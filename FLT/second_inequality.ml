(* ========================================================================= *)
(* The second inequality of global class field theory by Kummer theory: for  *)
(* a Galois extension l/k of number fields with solvable group, the index    *)
(* [I_k : k^x N(I_l)] divides [l:k] (Neukirch, ANT VI.4; Milne, CFT VII).    *)
(* The statements are idelic, in the conventions of unit_ideles.ml and       *)
(* adele_basechange.ml, and the file adds no constants. The route, in        *)
(* stages: (A) local indices of n-th powers; (B) Kummer theory of finite     *)
(* extensions; (C) consequences of the first inequality; (D) the Kummer      *)
(* core, of prime degree p with mu_p in k; (E) norm transitivity, towers and *)
(* the descent from k(zeta_p). E2 is the second inequality in prime degree   *)
(* without mu_p in k; E3, the solvable case, is not done here.               *)
(*                                                                           *)
(* The index of n-th powers, in FLT/localfield_units.ml.                     *)
(* For an abelian group A with subgroups W <= V such that V^n = W, V has no  *)
(* n-torsion and A/W is finite, [A : A^n] = |A[n]| [V : W]                   *)
(* (ABELIAN_GROUP_POWERS_INDEX): [A : A^n] is the order of the cokernel of   *)
(* the n-th power map on the finite group A/W                                *)
(* (ABELIAN_GROUP_POWERS_INDEX_KERNEL, by the third isomorphism theorem),    *)
(* the cokernel and the kernel of an endomorphism of a finite abelian group  *)
(* have the same order (FINITE_ABELIAN_GROUP_ENDOMORPHISM_COKERNEL), and     *)
(* that kernel is the product of the images of A[n] and V, which meet        *)
(* trivially (ABELIAN_GROUP_POWERS_KERNEL_CARD). With a valuation: if v : A  *)
(* -> Z is additive with v(p) = 1, and the kernel of v is the image of G     *)
(* under an injective homomorphism h, then [A : A^n] = n [G : G^n]           *)
(* (ABELIAN_GROUP_POWERS_INDEX_VALUATION), with the transversal (i, C) |->   *)
(* p^i h(c) for i < n and c a representative of the coset C of G^n           *)
(* (HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL of FLT/localfield_units.ml).         *)
(*                                                                           *)
(* A1, in FLT/localfield_units.ml.                                           *)
(* For a complete DVR r of characteristic 0 with maximal ideal m and finite  *)
(* residue field, and n nonzero, [r^x : r^xn] = |mu_n(r)| |r/(n)| and [K^x : *)
(* K^xn] = n |mu_n(r)| |r/(n)| for the fraction field K = fraction_ring r    *)
(* (DVR_UNITS_MOD_POWERS). Route: (n) = m^e (DVR_IDEAL_MAXIMAL_POW). For the *)
(* principal units V = U^(e+1) and W = U^(2e+1) of localfield_units.ml, the  *)
(* n-th power maps V into W (PRINCIPAL_UNITS_POW, from (1 + y)^n = 1 + n y + *)
(* y^2 w) and onto W (PRINCIPAL_UNITS_POW_SURJECTIVE), V has no n-torsion    *)
(* (PRINCIPAL_UNITS_POW_EQ_1), r^x/W is finite                               *)
(* (CARD_QUOTIENT_PRINCIPAL_UNITS) and [V : W] = q^e = |r/m^e|               *)
(* (CARD_QUOTIENT_PRINCIPAL_UNITS_ADD, CARD_IMAGE_RING_COSET_IDEAL_POW);     *)
(* r^x/r^xn is finite as a quotient of r^x/W (FINITE_QUOTIENT_GROUP_MONO).   *)
(* The fraction field: for any field of fractions (r,k) h of a DVR, [k^x :   *)
(* k^xn] = n [r^x : r^xn] (DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS), by      *)
(* ABELIAN_GROUP_POWERS_INDEX_VALUATION with v the valuation of m            *)
(* (DVR_DEDEKIND_VALUATION) and p the image of a generator of m.             *)
(*                                                                           *)
(* A2 (with mu_n in k). For a nonzero prime P of a number field k containing *)
(* a primitive n-th root of unity, [K_P^x : K_P^xn] = n^2 N(P)^(v_P(n)) for  *)
(* K_P = fraction_ring(adic_completion_ring O P)                             *)
(* (NUMBER_FIELD_ADIC_COMPLETION_UNITS_MOD_POWERS): A1 at the complete DVR   *)
(* O_P of DEDEKIND_ADIC_COMPLETION, whose residue field is O/P               *)
(* (DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD), whose valuations extend those   *)
(* of O (DEDEKIND_ADIC_COMPLETION_VALUATION) and whose characteristic is 0   *)
(* (RING_CHAR_MONOMORPHIC_IMAGE); the image of the root of unity has order n *)
(* in O_P, so O_P has exactly n n-th roots of unity                          *)
(* (ROOTS_OF_UNITY_RING_ORDER), and |O_P/(n)| = q^(v(n))                     *)
(* (DVR_CARD_QUOTIENT_IDEAL_GENERATED).                                      *)
(*                                                                           *)
(* A3 (at all infinite places at once). For n nonzero, [K_inf^x :            *)
(* K_inf^xn] is 2^r1 if n is even and 1 if n is odd, for the infinite adeles *)
(* K_inf = infinite_adele_ring k of adele_ring.ml                            *)
(* (NUMBER_FIELD_INFINITE_ADELES_UNITS_MOD_POWERS). Powers are taken         *)
(* componentwise (INFINITE_ADELE_RING_POW), and the values at the real       *)
(* embeddings are real (INFINITE_ADELE_RING_REAL). A unit that is positive   *)
(* at the real embeddings when n is even is an n-th power                    *)
(* (INFINITE_ADELE_RING_ROOT): at a real embedding take the real root, at a  *)
(* pair g, cnj o g of complex embeddings take a root at the representative   *)
(* @h. |h| = |g| of the pair and its conjugate at the other. The quotient is *)
(* counted by the transversal of the elements with value -1 on a set of real *)
(* embeddings and 1 elsewhere.                                               *)
(*                                                                           *)
(* A4. For p prime with mu_p in k and a finite set S of nonzero primes       *)
(* containing those above p, prod_{P in S} [K_P^x : K_P^xp] [K_inf^x :       *)
(* K_inf^xp] = p^(2 (|S|                                                     *)
(* + #infinite places)) (NUMBER_FIELD_LOCAL_UNITS_MOD_POWERS_PRODUCT): by A2 *)
(* and A3, the norm of (p), which is p^[k:Q]                                 *)
(* (RING_OF_INTEGERS_IDEAL_NORM_INTEGER), is the product of the              *)
(* N(P)^(v_P(p)) over S (IDEAL_NORM_FACTORIZATION, the other primes of S     *)
(* contributing 1), and r1 + [k:Q] = 2 #infinite places                      *)
(* (CARD_INFINITE_PLACES); for p odd there are no real embeddings            *)
(* (REAL_EMBEDDINGS_EMPTY_ROOT_OF_UNITY: a real embedding maps a root of     *)
(* unity of order n > 2 to +-1).                                             *)
(*                                                                           *)
(* B1 (Kummer theory of finitely many radicals; Neukirch, ANT IV.3). If k    *)
(* has n distinct n-th roots of unity and l is generated over h(k) by a      *)
(* finite set of n-th roots of elements of k, then l/k is finite Galois and  *)
(* abelian of exponent n (KUMMER_EXTENSION_RADICALS: composita of the        *)
(* one-radical extensions of KUMMER_EXTENSION_ABELIAN by                     *)
(* GALOIS_EXTENSION_COMPOSITUM, and each automorphism multiplies each        *)
(* radical by a root of unity, GALOIS_GROUP_KUMMER_ROOT_OF_UNITY). For n = p *)
(* prime and nonzero radicals, [l:k] is the index of k^xp in the subgroup    *)
(* Delta of k^x generated by k^xp and the radicands, and a unit of k is a    *)
(* p-th power in l exactly when it lies in Delta                             *)
(* (KUMMER_EXTENSION_PRIME_RADICALS). Route: induction on the radicals. Over *)
(* an intermediate field s with p distinct p-th roots of unity, [s(d):s] is  *)
(* 1 or p as d is in s or not (KUMMER_PRIME_INTERMEDIATE, from               *)
(* KUMMER_EXTENSION_CYCLIC_INTERMEDIATE), and an element y of s(d) with y^p  *)
(* in s is f d^j with f in s (KUMMER_PRIME_INTERMEDIATE_POWER: a generator t *)
(* of the Galois group has t d = c d and t y = c^j y, so y d^(p-j) is fixed  *)
(* by t). The p-th roots of unity of l are those of h(k)                     *)
(* (FIELD_EXTENSION_ROOTS_OF_UNITY); adjoining to a subgroup H containing N  *)
(* an element b with b^p in N multiplies [H : N] by p unless b is in H       *)
(* (HAS_SIZE_QUOTIENT_SUBGROUP_GENERATED_INSERT_PRIME, through               *)
(* HAS_SIZE_SUBGROUP_GENERATED_INSERT_PRIME in G/N); and degrees multiply in *)
(* towers (EXTENSION_DEGREE_TOWER_LAW).                                      *)
(*                                                                           *)
(* B2 (unit radicands are unramified away from p), in FLT/kummerfinite.ml    *)
(* with RING_OF_INTEGERS_POW_IMP.                                            *)
(* If each radicand c has v_P(c) = 0 at a nonzero prime P with p NOTIN P,    *)
(* every prime Q of O_l above P has trivial inertia group                    *)
(* (NUMBER_FIELD_KUMMER_INERTIA_GROUP; the hypothesis of                     *)
(* NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM): write c = a1 / b1 with a1, b1   *)
(* in O_k \ P (DEDEKIND_VALUATION_POS); x = h(b1) a is in O_l, since x^p is  *)
(* (RING_OF_INTEGERS_POW_IMP), and not in Q; an inertia element f has f x =  *)
(* z x with z = f(a) / a a p-th root of unity, so (z - 1) x is in Q and z =  *)
(* 1 (ROOTS_OF_UNITY_EQ_MOD_IDEAL).                                          *)
(*                                                                           *)
(* B3 (the decomposition-group criterion). For a Galois extension l/k of     *)
(* number fields, k with n distinct n-th roots of unity, a nonzero a in l    *)
(* with a^n = h c and Q above P, the image c_P of c in K_P is an n-th power  *)
(* exactly when the decomposition group D(Q) fixes a                         *)
(* (NUMBER_FIELD_KUMMER_DECOMPOSITION_GROUP); so for l generated by such     *)
(* radicals, D(Q) is trivial exactly when every radicand is an n-th power in *)
(* K_P (NUMBER_FIELD_KUMMER_DECOMPOSITION_TRIVIAL). The field theory is      *)
(* KUMMER_LOCAL_POWER_CRITERION, for embeddings jk: k -> kp, jl: l -> lq and *)
(* a Galois extension hq: kp -> lq with hq o jk = jl o h whose Galois group  *)
(* is the image of a set G of automorphisms of l acting compatibly: if jk(c) *)
(* = z^n, then jl(a) / hq(z) is an n-th root of unity of lq, hence the image *)
(* of one of k (FIELD_EXTENSION_ROOTS_OF_UNITY), so jl(a) is in the image of *)
(* kp and fixed by the Galois group; conversely jl(a) fixed by the Galois    *)
(* group is hq(z) (FIXED_FIELD_GALOIS_GROUP), and z^n = jk(c). The number    *)
(* field case takes the components x |-> x_P                                 *)
(* (FINITE_ADELE_COMPONENT_MONOMORPHISM) and NUMBER_FIELD_COMPLETION_GALOIS  *)
(* and NUMBER_FIELD_ADIC_COMPLETION_EXTENSION.                               *)
(*                                                                           *)
(* D1 (the box index; with finiteness hypotheses on the local indices). For  *)
(* a finite set S of nonzero primes, subgroups H_P of K_P^x (P in S) and     *)
(* H_inf of K_inf^x of finite index, the box B = {x in U_S | x_P in H_P for  *)
(* P in S, x_inf in H_inf} in the unit ideles U_S = unit_ideles_outside k S  *)
(* has [U_S : B] = prod_{P in S} [K_P^x : H_P] [K_inf^x : H_inf]             *)
(* (NUMBER_FIELD_UNIT_IDELES_BOX_INDEX). The components x |-> x_inf and x    *)
(* |-> x_P are ring homomorphisms of the adeles                              *)
(* (RING_HOMOMORPHISM_ADELE_COMPONENTS), so B is a subgroup; the transversal *)
(* is the ideles with a chosen representative of a coset of H_P at each P in *)
(* S (RIGHT_COSET_CHOICE), one of H_inf at infinity and 1 elsewhere          *)
(* (UNIT_IDELES_OUTSIDE_PRESCRIBED), indexed by a cartesian product          *)
(* (CARD_CARTESIAN_PRODUCT).                                                 *)
(*                                                                           *)
(* E0. For a tower k -> m -> e of number fields and an adele x of e,         *)
(* N_{e/k}(x) = N_{m/k}(N_{e/m}(x)) for the idelic norms of                  *)
(* adele_basechange.ml (IDELIC_NORM_TOWER). At infinity the complex          *)
(* embeddings of e over an embedding w of k are the disjoint union, over the *)
(* extensions u of w to m, of those over u (INFINITE_IDELIC_NORM_TOWER); at  *)
(* a prime p of O_k the primes of O_e above p are the disjoint union, over   *)
(* the primes P of O_m above p, of those above P (FINITE_IDELIC_NORM_TOWER), *)
(* and the local norms compose (ADIC_COMPLETION_NORM_TOWER, from             *)
(* ALGEBRA_TRACE_NORM_TOWER and DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE,  *)
(* with ALGEBRA_NORM_EQ_ON_CARRIER: maps that agree on k give the same       *)
(* norm). The idelic norm of the trivial extension (k,k) along I is the      *)
(* identity (IDELIC_NORM_I).                                                 *)
(*                                                                           *)
(* E1 (towers; with finiteness hypotheses, since CARD of an infinite set is  *)
(* unspecified).                                                             *)
(* For k -> m -> e with [I_k : k^x N_{m/k}(I_m)] and [I_m : m^x              *)
(* N_{e/m}(I_e)] finite, [I_k : k^x N_{e/k}(I_e)] is finite and divides      *)
(* their product (NUMBER_FIELD_NORM_INDEX_TOWER). The group core: for f: H   *)
(* -> G of abelian groups, subgroups a <= b of G and k of H with f(k) <= a   *)
(* and f(H) <= b <= a f(H), [G:a] divides [G:b] [H:k]                        *)
(* (ABELIAN_INDEX_TOWER_DIVIDES: b/a is the image of H/k, and [G/a : b/a] =  *)
(* [G:b]); it applies with f = N_{m/k}, by E0 and N_{m/k}(m^x) <= k^x        *)
(* (IDELIC_NORM_PRINCIPAL_IDELES). The norm groups move down a commutative   *)
(* square of number fields: for g o f = j o h, the norm from e to k maps     *)
(* NG(e,w) into NG(k,l) (IDELIC_NORM_NORM_GROUP_TRANSFER, by E0 twice and    *)
(* IDELIC_NORM_PRINCIPAL_IDELES).                                            *)
(*                                                                           *)
(* E2, the descent step (no induction on p). For a Galois extension l/k of   *)
(* degree n, the n-th power of every idele of k is a norm from l             *)
(* (IDELIC_NORM_POW_EXTENSION_DEGREE): at a prime p with Q above p the local *)
(* degree |D(Q)| divides n (NUMBER_FIELD_COMPLETION_DEGREE_DIVIDES) and u^n  *)
(* = N(u^(n/d)) (ALGEBRA_TRACE_NORM_BASE); at a real place whose extensions  *)
(* are all complex, conjugation pairs off the n extensions, so n is even;    *)
(* IDELIC_NORM_LOCAL_NORMS assembles these. For a commuting square k -> l -> *)
(* e, k -> m -> e with l/k and m/k Galois of coprime degrees, [I_k : k^x     *)
(* N_{l/k}(I_l)] is finite and divides [I_m : m^x N_{e/m}(I_e)] when the     *)
(* latter is finite (NUMBER_FIELD_NORM_INDEX_DESCENT): I_k = k^x             *)
(* N_{l/k}(I_l) N_{m/k}(I_m) by the two power maps and Bezout, and N_{m/k}   *)
(* maps m^x N_{e/m}(I_e) into k^x N_{l/k}(I_l) by E0 on both sides of the    *)
(* square; the group core is ABELIAN_INDEX_COVER_DIVIDES (G = c f(H) and     *)
(* f(k) <= c give [G:c] dividing [H:k]). With m = k(zeta_p) and e = l m this *)
(* reduces E2 to the Kummer case D4.                                         *)
(*                                                                           *)
(* For l/k Galois of prime degree n and a nonzero prime p of k with Q above  *)
(* p, exactly one of the number of primes above p, the ramification index    *)
(* and the residue degree of Q is n and the other two are 1                  *)
(* (NUMBER_FIELD_GALOIS_PRIME_DEGREE_SPLITTING): their product is n by       *)
(* NUMBER_FIELD_DECOMPOSITION_GROUP.                                         *)
(*                                                                           *)
(* C1 (consequences of the first inequality NUMBER_FIELD_FIRST_INEQUALITY).  *)
(* A cyclic Galois extension l/k in which every idele is a principal idele   *)
(* times a norm has degree 1 (NUMBER_FIELD_IDELIC_NORMS_DEGREE_ONE). If      *)
(* [l:k] <> 1, then for every finite set S there are a nonzero prime P of k  *)
(* outside S and Q above P with D(Q|P) <> {I}                                *)
(* (NUMBER_FIELD_NONSPLIT_PRIME_EXISTS, C1b): otherwise adjust an idele x by *)
(* a in k^x (IDELE_ADJUSTER_EXISTS for the ideal (n n N!), N! lying in every *)
(* prime of S) so that w = x/a is positive at the real places and, at P in   *)
(* S, w_P = 1 or v_P(w_P - 1) >= 2 v_P(n) + 1; then w_P is an n-th power     *)
(* (FINITE_ADELE_NEAR_ONE_POW, from DVR_FRACTION_POW_NEAR_ONE,               *)
(* PRINCIPAL_UNITS_POW_SURJECTIVE and                                        *)
(* NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM) and hence a local norm         *)
(* (NUMBER_FIELD_COMPLETION_POW_DEGREE_NORM), outside S the local extensions *)
(* are trivial (NUMBER_FIELD_COMPLETION_SPLIT_NORM, by                       *)
(* NUMBER_FIELD_COMPLETION_DEGREE: [L_Q:K_P] = |D(Q)|), and                  *)
(* IDELIC_NORM_LOCAL_NORMS makes w a norm.                                   *)
(*                                                                           *)
(* C3 (the Kummer lemma, Neukirch VI (4.3)). For p prime with mu_p in k,     *)
(* finite disjoint sets S, T of nonzero primes with S containing the primes  *)
(* over p and generating the class group, the S-units mapping onto the       *)
(* T-components of the finite unit ideles outside S modulo p-th powers (in   *)
(* the form: every x in finite_unit_ideles_outside (ring_of_integers k) S),  *)
(* and u an (S u T)-unit that is a p-th power at S and positive at the real  *)
(* embeddings, any p-th root b of h(u) generating an extension m of k lies   *)
(* in h(k) (NUMBER_FIELD_KUMMER_LEMMA_RADICAL).                              *)
(* Every idele is c y with c principal and y a unit outside S                *)
(* (IDELES_PRINCIPAL_UNIT_IDELES_OUTSIDE); an S-unit s adjusts y at T; w =   *)
(* y/s is then a local norm at S (m splits there: B3's                       *)
(* NUMBER_FIELD_KUMMER_DECOMPOSITION_TRIVIAL), at T (a p-th power) and       *)
(* elsewhere (m is unramified there by B2, and                               *)
(* NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM applies to the unit w_P), and no  *)
(* real place of k becomes complex in m (KUMMER_RADICAL_REAL_PLACES: for p = *)
(* 2, t(b)^2 = g(u) > 0 forces t(b) real, COMPLEX_POW_2_POS_REAL); so C1a    *)
(* gives [m:k] = 1, and KUMMER_PRIME_INTERMEDIATE puts b in h(k).            *)
(*                                                                           *)
(* C3 in conclusion form: under C3's hypotheses an (S u T)-unit u that is a  *)
(* p-th power at S and positive at the real embeddings is a p-th power in k  *)
(* (NUMBER_FIELD_KUMMER_LEMMA), with the p-th root b of h(u) taken in an     *)
(* algebraic closure (ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH,                    *)
(* ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) and the number field k(b) finite     *)
(* over k by B1.                                                             *)
(*                                                                           *)
(* C2 (primes with a given decomposition group, in the form D2 uses). For    *)
(* mu_p in k, a and x nonzero with x not of the form a^j c^p, and a finite   *)
(* set F of primes containing those over p and those where a or x is not a   *)
(* unit, there is a prime P outside F at which a is a p-th power and x is    *)
(* not (NUMBER_FIELD_KUMMER_SPLIT_NONSPLIT_PRIME). In an algebraic closure   *)
(* take m = k(alpha) and e = k(alpha, xi) with alpha^p = a and xi^p = x: e/m *)
(* is Galois of degree p (KUMMER_PRIME_INTERMEDIATE; xi is not in m by       *)
(* KUMMER_PRIME_INTERMEDIATE_POWER), so C1b gives a prime of m off the       *)
(* primes over F (NUMBER_FIELD_PRIMES_ABOVE_SET) whose decomposition group   *)
(* in e/m is nontrivial. Below it the decomposition group in e/k is cyclic   *)
(* (NUMBER_FIELD_UNRAMIFIED_DECOMPOSITION_CYCLIC, with B2) of exponent p     *)
(* (KUMMER_EXTENSION_RADICALS), hence generated by any sigma <> 1 of the     *)
(* smaller group (CYCLIC_GROUP_EXPONENT_PRIME_GENERATOR), and sigma fixes    *)
(* alpha but not xi (GALOIS_GROUP_EQ_ON_GENERATORS); B3 turns this into the  *)
(* local powers.                                                             *)
(*                                                                           *)
(* D3 (the Kummer box lies in the norm group). For l = k(b) with b^p = h a,  *)
(* mu_p in k, S containing the primes over p and those where v(a) <> 0, and  *)
(* a a p-th power at every P of a set T disjoint from S, every idele that is *)
(* a unit outside S u T, a p-th power at S and a p-th power at infinity is   *)
(* an idelic norm from l (NUMBER_FIELD_KUMMER_BOX_NORMS): at S the local     *)
(* degree divides p (KUMMER_RADICAL_EXTENSION_DEGREE: [l:k] divides p, and   *)
(* is 1 iff b is in h(k)), so x_P = t^p is a local norm                      *)
(* (NUMBER_FIELD_COMPLETION_POW_DEGREE_NORM); at T l splits (B3); outside S  *)
(* u T l is unramified (B2) and x_P is a unit                                *)
(* (NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM); at a real place x is a square  *)
(* when p = 2, and for p odd k has no real places.                           *)
(*                                                                           *)
(* D4 (the Kummer core). With C the principal ideles, U = U_{S u T} and B    *)
(* the box of D3, [I_k : C B] [C n U : C n B] = [U : B]                      *)
(* (ABELIAN_INDEX_SETMUL_BOX, through ABELIAN_QUOTIENT_INDEX_TOWER, when C U *)
(* = I_k); [U : B] = p^(2s) with s = |S| + #inf                              *)
(* (NUMBER_FIELD_KUMMER_BOX_INDEX, by D1 and A4); C n B consists of the p-th *)
(* powers of the (S u T)-units by C3 (NUMBER_FIELD_KUMMER_PRINCIPAL_BOX), of *)
(* index p^(s + |T|) (NUMBER_FIELD_KUMMER_PRINCIPAL_BOX_INDEX, by            *)
(* NUMBER_FIELD_S_UNITS_MOD_POWERS); so [I_k : C B] = p when |T| = s - 1,    *)
(* and D3 makes the norm index finite and a divisor of p                     *)
(* (NUMBER_FIELD_KUMMER_NORM_INDEX_BOX). For the full D4                     *)
(* (NUMBER_FIELD_KUMMER_NORM_INDEX: l = k(b), b^p in h(k), b not in h(k)) S  *)
(* consists of primes whose classes generate the class group                 *)
(* (NUMBER_FIELD_CLASS_GROUP_PRIMES), the primes over p and those of a, and  *)
(* T comes from D2.                                                          *)
(*                                                                           *)
(* D2 (the auxiliary primes). For mu_p in k, S finite containing the primes  *)
(* over p and an S-unit a that is not a p-th power, there is a set T of s -  *)
(* 1 primes outside S at which a is a p-th power and such that every finite  *)
(* unit idele outside S agrees with an S-unit modulo p-th powers at T, in    *)
(* C3's form (NUMBER_FIELD_KUMMER_AUXILIARY_PRIMES). Induction on j < s: the *)
(* S-units W_j that are p-th powers at T_j form a subgroup                   *)
(* (NUMBER_FIELD_S_UNITS_LOCAL_POWERS_SUBGROUP, through                      *)
(* SUBGROUP_OF_FAMILY_PREIMAGES) with [W_j : O_S^xp] = p^(s - j); while j <= *)
(* s - 2 some x in W_j lies outside <a, O_S^xp>, which has index p           *)
(* (ABELIAN_QUOTIENT_SUBGROUP_IMAGE), C2 gives the next prime P, and at P    *)
(* the class of x generates the local units modulo p-th powers               *)
(* (NUMBER_FIELD_ADIC_UNITS_MOD_POWERS_GENERATOR, from [O_P^x : O_P^xp] = p  *)
(* for P not over p, the integral half of A2:                                *)
(* NUMBER_FIELD_ADIC_INTEGERS_UNITS_MOD_POWERS). So a power x^m adjusts the  *)
(* S-unit at P, and W_j = <x, W_(j+1)> gives [W_(j+1) : O_S^xp] = p^(s - j - *)
(* 1) (HAS_SIZE_QUOTIENT_SUBGROUP_GENERATED_INSERT_PRIME). The components of *)
(* the adele map at P form a ring homomorphism                               *)
(* (NUMBER_FIELD_ADELE_MAP_COMPONENT), S-units are local units outside S     *)
(* (NUMBER_FIELD_S_UNIT_ADIC_UNIT), and the local units are closed under     *)
(* division (NUMBER_FIELD_ADIC_UNIT_DIV).                                    *)
(*                                                                           *)
(* E2. For a Galois extension l/k of prime degree p, [I_k : k^x N(I_l)] is   *)
(* finite and divides p (NUMBER_FIELD_NORM_INDEX_PRIME_DEGREE): in an        *)
(* algebraic closure c of l with a primitive p-th root of unity zeta         *)
(* (ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY), k' = k(zeta) has    *)
(* degree less than p over k (EXTENSION_DEGREE_ROOT_OF_UNITY_LT of           *)
(* FLT/infgalois.ml), e' = l k' is Galois of degree p over k'                *)
(* (GALOIS_COMPOSITUM_PRIME_DEGREE of FLT/infgalois.ml) and Kummer           *)
(* (KUMMER_CYCLIC_EXTENSION), so D4 gives NI(k',e') | p, and the descent     *)
(* gives NI(k,l) | NI(k',e'). GALOIS_EXTENSION_EQ_IMAGE of Library/galois.ml *)
(* moves the base of an extension to its image in c.                         *)
(*                                                                           *)
(* Uses: FLT/localfield_units.ml (the principal units and their indices,     *)
(* HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL, the index of n-th powers and A1;     *)
(* through it FLT/localfield.ml,                                             *)
(* ANT/dedekind_valuation.ml, ANT/dedekind_struct.ml and                     *)
(* Library/ring_groups.ml) and FLT/unit_ideles.ml (the ideles; through it    *)
(* FLT/adele_ring.ml, FLT/ideles.ml, ANT/infinite_places.ml,                 *)
(* ANT/ring_of_integers.ml and Multivariate/transcendentals.ml) and          *)
(* FLT/localfield_unitcoh.ml (for CARD_CARTESIAN_PRODUCT of                  *)
(* FLT/tate_lattices.ml, generic) and FLT/sidele_cohomology.ml (for B3:      *)
(* NUMBER_FIELD_COMPLETION_GALOIS; through it                                *)
(* FLT/adele_galois.ml, FLT/sunit_rank.ml, ANT/unit_theorem.ml and           *)
(* ANT/splitting_types.ml). E0 uses                                          *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE of FLT/localfield_absgal.ml,   *)
(* loaded through FLT/adele_basechange.ml. And FLT/first_inequality.ml       *)
(* (part (C): NUMBER_FIELD_FIRST_INEQUALITY; it needs only                   *)
(* FLT/sidele_cohomology.ml). And                                            *)
(* FLT/kummerfinite.ml, for B2.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 64 of the 66 theorems of this file are kept.  *)

needs "FLT/localfield_units.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/localfield_unitcoh.ml";;
needs "FLT/sidele_cohomology.ml";;
needs "FLT/first_inequality.ml";;
needs "FLT/kummerfinite.ml";;

(* ------------------------------------------------------------------------- *)
(* A2: n-th powers at a prime of a number field.                             *)
(* ------------------------------------------------------------------------- *)

(* A2 (with mu_n in k).                                                      *)
let NUMBER_FIELD_ADIC_COMPLETION_UNITS_MOD_POWERS = prove
 (`!k:A ring P n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(n = 0) /\
        (?z. z IN ring_carrier k /\ ring_order k z = n)
        ==> group_carrier
             (quotient_group
               (unit_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
               {ring_pow (fraction_ring
                           (adic_completion_ring (ring_of_integers k) P)) x n |
                x | ring_unit (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                              x})
            HAS_SIZE
            n EXP 2 * ideal_norm (ring_of_integers k) P EXP
                      ideal_valuation (ring_of_integers k) P
                        (ideal_generated (ring_of_integers k)
                          {ring_of_num k n})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers k:A ring)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  (* the primitive root z is an integer of k of order n *)
  SUBGOAL_THEN
   `z IN ring_carrier(ring_of_integers k:A ring) /\
    ring_order (ring_of_integers k) z = n`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
      EXISTS_TAC `n:num` THEN ASM_MESON_TAC[RING_POW_RING_ORDER];
      REWRITE_TAC[ring_of_integers] THEN
      ASM_SIMP_TAC[RING_ORDER_SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers k) (P:A->bool)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(ring_of_integers k:A ring) = 0` ASSUME_TAC THENL
   [REWRITE_TAC[ring_of_integers; RING_CHAR_SUBRING_GENERATED] THEN
    ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (ring_of_integers k) n:A = ring_0(ring_of_integers k))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ring_of_num (ring_of_integers k) n:A`]
    DEDEKIND_ADIC_COMPLETION_VALUATION) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC `r = adic_completion_ring (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC
   `h = adic_completion_ring_map (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC `m = ideal_generated (r:(num->A->bool)ring)
                    (IMAGE (h:A->num->A->bool) P)` THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "val") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  (* the residue field of r is that of P *)
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring r (m:(num->A->bool)->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_RING_FINITENESS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring r (m:(num->A->bool)->bool))) =
    ideal_norm (ring_of_integers k) (P:A->bool)`
  (LABEL_TAC "q") THENL
   [REWRITE_TAC[ideal_norm] THEN ASM_SMT_TAC[ISOMORPHIC_RING_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(r:(num->A->bool)ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  (* n-th roots of unity in r *)
  SUBGOAL_THEN
   `{x | x IN ring_carrier(r:(num->A->bool)ring) /\
         ring_pow r x n = ring_1 r} HAS_SIZE n`
  (LABEL_TAC "roots") THENL
   [MP_TAC(ISPECL [`r:(num->A->bool)ring`; `(h:A->num->A->bool) z`; `n:num`]
      ROOTS_OF_UNITY_RING_ORDER) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DVR; PID];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPECL [`h:A->num->A->bool`; `ring_of_integers k:A ring`;
                     `r:(num->A->bool)ring`; `z:A`]
        RING_ORDER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the image of n in r *)
  SUBGOAL_THEN
   `ring_of_num r n = (h:A->num->A->bool) (ring_of_num k n)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `n:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:(num->A->bool)ring`; `m:(num->A->bool)->bool`; `n:num`]
    DVR_UNITS_MOD_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring r
           (ideal_generated r {(h:A->num->A->bool) (ring_of_num k n)}))) =
    ideal_norm (ring_of_integers k) (P:A->bool) EXP
    ideal_valuation (ring_of_integers k) P
      (ideal_generated (ring_of_integers k) {ring_of_num k n})`
  SUBST1_TAC THENL
   [REMOVE_THEN "q" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "val" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DVR_CARD_QUOTIENT_IDEAL_GENERATED THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM;
                    RING_OF_INTEGERS];
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM; RING_OF_INTEGERS]];
    ALL_TAC] THEN
  REMOVE_THEN "roots" (SUBST1_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  REWRITE_TAC[EXP_2; MULT_ASSOC]);;


(* ------------------------------------------------------------------------- *)
(* A3: n-th powers at the infinite places.                                   *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_RING_POW = prove
 (`!(k:A ring) z n.
        z IN ring_carrier(infinite_adele_ring k)
        ==> ring_pow (infinite_adele_ring k) z n =
            RESTRICTION (complex_embeddings k) (\g. z g pow n)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; INFINITE_ADELE_RING; complex_pow; BETA_THM] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION]);;

let INFINITE_ADELE_RING_REAL = prove
 (`!(k:A ring) z g.
        z IN ring_carrier(infinite_adele_ring k) /\ g IN real_embeddings k
        ==> real(z g)`,
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; REAL_EMBEDDINGS_CNJ] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CNJ] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* A unit of the infinite adeles, positive at the real embeddings when n is  *)
(* even, is an n-th power.                                                   *)
let INFINITE_ADELE_RING_ROOT = prove
 (`!(k:A ring) z n.
        ~(n = 0) /\ ring_unit (infinite_adele_ring k) z /\
        (EVEN n ==> !g. g IN real_embeddings k ==> &0 < Re(z g))
        ==> ?w. ring_unit (infinite_adele_ring k) w /\
                ring_pow (infinite_adele_ring k) w n = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_UNIT_INFINITE_ADELE_RING]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nz") o check (fun th ->
    is_conj(concl th) &&
    can (term_match [] `(z:(A->complex)->complex) IN s`)
        (lhand(concl th)))) THEN
  SUBGOAL_THEN
   `z IN cartesian_product (complex_embeddings k)
           (\g:A->complex. (:complex)) /\
    !g. g IN complex_embeddings k
        ==> (z:(A->complex)->complex)
              (RESTRICTION (ring_carrier k) (cnj o g)) = cnj(z g)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sym")) THENL
   [UNDISCH_TAC `(z:(A->complex)->complex) IN
                 ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  (* a root function on C, real on the real numbers where possible *)
  ABBREV_TAC
   `rt = \c. if real c /\ (&0 < Re c \/ ODD n) then Cx(root n (Re c))
             else @w. w pow n = c` THEN
  SUBGOAL_THEN
   `!c. ~(c = Cx(&0))
        ==> (rt:complex->complex) c pow n = c /\ ~(rt c = Cx(&0)) /\
            (real c /\ (&0 < Re c \/ ODD n) ==> real(rt c))`
  (LABEL_TAC "rt") THENL
   [X_GEN_TAC `c:complex` THEN DISCH_TAC THEN EXPAND_TAC "rt" THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_CX] THENL
     [SUBGOAL_THEN `Cx(Re c) = c` ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL]; ALL_TAC] THEN
      REWRITE_TAC[GSYM CX_POW; CX_INJ; ROOT_EQ_0] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`n:num`; `Re c`] REAL_POW_ROOT) THEN ANTS_TAC THENL
         [ASM_SMT_TAC[REAL_LT_IMP_LE]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~(c = Cx(&0))` THEN
        UNDISCH_TAC `Cx(Re c) = c` THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[]];
      MP_TAC(ISPECL [`c:complex`; `n:num`] EXISTS_COMPLEX_ROOT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SELECT_RULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `(@w:complex. w pow n = c) pow n = c` THEN
      ASM_REWRITE_TAC[COMPLEX_POW_ZERO] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* a representative of each conjugate pair of embeddings *)
  ABBREV_TAC
   `rp = \g:A->complex. @h. h IN complex_embeddings k /\
                            (\x. norm(h x)) = (\x. norm(g x))` THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (\x. norm(RESTRICTION (ring_carrier k) (cnj o g) x)) =
            (\x. norm(g x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (rp:(A->complex)->(A->complex)) g IN complex_embeddings k /\
            (rp g = g \/ rp g = RESTRICTION (ring_carrier k) (cnj o g)) /\
            rp(RESTRICTION (ring_carrier k) (cnj o g)) = rp g`
  (LABEL_TAC "rp") THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(rp:(A->complex)->(A->complex)) g IN complex_embeddings k /\
      (\x. norm(rp g x)) = (\x. norm((g:A->complex) x))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "rp" THEN REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `g:A->complex`;
                     `(rp:(A->complex)->(A->complex)) g`]
        COMPLEX_EMBEDDINGS_NORM_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      SIMP_TAC[FUN_EQ_THM];
      EXPAND_TAC "rp" THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> RESTRICTION (ring_carrier k) (cnj o g) IN complex_embeddings k /\
            RESTRICTION (ring_carrier k)
              (cnj o RESTRICTION (ring_carrier k) (cnj o g)) = g`
  (LABEL_TAC "cj") THENL
   [SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings k)
     (\g:A->complex. if rp g = g then (rt:complex->complex)(z g)
                     else cnj(rt(z(rp g))))` THEN
  ABBREV_TAC
   `w = RESTRICTION (complex_embeddings k)
     (\g:A->complex. if rp g = g then (rt:complex->complex)(z g)
                     else cnj(rt(z(rp g))))` THEN
  SUBGOAL_THEN
   `!h:A->complex.
        h IN complex_embeddings k
        ==> (w:(A->complex)->complex) h =
            if rp h = h then (rt:complex->complex)(z h)
            else cnj(rt(z(rp h)))`
  (LABEL_TAC "wv") THENL
   [EXPAND_TAC "w" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  (* the values of w and their n-th powers *)
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> ~((w:(A->complex)->complex) g = Cx(&0)) /\ w g pow n = z g /\
            w(RESTRICTION (ring_carrier k) (cnj o g)) = cnj(w g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    USE_THEN "cj" (MP_TAC o SPEC `g:A->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "rp" (MP_TAC o SPEC `g:A->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "sym" (MP_TAC o SPEC `g:A->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "nz" (MP_TAC o SPEC `g:A->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `g' = RESTRICTION (ring_carrier k) (cnj o (g:A->complex))` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    USE_THEN "nz" (MP_TAC o SPEC `g':A->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "wv" (fun th ->
      REWRITE_TAC[MP (SPEC `g:A->complex` th)
                     (ASSUME `(g:A->complex) IN complex_embeddings k`);
                  MP (SPEC `g':A->complex` th)
                     (ASSUME `(g':A->complex) IN complex_embeddings k`)]) THEN
    USE_THEN "rt" (fun th ->
      MP_TAC(MP (SPEC `(z:(A->complex)->complex) g'` th)
                (ASSUME `~((z:(A->complex)->complex) g' = Cx(&0))`)) THEN
      MP_TAC(MP (SPEC `(z:(A->complex)->complex) g` th)
                (ASSUME `~((z:(A->complex)->complex) g = Cx(&0))`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "rg"))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (K ALL_TAC))) THEN
    ASM_CASES_TAC `(rp:(A->complex)->(A->complex)) g = g` THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `g':A->complex = g` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `g':A->complex = g`)) THEN
      SUBGOAL_THEN `cnj((z:(A->complex)->complex) g) = z g`
      (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM REAL_CNJ] THEN
      REMOVE_THEN "rg" MATCH_MP_TAC THEN
      SUBGOAL_THEN `(g:A->complex) IN real_embeddings k` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[REAL_CNJ]; ALL_TAC] THEN
      ASM_CASES_TAC `EVEN n` THEN ASM_SIMP_TAC[GSYM NOT_EVEN];
      SUBGOAL_THEN `(rp:(A->complex)->(A->complex)) g = g'` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `~((rp:(A->complex)->(A->complex)) g = g)`;
                  ASSUME `(rp:(A->complex)->(A->complex)) g = g'`;
                  ASSUME `(rp:(A->complex)->(A->complex)) g' = rp g`] THEN
      REWRITE_TAC[CNJ_EQ_0; GSYM CNJ_POW; CNJ_CNJ;
                  ASSUME `(rt:complex->complex)
                           ((z:(A->complex)->complex) g') pow n = z g'`;
                  ASSUME `~((rt:complex->complex)
                            ((z:(A->complex)->complex) g') = Cx(&0))`] THEN
      ASM_REWRITE_TAC[CNJ_CNJ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:(A->complex)->complex) IN
                ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "w" THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING_POW] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `(z:(A->complex)->complex) IN
     cartesian_product (complex_embeddings k)
       (\g:A->complex. (:complex))`)) THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:(A->complex)->complex) IN EXTENSIONAL (complex_embeddings k)`
  MP_TAC THENL [ASM_REWRITE_TAC[IN]; REWRITE_TAC[IN_EXTENSIONAL]] THEN
  DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `g:A->complex` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* A3.                                                                       *)
let NUMBER_FIELD_INFINITE_ADELES_UNITS_MOD_POWERS = prove
 (`!k:A ring n.
        number_field k /\ ~(n = 0)
        ==> group_carrier
             (quotient_group (unit_group(infinite_adele_ring k))
               {ring_pow (infinite_adele_ring k) x n | x |
                ring_unit (infinite_adele_ring k) x})
            HAS_SIZE (if EVEN n then 2 EXP CARD(real_embeddings k) else 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{ring_pow (infinite_adele_ring k) x n | x |
     ring_unit (infinite_adele_ring k) x} normal_subgroup_of
    unit_group(infinite_adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
    SUBGOAL_THEN
     `{ring_pow (infinite_adele_ring k) x n | x |
       ring_unit (infinite_adele_ring k) x} =
      IMAGE (\x. group_pow (unit_group(infinite_adele_ring k)) x n)
            (group_carrier(unit_group(infinite_adele_ring(k:A ring))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(infinite_adele_ring(k:A ring))` THEN
    SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP;
             CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(real_embeddings(k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `complex_embeddings(k:A ring)` THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[real_embeddings] THEN SET_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(INST_TYPE [`:num`,`:K`]
      HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL) THEN
    MAP_EVERY EXISTS_TAC
     [`\i:num. ring_1(infinite_adele_ring(k:A ring))`; `{0}`] THEN
    ASM_REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING; IN_SING; UNIT_GROUP;
                    IN_ELIM_THM; RING_UNIT_1] THEN
    REWRITE_TAC[group_div; UNIT_GROUP; RING_INV_1] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:(A->complex)->complex` THEN DISCH_TAC THEN
      EXISTS_TAC `0` THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER] THEN
      MP_TAC(ISPECL [`k:A ring`; `x:(A->complex)->complex`; `n:num`]
        INFINITE_ADELE_RING_ROOT) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MESON_TAC[]]] THEN
  ABBREV_TAC
   `sg = \S. RESTRICTION (complex_embeddings k)
              (\g:A->complex. if g IN S then --Cx(&1) else Cx(&1))` THEN
  SUBGOAL_THEN
   `!S. S SUBSET real_embeddings k
        ==> (sg:((A->complex)->bool)->(A->complex)->complex) S IN
            ring_carrier(infinite_adele_ring k) /\
            ring_unit (infinite_adele_ring k) (sg S) /\
            ring_mul (infinite_adele_ring k) (sg S) (sg S) =
            ring_1(infinite_adele_ring k)`
  (LABEL_TAC "sg") THENL
   [X_GEN_TAC `S:(A->complex)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "sg" THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
      ASM_CASES_TAC `(g:A->complex) IN S` THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `RESTRICTION (ring_carrier k) (cnj o g) = (g:A->complex)`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ; SUBSET];
          ASM_REWRITE_TAC[CNJ_NEG; CNJ_CX]];
        COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
        UNDISCH_TAC `~((g:A->complex) IN S)` THEN
        SUBGOAL_THEN
         `RESTRICTION (ring_carrier k)
           (cnj o RESTRICTION (ring_carrier k) (cnj o g)) = (g:A->complex)`
        (fun th -> MP_TAC th) THENL
         [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
        ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ; SUBSET]];
      DISCH_TAC THEN ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
      EXPAND_TAC "sg" THEN
      REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION] THEN CONJ_TAC THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG;
                  COMPLEX_MUL_LID; CX_INJ; COMPLEX_NEG_EQ_0] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:(A->complex)->bool`,`:K`;
                          `:(A->complex)->complex`,`:A`]
    HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL) THEN
  MAP_EVERY EXISTS_TAC
   [`sg:((A->complex)->bool)->(A->complex)->complex`;
    `{S | S SUBSET real_embeddings(k:A ring)}`] THEN
  ASM_SIMP_TAC[HAS_SIZE_POWERSET; HAS_SIZE; UNIT_GROUP; IN_ELIM_THM] THEN
  REWRITE_TAC[group_div; UNIT_GROUP] THEN CONJ_TAC THENL
   [(* every unit is a sign element times an n-th power *)
    X_GEN_TAC `x:(A->complex)->complex` THEN DISCH_TAC THEN
    EXISTS_TAC `{g | g IN real_embeddings k /\
                     Re((x:(A->complex)->complex) g) < &0}` THEN
    REWRITE_TAC[SUBSET_RESTRICT] THEN
    ABBREV_TAC `S = {g | g IN real_embeddings k /\
                         Re((x:(A->complex)->complex) g) < &0}` THEN
    SUBGOAL_THEN `S SUBSET real_embeddings(k:A ring)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN SET_TAC[]; ALL_TAC] THEN
    USE_THEN "sg" (MP_TAC o SPEC `S:(A->complex)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (infinite_adele_ring k)
        ((sg:((A->complex)->bool)->(A->complex)->complex) S) = sg S`
    SUBST1_TAC THENL [ASM_SMT_TAC[RING_RINV_UNIQUE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_mul (infinite_adele_ring k) x
                     ((sg:((A->complex)->bool)->(A->complex)->complex) S)`;
                   `n:num`] INFINITE_ADELE_RING_ROOT) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN `real((x:(A->complex)->complex) g) /\ ~(x g = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[INFINITE_ADELE_RING_REAL; RING_UNIT_INFINITE_ADELE_RING;
                    RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    EXPAND_TAC "sg" THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; RING_UNIT_IN_CARRIER] THEN
    EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `~((x:(A->complex)->complex) g = Cx(&0))` THEN
    UNDISCH_TAC `real((x:(A->complex)->complex) g)` THEN
    REWRITE_TAC[real; COMPLEX_EQ; RE_CX; IM_CX] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_MUL_RID; RE_NEG] THEN
    ASM_REAL_ARITH_TAC;
    (* distinct sign elements are distinct modulo n-th powers *)
    MAP_EVERY X_GEN_TAC
     [`S1:(A->complex)->bool`; `S2:(A->complex)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:(A->complex)->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))))) THEN
    USE_THEN "sg" (MP_TAC o SPEC `S2:(A->complex)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sg" (MP_TAC o SPEC `S1:(A->complex)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (infinite_adele_ring k)
        ((sg:((A->complex)->bool)->(A->complex)->complex) S2) = sg S2`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_SMT_TAC[RING_RINV_UNIQUE]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `g:A->complex` THEN
    ASM_CASES_TAC `(g:A->complex) IN real_embeddings k` THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN `?t. (x:(A->complex)->complex) g = Cx t /\ ~(t = &0)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `real((x:(A->complex)->complex) g) /\ ~(x g = Cx(&0))`
      MP_TAC THENL
       [ASM_SMT_TAC[INFINITE_ADELE_RING_REAL; RING_UNIT_INFINITE_ADELE_RING;
                      RING_UNIT_IN_CARRIER];
        MESON_TAC[REAL_EXISTS; CX_INJ]];
      ALL_TAC] THEN
    REMOVE_THEN "eq" (MP_TAC o C AP_THM `g:A->complex`) THEN
    EXPAND_TAC "sg" THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; INFINITE_ADELE_RING_POW; RESTRICTION;
                 RING_UNIT_IN_CARRIER] THEN
    SUBGOAL_THEN `&0 < (t:real) pow n` MP_TAC THENL
     [UNDISCH_TAC `EVEN n` THEN REWRITE_TAC[EVEN_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
      REWRITE_TAC[GSYM REAL_POW_POW] THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REWRITE_TAC[REAL_LT_POW_2];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CX_POW] THEN
    ASM_CASES_TAC `(g:A->complex) IN S1` THEN
    ASM_CASES_TAC `(g:A->complex) IN S2` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG;
                    COMPLEX_MUL_LID; COMPLEX_MUL_RID; GSYM CX_NEG;
                    GSYM CX_MUL; CX_INJ] THEN
    REAL_ARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* A4: the product formula for the local indices.                            *)
(* ------------------------------------------------------------------------- *)

(* A4.                                                                       *)
let NUMBER_FIELD_LOCAL_UNITS_MOD_POWERS_PRODUCT = prove
 (`!k:A ring p S.
        number_field k /\ prime p /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\ FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S)
        ==> nproduct S
             (\P. CARD(group_carrier
                    (quotient_group
                      (unit_group(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))
                      {ring_pow (fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)) x p |
                       x | ring_unit (fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)) x}))) *
            CARD(group_carrier
                  (quotient_group (unit_group(infinite_adele_ring k))
                    {ring_pow (infinite_adele_ring k) x p | x |
                     ring_unit (infinite_adele_ring k) x})) =
            p EXP (2 * (CARD S + CARD(infinite_places k)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "S")
    (LABEL_TAC "over")))))) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  (* the local factors *)
  SUBGOAL_THEN
   `nproduct S
     (\P. CARD(group_carrier
           (quotient_group
             (unit_group(fraction_ring
                (adic_completion_ring (ring_of_integers (k:A ring)) P)))
             {ring_pow (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)) x p |
              x | ring_unit (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)) x}))) =
    nproduct S
     (\P. p EXP 2 * ideal_norm (ring_of_integers k) P EXP
          ideal_valuation (ring_of_integers k) P
            (ideal_generated (ring_of_integers k) {ring_of_num k p}))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`]
      NUMBER_FIELD_ADIC_COMPLETION_UNITS_MOD_POWERS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[HAS_SIZE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NPRODUCT_MUL; NPRODUCT_CONST] THEN
  (* the norm of (p) *)
  SUBGOAL_THEN
   `nproduct S
     (\P. ideal_norm (ring_of_integers (k:A ring)) P EXP
          ideal_valuation (ring_of_integers k) P
            (ideal_generated (ring_of_integers k) {ring_of_num k p})) =
    p EXP extension_degree (subfield_generated k {},k) I`
  SUBST1_TAC THENL
   [ALL_TAC;
    (* the infinite factor *)
    MP_TAC(ISPECL [`k:A ring`; `p:num`]
      NUMBER_FIELD_INFINITE_ADELES_UNITS_MOD_POWERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [HAS_SIZE]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CARD_INFINITE_PLACES) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    SIMP_TAC[HAS_SIZE] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `p = 2` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[PRIME_ODD; NOT_ODD]; ALL_TAC] THEN
      DISCH_TAC THEN REWRITE_TAC[EXP_EXP; GSYM EXP_ADD] THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      SUBGOAL_THEN `real_embeddings(k:A ring) = {}` SUBST1_TAC THENL
       [MATCH_MP_TAC REAL_EMBEDDINGS_EMPTY_ROOT_OF_UNITY THEN
        MAP_EVERY EXISTS_TAC [`z:A`; `p:num`] THEN
        ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
        SUBGOAL_THEN `2 <= p /\ ~(p = 2)` MP_TAC THENL
         [ASM_SIMP_TAC[PRIME_GE_2] THEN DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC `~EVEN 2` THEN REWRITE_TAC[ARITH];
          ARITH_TAC];
        REWRITE_TAC[CARD_CLAUSES; ADD_CLAUSES; MULT_CLAUSES] THEN
        DISCH_TAC THEN REWRITE_TAC[EXP_EXP; GSYM EXP_ADD] THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC]]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  ABBREV_TAC
   `j = ideal_generated (ring_of_integers k) {ring_of_num k p:A}` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k) (j:A->bool) /\
    ~(j = {ring_0(ring_of_integers k)}) /\
    FINITE(ring_carrier(quotient_ring (ring_of_integers k) j)) /\
    ideal_norm (ring_of_integers k) j =
    p EXP extension_degree (subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `&p:int`]
      RING_OF_INTEGERS_IDEAL_NORM_INTEGER) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; RING_OF_INT_OF_NUM; INT_ABS_NUM;
                    NUM_OF_INT_OF_NUM] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) /\ s ==> p /\ q /\ r /\ s`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      EXPAND_TAC "j" THEN REWRITE_TAC[IDEAL_GENERATED_EQ_0] THEN
      SUBGOAL_THEN
       `ring_of_num k p = ring_of_num (ring_of_integers k) p:A`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
      REWRITE_TAC[ring_of_integers; RING_CHAR_SUBRING_GENERATED] THEN
      ASM_MESON_TAC[number_field; DIVIDES_ZERO];
      STRIP_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th =
    `ideal_norm (ring_of_integers k) (j:A->bool) =
     p EXP extension_degree (subfield_generated k {},k) I`)) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:A->bool`]
    IDEAL_NORM_FACTORIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NPRODUCT_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "over" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    EXPAND_TAC "j" THEN REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    MESON_TAC[RING_OF_NUM; RING_OF_INTEGERS];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[EXP] `n = 0 ==> m EXP n = 1`) THEN
    USE_THEN "S" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `j:A->bool`]
      IDEAL_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; SUBSET]]);;


(* ------------------------------------------------------------------------- *)
(* B1: Kummer theory of finitely many radicals.                              *)
(* ------------------------------------------------------------------------- *)

(* In an abelian group, adjoining an element c with c^p = 1, p prime, to a   *)
(* finite subgroup h not containing it multiplies the order by p.            *)
let HAS_SIZE_SUBGROUP_GENERATED_INSERT_PRIME = prove
 (`!G h (c:A) p.
        abelian_group G /\ prime p /\ h subgroup_of G /\ FINITE h /\
        c IN group_carrier G /\ group_pow G c p = group_id G /\ ~(c IN h)
        ==> group_carrier(subgroup_generated G (c INSERT h)) HAS_SIZE
            p * CARD h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_element_order G (c:A) = p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME] THEN
    ASM_MESON_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(subgroup_generated G {c:A})) /\
    CARD(group_carrier(subgroup_generated G {c:A})) = p`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER; PRIME_IMP_NZ];
      ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUP_ORDER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `{c:A}`]
    SUBGROUP_GENERATED_UNION_RIGHT) THEN
  REWRITE_TAC[SET_RULE `h UNION {c:A} = c INSERT h`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `z = group_carrier(subgroup_generated G {c:A})` THEN
  SUBGOAL_THEN `(z:A->bool) subgroup_of G /\ c IN z` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G (h UNION z)) =
    group_setmul G h (z:A->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_UNION_LEFT THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `z:A->bool`]
    CARD_GROUP_SETMUL_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `CARD(h INTER z:A->bool) = 1` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G {c:A}`; `h INTER z:A->bool`]
      LAGRANGE_THEOREM) THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_INTER; INTER_SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(CARD(h INTER z:A->bool) = p)` MP_TAC THENL
     [DISCH_TAC THEN SUBGOAL_THEN `h INTER z:A->bool = z` MP_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[INTER_SUBSET];
        ASM SET_TAC[]];
      ASM_MESON_TAC[prime]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; HAS_SIZE] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FINITE_GROUP_SETMUL] THEN MESON_TAC[MULT_SYM]);;

(* The same for indices: if n <= h, b^p is in n and b is not in h, then      *)
(* [<b,h> : n] = p [h : n].                                                  *)
let HAS_SIZE_QUOTIENT_SUBGROUP_GENERATED_INSERT_PRIME = prove
 (`!G n h (b:A) p m.
        abelian_group G /\ prime p /\ n subgroup_of G /\ h subgroup_of G /\
        n SUBSET h /\ b IN group_carrier G /\ group_pow G b p IN n /\
        ~(b IN h) /\
        group_carrier(quotient_group (subgroup_generated G h) n) HAS_SIZE m
        ==> group_carrier(quotient_group (subgroup_generated G (b INSERT h)) n)
            HAS_SIZE (p * m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  (* the quotient by n of a subgroup containing n, as an image in G/n *)
  SUBGOAL_THEN
   `!s. s SUBSET group_carrier G /\
        n SUBSET group_carrier(subgroup_generated G s)
        ==> group_carrier(quotient_group (subgroup_generated G s) n) =
            IMAGE (right_coset G n)
                  (group_carrier(subgroup_generated G (s:A->bool)))`
  (LABEL_TAC "q") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(n:A->bool) normal_subgroup_of (subgroup_generated G s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED_GEN THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    SUBGOAL_THEN
     `right_coset (subgroup_generated G s) = right_coset (G:A group)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; right_coset; GROUP_SETMUL_SUBGROUP_GENERATED];
      REWRITE_TAC[SIMPLE_IMAGE; ETA_AX]];
    ALL_TAC] THEN
  USE_THEN "q" (MP_TAC o SPEC `h:A->bool`) THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           ASSUME `(h:A->bool) subgroup_of G`;
           ASSUME `(h:A->bool) SUBSET group_carrier G`;
           ASSUME `(n:A->bool) SUBSET h`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  USE_THEN "q" (MP_TAC o SPEC `(b:A) INSERT h`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    TRANS_TAC SUBSET_TRANS `group_carrier G INTER ((b:A) INSERT h)` THEN
    REWRITE_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(G,quotient_group G n) (right_coset G (n:A->bool))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_EPIMORPHISM_RIGHT_COSET; group_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `quotient_group G (n:A->bool)`;
                 `right_coset G (n:A->bool)`; `(b:A) INSERT h`]
    SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[INSERT_SUBSET] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN
  SUBGOAL_THEN `CARD(IMAGE (right_coset G n) (h:A->bool)) = m`
  (SUBST1_TAC o SYM) THENL [ASM_MESON_TAC[HAS_SIZE]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_SUBGROUP_GENERATED_INSERT_PRIME THEN
  ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[HAS_SIZE];
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    FIRST_ASSUM(MP_TAC o SPECL [`b:A`; `p:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; RIGHT_COSET_EQ_SUBGROUP; GROUP_POW];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `b:A`; `y:A`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((b:A) IN h)` THEN REWRITE_TAC[] THEN
    MP_TAC(GROUP_RULE
     `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                ==> group_mul G (group_div G x y) y = x`) THEN
    DISCH_THEN(MP_TAC o SPECL [`G:A group`; `b:A`; `y:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[subgroup_of; SUBSET]]);;

(* One radical d of prime degree over an intermediate field s with p         *)
(* distinct p-th roots of unity: [s(d):s] is 1 or p as d is in s or not.     *)
let KUMMER_PRIME_INTERMEDIATE = prove
 (`!(l:B ring) s d p.
        field l /\ s subfield_of l /\ prime p /\
        {x | x IN s /\ ring_pow l x p = ring_1 l} HAS_SIZE p /\
        d IN ring_carrier l /\ ring_pow l d p IN s
        ==> finite_extension
             (subfield_generated l s,subfield_generated l (d INSERT s)) I /\
            galois_extension
             (subfield_generated l s,subfield_generated l (d INSERT s)) I /\
            extension_degree
             (subfield_generated l s,subfield_generated l (d INSERT s)) I =
            (if d IN s then 1 else p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `d:B`; `p:num`]
    KUMMER_EXTENSION_ABELIAN_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `d:B`; `p:num`]
    KUMMER_EXTENSION_CYCLIC_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `d IN ring_carrier(subfield_generated l ((d:B) INSERT s))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(d:B) INSERT s`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e = subfield_generated l (s:B->bool)` THEN
  ABBREV_TAC `e' = subfield_generated l ((d:B) INSERT s)` THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field_extension (e,e') (I:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(e:B ring) = s` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree (e,e') (I:B->B) = 1 <=> (d:B) IN s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_1; IMAGE_I] THEN EQ_TAC THENL
     [DISCH_THEN(fun th -> UNDISCH_TAC `(d:B) IN ring_carrier e'` THEN
                           REWRITE_TAC[GSYM th]);
      DISCH_TAC THEN EXPAND_TAC "e'" THEN
      ASM_SIMP_TAC[SET_RULE `(d:B) IN s ==> d INSERT s = s`;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree (e,e') (I:B->B) divides p` MP_TAC THENL
   [SUBGOAL_THEN
     `CARD(group_carrier(galois_group(e,e') (I:B->B))) =
      extension_degree (e,e') I`
     (fun th -> ASM_SMT_TAC[th]) THEN
    ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN ASM_SMT_TAC[]);;

(* An element y of s(d) with y^p in s is f d^j with f in s.                  *)
let KUMMER_PRIME_INTERMEDIATE_POWER = prove
 (`!(l:B ring) s d p y.
        field l /\ s subfield_of l /\ prime p /\
        {x | x IN s /\ ring_pow l x p = ring_1 l} HAS_SIZE p /\
        d IN ring_carrier l /\ ring_pow l d p IN s /\
        y IN ring_carrier(subfield_generated l (d INSERT s)) /\
        ring_pow l y p IN s
        ==> ?f j. f IN s /\ y = ring_mul l f (ring_pow l d j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `(d:B) IN s` THENL
   [MAP_EVERY EXISTS_TAC [`y:B`; `0`] THEN
    UNDISCH_TAC `(y:B) IN ring_carrier(subfield_generated l (d INSERT s))` THEN
    ASM_SIMP_TAC[SET_RULE `(d:B) IN s ==> d INSERT s = s`;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD; ring_pow;
                 RING_MUL_RID];
    ALL_TAC] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 l:B`; `0`] THEN
    ASM_SIMP_TAC[IN_SUBFIELD_0; ring_pow; RING_MUL_LZERO; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:B = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBFIELD_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `d:B`; `p:num`]
    KUMMER_PRIME_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `d:B`; `p:num`]
    KUMMER_EXTENSION_CYCLIC_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `d IN ring_carrier(subfield_generated l ((d:B) INSERT s))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(d:B) INSERT s`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subfield_generated l ((d:B) INSERT s)) /\
        ~(x = ring_0 l)
        ==> ring_inv (subfield_generated l (d INSERT s)) x = ring_inv l x /\
            ring_inv l x IN ring_carrier(subfield_generated l (d INSERT s))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_INV_SUBFIELD_GENERATED;
                 RING_INV_IN_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `e = subfield_generated l (s:B->bool)` THEN
  ABBREV_TAC `e' = subfield_generated l ((d:B) INSERT s)` THEN
  REWRITE_TAC[cyclic_group] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC)
    (K ALL_TAC)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (e,e') (I:B->B) /\ field(e':B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(e:B ring) = s /\ ring_pow e = ring_pow l /\
    ring_1 e = ring_1 l /\ ring_pow e' = ring_pow l /\
    ring_mul e' = ring_mul l /\ ring_0 e' = ring_0 l /\ ring_1 e' = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e"; "e'"] THEN
    SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
             ASSUME `(s:B->bool) subfield_of l`;
             RING_POW_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(e:B ring) /\ ring_pow e x p = ring_1 e} HAS_SIZE p`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the generator multiplies d and y by roots of unity *)
  MP_TAC(ISPECL [`I:B->B`; `t:B->B`; `e:B ring`; `e':B ring`; `y:B`; `p:num`]
    GALOIS_GROUP_KUMMER_ROOT_OF_UNITY) THEN
  MP_TAC(ISPECL [`I:B->B`; `t:B->B`; `e:B ring`; `e':B ring`; `d:B`; `p:num`]
    GALOIS_GROUP_KUMMER_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `fixed_field e' {t:B->B} = s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `e:B ring`; `e':B ring`; `{t:B->B}`]
      FIXED_FIELD_GALOIS_GROUP_GENERATORS) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(e',e') (t:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:B) IN ring_carrier l /\ (c':B) IN ring_carrier l /\ ring_order l c = p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `c:B`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((d:B) IN s)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `fixed_field e' {t:B->B} = s`)) THEN
    REWRITE_TAC[IN_FIXED_FIELD; IN_SING; FORALL_UNWIND_THM2] THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `c:B`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
  DISCH_THEN(MP_TAC o SPEC `c':B` o REWRITE_RULE[EXTENSION] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(j:num) < p` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  (* the homomorphism t in the operations of l *)
  SUBGOAL_THEN
   `(!a b. a IN ring_carrier e' /\ b IN ring_carrier e'
           ==> (t:B->B)(ring_mul l a b) = ring_mul l (t a) (t b)) /\
    (!a n. a IN ring_carrier e'
           ==> (t:B->B)(ring_pow l a n) = ring_pow l (t a) n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(e',e') (t:B->B)` THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
                         MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier e' /\ (y:B) IN ring_carrier e'`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (d:B) (p - j) IN ring_carrier e'` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_pow (e':B ring) = ring_pow l`)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  (* g = y d^(p-j) is fixed by t, so it lies in s *)
  SUBGOAL_THEN `ring_mul l y (ring_pow l d (p - j)) IN (s:B->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `fixed_field e' {t:B->B} = s`)) THEN
    REWRITE_TAC[IN_FIXED_FIELD; IN_SING; FORALL_UNWIND_THM2] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul (e':B ring) = ring_mul l`)) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(d:B) IN ring_carrier l /\ (c:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r a b = ring_1 r
      ==> ring_mul r (ring_mul r a y) (ring_mul r b e) =
          ring_mul r y (e:B)`)) THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD;
                 ARITH_RULE `(j:num) < p ==> j + p - j = p`];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul l (ring_mul l y (ring_pow l d (p - j)))
               (ring_inv l (ring_pow l d p)):B` THEN
  EXISTS_TAC `j:num` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (ring_pow l (d:B) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r a b = ring_pow r d p /\ ring_mul r (ring_pow r d p) w = ring_1 r
    ==> y = ring_mul r (ring_mul r (ring_mul r y a) w) (b:B)`)) THEN
  ASM_SIMP_TAC[RING_POW; RING_INV; RING_MUL_RINV; GSYM RING_POW_ADD;
               ARITH_RULE `(j:num) < p ==> p - j + j = p`]);;

(* Finitely many n-th roots of elements of k, when k has n distinct n-th     *)
(* roots of unity, generate a finite Galois abelian extension of exponent n. *)
let KUMMER_EXTENSION_RADICALS = prove
 (`!(h:A->B) k l s n.
        field_extension(k,l) h /\
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} HAS_SIZE n /\
        FINITE s /\ s SUBSET ring_carrier l /\
        (!a. a IN s ==> ring_pow l a n IN IMAGE h (ring_carrier k)) /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION s) = l
        ==> finite_extension(k,l) h /\ galois_extension(k,l) h /\
            abelian_group(galois_group(k,l) h) /\
            !f. f IN group_carrier(galois_group(k,l) h)
                ==> group_pow (galois_group(k,l) h) f n =
                    group_id(galois_group(k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  (* finite and Galois, by induction on the radicals through composita *)
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET s
            ==> finite_extension
                 (k,subfield_generated l
                      (IMAGE (h:A->B) (ring_carrier k) UNION t)) h /\
                galois_extension
                 (k,subfield_generated l
                      (IMAGE h (ring_carrier k) UNION t)) h`
  (MP_TAC o SPEC `s:B->bool`) THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_EMPTY; EMPTY_SUBSET] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
        RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
      ASM_SIMP_TAC[FINITE_EXTENSION_ISOMORPHISM;
                   GALOIS_EXTENSION_ISOMORPHISM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`d:B`; `t:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    REMOVE_THEN "ih" (fun th ->
      MP_TAC(MP th (ASSUME `(t:B->bool) SUBSET s`))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(d:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (h:A->B) (ring_carrier k) UNION (d INSERT t) =
      (IMAGE h (ring_carrier k) UNION t) UNION
      (d INSERT IMAGE h (ring_carrier k))`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM SUBFIELD_GENERATED_UNION] THEN
    MATCH_MP_TAC GALOIS_EXTENSION_COMPOSITUM THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN
     `field_extension
       (k,subfield_generated l ((d:B) INSERT IMAGE (h:A->B) (ring_carrier k)))
       h`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`;
      `subfield_generated l ((d:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `d:B`; `n:num`] KUMMER_EXTENSION_ABELIAN) THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT; RING_POW_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_INC_GEN; IN_INSERT];
    ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  (* each automorphism multiplies each radical by a root of unity *)
  SUBGOAL_THEN
   `!f x. f IN group_carrier(galois_group(k,l) (h:A->B)) /\ x IN s
          ==> ?c. c IN ring_carrier k /\ ring_pow k c n = ring_1 k /\
                  f x = ring_mul l (h c) x`
  (LABEL_TAC "root") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_KUMMER_ROOT_OF_UNITY THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GALOIS_GROUP_ON_GENERATORS THEN
    EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "root" (MP_TAC o SPECL [`g:B->B`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "root" (MP_TAC o SPECL [`f:B->B`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism(l,l) (f:B->B) /\ ring_homomorphism(l,l) (g:B->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l /\
      h c' IN ring_carrier l /\ f(h c) = h c /\ g(h c') = h c'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; RING_HOMOMORPHISM_IN_CARRIER; GALOIS_GROUP_FIXES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(l,l) (f:B->B)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(l,l) (g:B->B)`)] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  (* each automorphism has order dividing n *)
  X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
  MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
  MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`] THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "root" (MP_TAC o SPECL [`f:B->B`; `x:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l /\
    (f:B->B)(h c) = h c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; RING_HOMOMORPHISM_IN_CARRIER; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_pow (galois_group(k,l) (h:A->B)) f m x =
        ring_mul l (ring_pow l (h c) m) x`
  (fun th -> REWRITE_TAC[th]) THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GALOIS_GROUP; I_THM; o_THM; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(l,l) (f:B->B)`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(l,l) (f:B->B)`)] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_SYM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l ((h:A->B) c) n = ring_1 l` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_1];
    ASM_SIMP_TAC[RING_MUL_LID; GALOIS_GROUP; I_THM]]);;


(* ------------------------------------------------------------------------- *)
(* D1: the index of a box in the unit ideles outside S.                      *)
(* ------------------------------------------------------------------------- *)

(* A chosen element of a coset is in the group and represents the coset.     *)
let RIGHT_COSET_CHOICE = prove
 (`!G n (C:A->bool).
        n normal_subgroup_of G /\ C IN group_carrier(quotient_group G n)
        ==> (@x. x IN C) IN group_carrier G /\
            right_coset G n (@x. x IN C) = C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  UNDISCH_TAC `(C:A->bool) IN group_carrier(quotient_group G n)` THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(@x:A. x IN right_coset G n g) IN right_coset G n g`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:A` THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    ALL_TAC] THEN
  ABBREV_TAC `c = @x:A. x IN right_coset G n g` THEN
  SUBGOAL_THEN `(c:A) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `g:A`] RIGHT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
  UNDISCH_TAC `(c:A) IN right_coset G n g` THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET; group_div]);;

(* The components of an adele are ring homomorphisms.                        *)
let RING_HOMOMORPHISM_ADELE_COMPONENTS = prove
 (`!k:A ring P.
        ring_homomorphism(adele_ring k,infinite_adele_ring k) FST /\
        (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
         ==> ring_homomorphism
              (adele_ring k,
               fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (\x. SND x P))`,
  let lemma = prove
   (`!P:B. (\x:A#(B->C). SND x P) = (\y. y P) o SND`,
    REWRITE_TAC[FUN_EQ_THM; o_THM]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST] THEN
  STRIP_TAC THEN REWRITE_TAC[lemma] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `finite_adele_ring (ring_of_integers (k:A ring))` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_SND] THEN REWRITE_TAC[finite_adele_ring] THEN
  MP_TAC(ISPECL
   [`\P. fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `{P | prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k):A})}`;
    `\P. IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k)
                 (P:A->bool))
                 {a | ring_regular (adic_completion_ring
                        (ring_of_integers k) P) a})
               (ring_carrier(adic_completion_ring (ring_of_integers k) P))`;
    `P:A->bool`]
   RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS; BETA_THM]);;

(* D1.                                                                       *)
let NUMBER_FIELD_UNIT_IDELES_BOX_INDEX = prove
 (`!k:A ring S H Hinf.
        number_field k /\ FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 H P subgroup_of
                 unit_group(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)) /\
                 FINITE(group_carrier
                   (quotient_group
                     (unit_group(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (H P)))) /\
        Hinf subgroup_of unit_group(infinite_adele_ring k) /\
        FINITE(group_carrier
                (quotient_group (unit_group(infinite_adele_ring k)) Hinf))
        ==> group_carrier
             (quotient_group
               (subgroup_generated (unit_group(adele_ring k))
                  (unit_ideles_outside k S))
               {x | x IN unit_ideles_outside k S /\
                    (!P. P IN S ==> SND x P IN H P) /\ FST x IN Hinf})
            HAS_SIZE
            nproduct S
             (\P. CARD(group_carrier
                   (quotient_group
                     (unit_group(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (H P)))) *
            CARD(group_carrier
                  (quotient_group (unit_group(infinite_adele_ring k)) Hinf))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "S") STRIP_ASSUME_TAC))) THEN
  (* the components are homomorphisms of the unit groups *)
  SUBGOAL_THEN
   `group_homomorphism(unit_group(adele_ring k),
                       unit_group(infinite_adele_ring (k:A ring))) FST /\
    !P. P IN S
        ==> group_homomorphism
             (unit_group(adele_ring k),
              unit_group(fraction_ring
                (adic_completion_ring (ring_of_integers k) P)))
             (\x. SND x P)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hom")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_ADELE_COMPONENTS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      MATCH_MP_TAC(CONJUNCT2(SPEC_ALL RING_HOMOMORPHISM_ADELE_COMPONENTS)) THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `unit_ideles_outside k S subgroup_of unit_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP]; ALL_TAC] THEN
  ABBREV_TAC
   `B = {x | x IN unit_ideles_outside (k:A ring) S /\
             (!P. P IN S ==> SND x P IN H P) /\ FST x IN Hinf}` THEN
  (* the box is a normal subgroup of the unit ideles outside S *)
  SUBGOAL_THEN
   `(B:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
       ->bool) subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ASM_SMT_TAC[IN_SUBGROUP_ID];
      REPEAT STRIP_TAC THEN USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[IN_SUBGROUP_ID];
      FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
        check (fun th -> is_comb(concl th) &&
                         rand(concl th) = `FST:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
           (A->complex)->complex`)) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[IN_SUBGROUP_ID];
      X_GEN_TAC
       `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `x IN group_carrier(unit_group(adele_ring(k:A ring)))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBGROUP_INV];
        X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC
         `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SMT_TAC[IN_SUBGROUP_INV];
        FIRST_ASSUM(MP_TAC o SPEC
         `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)` o MATCH_MP GROUP_HOMOMORPHISM_INV o
          check (fun th -> is_comb(concl th) &&
                           rand(concl th) = `FST:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
             (A->complex)->complex`)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SMT_TAC[IN_SUBGROUP_INV]];
      MAP_EVERY X_GEN_TAC
       [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)`;
        `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `x IN group_carrier(unit_group(adele_ring(k:A ring))) /\
        y IN group_carrier(unit_group(adele_ring k))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBGROUP_MUL];
        X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL
         [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)`;
          `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)`] o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SMT_TAC[IN_SUBGROUP_MUL];
        FIRST_ASSUM(MP_TAC o SPECL
         [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)`;
          `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)`] o MATCH_MP GROUP_HOMOMORPHISM_MUL o
          check (fun th -> is_comb(concl th) &&
                           rand(concl th) = `FST:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
             (A->complex)->complex`)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SMT_TAC[IN_SUBGROUP_MUL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `B normal_subgroup_of
    subgroup_generated (unit_group(adele_ring (k:A ring)))
      (unit_ideles_outside k S)`
  ASSUME_TAC THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
             ABELIAN_UNIT_GROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "B" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> H P normal_subgroup_of
            unit_group(fraction_ring
              (adic_completion_ring (ring_of_integers k) (P:A->bool)))`
  (LABEL_TAC "HP") THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Hinf normal_subgroup_of unit_group(infinite_adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  (* the chosen representatives are unit ideles outside S *)
  SUBGOAL_THEN
   `!c d. c IN cartesian_product S
                (\P. group_carrier
                      (quotient_group
                        (unit_group(fraction_ring
                           (adic_completion_ring (ring_of_integers k) P)))
                        (H P))) /\
          d IN group_carrier(quotient_group
                 (unit_group(infinite_adele_ring (k:A ring))) Hinf)
          ==> ((@z:(A->complex)->complex. z IN d),
               RESTRICTION
                {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
                (\P. if P IN S then @y. y IN c P
                     else ring_1(fraction_ring
                           (adic_completion_ring (ring_of_integers k) P))))
              IN unit_ideles_outside k S`
  (LABEL_TAC "fUS") THENL
   [MAP_EVERY X_GEN_TAC
     [`c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`;
      `d:((A->complex)->complex)->bool`] THEN
    STRIP_TAC THEN MATCH_MP_TAC UNIT_IDELES_OUTSIDE_PRESCRIBED THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group(infinite_adele_ring (k:A ring))`;
                     `Hinf:((A->complex)->complex)->bool`;
                     `d:((A->complex)->complex)->bool`]
        RIGHT_COSET_CHOICE) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`unit_group(fraction_ring
          (adic_completion_ring (ring_of_integers k) (P:A->bool)))`;
        `(H:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`;
        `(c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`]
        RIGHT_COSET_CHOICE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC
         `(c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) IN
          cartesian_product S
           (\P. group_carrier
                 (quotient_group
                   (unit_group(fraction_ring
                      (adic_completion_ring (ring_of_integers k) P)))
                   (H P)))` THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SMT_TAC[];
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE
   [`:((A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool)#
      (((A->complex)->complex)->bool)`,`:K`;
    `:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`,`:A`]
   HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL) THEN
  MAP_EVERY EXISTS_TAC
   [`\c:((A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool)#
        (((A->complex)->complex)->bool).
       (@z:(A->complex)->complex. z IN SND c),
       RESTRICTION
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
        (\P. if P IN S then @y. y IN FST c P
             else ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)))`;
    `cartesian_product S
      (\P. group_carrier
            (quotient_group
              (unit_group(fraction_ring
                 (adic_completion_ring (ring_of_integers (k:A ring)) P)))
              (H P))) CROSS
     group_carrier(quotient_group (unit_group(infinite_adele_ring k))
                   Hinf)`] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_DIV_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ;
              FST; SND] THEN
  REPEAT CONJ_TAC THENL
   [(* the index set *)
    MATCH_MP_TAC HAS_SIZE_CROSS THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
    MP_TAC(ISPECL
     [`S:(A->bool)->bool`;
      `\P. group_carrier
            (quotient_group
              (unit_group(fraction_ring
                 (adic_completion_ring (ring_of_integers (k:A ring)) P)))
              (H P))`] CARD_CARTESIAN_PRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    (* the representatives are unit ideles outside S *)
    MAP_EVERY X_GEN_TAC
     [`c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`;
      `d:((A->complex)->complex)->bool`] THEN
    DISCH_TAC THEN USE_THEN "fUS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* every unit idele outside S is a representative times a box element *)
    MAP_EVERY X_GEN_TAC
     [`z:(A->complex)->complex`;
      `xf:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(z,xf) IN group_carrier(unit_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ABBREV_TAC
     `c0 = RESTRICTION S
            (\P. right_coset
                  (unit_group(fraction_ring
                    (adic_completion_ring (ring_of_integers k) (P:A->bool))))
                  (H P)
                  ((xf:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P))` THEN
    ABBREV_TAC
     `d0 = right_coset (unit_group(infinite_adele_ring (k:A ring))) Hinf
            (z:(A->complex)->complex)` THEN
    MAP_EVERY EXISTS_TAC
     [`c0:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`;
      `d0:((A->complex)->complex)->bool`] THEN
    (* the components of (z,xf) are units *)
    SUBGOAL_THEN
     `z IN group_carrier(unit_group(infinite_adele_ring (k:A ring))) /\
      !P. P IN S
          ==> xf P IN group_carrier(unit_group(fraction_ring
                (adic_completion_ring (ring_of_integers k) (P:A->bool))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
          rand(concl th) = `FST:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
             (A->complex)->complex`)) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC
                   `(z,
                     xf):((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
                         o CONJUNCT1) THEN
        ASM_REWRITE_TAC[FST];
        X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC
                   `(z,
                     xf):((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
                         o CONJUNCT1) THEN
        ASM_REWRITE_TAC[SND]];
      ALL_TAC] THEN
    (* the chosen cosets are in the index set *)
    SUBGOAL_THEN
     `c0 IN cartesian_product S
             (\P. group_carrier
                   (quotient_group
                     (unit_group(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P)))
                     (H P))) /\
      d0 IN group_carrier(quotient_group
              (unit_group(infinite_adele_ring (k:A ring))) Hinf)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["c0"; "d0"] THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN CONJ_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        USE_THEN "HP" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
        EXISTS_TAC
         `(xf:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P` THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fUS" (MP_TAC o SPECL
     [`c0:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`;
      `d0:((A->complex)->complex)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ABBREV_TAC
     `f0 = ((@z:(A->complex)->complex.
               z IN (d0:((A->complex)->complex)->bool)),
            RESTRICTION
             {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                  ~(P = {ring_0 k})}
             (\P. if P IN S
                  then @y. y IN
                       (c0:(A->bool)->((num->A->bool)#(num->A->bool)->bool)
                           ->bool) P
                  else ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))))` THEN
    SUBGOAL_THEN
      `(f0:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
          IN group_carrier(unit_group(adele_ring k))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_DIV];
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
                 [`(z,
                    xf):((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                        `f0:((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] o
        MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[SND] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "f0" THEN
      SUBGOAL_THEN
       `(P:A->bool) IN
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}`
      ASSUME_TAC THENL
       [USE_THEN "S" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[IN_ELIM_THM]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION; SND] THEN EXPAND_TAC "c0" THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL
       [`unit_group(fraction_ring
          (adic_completion_ring (ring_of_integers k) (P:A->bool)))`;
        `(H:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`;
        `right_coset
          (unit_group(fraction_ring
            (adic_completion_ring (ring_of_integers k) (P:A->bool))))
          ((H:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P)
          ((xf:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)`]
        RIGHT_COSET_CHOICE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        USE_THEN "HP" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(H:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool)
                    P subgroup_of
                    unit_group(fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SYM o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ];
      FIRST_ASSUM(MP_TAC o SPECL
                  [`(z,
                     xf):((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                         `f0:((A->complex)->complex)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] o
        MATCH_MP GROUP_HOMOMORPHISM_DIV o
        check (fun th -> is_comb(concl th) && rand(concl th) =
               `FST:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
             (A->complex)->complex`)) THEN
      ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "f0" THEN REWRITE_TAC[FST] THEN EXPAND_TAC "d0" THEN
      MP_TAC(ISPECL
       [`unit_group(infinite_adele_ring (k:A ring))`;
        `Hinf:((A->complex)->complex)->bool`;
        `right_coset (unit_group(infinite_adele_ring (k:A ring))) Hinf
          (z:(A->complex)->complex)`]
        RIGHT_COSET_CHOICE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SYM o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ]];
    (* distinct representatives are distinct modulo the box *)
    MAP_EVERY X_GEN_TAC
     [`c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`;
      `d:((A->complex)->complex)->bool`;
      `c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`;
      `d':((A->complex)->complex)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
    USE_THEN "fUS" (MP_TAC o SPECL
                    [`c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`;
                     `d:((A->complex)->complex)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "fUS" (MP_TAC o SPECL
     [`c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`;
      `d':((A->complex)->complex)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ABBREV_TAC
     `f1 = ((@z:(A->complex)->complex.
               z IN (d:((A->complex)->complex)->bool)),
            RESTRICTION
             {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                  ~(P = {ring_0 k})}
             (\P. if P IN S then @y. y IN
              (c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P
                  else ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))))` THEN
    ABBREV_TAC
     `f2 = ((@z:(A->complex)->complex.
               z IN (d':((A->complex)->complex)->bool)),
            RESTRICTION
             {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                  ~(P = {ring_0 k})}
             (\P. if P IN S then @y. y IN
              (c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P
                  else ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))))` THEN
    SUBGOAL_THEN
     `(f1:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
         IN group_carrier(unit_group(adele_ring k)) /\
      (f2:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
          IN group_carrier(unit_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "comp") ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
      MAP_EVERY EXISTS_TAC
       [`S:(A->bool)->bool`;
        `\P. group_carrier
              (quotient_group
                (unit_group(fraction_ring
                   (adic_completion_ring (ring_of_integers (k:A ring)) P)))
                (H P))`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(P:A->bool) IN
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})} /\
        (H:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P subgroup_of
        unit_group(fraction_ring
          (adic_completion_ring (ring_of_integers k) P)) /\
        (c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P IN
          group_carrier
          (quotient_group (unit_group(fraction_ring
             (adic_completion_ring (ring_of_integers k) P))) (H P)) /\
        (c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P IN
          group_carrier
          (quotient_group (unit_group(fraction_ring
             (adic_completion_ring (ring_of_integers k) P))) (H P))`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "S" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[IN_ELIM_THM]] THEN
        DISCH_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "comp" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
                 [`f1:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                     `f2:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] o
        MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXPAND_TAC ["f1"; "f2"] THEN
      ASM_REWRITE_TAC[RESTRICTION; SND] THEN
      MP_TAC(ISPECL
       [`unit_group(fraction_ring
          (adic_completion_ring (ring_of_integers k) (P:A->bool)))`;
        `(H:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`;
        `(c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`]
          RIGHT_COSET_CHOICE) THEN
      MP_TAC(ISPECL
       [`unit_group(fraction_ring
          (adic_completion_ring (ring_of_integers k) (P:A->bool)))`;
        `(H:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`;
        `(c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`]
          RIGHT_COSET_CHOICE) THEN
      USE_THEN "HP" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM RIGHT_COSET_EQ];
      SUBGOAL_THEN
       `Hinf subgroup_of unit_group(infinite_adele_ring (k:A ring))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL
                  [`f1:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                      `f2:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] o
        MATCH_MP GROUP_HOMOMORPHISM_DIV o
        check (fun th -> is_comb(concl th) && rand(concl th) =
               `FST:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
             (A->complex)->complex`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `group_div (unit_group(infinite_adele_ring (k:A ring)))
                  (FST(f1:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
                  (FST(f2:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) IN
        Hinf` THEN
      MAP_EVERY EXPAND_TAC ["f1"; "f2"] THEN REWRITE_TAC[FST] THEN
      MP_TAC(ISPECL [`unit_group(infinite_adele_ring (k:A ring))`;
                     `Hinf:((A->complex)->complex)->bool`;
                     `d':((A->complex)->complex)->bool`]
        RIGHT_COSET_CHOICE) THEN
      MP_TAC(ISPECL [`unit_group(infinite_adele_ring (k:A ring))`;
                     `Hinf:((A->complex)->complex)->bool`;
                     `d:((A->complex)->complex)->bool`]
        RIGHT_COSET_CHOICE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM RIGHT_COSET_EQ]]]);;


(* ------------------------------------------------------------------------- *)
(* B3: the decomposition-group criterion for radicals.                       *)
(* ------------------------------------------------------------------------- *)

(* The field theory of B3: for compatible embeddings into a Galois extension *)
(* hq: kp -> lq whose group is the image of G, jk(c) is an n-th power iff G  *)
(* fixes a.                                                                  *)
let KUMMER_LOCAL_POWER_CRITERION = prove
 (`!(h:A->B) (jk:A->C) (jl:B->E) (hq:C->E) k l kp lq G (d:(B->B)->E->E)
    n a c.
        field k /\ field l /\ ring_monomorphism(k,l) h /\
        field kp /\ field lq /\ ring_monomorphism(k,kp) jk /\
        ring_monomorphism(l,lq) jl /\ ring_monomorphism(kp,lq) hq /\
        (!x. x IN ring_carrier k ==> hq(jk x) = jl(h x)) /\
        galois_extension(kp,lq) hq /\
        IMAGE d G = group_carrier(galois_group(kp,lq) hq) /\
        (!f y. f IN G /\ y IN ring_carrier l
               ==> f y IN ring_carrier l /\ d f (jl y) = jl(f y)) /\
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} HAS_SIZE n /\
        a IN ring_carrier l /\ ~(a = ring_0 l) /\
        c IN ring_carrier k /\ ring_pow l a n = h c
        ==> (jk c IN {ring_pow kp x n | x | ring_unit kp x} <=>
             !f. f IN G ==> f a = a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "compat") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "onto") (CONJUNCTS_THEN2 (LABEL_TAC "act")
    STRIP_ASSUME_TAC)))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ROOTS_OF_UNITY_HAS_SIZE_NONZERO) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(k,kp) (jk:A->C) /\
    ring_homomorphism(l,lq) (jl:B->E) /\ ring_homomorphism(kp,lq) (hq:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(jl:B->E) a IN ring_carrier lq /\ ~(jl a = ring_0 lq) /\
    (jk:A->C) c IN ring_carrier kp /\
    ring_pow lq (jl a) n = (hq:C->E)(jk c)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC THEN UNDISCH_TAC `~(a:B = ring_0 l)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_monomorphism(l,lq) (jl:B->E)` THEN
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      USE_THEN "compat" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_pow l (a:B) n = (h:A->B) c`)) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                    (ASSUME `ring_homomorphism(l,lq) (jl:B->E)`)]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(z:C) IN ring_carrier kp /\ (hq:C->E) z IN ring_carrier lq /\
      ring_unit lq (hq z)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        STRIP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
        UNDISCH_TAC `ring_unit kp (z:C)` THEN
        ASM_SIMP_TAC[FIELD_UNIT] THEN
        UNDISCH_TAC `ring_monomorphism(kp,lq) (hq:C->E)` THEN
        REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
      ALL_TAC] THEN
    (* jl(a) / hq(z) is an n-th root of unity of lq, the image of one of k *)
    MP_TAC(ISPECL [`(jl:B->E) o (h:A->B)`; `k:A ring`; `lq:E ring`; `n:num`]
      FIELD_EXTENSION_ROOTS_OF_UNITY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC
      `ring_mul lq ((jl:B->E) a) (ring_inv lq ((hq:C->E) z))`) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW; GSYM RING_INV_POW] THEN
    SUBGOAL_THEN
     `ring_pow lq ((hq:C->E) z) n = hq(jk(c:A))`
    SUBST1_TAC THENL
     [SUBST1_TAC(ASSUME `(jk:A->C) c = ring_pow kp z n`) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(kp,lq) (hq:C->E)`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit lq ((jl:B->E)((h:A->B) c))` ASSUME_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `ring_pow l (a:B) n = (h:A->B) c`)) THEN
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(l,lq) (jl:B->E)`);
               ASSUME `(a:B) IN ring_carrier l`] THEN
      SIMP_TAC[FIELD_UNIT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; ASSUME `field(lq:E ring)`;
               ASSUME `(jl:B->E) a IN ring_carrier lq`;
               ASSUME `~((jl:B->E) a = ring_0 lq)`; ASSUME `~(n = 0)`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RINV] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(jk:A->C) w IN ring_carrier kp` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    (* so jl(a) = hq(jk(w) z) is fixed by d f *)
    SUBGOAL_THEN
     `(jl:B->E) a = (hq:C->E)(ring_mul kp ((jk:A->C) w) z)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(kp,lq) (hq:C->E)`);
                   RING_HOMOMORPHISM_IN_CARRIER] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(kp,lq) (hq:C->E)`)] THEN
      USE_THEN "compat" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `(jl:B->E)((h:A->B) w)`)) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    USE_THEN "act" (MP_TAC o SPECL [`f:B->B`; `a:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN
     `(d:(B->B)->E->E) f IN group_carrier(galois_group(kp,lq) (hq:C->E))`
    ASSUME_TAC THENL
     [USE_THEN "onto" (SUBST1_TAC o SYM) THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(d:(B->B)->E->E) f ((hq:C->E)(ring_mul kp ((jk:A->C) w) z)) =
      hq(ring_mul kp (jk w) z)`
    MP_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC [`kp:C ring`; `lq:E ring`] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(jl:B->E) a = (hq:C->E)(ring_mul kp ((jk:A->C) w) z)`)) THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_monomorphism(l,lq) (jl:B->E)` THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* conversely, jl(a) is fixed by the Galois group of lq/kp *)
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(jl:B->E) a IN
    fixed_field lq (group_carrier(galois_group(kp,lq) (hq:C->E)))`
  MP_TAC THENL
   [REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "onto" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    USE_THEN "act" (MP_TAC o SPECL [`f:B->B`; `a:B`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIXED_FIELD_GALOIS_GROUP; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:C` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((jl:B->E) a = ring_0 lq)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_monomorphism(kp,lq) (hq:C->E)` THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(kp,lq) (hq:C->E)`)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `(jl:B->E) a = (hq:C->E) z`)) THEN
  ASM_SIMP_TAC[]);;

(* The component x |-> x_P embeds k in the field K_P.                        *)
let FINITE_ADELE_COMPONENT_MONOMORPHISM = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> field(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)) /\
            ring_monomorphism
             (k,fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (\x. finite_adele_map (ring_of_integers k,k) I x P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    SMT_TAC[field_of_fractions];
    DISCH_TAC] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
  SUBGOAL_THEN
   `(\x. finite_adele_map (ring_of_integers k,k) I x P) =
    (\x. SND x P) o adele_map (k:A ring)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; adele_map; SND]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `adele_ring(k:A ring)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ADELE_COMPONENTS;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_MONOMORPHISM_ADELE_MAP]);;

(* B3: c_P is an n-th power in K_P iff the decomposition group of Q fixes a. *)
let NUMBER_FIELD_KUMMER_DECOMPOSITION_GROUP = prove
 (`!k:A ring l:B ring h n P Q a c.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} HAS_SIZE n /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        a IN ring_carrier l /\ ~(a = ring_0 l) /\
        c IN ring_carrier k /\ ring_pow l a n = h c
        ==> (SND(adele_map k c) P IN
             {ring_pow (fraction_ring(adic_completion_ring
                          (ring_of_integers k) P)) x n | x |
              ring_unit (fraction_ring(adic_completion_ring
                          (ring_of_integers k) P)) x} <=>
             !f. f IN group_carrier(decomposition_group(k,l) h Q)
                 ==> f a = a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[adele_map; SND] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `\x. finite_adele_map (ring_of_integers k,k) I x (P:A->bool)`;
    `\y. finite_adele_map (ring_of_integers l,l) I y (Q:B->bool)`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) P Q`;
    `k:A ring`; `l:B ring`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `group_carrier(decomposition_group(k,l) (h:A->B) Q)`;
    `\(f:B->B) x.
       if x IN ring_carrier
                (fraction_ring
                  (adic_completion_ring (ring_of_integers (l:B ring))
                    (Q:B->bool)))
       then adic_completion_field_hom
             (ring_of_integers l,ring_of_integers l) f Q Q x
       else x`;
    `n:num`; `a:B`; `c:A`] KUMMER_LOCAL_POWER_CRITERION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
                  FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:B->B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers l,l) I y (Q:B->bool) IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l) Q))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`; `Q:B->bool`;
                 `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* The split criterion: the decomposition group of Q is trivial iff every    *)
(* radicand is an n-th power in K_P.                                         *)
let NUMBER_FIELD_KUMMER_DECOMPOSITION_TRIVIAL = prove
 (`!k:A ring l:B ring h n s P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} HAS_SIZE n /\
        s SUBSET ring_carrier l /\ ~(ring_0 l IN s) /\
        (!a. a IN s ==> ring_pow l a n IN IMAGE h (ring_carrier k)) /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION s) = l /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
        ==> (group_carrier(decomposition_group(k,l) h Q) = {I} <=>
             !a c. a IN s /\ c IN ring_carrier k /\ ring_pow l a n = h c
                   ==> SND(adele_map k c) P IN
                       {ring_pow (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) P)) x n | x |
                        ring_unit (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) P)) x})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a c. a IN s /\ c IN ring_carrier k /\ ring_pow l a n = (h:A->B) c
          ==> (SND(adele_map k c) P IN
               {ring_pow (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) x n | x |
                ring_unit (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) x} <=>
               !f. f IN group_carrier(decomposition_group(k,l) h Q)
                   ==> f a = a)`
  (fun th -> SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NUMBER_FIELD_KUMMER_DECOMPOSITION_GROUP THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_SING] THEN SIMP_TAC[I_THM];
    DISCH_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:B->B` THEN
  REWRITE_TAC[IN_SING] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`] THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_I; I_THM] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `(f:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?c. c IN ring_carrier k /\ ring_pow l a n = (h:A->B) c`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:B`; `c:A`] o check (fun th ->
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM; GALOIS_GROUP_I; IMAGE_I]]);;


(* ------------------------------------------------------------------------- *)
(* E0: the idelic norm in a tower.                                           *)
(* ------------------------------------------------------------------------- *)

(* The infinite part.                                                        *)
let INFINITE_IDELIC_NORM_TOWER = prove
 (`!k:A ring m:B ring e:C ring h g z.
        number_field m /\ number_field e /\
        ring_homomorphism(k,m) h /\ ring_homomorphism(m,e) g
        ==> infinite_idelic_norm (k,e) (g o h) z =
            infinite_idelic_norm (k,m) h (infinite_idelic_norm (m,e) g z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[infinite_idelic_norm; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `w:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!u:B->complex.
        ring_homomorphism_extensions (m,e,complex_ring) (g:B->C,u) SUBSET
        complex_embeddings e) /\
    ring_homomorphism_extensions (k,m,complex_ring) (h:A->B,w) SUBSET
    complex_embeddings m /\
    ring_homomorphism_extensions (k,e,complex_ring) ((g:B->C) o h,w) SUBSET
    complex_embeddings e`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism_extensions; complex_embeddings] THEN
    SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct (ring_homomorphism_extensions (k,m,complex_ring) (h:A->B,w))
     (\u. cproduct (ring_homomorphism_extensions (m,e,complex_ring)
                     (g:B->C,u)) (z:(C->complex)->complex))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[] THEN
    X_GEN_TAC `u:B->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:B->complex) IN complex_embeddings m` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[RESTRICTION]]] THEN
  SUBGOAL_THEN
   `FINITE(complex_embeddings(m:B ring)) /\
    FINITE(complex_embeddings(e:C ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  (* the extensions of w to e are those of its extensions u to m *)
  SUBGOAL_THEN
   `ring_homomorphism_extensions (k,e,complex_ring) ((g:B->C) o h,w) =
    UNIONS {ring_homomorphism_extensions (m,e,complex_ring) (g,u) | u |
            u IN ring_homomorphism_extensions (k,m,complex_ring) (h:A->B,w)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `t:C->complex` THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; ring_homomorphism_extensions;
                o_THM] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION (ring_carrier m) ((t:C->complex) o (g:B->C))` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; o_THM] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`m:B ring`; `e:C ring`; `g:B->C`; `t:C->complex`]
          COMPLEX_EMBEDDINGS_COMPOSE) THEN
        ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN SIMP_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(h:A->B) x IN ring_carrier m` ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        ASM_SIMP_TAC[RESTRICTION; o_THM]];
      DISCH_THEN(X_CHOOSE_THEN `u:B->complex` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) x IN ring_carrier m` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_homomorphism_extensions (k,m,complex_ring) (h:A->B,w)) /\
    (!u:B->complex.
       FINITE(ring_homomorphism_extensions (m,e,complex_ring) (g:B->C,u)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(UNIONS {ring_homomorphism_extensions (m,e,complex_ring)
                    (g:B->C,u) | u |
                   u IN ring_homomorphism_extensions (k,m,complex_ring)
                         (h:A->B,w)})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `complex_embeddings(e:C ring)` THEN
    ASM_REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM COMPLEX_RING_PRODUCT] THEN
  MATCH_MP_TAC RING_PRODUCT_UNIONS_PAIRWISE_DISJOINT THEN
  ASM_REWRITE_TAC[pairwise; DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`u1:B->complex`; `u2:B->complex`] THEN
  REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
  STRIP_TAC THEN X_GEN_TAC `t:C->complex` THEN STRIP_TAC THEN
  UNDISCH_TAC `~(u1:B->complex = u2)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(m:B ring)` THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* The local norms compose in a tower of completions.                        *)
let ADIC_COMPLETION_NORM_TOWER = prove
 (`!k:A ring m:B ring e:C ring h g p P R y.
        number_field k /\ number_field m /\ number_field e /\
        ring_homomorphism(k,m) h /\ ring_homomorphism(m,e) g /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) P /\ IMAGE h p SUBSET P /\
        prime_ideal (ring_of_integers e) R /\ IMAGE g P SUBSET R /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers e) R))
        ==> algebra_norm
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers e) R))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers e) (g o h) p R) y =
            algebra_norm
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers m) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers m) h p P)
             (algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers m) P),
                fraction_ring(adic_completion_ring (ring_of_integers e) R))
               (adic_completion_field_hom
                 (ring_of_integers m,ring_of_integers e) g P R) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,e) ((g:B->C) o (h:A->B)) /\
                IMAGE (g o h) p SUBSET (R:C->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `m:B ring` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMAGE_o] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:B ring`; `e:C ring`; `g:B->C`; `P:B->bool`; `R:C->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `(g:B->C) o (h:A->B)`; `p:A->bool`;
                 `R:C->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`m:B ring`; `P:B->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`e:C ring`; `R:C->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the composite of the completion maps is the completion map of g o h *)
  SUBGOAL_THEN
   `!x. x IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        ==> adic_completion_field_hom
             (ring_of_integers k,ring_of_integers e) ((g:B->C) o (h:A->B))
             p R x =
            adic_completion_field_hom
             (ring_of_integers m,ring_of_integers e) g P R
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers m) h p P x)`
  (LABEL_TAC "comp") THENL
   [SUBGOAL_THEN
     `ring_monomorphism(ring_of_integers k,ring_of_integers m) (h:A->B) /\
      ring_monomorphism(ring_of_integers m,ring_of_integers e) (g:B->C) /\
      dedekind_domain(ring_of_integers k) /\
      dedekind_domain(ring_of_integers m) /\
      dedekind_domain(ring_of_integers e)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
     (ISPECL [`ring_of_integers k:A ring`; `ring_of_integers m:B ring`;
              `ring_of_integers e:C ring`; `h:A->B`; `g:B->C`;
              `p:A->bool`; `P:B->bool`; `R:C->bool`]
       DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE)) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    REWRITE_TAC[GSYM adic_completion_field_hom];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (fraction_ring(adic_completion_ring (ring_of_integers k) p),
      fraction_ring(adic_completion_ring (ring_of_integers m) P))
     (adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
        (h:A->B) p P) /\
    field_extension
     (fraction_ring(adic_completion_ring (ring_of_integers m) P),
      fraction_ring(adic_completion_ring (ring_of_integers e) R))
     (adic_completion_field_hom (ring_of_integers m,ring_of_integers e)
        (g:B->C) P R)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
      (h:A->B) p P`;
    `adic_completion_field_hom (ring_of_integers m,ring_of_integers e)
      (g:B->C) P R`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers m) (P:B->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers e) (R:C->bool))`;
    `y:(num->C->bool)#(num->C->bool)->bool`] ALGEBRA_TRACE_NORM_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  (* the two maps agree on K_p, so the norms agree *)
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ALGEBRA_NORM_EQ_ON_CARRIER THEN
  ASM_REWRITE_TAC[o_THM] THEN USE_THEN "comp" (fun th -> SIMP_TAC[th]));;

(* The finite part.                                                          *)
let FINITE_IDELIC_NORM_TOWER = prove
 (`!k:A ring m:B ring e:C ring h g a.
        number_field k /\ number_field m /\ number_field e /\
        ring_homomorphism(k,m) h /\ ring_homomorphism(m,e) g /\
        (!R. prime_ideal (ring_of_integers e) R /\ ~(R = {ring_0 e})
             ==> a R IN ring_carrier
                   (fraction_ring(adic_completion_ring (ring_of_integers e) R)))
        ==> finite_idelic_norm (k,e) (g o h) a =
            finite_idelic_norm (k,m) h (finite_idelic_norm (m,e) g a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a")))))) THEN
  REWRITE_TAC[finite_idelic_norm; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,e) ((g:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `m:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Sp")) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `(g:B->C) o (h:A->B)`; `p:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Rp")) THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers m) P /\ IMAGE (h:A->B) p SUBSET P
        ==> ~(P = {ring_0(ring_of_integers m)}) /\
            FINITE {R | prime_ideal (ring_of_integers e) R /\
                        IMAGE (g:B->C) P SUBSET R} /\
            !R. prime_ideal (ring_of_integers e) R /\ IMAGE g P SUBSET R
                ==> ~(R = {ring_0(ring_of_integers e)}) /\
                    P = {x | x IN ring_carrier(ring_of_integers m) /\
                             g x IN R}`
  (LABEL_TAC "TP") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "Sp" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NUMBER_FIELD_PRIMES_ABOVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* each factor of the right side, by the local tower *)
  TRANS_TAC EQ_TRANS
   `ring_product
     (fraction_ring(adic_completion_ring (ring_of_integers k) p))
     {P | prime_ideal (ring_of_integers m) P /\ IMAGE (h:A->B) p SUBSET P}
     (\P. ring_product
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           {R | prime_ideal (ring_of_integers e) R /\
                IMAGE (g:B->C) P SUBSET R}
           (\R. algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers e) R))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers e) (g o h) p R)
                 (a R)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "TP" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `p:A->bool`;
                   `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ALGEBRA_NORM_PRODUCT o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   ALGEBRA_TRACE_NORM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `R:C->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC ADIC_COMPLETION_NORM_TOWER THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "a" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS]] THEN
  (* the primes of O_e above p are those above the primes of O_m above p *)
  SUBGOAL_THEN
   `{R | prime_ideal (ring_of_integers e) R /\
         IMAGE ((g:B->C) o (h:A->B)) p SUBSET R} =
    UNIONS {{R | prime_ideal (ring_of_integers e) R /\ IMAGE g P SUBSET R} |
            P | P IN {P | prime_ideal (ring_of_integers m) P /\
                          IMAGE h p SUBSET P}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `R:C->bool` THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `{x | x IN ring_carrier(ring_of_integers m) /\
                       (g:B->C) x IN R}` THEN
      USE_THEN "Rp" (MP_TAC o SPEC `R:C->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`m:B ring`; `e:C ring`; `g:B->C`; `R:C->bool`]
        NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS
         (ASSUME `ring_homomorphism(k,m) (h:A->B)`)) THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[IMAGE_o] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_UNIONS_PAIRWISE_DISJOINT THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "TP" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[pairwise; SET_RULE
   `DISJOINT s t <=> !x:C->bool. ~(x IN s /\ x IN t)`; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`P1:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `R:C->bool` THEN STRIP_TAC THEN
  UNDISCH_TAC `~(P1:B->bool = P2)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers m) P /\ IMAGE (h:A->B) p SUBSET P /\
        IMAGE (g:B->C) P SUBSET R
        ==> P = {x | x IN ring_carrier(ring_of_integers m) /\ g x IN R}`
  (LABEL_TAC "uniq") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "TP" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `R:C->bool` o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "uniq" (fun th ->
    MP_TAC(SPEC `P1:B->bool` th) THEN MP_TAC(SPEC `P2:B->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* E0: N_{e/k} = N_{m/k} o N_{e/m} on the adeles of e.                       *)
let IDELIC_NORM_TOWER = prove
 (`!k:A ring m:B ring e:C ring h g x.
        number_field k /\ number_field m /\ number_field e /\
        ring_homomorphism(k,m) h /\ ring_homomorphism(m,e) g /\
        x IN ring_carrier(adele_ring e)
        ==> idelic_norm (k,e) (g o h) x =
            idelic_norm (k,m) h (idelic_norm (m,e) g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idelic_norm; PAIR_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INFINITE_IDELIC_NORM_TOWER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_IDELIC_NORM_TOWER THEN ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `(x:((C->complex)->complex)#
                  ((C->bool)->(num->C->bool)#(num->C->bool)->bool)) IN
               ring_carrier(adele_ring e)` THEN
  SPEC_TAC(`x:((C->complex)->complex)#
              ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`,
           `x:((C->complex)->complex)#
              ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
              FINITE_ADELE_RING] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; RING_OF_INTEGERS] THEN
  SIMP_TAC[]);;

(* The idelic norm of the trivial extension (k,k) along I is the identity    *)
(* (IDELIC_NORM_I): at infinity the only extension of an embedding along I   *)
(* is itself, and at a nonzero prime P the only prime over P is P, the       *)
(* completion map is I (ADIC_COMPLETION_FIELD_HOM_I) and the local norm is   *)
(* the identity (ALGEBRA_TRACE_NORM_BASE, EXTENSION_DEGREE_ISOMORPHISM).     *)

let IDELIC_NORM_I = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier(adele_ring k)
        ==> idelic_norm (k,k) I x = x`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p:(A->complex)->complex`;
    `q:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN STRIP_TAC THEN
  REWRITE_TAC[idelic_norm; infinite_idelic_norm; finite_idelic_norm;
              PAIR_EQ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `(p:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `g:A->complex` THEN COND_CASES_TAC THENL
     [ALL_TAC; ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN
     `ring_homomorphism_extensions (k,k,complex_ring) (I,g) = {g:A->complex}`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_homomorphism_extensions; EXTENSION; IN_ELIM_THM;
                  IN_SING; I_THM] THEN
      X_GEN_TAC `f:A->complex` THEN
      UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
      EQ_TAC THENL
       [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
        ASM_CASES_TAC `(y:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
        ASM_MESON_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[CPRODUCT_SING]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(q:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring(ring_of_integers k))` THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
              EXTENSIONAL] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM; RING_OF_INTEGERS]) THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN
   `{Q | prime_ideal (ring_of_integers k) Q /\ IMAGE I P SUBSET Q} =
    {P:A->bool}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING; IMAGE_I] THEN
    X_GEN_TAC `Q:A->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
        DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      REWRITE_TAC[maximal_ideal; PSUBSET] THEN
      ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_PRODUCT_SING] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_HOM_I] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(q:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:((num->A->bool)#(num->A->bool)->bool)->
       ((num->A->bool)#(num->A->bool)->bool)`;
    `adic_completion_field_hom (ring_of_integers k:A ring,ring_of_integers k)
      (I:A->A) (P:A->bool) (P:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `(q:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`]
    ALGEBRA_NORM_EQ_ON_CARRIER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_I; ADIC_COMPLETION_FIELD_HOM_I; I_THM;
                 DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`I:((num->A->bool)#(num->A->bool)->bool)->
       ((num->A->bool)#(num->A->bool)->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `(q:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`]
    ALGEBRA_TRACE_NORM_BASE) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_REFL; EXTENSION_DEGREE_REFL; RING_POW_1;
               I_THM]);;


(* ------------------------------------------------------------------------- *)
(* E1: the norm index in a tower.                                            *)
(* ------------------------------------------------------------------------- *)

(* The group core of E1.                                                     *)
let ABELIAN_INDEX_TOWER_DIVIDES = prove
 (`!G H (f:B->A) a b k.
        abelian_group G /\ abelian_group H /\ group_homomorphism(H,G) f /\
        a subgroup_of G /\ b subgroup_of G /\ a SUBSET b /\
        k subgroup_of H /\ IMAGE f k SUBSET a /\
        IMAGE f (group_carrier H) SUBSET b /\
        b SUBSET group_setmul G a (IMAGE f (group_carrier H)) /\
        FINITE(group_carrier(quotient_group G b)) /\
        FINITE(group_carrier(quotient_group H k))
        ==> FINITE(group_carrier(quotient_group G a)) /\
            CARD(group_carrier(quotient_group G a)) divides
            CARD(group_carrier(quotient_group G b)) *
            CARD(group_carrier(quotient_group H k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A->bool) normal_subgroup_of G /\ (b:A->bool) normal_subgroup_of G /\
    (k:B->bool) normal_subgroup_of H`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(quotient_group G (a:A->bool)) /\
    group_epimorphism(G,quotient_group G a) (right_coset G a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; GROUP_EPIMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(G,quotient_group G a) (right_coset G (a:A->bool))`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_epimorphism]; ALL_TAC] THEN
  (* c = b/a is the image of H *)
  SUBGOAL_THEN
   `IMAGE (right_coset G a o (f:B->A)) (group_carrier H) =
    IMAGE (right_coset G (a:A->bool)) b`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `?a0 y. a0 IN a /\ y IN group_carrier H /\
                           x = group_mul G a0 ((f:B->A) y)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(b:A->bool) SUBSET
                     group_setmul G a (IMAGE (f:B->A) (group_carrier H))` THEN
        REWRITE_TAC[SUBSET; IN_GROUP_SETMUL; IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(f:B->A) y` THEN
      CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
      SUBGOAL_THEN `(a0:A) IN group_carrier G /\ (f:B->A) y IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
          UNDISCH_TAC `group_homomorphism(H,G) (f:B->A)` THEN
          REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; NORMAL_SUBGROUP_IMP_SUBGROUP; GROUP_MUL] THEN
      ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_RINV; GROUP_MUL_RID];
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `c = IMAGE (right_coset G (a:A->bool)) b` THEN
  SUBGOAL_THEN
   `(c:(A->bool)->bool) normal_subgroup_of quotient_group G (a:A->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP ABELIAN_GROUP_NORMAL_SUBGROUP
     (ASSUME `abelian_group(quotient_group G (a:A->bool))`)] THEN
    EXPAND_TAC "c" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* [G/a : c] = [G : b] *)
  SUBGOAL_THEN
   `group_carrier(quotient_group (quotient_group G (a:A->bool)) c) =_c
    group_carrier(quotient_group G (b:A->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP (CONJUNCT1 QUOTIENT_GROUP)
     (ASSUME `(c:(A->bool)->bool) normal_subgroup_of
              quotient_group G (a:A->bool)`);
                MATCH_MP (CONJUNCT1 QUOTIENT_GROUP)
     (ASSUME `(b:A->bool) normal_subgroup_of G`)] THEN
    REWRITE_TAC[GSYM group_cosets] THEN EXPAND_TAC "c" THEN
    MATCH_MP_TAC CARD_EQ_GROUP_COSETS_QUOTIENT_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* c is the image of H/k, so |c| divides [H:k] *)
  MP_TAC(ISPECL [`H:B group`; `quotient_group G (a:A->bool)`; `k:B->bool`;
                 `right_coset G (a:A->bool) o (f:B->A)`]
    QUOTIENT_GROUP_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN group_carrier H /\ (f:B->A) y IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
          DISCH_TAC THEN UNDISCH_TAC `group_homomorphism(H,G) (f:B->A)` THEN
          REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; RIGHT_COSET_EQ_SUBGROUP;
                   NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
      ASM SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `u:(B->bool)->(A->bool)` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`quotient_group H (k:B->bool)`; `quotient_group G (a:A->bool)`;
                 `u:(B->bool)->(A->bool)`] CARD_EQ_GROUP_IMAGE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_image(quotient_group H k,quotient_group G a)
      (u:(B->bool)->(A->bool)) = c`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `IMAGE (right_coset G (a:A->bool) o (f:B->A))
                        (group_carrier H) = c`)) THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `FINITE(c:(A->bool)->bool) /\
    FINITE(group_kernel(quotient_group H k,quotient_group G a)
             (u:(B->bool)->(A->bool))) /\
    CARD(c:(A->bool)->bool) *
    CARD(group_kernel(quotient_group H k,quotient_group G a)
           (u:(B->bool)->(A->bool))) =
    CARD(group_carrier(quotient_group H (k:B->bool)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:(A->bool)->bool`;
                     `group_kernel(quotient_group H k,quotient_group G a)
                        (u:(B->bool)->(A->bool))`] CARD_MUL_FINITE_EQ) THEN
      SUBGOAL_THEN
       `FINITE((c:(A->bool)->bool) *_c
               group_kernel(quotient_group H k,quotient_group G a)
                (u:(B->bool)->(A->bool)))`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[CARD_FINITE_CONG]; ALL_TAC] THEN
      SUBGOAL_THEN
       `~(c:(A->bool)->bool = {}) /\
        ~(group_kernel(quotient_group H k,quotient_group G a)
           (u:(B->bool)->(A->bool)) = {})`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_MESON_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP;
                        SUBGROUP_OF_IMP_NONEMPTY];
          ASM_SMT_TAC[GROUP_KERNEL_NONEMPTY]];
        ASM_REWRITE_TAC[]];
      STRIP_TAC THEN ASM_SIMP_TAC[GSYM CARD_MUL_C] THEN
      MATCH_MP_TAC(SMT[CARD_EQ_CARD; CARD_MUL_FINITE]
       `!(s:X->bool) (t:Y->bool) (u:Z->bool).
          FINITE s /\ FINITE t /\ FINITE u /\ s *_c t =_c u
          ==> CARD(s *_c t) = CARD u`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* [G : a] = [G/a : c] |c| *)
  MP_TAC(ISPECL [`quotient_group G (a:A->bool)`;
                 `quotient_group (quotient_group G (a:A->bool)) c`;
                 `right_coset (quotient_group G (a:A->bool)) c`]
    CARD_EQ_GROUP_IMAGE_KERNEL) THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET; GROUP_KERNEL_RIGHT_COSET;
               REWRITE_RULE[group_epimorphism] GROUP_EPIMORPHISM_RIGHT_COSET;
               group_image] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group (quotient_group G (a:A->bool)) c))`
  ASSUME_TAC THENL [ASM_SMT_TAC[CARD_FINITE_CONG]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`group_carrier(quotient_group (quotient_group G (a:A->bool)) c) *_c
       (c:(A->bool)->bool)`;
      `group_carrier(quotient_group G (a:A->bool))`] CARD_FINITE_CONG) THEN
    ASM_SIMP_TAC[CARD_MUL_FINITE];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group G (a:A->bool))) =
    CARD(group_carrier(quotient_group G (b:A->bool))) *
    CARD(c:(A->bool)->bool)`
  SUBST1_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[divides] THEN EXISTS_TAC
     `CARD(group_kernel(quotient_group H k,quotient_group G a)
             (u:(B->bool)->(A->bool)))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rhs(concl th) = `CARD(group_carrier(quotient_group H (k:B->bool)))`)) THEN
    REWRITE_TAC[MULT_ASSOC]] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group G (b:A->bool))) =
    CARD(group_carrier(quotient_group (quotient_group G (a:A->bool)) c))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_CARD; CARD_EQ_SYM]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CARD_MUL_C] THEN
  ASM_SMT_TAC[CARD_EQ_CARD; CARD_MUL_FINITE; CARD_EQ_SYM]);;

(* The norm maps the principal ideles of l into those of k.                  *)
let IDELIC_NORM_PRINCIPAL_IDELES = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> IMAGE (idelic_norm (k,l) h) (principal_ideles l) SUBSET
            principal_ideles k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[principal_ideles; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[IDELIC_NORM_ADELE_MAP] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_EXTENSION_FREE_BASIS o CONJUNCT1) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y:B`]
    ALGEBRA_NORM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* The norm groups move down a commutative square of number fields: for g o  *)
(* f = j o h, the norm from e to k maps NG(e,w) into NG(k,l)                 *)
(* (IDELIC_NORM_NORM_GROUP_TRANSFER, by IDELIC_NORM_TOWER twice and          *)
(* IDELIC_NORM_PRINCIPAL_IDELES).                                            *)

let IDELIC_NORM_NORM_GROUP_TRANSFER = prove
 (`!(k:A ring) (l:B ring) (e:C ring) (w:D ring) h f g j x.
        number_field k /\ number_field l /\ number_field e /\
        number_field w /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(k,e) f /\
        ring_homomorphism(e,w) g /\ ring_homomorphism(l,w) j /\
        g o f = j o h /\
        x IN group_setmul (unit_group(adele_ring e)) (principal_ideles e)
              (IMAGE (idelic_norm (e,w) g)
                (group_carrier(unit_group(adele_ring w))))
        ==> idelic_norm (k,e) f x IN
            group_setmul (unit_group(adele_ring k)) (principal_ideles k)
              (IMAGE (idelic_norm (k,l) h)
                (group_carrier(unit_group(adele_ring l))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:((C->complex)->complex)#
                ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`
   (X_CHOOSE_THEN `q:((C->complex)->complex)#
                ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v:((D->complex)->complex)#
                ((D->bool)->(num->D->bool)#(num->D->bool)->bool)`
        STRIP_ASSUME_TAC)) ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `p IN group_carrier(unit_group(adele_ring(e:C ring))) /\
    q IN group_carrier(unit_group(adele_ring e)) /\
    v IN ring_carrier(adele_ring(w:D ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[PRINCIPAL_IDELES_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                    SUBSET];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`e:C ring`; `w:D ring`; `g:C->D`]
        GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      UNDISCH_TAC
       `v IN group_carrier(unit_group(adele_ring(w:D ring)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER] THEN
      MESON_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`idelic_norm (k:A ring,e:C ring) f p`;
    `idelic_norm (k:A ring,e:C ring) f q`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `f:A->C`]
      IDELIC_NORM_PRINCIPAL_IDELES) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    EXISTS_TAC `idelic_norm (l:B ring,w:D ring) j v` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `w:D ring`; `f:A->C`; `g:C->D`;
                     `v:((D->complex)->complex)#
                        ((D->bool)->(num->D->bool)#(num->D->bool)->bool)`]
        IDELIC_NORM_TOWER) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `w:D ring`; `h:A->B`; `j:B->D`;
                     `v:((D->complex)->complex)#
                        ((D->bool)->(num->D->bool)#(num->D->bool)->bool)`]
        IDELIC_NORM_TOWER) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REFL_TAC;
      MP_TAC(ISPECL [`l:B ring`; `w:D ring`; `j:B->D`]
        GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `f:A->C`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* E1, with finiteness hypotheses.                                           *)
let NUMBER_FIELD_NORM_INDEX_TOWER = prove
 (`!k:A ring m:B ring e:C ring h g.
        number_field k /\ number_field m /\ number_field e /\
        ring_homomorphism(k,m) h /\ ring_homomorphism(m,e) g /\
        FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
         (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
           (IMAGE (idelic_norm (k,m) h)
                  (group_carrier(unit_group(adele_ring m))))))) /\
        FINITE(group_carrier(quotient_group (unit_group(adele_ring m))
         (group_setmul (unit_group(adele_ring m)) (principal_ideles m)
           (IMAGE (idelic_norm (m,e) g)
                  (group_carrier(unit_group(adele_ring e)))))))
        ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,e) (g o h))
                      (group_carrier(unit_group(adele_ring e))))))) /\
            CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,e) (g o h))
                      (group_carrier(unit_group(adele_ring e))))))) divides
            CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,m) h)
                      (group_carrier(unit_group(adele_ring m))))))) *
            CARD(group_carrier(quotient_group (unit_group(adele_ring m))
             (group_setmul (unit_group(adele_ring m)) (principal_ideles m)
               (IMAGE (idelic_norm (m,e) g)
                      (group_carrier(unit_group(adele_ring e)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,e) ((g:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `m:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  MP_TAC(ISPECL [`m:B ring`; `e:C ring`; `g:B->C`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `(g:B->C) o (h:A->B)`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`]
    IDELIC_NORM_PRINCIPAL_IDELES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring e))
        ==> idelic_norm (k,e) ((g:B->C) o (h:A->B)) x =
            idelic_norm (k,m) h (idelic_norm (m,e) g x)`
  (LABEL_TAC "E0") THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IDELIC_NORM_TOWER THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `principal_ideles(k:A ring) subgroup_of unit_group(adele_ring k) /\
    principal_ideles(m:B ring) subgroup_of unit_group(adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]; ALL_TAC] THEN
  MATCH_MP_TAC ABELIAN_INDEX_TOWER_DIVIDES THEN
  EXISTS_TAC `idelic_norm (k:A ring,m:B ring) h` THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [(* the subgroups *)
    MATCH_MP_TAC SUBGROUP_SETMUL THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring(e:C ring))` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC SUBGROUP_SETMUL THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring(m:B ring))` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    (* NG(k,e) <= NG(k,m) *)
    MATCH_MP_TAC GROUP_SETMUL_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:((C->complex)->complex)#
                 ((C->bool)->(num->C->bool)#(num->C->bool)->bool)` THEN
    DISCH_TAC THEN USE_THEN "E0" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    UNDISCH_TAC `group_homomorphism
                  (unit_group(adele_ring e),unit_group(adele_ring m))
                  (idelic_norm (m:B ring,e:C ring) g)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC SUBGROUP_SETMUL THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring(e:C ring))` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    (* N_{m/k}(NG(m,e)) <= NG(k,e) *)
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    REWRITE_TAC[IN_GROUP_SETMUL; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
     (X_CHOOSE_THEN `y:((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:((C->complex)->complex)#
                 ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `c IN group_carrier(unit_group(adele_ring(m:B ring))) /\
      idelic_norm (m:B ring,e:C ring) g w IN
      group_carrier(unit_group(adele_ring m))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC
         `principal_ideles(m:B ring) subgroup_of unit_group(adele_ring m)` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `group_homomorphism
           (unit_group(adele_ring e),unit_group(adele_ring m))
           (idelic_norm (m:B ring,e:C ring) g)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`idelic_norm (k:A ring,m:B ring) h c`;
      `idelic_norm (k:A ring,e:C ring) ((g:B->C) o (h:A->B)) w`] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `IMAGE (idelic_norm (k:A ring,m:B ring) h) (principal_ideles m) SUBSET
        principal_ideles k` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `w:((C->complex)->complex)#
                    ((C->bool)->(num->C->bool)#(num->C->bool)->bool)` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "E0" (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
       `group_homomorphism
         (unit_group(adele_ring m),unit_group(adele_ring k))
         (idelic_norm (k:A ring,m:B ring) h)`)]];
    (* N_{m/k}(I_m) <= NG(k,m) *)
    MATCH_MP_TAC(CONJUNCT1 GROUP_SETMUL_INC_GEN) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `principal_ideles(k:A ring) subgroup_of unit_group(adele_ring k)` THEN
      SIMP_TAC[subgroup_of];
      UNDISCH_TAC
       `group_homomorphism
         (unit_group(adele_ring m),unit_group(adele_ring k))
         (idelic_norm (k:A ring,m:B ring) h)` THEN
      SIMP_TAC[group_homomorphism]];
    (* NG(k,m) <= NG(k,e) N_{m/k}(I_m) *)
    MATCH_MP_TAC GROUP_SETMUL_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
    MATCH_MP_TAC(CONJUNCT2 GROUP_SETMUL_INC_GEN) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `principal_ideles(k:A ring) subgroup_of unit_group(adele_ring k)` THEN
      SIMP_TAC[subgroup_of];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `group_id(unit_group(adele_ring(e:C ring)))` THEN
      REWRITE_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN
      UNDISCH_TAC
       `group_homomorphism
         (unit_group(adele_ring e),unit_group(adele_ring k))
         (idelic_norm (k:A ring,e:C ring) ((g:B->C) o (h:A->B)))` THEN
      SIMP_TAC[group_homomorphism]]]);;


(* ------------------------------------------------------------------------- *)
(* E2: the descent from k(zeta_p).                                           *)
(* ------------------------------------------------------------------------- *)

(* For l/k Galois, the local degree at Q divides [l:k].                      *)
let NUMBER_FIELD_COMPLETION_DEGREE_DIVIDES = prove
 (`!k:A ring l:B ring h p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> extension_degree
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p Q) divides
            extension_degree(k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`]
   GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`]
   CARD_GALOIS_GROUP_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(group_carrier
     (galois_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p),
        fraction_ring(adic_completion_ring (ring_of_integers l) Q))
       (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) p Q))) =
    CARD(group_carrier(decomposition_group(k,l) h Q))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MESON[CARD_EQ_CARD; CARD_FINITE_CONG]
     `!(s:X->bool) (t:Y->bool). FINITE t /\ s =_c t ==> CARD s = CARD t`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
    REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM o CONJUNCT2)) THEN
  REWRITE_TAC[divides] THEN
  EXISTS_TAC `CARD {P | prime_ideal (ring_of_integers l) P /\
                        IMAGE (h:A->B) p SUBSET P}` THEN
  REWRITE_TAC[MULT_AC]);;

(* For l/k Galois of degree n, the n-th power of every idele of k is a norm  *)
(* from l.                                                                   *)
let IDELIC_NORM_POW_EXTENSION_DEGREE = prove
 (`!k:A ring l:B ring h u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ ring_unit (adele_ring k) u
        ==> ?x. ring_unit (adele_ring l) x /\
                idelic_norm (k,l) h x =
                ring_pow (adele_ring k) u (extension_degree(k,l) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ finite_extension(k,l) (h:A->B) /\
    (u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
    ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_UNIT_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC IDELIC_NORM_LOCAL_NORMS THEN
  ASM_SIMP_TAC[RING_UNIT_POW] THEN CONJ_TAC THENL
   [(* a finite place p *)
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
      FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
    MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`]
      FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    (* the component at p of u^n is the n-th power of that of u *)
    SUBGOAL_THEN
     `SND (u:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) p IN
      ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers k) p)) /\
      SND(ring_pow (adele_ring k) u (extension_degree(k:A ring,l:B ring) h))
         p =
      ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) p))
       (SND u p) (extension_degree(k,l) h)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
        RING_HOMOMORPHISM_ADELE_COMPONENTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`adele_ring(k:A ring)`;
          `fraction_ring(adic_completion_ring (ring_of_integers k)
                          (p:A->bool))`;
          `\x:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x p`;
          `u:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
         RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(MP_TAC o SPECL
         [`u:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `extension_degree(k:A ring,l:B ring) h`] o
         MATCH_MP RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_COMPLETION_DEGREE_DIVIDES) THEN
    ASM_REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    EXISTS_TAC `Q:B->bool` THEN
    EXISTS_TAC
     `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p Q
        (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) p))
          (SND (u:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) p) m)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC
       `fraction_ring(adic_completion_ring (ring_of_integers k)
                       (p:A->bool))` THEN
      ASM_SIMP_TAC[RING_POW; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p Q`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
      `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
      `ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) p))
         (SND (u:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) p) m`]
     ALGEBRA_TRACE_NORM_BASE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[field_extension; RING_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  (* a real place g all of whose extensions to l are complex *)
  X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A->complex) IN complex_embeddings k /\
    RESTRICTION (ring_carrier k) (cnj o g) = g`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REAL_EMBEDDINGS_CNJ]; ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT1(SPEC_ALL(ISPEC `k:A ring`
    RING_HOMOMORPHISM_ADELE_COMPONENTS))) THEN
  SUBGOAL_THEN
   `FST(ring_pow (adele_ring k) u (extension_degree(k:A ring,l:B ring) h))
       g =
    FST (u:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g pow
    extension_degree(k,l) h /\
    real(FST u g) /\ ~(FST u g = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (infinite_adele_ring k)
       (FST (u:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `adele_ring(k:A ring)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `real(FST (u:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INFINITE_ADELE_RING_REAL THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
      `ring_homomorphism(adele_ring(k:A ring),infinite_adele_ring k) FST`);
                 INFINITE_ADELE_RING_POW; RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:real` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [REAL_EXISTS] o check (fun th ->
      concl th =
      `real(FST (u:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) g)`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CX_INJ]) THEN
  REWRITE_TAC[GSYM CX_POW; RE_CX] THEN
  ASM_CASES_TAC `EVEN(extension_degree(k:A ring,l:B ring) h)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
      REWRITE_RULE[EVEN_EXISTS]) THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REWRITE_TAC[REAL_POW_2; REAL_LT_SQUARE];
    UNDISCH_TAC `~EVEN(extension_degree(k:A ring,l:B ring) h)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)] THEN
  (* conjugation pairs off the extensions of g, so their number is even *)
  MP_TAC(ISPECL [`h:A->B`; `g:A->complex`; `k:A ring`; `l:B ring`;
                 `complex_ring`] HAS_SIZE_RING_HOMOMORPHISM_EXTENSIONS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION;
                 ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    rhs(concl th) = `extension_degree(k:A ring,l:B ring) h`)) THEN
  MATCH_MP_TAC INVOLUTION_EVEN_NOFIXPOINTS THEN
  EXISTS_TAC `\f:B->complex. RESTRICTION (ring_carrier l) (cnj o f)` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:B->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:B->complex) IN complex_embeddings l /\
    t IN EXTENSIONAL(ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(t:B->complex) IN
      ring_homomorphism_extensions (k,l,complex_ring) (h:A->B,g)` THEN
    SIMP_TAC[ring_homomorphism_extensions; complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:A->complex`]
      COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `t:B->complex` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC
     `ring_homomorphism_extensions (k,l,complex_ring) (h:A->B,g) INTER
      real_embeddings l = {}` THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `t:B->complex`) THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ];
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `y:B` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CNJ] THEN
    UNDISCH_TAC `(t:B->complex) IN EXTENSIONAL(ring_carrier l)` THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* The group core of the descent.                                            *)
let ABELIAN_INDEX_COVER_DIVIDES = prove
 (`!G H (f:B->A) c k.
        abelian_group G /\ group_homomorphism(H,G) f /\
        c subgroup_of G /\ k normal_subgroup_of H /\ IMAGE f k SUBSET c /\
        group_carrier G SUBSET group_setmul G c (IMAGE f (group_carrier H)) /\
        FINITE(group_carrier(quotient_group H k))
        ==> FINITE(group_carrier(quotient_group G c)) /\
            CARD(group_carrier(quotient_group G c)) divides
            CARD(group_carrier(quotient_group H k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:A->bool) normal_subgroup_of G /\ (k:B->bool) subgroup_of H`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; NORMAL_SUBGROUP_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(G,quotient_group G c) (right_coset G (c:A->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_epimorphism; GROUP_EPIMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:B group`; `quotient_group G (c:A->bool)`; `k:B->bool`;
                 `right_coset G (c:A->bool) o (f:B->A)`]
    QUOTIENT_GROUP_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN group_carrier H /\ (f:B->A) y IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
          DISCH_TAC THEN UNDISCH_TAC `group_homomorphism(H,G) (f:B->A)` THEN
          REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; RIGHT_COSET_EQ_SUBGROUP;
                   NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
      ASM SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `u:(B->bool)->(A->bool)` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`quotient_group H (k:B->bool)`; `quotient_group G (c:A->bool)`;
                 `u:(B->bool)->(A->bool)`] CARD_EQ_GROUP_IMAGE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  (* u is onto G/c, since G = c f(H) *)
  SUBGOAL_THEN
   `group_image(quotient_group H k,quotient_group G c)
      (u:(B->bool)->(A->bool)) = group_carrier(quotient_group G c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; ETA_AX] THEN
    TRANS_TAC EQ_TRANS
     `IMAGE (right_coset G (c:A->bool)) (IMAGE (f:B->A) (group_carrier H))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SUBSET THEN
      UNDISCH_TAC `group_homomorphism(H,G) (f:B->A)` THEN
      SIMP_TAC[group_homomorphism];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a0 y. a0 IN c /\ y IN group_carrier H /\
                         x = group_mul G a0 ((f:B->A) y)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_carrier G SUBSET
                   group_setmul G c (IMAGE (f:B->A) (group_carrier H))` THEN
      REWRITE_TAC[SUBSET; IN_GROUP_SETMUL; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(f:B->A) y` THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(a0:A) IN group_carrier G /\ (f:B->A) y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        UNDISCH_TAC `group_homomorphism(H,G) (f:B->A)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; NORMAL_SUBGROUP_IMP_SUBGROUP; GROUP_MUL] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_RID];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group G (c:A->bool))) /\
    FINITE(group_kernel(quotient_group H k,quotient_group G c)
             (u:(B->bool)->(A->bool))) /\
    CARD(group_carrier(quotient_group G (c:A->bool))) *
    CARD(group_kernel(quotient_group H k,quotient_group G c)
           (u:(B->bool)->(A->bool))) =
    CARD(group_carrier(quotient_group H (k:B->bool)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`group_carrier(quotient_group G (c:A->bool))`;
                     `group_kernel(quotient_group H k,quotient_group G c)
                        (u:(B->bool)->(A->bool))`] CARD_MUL_FINITE_EQ) THEN
      SUBGOAL_THEN
       `FINITE(group_carrier(quotient_group G (c:A->bool)) *_c
               group_kernel(quotient_group H k,quotient_group G c)
                (u:(B->bool)->(A->bool)))`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[CARD_FINITE_CONG]; ALL_TAC] THEN
      SUBGOAL_THEN
       `~(group_kernel(quotient_group H k,quotient_group G c)
           (u:(B->bool)->(A->bool)) = {})`
      (fun th -> REWRITE_TAC[th; GROUP_CARRIER_NONEMPTY]) THEN
      ASM_MESON_TAC[GROUP_KERNEL_NONEMPTY];
      STRIP_TAC THEN ASM_SIMP_TAC[GSYM CARD_MUL_C] THEN
      MATCH_MP_TAC(SMT[CARD_EQ_CARD; CARD_MUL_FINITE]
       `!(s:X->bool) (t:Y->bool) (u:Z->bool).
          FINITE s /\ FINITE t /\ FINITE u /\ s *_c t =_c u
          ==> CARD(s *_c t) = CARD u`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN
  EXISTS_TAC `CARD(group_kernel(quotient_group H k,quotient_group G c)
                (u:(B->bool)->(A->bool)))` THEN
  ASM_REWRITE_TAC[]);;

(* The descent: for a commuting square with l/k and m/k Galois of coprime    *)
(* degrees, the norm index of l/k divides that of e/m.                       *)
let NUMBER_FIELD_NORM_INDEX_DESCENT = prove
 (`!k:A ring l:B ring m:C ring e:D ring h1 h2 g1 g2.
        number_field k /\ number_field l /\ number_field m /\ number_field e /\
        ring_homomorphism(k,l) h1 /\ ring_homomorphism(k,m) h2 /\
        ring_homomorphism(l,e) g1 /\ ring_homomorphism(m,e) g2 /\
        g1 o h1 = g2 o h2 /\
        galois_extension(k,l) h1 /\ galois_extension(k,m) h2 /\
        coprime(extension_degree(k,l) h1,extension_degree(k,m) h2) /\
        FINITE(group_carrier(quotient_group (unit_group(adele_ring m))
         (group_setmul (unit_group(adele_ring m)) (principal_ideles m)
           (IMAGE (idelic_norm (m,e) g2)
                  (group_carrier(unit_group(adele_ring e)))))))
        ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h1)
                      (group_carrier(unit_group(adele_ring l))))))) /\
            CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h1)
                      (group_carrier(unit_group(adele_ring l))))))) divides
            CARD(group_carrier(quotient_group (unit_group(adele_ring m))
             (group_setmul (unit_group(adele_ring m)) (principal_ideles m)
               (IMAGE (idelic_norm (m,e) g2)
                      (group_carrier(unit_group(adele_ring e)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `h2:A->C`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h1:A->B`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  MP_TAC(ISPECL [`m:C ring`; `e:D ring`; `g2:C->D`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  MP_TAC(ISPECL [`l:B ring`; `e:D ring`; `g1:B->D`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `h2:A->C`]
    IDELIC_NORM_PRINCIPAL_IDELES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `principal_ideles(k:A ring) subgroup_of unit_group(adele_ring k) /\
    principal_ideles(m:C ring) subgroup_of unit_group(adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul (unit_group(adele_ring k)) (principal_ideles k)
     (IMAGE (idelic_norm (k:A ring,l:B ring) h1)
            (group_carrier(unit_group(adele_ring l)))) subgroup_of
    unit_group(adele_ring k) /\
    group_setmul (unit_group(adele_ring m)) (principal_ideles m)
     (IMAGE (idelic_norm (m:C ring,e:D ring) g2)
            (group_carrier(unit_group(adele_ring e)))) subgroup_of
    unit_group(adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_SETMUL THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THENL
     [EXISTS_TAC `unit_group(adele_ring(l:B ring))` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
      EXISTS_TAC `unit_group(adele_ring(e:D ring))` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  (* the two ways round the square give the same norm, by E0 *)
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring e))
        ==> idelic_norm (k,m) (h2:A->C) (idelic_norm (m,e) (g2:C->D) x) =
            idelic_norm (k,l) (h1:A->B) (idelic_norm (l,e) (g1:B->D) x)`
  (LABEL_TAC "sq") THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `idelic_norm (k,e) ((g2:C->D) o (h2:A->C)) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IDELIC_NORM_TOWER THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(g1:B->D) o (h1:A->B) = (g2:C->D) o (h2:A->C)`)) THEN
      MATCH_MP_TAC IDELIC_NORM_TOWER THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MATCH_MP_TAC ABELIAN_INDEX_COVER_DIVIDES THEN
  EXISTS_TAC `idelic_norm (k:A ring,m:C ring) h2` THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [(* m^x N_{e/m}(I_e) is normal *)
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    (* N_{m/k}(m^x N_{e/m}(I_e)) <= k^x N_{l/k}(I_l) *)
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:((C->complex)->complex)#
                 ((C->bool)->(num->C->bool)#(num->C->bool)->bool)` THEN
    REWRITE_TAC[IN_GROUP_SETMUL; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((C->complex)->complex)#
                 ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`
     (X_CHOOSE_THEN `y:((C->complex)->complex)#
                 ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:((D->complex)->complex)#
                 ((D->bool)->(num->D->bool)#(num->D->bool)->bool)`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `c IN group_carrier(unit_group(adele_ring(m:C ring))) /\
      idelic_norm (m:C ring,e:D ring) g2 w IN
      group_carrier(unit_group(adele_ring m)) /\
      idelic_norm (l:B ring,e:D ring) g1 w IN
      group_carrier(unit_group(adele_ring l))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC
         `principal_ideles(m:C ring) subgroup_of unit_group(adele_ring m)` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `group_homomorphism
           (unit_group(adele_ring e),unit_group(adele_ring m))
           (idelic_norm (m:C ring,e:D ring) g2)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        UNDISCH_TAC
         `group_homomorphism
           (unit_group(adele_ring e),unit_group(adele_ring l))
           (idelic_norm (l:B ring,e:D ring) g1)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`idelic_norm (k:A ring,m:C ring) h2 c`;
      `idelic_norm (k:A ring,l:B ring) h1
        (idelic_norm (l:B ring,e:D ring) g1 w)`] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `IMAGE (idelic_norm (k:A ring,m:C ring) h2) (principal_ideles m) SUBSET
        principal_ideles k` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `idelic_norm (l:B ring,e:D ring) g1 w` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
       `group_homomorphism
         (unit_group(adele_ring m),unit_group(adele_ring k))
         (idelic_norm (k:A ring,m:C ring) h2)`)]];
    (* the cover: I_k = k^x N_{l/k}(I_l) N_{m/k}(I_m) *)
    REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k)
       (x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
        group_carrier(unit_group(adele_ring k))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?a b. extension_degree(k:A ring,m:C ring) h2 * a =
            extension_degree(k:A ring,l:B ring) h1 * b + 1`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `gcd(extension_degree(k:A ring,m:C ring) h2,
            extension_degree(k:A ring,l:B ring) h1) = 1`
      (SUBST1_TAC o SYM) THENL
       [ASM_SMT_TAC[COPRIME_GCD; COPRIME_SYM]; ALL_TAC] THEN
      MATCH_MP_TAC BEZOUT_GCD_STRONG THEN
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `h2:A->C`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FINITE_IMP_FIELD_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h1:A->B`;
                   `x:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      IDELIC_NORM_POW_EXTENSION_DEGREE) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `h2:A->C`;
                   `x:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      IDELIC_NORM_POW_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[GSYM UNIT_GROUP_POW] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((C->complex)->complex)#
                 ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`
      STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(y:((C->complex)->complex)#
         ((C->bool)->(num->C->bool)#(num->C->bool)->bool)) IN
      group_carrier(unit_group(adele_ring m)) /\
      (z:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) IN
      group_carrier(unit_group(adele_ring l))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [IN_GROUP_SETMUL] THEN
    MAP_EVERY EXISTS_TAC
     [`group_inv (unit_group(adele_ring k))
        (group_pow (unit_group(adele_ring k))
          (x:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
          (extension_degree(k:A ring,l:B ring) h1 * b))`;
      `group_pow (unit_group(adele_ring k))
        (x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
        (extension_degree(k:A ring,m:C ring) h2 * a)`] THEN
    REPEAT CONJ_TAC THENL
     [(* x^(-nb) is in k^x N_{l/k}(I_l) *)
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[GROUP_POW_MUL; ASSUME
       `(x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
        group_carrier(unit_group(adele_ring k))`] THEN
      MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) =
        `group_pow (unit_group(adele_ring k))
          (x:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
          (extension_degree(k:A ring,l:B ring) h1)`)) THEN
      REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC
       [`group_id(unit_group(adele_ring(k:A ring)))`;
        `idelic_norm (k:A ring,l:B ring) h1 z`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBGROUP_ID];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
        UNDISCH_TAC
         `group_homomorphism
           (unit_group(adele_ring l),unit_group(adele_ring k))
           (idelic_norm (k:A ring,l:B ring) h1)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
      (* x^(da) is in N_{m/k}(I_m) *)
      SIMP_TAC[GROUP_POW_MUL; ASSUME
       `(x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
        group_carrier(unit_group(adele_ring k))`] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) =
        `group_pow (unit_group(adele_ring k))
          (x:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
          (extension_degree(k:A ring,m:C ring) h2)`)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `group_pow (unit_group(adele_ring(m:C ring)))
                   (y:((C->complex)->complex)#
                      ((C->bool)->(num->C->bool)#(num->C->bool)->bool)) a` THEN
      ASM_SIMP_TAC[GROUP_POW] THEN
      CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW (ASSUME
       `group_homomorphism
         (unit_group(adele_ring m),unit_group(adele_ring k))
         (idelic_norm (k:A ring,m:C ring) h2)`)];
      (* x = x^(-nb) x^(da), as da = nb + 1 *)
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID]]]);;


(* ------------------------------------------------------------------------- *)
(* C1: consequences of the first inequality.                                 *)
(* ------------------------------------------------------------------------- *)

(* C1a: a cyclic extension in which every idele is a principal idele times a *)
(* norm is trivial.                                                          *)
let NUMBER_FIELD_IDELIC_NORMS_DEGREE_ONE = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        group_carrier(unit_group(adele_ring k)) SUBSET
        group_setmul (unit_group(adele_ring k)) (principal_ideles k)
         (IMAGE (idelic_norm (k,l) h)
                (group_carrier(unit_group(adele_ring l))))
        ==> extension_degree(k,l) h = 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    NUMBER_FIELD_FIRST_INEQUALITY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_setmul (unit_group(adele_ring k)) (principal_ideles k)
     (IMAGE (idelic_norm (k:A ring,l:B ring) h)
            (group_carrier(unit_group(adele_ring l)))) =
    group_carrier(unit_group(adele_ring k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SETMUL THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
      ASM_SIMP_TAC[subgroup_of];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
      ASM_SIMP_TAC[group_homomorphism]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `unit_group(adele_ring(k:A ring))`
    TRIVIAL_QUOTIENT_GROUP_SELF) THEN
  REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[DIVIDES_ONE] THEN MESON_TAC[]);;

(* In a complete DVR with (n) = m^e, z = 1 or v(z - 1) >= 2e + 1 makes z the *)
(* n-th power of a unit.                                                     *)
let DVR_FRACTION_POW_NEAR_ONE = prove
 (`!r (m:A->bool) (k:B ring) h n e z.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        field_of_fractions (r,k) h /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\
        z IN ring_carrier k /\
        (z = ring_1 k \/
         &(2 * e + 1) <= dedekind_valuation (r,k) h m (ring_sub k z (ring_1 k)))
        ==> ?x. ring_unit k x /\ ring_pow k x n = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  ASM_CASES_TAC `z = ring_1(k:B ring)` THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `ring_1(k:B ring)` THEN REWRITE_TAC[RING_UNIT_1; RING_POW_ONE];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_monomorphism(r,k) (h:A->B) /\
    dedekind_domain r /\ prime_ideal r m /\ ~(m = {ring_0 r}) /\
    local_ring r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; DVR_IMP_DEDEKIND;
                  MAXIMAL_IMP_PRIME_IDEAL; DVR_MAXIMAL_IDEAL_NONZERO; DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  (* z - 1 = h y for a nonzero y of r *)
  SUBGOAL_THEN
   `&0 <= dedekind_valuation (r,k) (h:A->B) m (ring_sub k z (ring_1 k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&(2 * e + 1):int` THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y. y IN ring_carrier r /\ ~(y = ring_0 r) /\
        ring_sub k z (ring_1 k) = (h:A->B) y`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_sub k z (ring_1 k):B`) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(z = ring_1(k:B ring))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `z:B`; `ring_1 k:B`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  (* y is in m^(2e+1), so 1 + y is a principal unit of level 2e + 1 *)
  SUBGOAL_THEN `(y:A) IN ideal_pow r m (2 * e + 1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `y:A`; `2 * e + 1`]
      DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `y:A`]
      DEDEKIND_VALUATION_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(h:A->B) y`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r (ring_1 r) (y:A) IN principal_units r m ((e + 1) + e)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(e + 1) + e = 2 * e + 1`] THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_ONE_ADD THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `e:num`; `e + 1`;
                 `ring_add r (ring_1 r) (y:A)`]
    PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `e < e + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (u:A) /\ u IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A) IN principal_units r m (e + 1)` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `(h:A->B) u` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW th)
                       (ASSUME `(u:A) IN ring_carrier r`))]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
                (ASSUME `ring_homomorphism(r,k) (h:A->B)`);
               MATCH_MP RING_HOMOMORPHISM_1
                (ASSUME `ring_homomorphism(r,k) (h:A->B)`); RING_1] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `(h:A->B) y`)) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add r (ring_1 r) (ring_sub r z (ring_1 r)) = (z:B)`) THEN
  ASM_REWRITE_TAC[]);;

(* For l/k Galois, [L_Q:K_P] = |D(Q)|.                                       *)
let NUMBER_FIELD_COMPLETION_DEGREE = prove
 (`!k:A ring l:B ring h p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> extension_degree
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p Q) =
            CARD(group_carrier(decomposition_group(k,l) h Q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`]
   GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`]
   CARD_GALOIS_GROUP_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(MESON[CARD_EQ_CARD; CARD_FINITE_CONG]
   `!(s:X->bool) (t:Y->bool). FINITE t /\ s =_c t ==> CARD s = CARD t`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
  REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[]);;

(* For l/k Galois, t^[l:k] is a local norm.                                  *)
let NUMBER_FIELD_COMPLETION_POW_DEGREE_NORM = prove
 (`!k:A ring l:B ring h p Q t.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        t IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        ==> ?y. y IN ring_carrier
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers l) Q)) /\
                algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p Q) y =
                ring_pow
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                 t (extension_degree(k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q:B->bool`] NUMBER_FIELD_COMPLETION_DEGREE_DIVIDES) THEN
  ASM_REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  EXISTS_TAC
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q
      (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        t j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers k)
                     (p:A->bool))` THEN
    ASM_SIMP_TAC[RING_POW; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) p))
       (t:(num->A->bool)#(num->A->bool)->bool) j`]
   ALGEBRA_TRACE_NORM_BASE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[field_extension; RING_POW]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM]);;

(* If D(Q) = {I}, every element of K_P is a local norm.                      *)
let NUMBER_FIELD_COMPLETION_SPLIT_NORM = prove
 (`!k:A ring l:B ring h p Q z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        group_carrier(decomposition_group(k,l) h Q) = {I} /\
        z IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        ==> ?y. y IN ring_carrier
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers l) Q)) /\
                algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p Q) y = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q:B->bool`] NUMBER_FIELD_COMPLETION_DEGREE) THEN
  ASM_REWRITE_TAC[CARD_SING] THEN DISCH_TAC THEN
  EXISTS_TAC
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers k)
                     (p:A->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `z:(num->A->bool)#(num->A->bool)->bool`]
   ALGEBRA_TRACE_NORM_BASE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[field_extension]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[RING_POW_1]);;

(* (n) = m_P^(v_P(n)) in the completion O_P.                                 *)
let NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM = prove
 (`!k:A ring P n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(n = 0)
        ==> ideal_generated (adic_completion_ring (ring_of_integers k) P)
             {ring_of_num (adic_completion_ring (ring_of_integers k) P) n} =
            ideal_pow (adic_completion_ring (ring_of_integers k) P)
             (ideal_generated (adic_completion_ring (ring_of_integers k) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
             (ideal_valuation (ring_of_integers k) P
               (ideal_generated (ring_of_integers k) {ring_of_num k n}))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers k:A ring)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(ring_of_integers k:A ring) = 0` ASSUME_TAC THENL
   [REWRITE_TAC[ring_of_integers; RING_CHAR_SUBRING_GENERATED] THEN
    ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (ring_of_integers k) n IN ring_carrier(ring_of_integers k) /\
    ~(ring_of_num (ring_of_integers k) n:A = ring_0(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ring_of_num (ring_of_integers k) n:A`]
    DEDEKIND_ADIC_COMPLETION_VALUATION) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC `r = adic_completion_ring (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC
   `h = adic_completion_ring_map (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC `m = ideal_generated (r:(num->A->bool)ring)
                    (IMAGE (h:A->num->A->bool) P)` THEN
  STRIP_TAC THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "val") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_of_num r n = (h:A->num->A->bool) (ring_of_num k n)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `n:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
  SUBGOAL_THEN
   `(h:A->num->A->bool) (ring_of_num k n) IN ring_carrier r /\
    ~(h (ring_of_num k n) = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:(num->A->bool)ring`; `m:(num->A->bool)->bool`;
                 `ideal_generated r {(h:A->num->A->bool) (ring_of_num k n)}`]
    DVR_IDEAL_MAXIMAL_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0];
    DISCH_THEN(X_CHOOSE_THEN `t:num` (fun th ->
      SUBST1_TAC th THEN ASSUME_TAC th))] THEN
  AP_TERM_TAC THEN
  REMOVE_THEN "val" (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:(num->A->bool)ring`; `m:(num->A->bool)->bool`;
                 `m:(num->A->bool)->bool`; `t:num`]
    IDEAL_VALUATION_IDEAL_POW) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; IDEAL_VALUATION_PRIME; MULT_CLAUSES]);;

(* A component near 1 at level 2 v_P(n) + 1 is an n-th power.                *)
let FINITE_ADELE_NEAR_ONE_POW = prove
 (`!k:A ring P n b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(n = 0) /\
        b IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        (b P = ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P)) \/
         &(2 * ideal_valuation (ring_of_integers k) P
                 (ideal_generated (ring_of_integers k)
                   {ring_of_num k n}) + 1) <=
         finite_adele_valuation (ring_of_integers k) P
          (ring_sub (finite_adele_ring (ring_of_integers k)) b
            (ring_1(finite_adele_ring (ring_of_integers k)))))
        ==> ?t. ring_unit (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)) t /\
                ring_pow (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) t n =
                b P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers k:A ring)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  (* the component at P of b - 1 is b_P - 1 *)
  SUBGOAL_THEN
   `(ring_sub (finite_adele_ring (ring_of_integers k)) b
      (ring_1(finite_adele_ring (ring_of_integers k)))) (P:A->bool) =
    ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (b P) (ring_1(fraction_ring(adic_completion_ring
                                  (ring_of_integers k) P)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_sub; FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(finite_adele_ring(ring_of_integers k))` THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`]
    NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
    `ideal_generated (adic_completion_ring (ring_of_integers k) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) (P:A->bool))`]
   DVR_FRACTION_POW_NEAR_ONE) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_fractionate (adic_completion_ring (ring_of_integers k) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k)
                          (P:A->bool)) a}`;
    `ideal_valuation (ring_of_integers k) P
      (ideal_generated (ring_of_integers k) {ring_of_num (k:A ring) n})`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
  ASM_REWRITE_TAC[finite_adele_valuation]);;

(* C1b: a non-split prime outside any finite set.                            *)
let NUMBER_FIELD_NONSPLIT_PRIME_EXISTS = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        ~(extension_degree(k,l) h = 1) /\ FINITE S
        ==> ?P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
                  ~(group_carrier(decomposition_group(k,l) h Q) = {I})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM; TAUT
   `~(a /\ b /\ c /\ d /\ e /\ ~f) <=> a /\ b /\ c /\ d /\ e ==> f`] THEN
  DISCH_THEN(LABEL_TAC "split") THEN
  UNDISCH_TAC `~(extension_degree(k:A ring,l:B ring) h = 1)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NUMBER_FIELD_IDELIC_NORMS_DEGREE_ONE THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
     (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      group_carrier(unit_group(adele_ring k))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ finite_extension(k,l) (h:A->B) /\
    ~(extension_degree(k,l) h = 0) /\ ring_char k = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FINITE_IMP_FIELD_EXTENSION] THEN
    ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. ring_of_num k j IN ring_carrier(ring_of_integers(k:A ring))) /\
    (!j. ~(j = 0) ==> ~(ring_of_num k j = ring_0 k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `j:num`] RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]];
    ALL_TAC] THEN
  (* N! lies in every prime of S *)
  SUBGOAL_THEN
   `!P. P IN S /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> prime(@p. prime p /\ ring_of_num (k:A ring) p IN P) /\
            ring_of_num k (@p. prime p /\ ring_of_num (k:A ring) p IN P) IN P`
  (LABEL_TAC "pp") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?N. !P. P IN S /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> ring_of_num (k:A ring) (FACT N) IN P`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `IMAGE (\P. @p. prime p /\ ring_of_num (k:A ring) p IN P) S`
     num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "pp" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(@p. prime p /\ ring_of_num (k:A ring) p IN P) divides FACT N`
    MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_FACT THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `2 <= p ==> 1 <= p`) THEN
      ASM_SIMP_TAC[PRIME_GE_2];
      ALL_TAC] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST1_TAC) THEN
    REWRITE_TAC[RING_OF_NUM_MUL] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `ring_of_num k
                     (@p. prime p /\ ring_of_num (k:A ring) p IN P)`;
                   `ring_of_num k (c:num):A`] IN_RING_IDEAL_RMUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  (* the ideal m = (n n N!) *)
  SUBGOAL_THEN
   `~(ring_of_num k (extension_degree(k:A ring,l:B ring) h *
                     extension_degree(k,l) h * FACT N) = ring_0 k) /\
    ~(ideal_generated (ring_of_integers k)
       {ring_of_num k (extension_degree(k:A ring,l:B ring) h *
                       extension_degree(k,l) h * FACT N)} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0; FACT_NZ];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                     `ring_of_num k (extension_degree(k:A ring,l:B ring) h *
                       extension_degree(k,l) h * FACT N):A`]
        IDEAL_GENERATED_EQ_0) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ideal_generated (ring_of_integers k)
              {ring_of_num k (extension_degree(k:A ring,l:B ring) h *
                              extension_degree(k,l) h * FACT N)} SUBSET P /\
            2 * ideal_valuation (ring_of_integers k) P
                  (ideal_generated (ring_of_integers k)
                    {ring_of_num k (extension_degree(k:A ring,l:B ring) h)}) +
            1 <= ideal_valuation (ring_of_integers k) P
                  (ideal_generated (ring_of_integers k)
                    {ring_of_num k (extension_degree(k:A ring,l:B ring) h *
                                    extension_degree(k,l) h * FACT N)})`
  (LABEL_TAC "mS") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num k (FACT N) IN (P:A->bool)` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; RING_OF_NUM_MUL] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
        IN_RING_IDEAL_LMUL) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `ring_of_num k (FACT N):A`; `1`]
      DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `ring_of_num k (extension_degree(k:A ring,l:B ring) h):A`;
                   `ring_of_num k (FACT N):A`]
      IDEAL_VALUATION_PRINCIPAL_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `ring_of_num k (extension_degree(k:A ring,l:B ring) h):A`;
                   `ring_of_num k (extension_degree(k:A ring,l:B ring) h *
                                   FACT N):A`]
      IDEAL_VALUATION_PRINCIPAL_MUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS; GSYM RING_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[IDEAL_POW_1; DEDEKIND_RING_OF_INTEGERS; MULT_EQ_0;
                 FACT_NZ] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (* adjust x by an element a of k *)
  MP_TAC(ISPECL
   [`k:A ring`;
    `ideal_generated (ring_of_integers k)
      {ring_of_num k (extension_degree(k:A ring,l:B ring) h *
                      extension_degree(k,l) h * FACT N)}`;
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   IDELE_ADJUSTER_EXISTS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; idele_adjuster] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "adj") (LABEL_TAC "pos"))))) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (adele_map k (a:A)) /\
    ring_unit (adele_ring k) (ring_div (adele_ring k) x (adele_map k a))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   RING_MONOMORPHISM_ADELE_MAP; FIELD_UNIT];
      ASM_SIMP_TAC[RING_UNIT_DIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(ring_div (adele_ring k) x (adele_map k (a:A))) IN
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adele_ring(k:A ring)` THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
    ALL_TAC] THEN
  (* x / a is a norm, by the local norms *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_div (adele_ring k) x (adele_map k (a:A))`]
    IDELIC_NORM_LOCAL_NORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
      USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `SND(ring_div (adele_ring k) x (adele_map k (a:A))) (p:A->bool) IN
      ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
        RING_HOMOMORPHISM_ADELE_COMPONENTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`adele_ring(k:A ring)`;
        `fraction_ring(adic_completion_ring (ring_of_integers k)
                        (p:A->bool))`;
        `\x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x p`;
        `ring_div (adele_ring k) x (adele_map k (a:A))`]
       RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_CASES_TAC `(p:A->bool) IN S` THENL
     [(* p in S: x/a is near 1 at p, so an n-th power there *)
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
                     `extension_degree(k:A ring,l:B ring) h`;
                     `SND(ring_div (adele_ring k) x (adele_map k (a:A)))`]
        FINITE_ADELE_NEAR_ONE_POW) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "mS" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        USE_THEN "adj" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
        MATCH_MP_TAC(INT_ARITH `a:int <= b ==> b <= c ==> a <= c`) THEN
        ASM_REWRITE_TAC[INT_OF_NUM_LE];
        DISCH_THEN(X_CHOOSE_THEN `t:(num->A->bool)#(num->A->bool)->bool`
          STRIP_ASSUME_TAC)] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) =
        `SND(ring_div (adele_ring k) x (adele_map k (a:A))) (p:A->bool)`)) THEN
      MATCH_MP_TAC NUMBER_FIELD_COMPLETION_POW_DEGREE_NORM THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      (* p not in S: the local extension is trivial *)
      MATCH_MP_TAC NUMBER_FIELD_COMPLETION_SPLIT_NORM THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "split" (MATCH_MP_TAC o SPEC `p:A->bool`) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `y:((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
      STRIP_ASSUME_TAC)] THEN
  (* so x = a (x/a) is a principal idele times a norm *)
  REWRITE_TAC[IN_GROUP_SETMUL] THEN
  MAP_EVERY EXISTS_TAC
   [`adele_map k (a:A)`;
    `ring_div (adele_ring k) x (adele_map k (a:A))`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[principal_ideles] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_SIMP_TAC[IN_ELIM_THM; FIELD_UNIT];
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `y:((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    REWRITE_TAC[UNIT_GROUP; ring_div] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r u v = ring_1 r
      ==> (z:X) = ring_mul r u (ring_mul r z v)`)) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]]);;


(* ------------------------------------------------------------------------- *)
(* C3: the Kummer lemma.                                                     *)
(* ------------------------------------------------------------------------- *)

(* A positive radicand keeps a real place real.                              *)
let KUMMER_RADICAL_REAL_PLACES = prove
 (`!k:A ring m:B ring h p u b g.
        number_field k /\ number_field m /\ ring_homomorphism(k,m) h /\
        prime p /\ (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        u IN ring_carrier k /\
        b IN ring_carrier m /\ ring_pow m b p = h u /\
        subfield_generated m (IMAGE h (ring_carrier k) UNION {b}) = m /\
        g IN real_embeddings k /\ &0 < Re(g u)
        ==> ~(ring_homomorphism_extensions (k,m,complex_ring) (h,g) INTER
              real_embeddings m = {})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(m:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ASM_CASES_TAC `p = 2` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
      REAL_EMBEDDINGS_EMPTY_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[NOT_IN_EMPTY]]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `finite_extension(k,m) (h:A->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->complex) IN complex_embeddings k /\
    RESTRICTION (ring_carrier k) (cnj o g) = g /\
    (!x. x IN ring_carrier k ==> real(g x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_EMBEDDINGS_CNJ];
      CONJ_TAC THENL
       [ASM_MESON_TAC[REAL_EMBEDDINGS_CNJ];
        UNDISCH_TAC `(g:A->complex) IN real_embeddings k` THEN
        SIMP_TAC[real_embeddings; IN_ELIM_THM]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `g:A->complex`; `k:A ring`; `m:B ring`;
                 `complex_ring`] RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                 ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY]] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:B->complex`) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
  EXISTS_TAC `t:B->complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism(m,complex_ring) (t:B->complex) /\
    t IN EXTENSIONAL(ring_carrier m) /\
    (!x. x IN ring_carrier k ==> t((h:A->B) x) = g x)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(t:B->complex) IN
      ring_homomorphism_extensions (k,m,complex_ring) (h:A->B,g)` THEN
    SIMP_TAC[ring_homomorphism_extensions; IN_ELIM_THM];
    ALL_TAC] THEN
  (* t(b) is real *)
  SUBGOAL_THEN `real((t:B->complex) b)` ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_POW_2_POS_REAL THEN
    EXISTS_TAC `Re((g:A->complex) u)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:B->complex) b pow 2 = g(u:A)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_RING_POW] THEN
      MP_TAC(ISPECL [`m:B ring`; `complex_ring`; `t:B->complex`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
      ASM_MESON_TAC[REAL; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  (* the conjugate of t is an extension of g *)
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier m) (cnj o (t:B->complex)) IN
    ring_homomorphism_extensions (k,m,complex_ring) (h:A->B,g)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `g:A->complex`]
      COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `t:B->complex` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
    STRIP_TAC] THEN
  REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(m:B ring)` THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  MP_TAC(ISPECL
   [`RESTRICTION (ring_carrier m) (cnj o (t:B->complex))`; `t:B->complex`;
    `m:B ring`; `complex_ring`;
    `IMAGE (h:A->B) (ring_carrier k) UNION {b}`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_UNION; IN_SING; IN_IMAGE] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
  ASM_REWRITE_TAC[GSYM REAL_CNJ] THEN ASM_SIMP_TAC[]);;

(* C3, for a given p-th root b of h(u).                                      *)
let NUMBER_FIELD_KUMMER_LEMMA_RADICAL = prove
 (`!k:A ring m:B ring h p S T' u b.
        number_field k /\ number_field m /\ ring_homomorphism(k,m) h /\
        prime p /\ (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        b IN ring_carrier m /\ ring_pow m b p = h u /\
        subfield_generated m (IMAGE h (ring_carrier k) UNION {b}) = m /\
        FINITE S /\ FINITE T' /\ DISJOINT S T' /\
        (!P. P IN S UNION T'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S) /\
        (!c. c IN group_carrier(class_group(ring_of_integers k))
             ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_class (ring_of_integers k) j = c /\
                     !v. prime_ideal (ring_of_integers k) v /\
                         ~(v = {ring_0 k}) /\ j SUBSET v
                         ==> v IN S) /\
        (!x. x IN finite_unit_ideles_outside (ring_of_integers k) S
             ==> ?s. s IN group_carrier(s_unit_group k S) /\
                     !P. P IN T'
                         ==> ring_div
                              (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                              (x P) (SND(adele_map k s) P) IN
                             {ring_pow (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) y p | y |
                              ring_unit (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)) y}) /\
        u IN group_carrier(s_unit_group k (S UNION T')) /\
        (!P. P IN S
             ==> SND(adele_map k u) P IN
                 {ring_pow (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y p | y |
                  ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y}) /\
        (!g. g IN real_embeddings k ==> &0 < Re(g u))
        ==> b IN IMAGE h (ring_carrier k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "prST") (CONJUNCTS_THEN2 (LABEL_TAC "over")
   (CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2 (LABEL_TAC "surj")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Spow")
    (LABEL_TAC "pos")))))))))))))))))) THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(m:B ring) /\ ring_monomorphism(k,m) (h:A->B) /\
    finite_extension(k,m) h /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(P IN S UNION T')
         ==> dedekind_valuation (ring_of_integers k,k) I P u = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      UNDISCH_TAC
       `(u:A) IN group_carrier(s_unit_group k (S UNION T'))` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
      UNDISCH_TAC
       `(u:A) IN group_carrier(s_unit_group k (S UNION T'))` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
      UNDISCH_TAC
       `(u:A) IN group_carrier(s_unit_group k (S UNION T'))` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} HAS_SIZE p /\
    ~(b = ring_0 m) /\ field_extension(k,m) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
        ROOTS_OF_UNITY_RING_ORDER) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow m (ring_0 m) p = (h:A->B) u` THEN
      ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ] THEN
      DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_0 m = b:B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  (* m/k is a finite Galois extension of degree 1 or p, so cyclic *)
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`; `{b:B}`; `p:num`]
    KUMMER_EXTENSION_RADICALS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(extension_degree(k,m) (h:A->B) = 1 <=> b IN IMAGE h (ring_carrier k)) /\
    extension_degree(k,m) h divides p`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `extension_degree(k,m) (h:A->B) =
      if b IN IMAGE h (ring_carrier k) then 1 else p`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`]
        RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:B ring`; `IMAGE (h:A->B) (ring_carrier k)`; `b:B`;
                     `p:num`] KUMMER_PRIME_INTERMEDIATE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`; `p:num`]
            FIELD_EXTENSION_ROOTS_OF_UNITY) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "musize")) THEN
          SUBGOAL_THEN
           `{x | x IN IMAGE (h:A->B) (ring_carrier k) /\
                 ring_pow m x p = ring_1 m} =
            {x | x IN ring_carrier m /\ ring_pow m x p = ring_1 m}`
          SUBST1_TAC THENL [ALL_TAC; USE_THEN "musize" ACCEPT_TAC] THEN
          GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
          REWRITE_TAC[IN_ELIM_THM] THEN
          ASM_CASES_TAC `ring_pow m (x:B) p = ring_1 m` THEN
          ASM_REWRITE_TAC[] THEN EQ_TAC THENL
           [REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
            EXISTS_TAC `k:A ring` THEN
            ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
            DISCH_TAC THEN
            SUBGOAL_THEN
             `(x:B) IN {x | x IN ring_carrier m /\ ring_pow m x p = ring_1 m}`
            MP_TAC THENL
             [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
            MESON_TAC[]];
          MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `subfield_generated m (b INSERT IMAGE (h:A->B) (ring_carrier k)) = m`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `b INSERT IMAGE (h:A->B) (ring_carrier k) =
          IMAGE h (ring_carrier k) UNION {b}`
        SUBST1_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
      MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
      ASM_SIMP_TAC[IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL] THEN
      ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group(galois_group(k,m) (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`] CARD_GALOIS_GROUP_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[prime];
    ALL_TAC] THEN
  (* by C1a it suffices that every idele is a principal idele times a norm *)
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`]
    NUMBER_FIELD_IDELIC_NORMS_DEGREE_ONE) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN
  (* x = c z with c principal and z a unit idele outside S *)
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
    IDELES_PRINCIPAL_UNIT_IDELES_OUTSIDE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o
   GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_GROUP_SETMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   (X_CHOOSE_THEN `y:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
     (y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) /\
    SND y IN finite_unit_ideles_outside (ring_of_integers k) S`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      unit_ideles_outside k S` THEN
    REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the S-unit s adjusting y at T *)
  USE_THEN "surj" (MP_TAC o SPEC
   `SND(y:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "sT"))) THEN
  SUBGOAL_THEN
   `s IN ring_carrier k /\ ~(s = ring_0 k) /\
    adele_map k (s:A) IN principal_ideles k /\
    adele_map k s IN unit_ideles_outside k S /\
    ring_unit (adele_ring k) (adele_map k s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(s:A) IN group_carrier(s_unit_group k S)` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(s:A) IN group_carrier(s_unit_group k S)` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `adele_map k (s:A) IN principal_ideles k INTER unit_ideles_outside k S`
    MP_TAC THENL
     [ASM_SIMP_TAC[PRINCIPAL_IDELES_INTER_UNIT_IDELES_OUTSIDE] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_INTER; unit_ideles_outside; IN_ELIM_THM] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = ring_div (adele_ring k)
         (y:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
         (adele_map k (s:A))` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
     (w:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) /\
    SND w IN finite_unit_ideles_outside (ring_of_integers k) S`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
                  unit_ideles_outside k S`
    MP_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
        UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
                     `unit_ideles_outside (k:A ring) S`]
        IN_SUBGROUP_MUL) THEN
      MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
                     `unit_ideles_outside (k:A ring) S`]
        IN_SUBGROUP_INV) THEN
      ASM_REWRITE_TAC[UNIT_GROUP] THEN ASM_SMT_TAC[];
      REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* w is a norm, by the local norms *)
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`;
                 `w:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    IDELIC_NORM_LOCAL_NORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `p:num`; `u:A`;
                     `b:B`; `g:A->complex`] KUMMER_RADICAL_REAL_PLACES) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
          USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[]]] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(k:A ring)})` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
    (* the component of w at P *)
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_HOMOMORPHISM_ADELE_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `SND(w:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P =
      ring_div (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (SND(y:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P)
       (SND(adele_map k (s:A)) P) /\
      SND w P IN
      ring_carrier(fraction_ring(adic_completion_ring
                                  (ring_of_integers k) P))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [EXPAND_TAC "w" THEN REWRITE_TAC[ring_div] THEN
        FIRST_ASSUM(fun th ->
          MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
          MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_INV th))) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV];
        DISCH_TAC THEN
        MP_TAC(ISPECL
         [`adele_ring(k:A ring)`;
          `fraction_ring(adic_completion_ring (ring_of_integers k)
                          (P:A->bool))`;
          `\x:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x P`;
          `w:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
         RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(P:A->bool) IN S` THENL
     [(* P in S: m splits completely at P *)
      MATCH_MP_TAC NUMBER_FIELD_COMPLETION_SPLIT_NORM THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `p:num`; `{b:B}`;
                     `P:A->bool`; `Q:B->bool`]
        NUMBER_FIELD_KUMMER_DECOMPOSITION_TRIVIAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_SING] THEN MAP_EVERY X_GEN_TAC [`a:B`; `c:A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `c:A = u` SUBST1_TAC THENL
       [UNDISCH_TAC `ring_monomorphism(k,m) (h:A->B)` THEN
        REWRITE_TAC[ring_monomorphism] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SMT_TAC[];
        USE_THEN "Spow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(P:A->bool) IN T'` THENL
     [(* P in T: w_P is a p-th power, hence a local norm *)
      USE_THEN "sT" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_ELIM_THM]] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:(num->A->bool)#(num->A->bool)->bool`
        STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `extension_degree(k:A ring,m:B ring) h divides p` THEN
      REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
      MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`;
                     `ring_pow (fraction_ring(adic_completion_ring
                                 (ring_of_integers (k:A ring)) (P:A->bool)))
                       (t:(num->A->bool)#(num->A->bool)->bool) j`]
        NUMBER_FIELD_COMPLETION_POW_DEGREE_NORM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POW; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `v:(num->B->bool)#(num->B->bool)->bool` THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POW_POW; RING_UNIT_IN_CARRIER] THEN
      AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    (* P outside S and T: m is unramified at P and w_P is a unit *)
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`;
                   `SND(w:((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                       P`]
      NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NUMBER_FIELD_KUMMER_INERTIA_GROUP THEN
        MAP_EVERY EXISTS_TAC [`{b:B}`; `p:num`; `P:A->bool`] THEN
        ASM_REWRITE_TAC[SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
          DISCH_TAC THEN UNDISCH_TAC `~((P:A->bool) IN S)` THEN
          REWRITE_TAC[] THEN USE_THEN "over" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `S:(A->bool)->bool`;
                       `SND(w:((A->complex)->complex)#
                              ((A->bool)->(num->A->bool)#
                               (num->A->bool)->bool))`]
          FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS]];
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `v:(num->B->bool)#(num->B->bool)->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      MP_TAC(ISPECL
       [`fraction_ring(adic_completion_ring (ring_of_integers (m:B ring))
                        (Q:B->bool))`;
        `IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (m:B ring)) Q)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers m) Q) a})
               (ring_carrier(adic_completion_ring (ring_of_integers m)
                              (Q:B->bool)))`]
        RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
      SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `v:((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
      STRIP_ASSUME_TAC)] THEN
  (* x = (c s) w *)
  REWRITE_TAC[IN_GROUP_SETMUL] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (adele_ring k) c (adele_map k (s:A))`;
    `w:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
                   `principal_ideles(k:A ring)`] IN_SUBGROUP_MUL) THEN
    ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP; UNIT_GROUP];
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `v:((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ASM_REWRITE_TAC[UNIT_GROUP] THEN
    SUBST1_TAC(SYM(ASSUME
     `ring_div (adele_ring k)
       (y:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
       (adele_map k (s:A)) = w`)) THEN
    REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r a v = ring_1 r
      ==> ring_mul r c y =
          ring_mul r (ring_mul r c a) (ring_mul r y v):X`)) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV] THEN
    MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `c:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

(* C3 in conclusion form: u is a p-th power in k.                            *)
let NUMBER_FIELD_KUMMER_LEMMA = prove
 (`!k:A ring p S T' u.
        number_field k /\ prime p /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        FINITE S /\ FINITE T' /\ DISJOINT S T' /\
        (!P. P IN S UNION T'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S) /\
        (!c. c IN group_carrier(class_group(ring_of_integers k))
             ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_class (ring_of_integers k) j = c /\
                     !v. prime_ideal (ring_of_integers k) v /\
                         ~(v = {ring_0 k}) /\ j SUBSET v
                         ==> v IN S) /\
        (!x. x IN finite_unit_ideles_outside (ring_of_integers k) S
             ==> ?s. s IN group_carrier(s_unit_group k S) /\
                     !P. P IN T'
                         ==> ring_div
                              (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                              (x P) (SND(adele_map k s) P) IN
                             {ring_pow (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) y p | y |
                              ring_unit (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)) y}) /\
        u IN group_carrier(s_unit_group k (S UNION T')) /\
        (!P. P IN S
             ==> SND(adele_map k u) P IN
                 {ring_pow (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y p | y |
                  ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y}) /\
        (!g. g IN real_embeddings k ==> &0 < Re(g u))
        ==> ?c. c IN ring_carrier k /\ ring_pow k c p = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ u IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `(u:A) IN group_carrier(s_unit_group k (S UNION T'))` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN `f:A->A#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field_extension(k,l) (f:A->A#num) /\ ring_homomorphism(k,l) f /\
    field l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION];
      SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; field_extension]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(f:A->A#num) u`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `b:A#num` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
   `m = subfield_generated l
         (IMAGE (f:A->A#num) (ring_carrier k) UNION {b})` THEN
  SUBGOAL_THEN
   `IMAGE (f:A->A#num) (ring_carrier k) SUBSET ring_carrier m /\
    b IN ring_carrier m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MP_TAC(ISPECL [`l:(A#num)ring`;
                   `IMAGE (f:A->A#num) (ring_carrier k) UNION {b}`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    SUBGOAL_THEN
     `IMAGE (f:A->A#num) (ring_carrier k) SUBSET ring_carrier l`
    MP_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,m) (f:A->A#num)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (f:A->A#num) (ring_carrier k) SUBSET ring_carrier m` THEN
    EXPAND_TAC "m" THEN
    UNDISCH_TAC `ring_homomorphism(k,l) (f:A->A#num)` THEN
    SIMP_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(m:(A#num)ring) /\ ring_pow m b p = (f:A->A#num) u /\
    subfield_generated m (IMAGE f (ring_carrier k) UNION {b}) = m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k,m) (f:A->A#num)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier k /\ ring_pow k x p = ring_1 (k:A ring)} HAS_SIZE p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `m:(A#num)ring`; `{b:A#num}`;
                 `p:num`] KUMMER_EXTENSION_RADICALS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `number_field(m:(A#num)ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `m:(A#num)ring`]
      PRIME_SUBFIELD_TOWER_LAW) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
    ASM_SIMP_TAC[number_field; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:(A#num)ring`; `f:A->A#num`; `p:num`;
                 `S:(A->bool)->bool`; `T':(A->bool)->bool`; `u:A`; `b:A#num`]
    NUMBER_FIELD_KUMMER_LEMMA_RADICAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `field_extension(k,m) (f:A->A#num)` THEN
  REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
    (ASSUME `ring_homomorphism(k,m) (f:A->A#num)`)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `(f:A->A#num) c`)) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* C2: primes with a cyclic decomposition group.                             *)
(* ------------------------------------------------------------------------- *)

(* In a finite cyclic group of prime exponent p, any element other than the  *)
(* identity generates.                                                       *)
let CYCLIC_GROUP_EXPONENT_PRIME_GENERATOR = prove
 (`!G (s:A) p.
        FINITE(group_carrier G) /\ cyclic_group G /\ prime p /\
        (!x. x IN group_carrier G ==> group_pow G x p = group_id G) /\
        s IN group_carrier G /\ ~(s = group_id G)
        ==> !x. x IN group_carrier G ==> ?n. x = group_pow G s n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_element_order G (s:A) = p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier G:A->bool) = p` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `CARD(group_carrier G:A->bool) divides p /\
      ~(CARD(group_carrier G:A->bool) = 1)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPEC `G:A group` CYCLIC_GROUP_ELEMENT_ORDER) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `g:A`
          (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
        ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID];
        DISCH_TAC THEN
        MP_TAC(ISPEC `group_carrier G:A->bool` CARD_LE_1) THEN
        ASM_REWRITE_TAC[LE_REFL] THEN
        DISCH_THEN(X_CHOOSE_TAC `a:A`) THEN
        UNDISCH_TAC `~(s:A = group_id G)` THEN REWRITE_TAC[] THEN
        MP_TAC(ISPEC `G:A group` GROUP_ID) THEN
        UNDISCH_TAC `(s:A) IN group_carrier G` THEN
        UNDISCH_TAC `group_carrier G SUBSET {a:A}` THEN
        REWRITE_TAC[SUBSET; IN_SING] THEN MESON_TAC[]];
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {s:A}) = group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    MP_TAC(ISPECL [`G:A group`; `s:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier G:A->bool` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `s:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

(* C2: a prime outside F at which a is a p-th power and x is not, for x not  *)
(* of the form a^j c^p.                                                      *)
let NUMBER_FIELD_KUMMER_SPLIT_NONSPLIT_PRIME = prove
 (`!k:A ring p a x Sx.
        number_field k /\ prime p /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        ~(?j c. c IN ring_carrier k /\
                x = ring_mul k (ring_pow k a j) (ring_pow k c p)) /\
        FINITE Sx /\
        (!P. P IN Sx
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN Sx) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN Sx)
             ==> dedekind_valuation (ring_of_integers k,k) I P a = &0 /\
                 dedekind_valuation (ring_of_integers k,k) I P x = &0)
        ==> ?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~(P IN Sx) /\
                SND(adele_map k a) P IN
                {ring_pow (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y p | y |
                 ring_unit (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y} /\
                ~(SND(adele_map k x) P IN
                  {ring_pow (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y p | y |
                   ring_unit (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) y})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "notpow") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "Fpr") (CONJUNCTS_THEN2 (LABEL_TAC "over")
    (LABEL_TAC "val")))))))))))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier k /\ ring_pow k y p = ring_1 (k:A ring)} HAS_SIZE p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  (* an algebraic closure l with p-th roots al of f(a) and rx of f(x) *)
  MP_TAC(ISPEC `k:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN `f:A->A#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field_extension(k,l) (f:A->A#num) /\ ring_homomorphism(k,l) f /\
    ring_monomorphism(k,l) f /\ field l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r /\ s) ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION];
      SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->A#num) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,l) (f:A->A#num)` THEN
    SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A#num) a IN ring_carrier l /\ f x IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(f:A->A#num) a`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `(f:A->A#num) x`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rx:A#num` STRIP_ASSUME_TAC) THEN
  (* the image of k and the p-th roots of unity *)
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `l:(A#num)ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `l:(A#num)ring`; `p:num`]
    FIELD_EXTENSION_ROOTS_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "muimage") (LABEL_TAC "musize")) THEN
  SUBGOAL_THEN
   `!s. IMAGE (f:A->A#num) (ring_carrier k) SUBSET s /\
        s SUBSET ring_carrier l
        ==> {y | y IN s /\ ring_pow l y p = ring_1 l} HAS_SIZE p`
  (LABEL_TAC "mus") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{y | y IN s /\ ring_pow l y p = ring_1 l} =
      {y | y IN ring_carrier l /\ ring_pow l y p = ring_1 (l:(A#num)ring)}`
    SUBST1_TAC THENL [ALL_TAC; USE_THEN "musize" ACCEPT_TAC] THEN
    USE_THEN "muimage" MP_TAC THEN
    UNDISCH_TAC `IMAGE (f:A->A#num) (ring_carrier k) SUBSET s` THEN
    UNDISCH_TAC `(s:A#num->bool) SUBSET ring_carrier l` THEN
    SET_TAC[];
    ALL_TAC] THEN
  (* the fields m = k(al) and e = k(al,rx) inside l *)
  SUBGOAL_THEN
   `IMAGE (f:A->A#num) (ring_carrier k) SUBSET
    ring_carrier(subfield_generated l (al INSERT IMAGE f (ring_carrier k))) /\
    al IN
    ring_carrier(subfield_generated l (al INSERT IMAGE f (ring_carrier k))) /\
    ring_carrier(subfield_generated l (al INSERT IMAGE f (ring_carrier k)))
    SUBSET ring_carrier(subfield_generated l
                         (rx INSERT al INSERT IMAGE f (ring_carrier k))) /\
    rx IN ring_carrier(subfield_generated l
                        (rx INSERT al INSERT IMAGE f (ring_carrier k)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  (* e is cyclic of degree p over m *)
  MP_TAC(ISPECL
   [`l:(A#num)ring`;
    `ring_carrier(subfield_generated (l:(A#num)ring)
                   (al INSERT IMAGE (f:A->A#num) (ring_carrier k)))`;
    `rx:A#num`; `p:num`] KUMMER_PRIME_INTERMEDIATE) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
              SUBFIELD_GENERATED_INSERT] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [USE_THEN "mus" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) &&
        lhand(concl th) = `IMAGE (f:A->A#num) (ring_carrier k)`)) THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(rx IN ring_carrier(subfield_generated (l:(A#num)ring)
                          (al INSERT IMAGE (f:A->A#num) (ring_carrier k))))`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`l:(A#num)ring`; `IMAGE (f:A->A#num) (ring_carrier k)`;
                   `al:A#num`; `p:num`; `rx:A#num`]
      KUMMER_PRIME_INTERMEDIATE_POWER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "mus" MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL];
        ASM_SIMP_TAC[FUN_IN_IMAGE];
        ASM_SIMP_TAC[FUN_IN_IMAGE]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A#num` (X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    USE_THEN "notpow" MP_TAC THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_monomorphism(k,l) (f:A->A#num)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                       MATCH_MP RING_HOMOMORPHISM_POW th;
                                       RING_POW]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(f:A->A#num) x`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `rx:A#num`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(f:A->A#num) a`)) THEN
    SUBGOAL_THEN `(f:A->A#num) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_MUL_SYM; RING_POW];
    ALL_TAC] THEN
  STRIP_TAC THEN
  (* the ring maps k -> m -> e, Kummer theory of e/k and number fields *)
  SUBGOAL_THEN
   `IMAGE (f:A->A#num) (ring_carrier k) SUBSET
    ring_carrier(subfield_generated l
                  (rx INSERT al INSERT IMAGE f (ring_carrier k))) /\
    al IN ring_carrier(subfield_generated l
                        (rx INSERT al INSERT IMAGE f (ring_carrier k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier(subfield_generated (l:(A#num)ring)
                      (al INSERT IMAGE (f:A->A#num) (ring_carrier k)))` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) &&
        lhand(concl th) =
        `ring_carrier(subfield_generated (l:(A#num)ring)
                       (al INSERT IMAGE (f:A->A#num) (ring_carrier k)))`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (k,subfield_generated l (al INSERT IMAGE f (ring_carrier k)))
     (f:A->A#num) /\
    ring_homomorphism
     (k,subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (f:A->A#num) /\
    ring_homomorphism
     (subfield_generated l (al INSERT IMAGE f (ring_carrier k)),
      subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (I:A#num->A#num)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `IMAGE (f:A->A#num) (ring_carrier k) SUBSET
        ring_carrier(subfield_generated l (al INSERT IMAGE f (ring_carrier k)))`
      THEN UNDISCH_TAC `ring_homomorphism(k,l) (f:A->A#num)` THEN
      SIMP_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED];
      UNDISCH_TAC
       `IMAGE (f:A->A#num) (ring_carrier k) SUBSET
        ring_carrier(subfield_generated l
                      (rx INSERT al INSERT IMAGE f (ring_carrier k)))` THEN
      UNDISCH_TAC `ring_homomorphism(k,l) (f:A->A#num)` THEN
      SIMP_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED];
      UNDISCH_TAC
       `ring_carrier(subfield_generated (l:(A#num)ring)
                      (al INSERT IMAGE (f:A->A#num) (ring_carrier k))) SUBSET
        ring_carrier(subfield_generated l
                      (rx INSERT al INSERT IMAGE f (ring_carrier k)))` THEN
      SIMP_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I;
               I_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated (l:(A#num)ring)
           (al INSERT IMAGE (f:A->A#num) (ring_carrier k))) /\
    field(subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (k,subfield_generated l (al INSERT IMAGE f (ring_carrier k)))
     (f:A->A#num) /\
    field_extension
     (k,subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (f:A->A#num)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN CONJ_TAC THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A->A#num`; `k:A ring`;
    `subfield_generated (l:(A#num)ring)
      (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
    `{al:A#num,rx}`; `p:num`] KUMMER_EXTENSION_RADICALS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
                    FORALL_IN_INSERT; NOT_IN_EMPTY; RING_POW_SUBFIELD_GENERATED;
                    FUN_IN_IMAGE] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    SUBGOAL_THEN
     `IMAGE (f:A->A#num) (ring_carrier k) UNION {al,rx} =
      rx INSERT al INSERT IMAGE f (ring_carrier k)`
    SUBST1_TAC THENL [SET_TAC[]; REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "expp"))))] THEN
  MP_TAC(ISPECL
   [`f:A->A#num`; `k:A ring`;
    `subfield_generated (l:(A#num)ring)
      (al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
    `{al:A#num}`; `p:num`] KUMMER_EXTENSION_RADICALS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
                    FORALL_IN_INSERT; NOT_IN_EMPTY; RING_POW_SUBFIELD_GENERATED;
                    FUN_IN_IMAGE] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    SUBGOAL_THEN
     `IMAGE (f:A->A#num) (ring_carrier k) UNION {al} =
      al INSERT IMAGE f (ring_carrier k)`
    SUBST1_TAC THENL [SET_TAC[]; REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated (l:(A#num)ring)
                  (al INSERT IMAGE (f:A->A#num) (ring_carrier k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:A->A#num`; `k:A ring`;
      `subfield_generated (l:(A#num)ring)
        (al INSERT IMAGE (f:A->A#num) (ring_carrier k))`]
      PRIME_SUBFIELD_TOWER_LAW) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
    ASM_SIMP_TAC[number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated (l:(A#num)ring)
                  (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:A->A#num`; `k:A ring`;
      `subfield_generated (l:(A#num)ring)
        (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k))`]
      PRIME_SUBFIELD_TOWER_LAW) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
    ASM_SIMP_TAC[number_field];
    ALL_TAC] THEN
  (* Gal(e/m) has prime order p; C1b gives a prime of m not over Sx *)
  SUBGOAL_THEN
   `cyclic_group(galois_group
     (subfield_generated (l:(A#num)ring)
       (al INSERT IMAGE (f:A->A#num) (ring_carrier k)),
      subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (I:A#num->A#num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    SUBGOAL_THEN
     `CARD(group_carrier(galois_group
       (subfield_generated (l:(A#num)ring)
         (al INSERT IMAGE (f:A->A#num) (ring_carrier k)),
        subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
       (I:A#num->A#num))) = p`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`I:A#num->A#num`;
      `subfield_generated (l:(A#num)ring)
        (al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
      `subfield_generated (l:(A#num)ring)
        (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k))`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (l:(A#num)ring)
      (al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
    `subfield_generated (l:(A#num)ring)
      (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
    `I:A#num->A#num`;
    `{Q | prime_ideal (ring_of_integers
                        (subfield_generated (l:(A#num)ring)
                          (al INSERT IMAGE (f:A->A#num) (ring_carrier k)))) Q /\
          ?P. P IN Sx /\ IMAGE f P SUBSET Q}`]
    NUMBER_FIELD_NONSPLIT_PRIME_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `prime p` THEN MESON_TAC[PRIME_1];
      MP_TAC(ISPECL
       [`k:A ring`;
        `subfield_generated (l:(A#num)ring)
          (al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
        `f:A->A#num`; `Sx:(A->bool)->bool`] NUMBER_FIELD_PRIMES_ABOVE_SET) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `PM:A#num->bool` (X_CHOOSE_THEN `Q:A#num->bool`
    STRIP_ASSUME_TAC)) THEN
  (* P below PM *)
  MP_TAC(ISPECL
   [`k:A ring`;
    `subfield_generated (l:(A#num)ring)
      (al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
    `f:A->A#num`; `PM:A#num->bool`] NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `P = {c | c IN ring_carrier(ring_of_integers k) /\
            (f:A->A#num) c IN PM}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `~((P:A->bool) IN Sx)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((PM:A#num->bool) IN
        {Q | prime_ideal (ring_of_integers
              (subfield_generated (l:(A#num)ring)
                (al INSERT IMAGE (f:A->A#num) (ring_carrier k)))) Q /\
             ?P. P IN Sx /\ IMAGE f P SUBSET Q})` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->A#num) P SUBSET Q` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `PM:A#num->bool` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `IMAGE (I:A#num->A#num) PM SUBSET Q` THEN
    REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
  (* the radicals are nonzero and the generators give e *)
  SUBGOAL_THEN `~(al = ring_0(l:(A#num)ring)) /\ ~(rx = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_pow l (ring_0 l) p = (f:A->A#num) a` THEN
      ASM_SIMP_TAC[RING_POW_ZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
      UNDISCH_TAC `ring_pow l (ring_0 l) p = (f:A->A#num) x` THEN
      ASM_SIMP_TAC[RING_POW_ZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated
     (subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (IMAGE (f:A->A#num) (ring_carrier k) UNION {al,rx}) =
    subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (f:A->A#num) (ring_carrier k) UNION {al,rx} =
      rx INSERT al INSERT IMAGE f (ring_carrier k)`
    SUBST1_TAC THENL [SET_TAC[]; REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k p IN (P:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((P:A->bool) IN Sx)` THEN
    REWRITE_TAC[] THEN USE_THEN "over" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* sigma <> 1 in D_{e/m}(Q) fixes m, so lies in D_{e/k}(Q) *)
  SUBGOAL_THEN
   `?sg. sg IN group_carrier(decomposition_group
            (subfield_generated (l:(A#num)ring)
              (al INSERT IMAGE (f:A->A#num) (ring_carrier k)),
             subfield_generated l
              (rx INSERT al INSERT IMAGE f (ring_carrier k)))
            (I:A#num->A#num) Q) /\ ~(sg = I)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `decomposition_group
       (subfield_generated (l:(A#num)ring)
         (al INSERT IMAGE (f:A->A#num) (ring_carrier k)),
        subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
       (I:A#num->A#num) Q` GROUP_ID) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP)] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_eq(dest_neg(concl th)) &&
      rand(dest_neg(concl th)) = `{I:A#num->A#num}`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sg permutes ring_carrier(subfield_generated (l:(A#num)ring)
                  (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k))) /\
    ring_automorphism
     (subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k))) sg /\
    IMAGE sg Q = Q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(decomposition_group
              (subfield_generated (l:(A#num)ring)
                (al INSERT IMAGE (f:A->A#num) (ring_carrier k)),
               subfield_generated l
                (rx INSERT al INSERT IMAGE f (ring_carrier k)))
              (I:A#num->A#num) Q)` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(subfield_generated (l:(A#num)ring)
                           (al INSERT IMAGE (f:A->A#num) (ring_carrier k)))
        ==> sg y = y`
  (LABEL_TAC "fixm") THENL
   [UNDISCH_TAC
     `sg IN group_carrier(decomposition_group
              (subfield_generated (l:(A#num)ring)
                (al INSERT IMAGE (f:A->A#num) (ring_carrier k)),
               subfield_generated l
                (rx INSERT al INSERT IMAGE f (ring_carrier k)))
              (I:A#num->A#num) Q)` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:A#num->A#num) al = al` ASSUME_TAC THENL
   [USE_THEN "fixm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sg IN group_carrier(galois_group
     (k,subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (f:A->A#num)) /\
    (I:A#num->A#num) IN group_carrier(galois_group
     (k,subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (f:A->A#num))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN USE_THEN "fixm" MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) &&
        lhand(concl th) = `IMAGE (f:A->A#num) (ring_carrier k)` &&
        rand(concl th) =
        `ring_carrier(subfield_generated (l:(A#num)ring)
                       (al INSERT IMAGE (f:A->A#num) (ring_carrier k)))`)) THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      MP_TAC(ISPEC
       `galois_group
         (k,subfield_generated (l:(A#num)ring)
             (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k)))
         (f:A->A#num)` GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sg IN group_carrier(decomposition_group
     (k,subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (f:A->A#num) Q)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  (* D_{e/k}(Q) is cyclic (P is unramified in e) of exponent p *)
  SUBGOAL_THEN
   `cyclic_group(decomposition_group
     (k,subfield_generated l (rx INSERT al INSERT IMAGE f (ring_carrier k)))
     (f:A->A#num) Q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_UNRAMIFIED_DECOMPOSITION_CYCLIC THEN
    EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NUMBER_FIELD_KUMMER_INERTIA_GROUP THEN
    MAP_EVERY EXISTS_TAC [`{al:A#num,rx}`; `p:num`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; FORALL_IN_INSERT;
                    NOT_IN_EMPTY; RING_POW_SUBFIELD_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; CONJUNCT1(CONJUNCT2
        SUBFIELD_GENERATED)] THEN
      ASM_SMT_TAC[];
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "val" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_SIMP_TAC[];
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "val" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`decomposition_group
      (k,subfield_generated (l:(A#num)ring)
          (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k)))
      (f:A->A#num) Q`;
    `sg:A#num->A#num`; `p:num`] CYCLIC_GROUP_EXPONENT_PRIME_GENERATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP)] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `group_carrier(galois_group
         (k,subfield_generated (l:(A#num)ring)
             (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k)))
         (f:A->A#num))` THEN
      ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
      REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
      X_GEN_TAC `t:A#num->A#num` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED] THEN
      USE_THEN "expp" (MP_TAC o SPEC `t:A#num->A#num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]];
    DISCH_THEN(LABEL_TAC "gen")] THEN
  SUBGOAL_THEN
   `!n. group_pow
         (decomposition_group
           (k,subfield_generated (l:(A#num)ring)
               (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k)))
           (f:A->A#num) Q) sg n al = al`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; DECOMPOSITION_GROUP; I_THM; o_THM];
    ALL_TAC] THEN
  (* a is a p-th power at P, x is not *)
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `subfield_generated (l:(A#num)ring)
        (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
      `f:A->A#num`; `p:num`; `P:A->bool`; `Q:A#num->bool`; `al:A#num`;
      `a:A`] NUMBER_FIELD_KUMMER_DECOMPOSITION_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED;
                      CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `t:A#num->A#num` THEN DISCH_TAC THEN
    USE_THEN "gen" (MP_TAC o SPEC `t:A#num->A#num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`;
      `subfield_generated (l:(A#num)ring)
        (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
      `f:A->A#num`; `p:num`; `P:A->bool`; `Q:A#num->bool`; `rx:A#num`;
      `x:A`] NUMBER_FIELD_KUMMER_DECOMPOSITION_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED;
                      CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `sg:A#num->A#num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(sg:A#num->A#num = I)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
    MAP_EVERY EXISTS_TAC
     [`f:A->A#num`; `k:A ring`;
      `subfield_generated (l:(A#num)ring)
        (rx INSERT al INSERT IMAGE (f:A->A#num) (ring_carrier k))`;
      `{al:A#num,rx}`] THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; I_THM]]);;


(* ------------------------------------------------------------------------- *)
(* D3: the Kummer box lies in the norm group.                                *)
(* ------------------------------------------------------------------------- *)

(* For l = k(b) with b^p in h(k), [l:k] divides p, and [l:k] = 1 iff b is in *)
(* h(k).                                                                     *)
let KUMMER_RADICAL_EXTENSION_DEGREE = prove
 (`!(h:A->B) k m p a b.
        field k /\ field m /\ ring_monomorphism(k,m) h /\ prime p /\
        {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} HAS_SIZE p /\
        a IN ring_carrier k /\ b IN ring_carrier m /\ ring_pow m b p = h a /\
        subfield_generated m (IMAGE h (ring_carrier k) UNION {b}) = m
        ==> (extension_degree(k,m) h = 1 <=> b IN IMAGE h (ring_carrier k)) /\
            extension_degree(k,m) h divides p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k,m) (h:A->B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree(k,m) (h:A->B) =
    if b IN IMAGE h (ring_carrier k) then 1 else p`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:B ring`; `IMAGE (h:A->B) (ring_carrier k)`; `b:B`;
                   `p:num`] KUMMER_PRIME_INTERMEDIATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`; `p:num`]
          FIELD_EXTENSION_ROOTS_OF_UNITY) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "musize")) THEN
        SUBGOAL_THEN
         `{x | x IN IMAGE (h:A->B) (ring_carrier k) /\
               ring_pow m x p = ring_1 m} =
          {x | x IN ring_carrier m /\ ring_pow m x p = ring_1 m}`
        SUBST1_TAC THENL [ALL_TAC; USE_THEN "musize" ACCEPT_TAC] THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_CASES_TAC `ring_pow m (x:B) p = ring_1 m` THEN
        ASM_REWRITE_TAC[] THEN EQ_TAC THENL
         [REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `k:A ring` THEN
          ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          DISCH_TAC THEN
          SUBGOAL_THEN
           `(x:B) IN {x | x IN ring_carrier m /\ ring_pow m x p = ring_1 m}`
          MP_TAC THENL
           [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
          MESON_TAC[]];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `subfield_generated m (b INSERT IMAGE (h:A->B) (ring_carrier k)) = m`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `b INSERT IMAGE (h:A->B) (ring_carrier k) =
        IMAGE h (ring_carrier k) UNION {b}`
      SUBST1_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
    ASM_SIMP_TAC[IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL] THEN
    ASM_MESON_TAC[PRIME_1]]);;

(* D3.                                                                       *)
let NUMBER_FIELD_KUMMER_BOX_NORMS = prove
 (`!k:A ring l:B ring h p S T' a b x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime p /\ (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier l /\ ring_pow l b p = h a /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION {b}) = l /\
        FINITE S /\ FINITE T' /\
        (!P. P IN S UNION T'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S)
             ==> dedekind_valuation (ring_of_integers k,k) I P a = &0) /\
        (!P. P IN T'
             ==> SND(adele_map k a) P IN
                 {ring_pow (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y p | y |
                  ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y}) /\
        x IN unit_ideles_outside k (S UNION T') /\
        (!P. P IN S
             ==> SND x P IN
                 {ring_pow (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y p | y |
                  ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y}) /\
        FST x IN {ring_pow (infinite_adele_ring k) y p | y |
                  ring_unit (infinite_adele_ring k) y}
        ==> ?y. ring_unit (adele_ring l) y /\ idelic_norm (k,l) h y = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "prST") (CONJUNCTS_THEN2 (LABEL_TAC "over")
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "Tpow")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Spow")
    ASSUME_TAC)))))))))))))))))) THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B) /\
    field_extension(k,l) h /\
    {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} HAS_SIZE p /\
    ~(b = ring_0 l) /\ ~(ring_0 l = b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r /\ s) ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[field_extension; NUMBER_FIELD_IMP_FIELD] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
        ROOTS_OF_UNITY_RING_ORDER) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ;
                   NUMBER_FIELD_IMP_FIELD];
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ring_pow l (ring_0 l) p = (h:A->B) a` THEN
        ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ] THEN
        DISCH_THEN(MP_TAC o SYM) THEN
        ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
        MESON_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `{b:B}`; `p:num`]
    KUMMER_EXTENSION_RADICALS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k)
     (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) /\
    SND x IN finite_unit_ideles_outside (ring_of_integers k) (S UNION T')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      unit_ideles_outside k (S UNION T')` THEN
    REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC IDELIC_NORM_LOCAL_NORMS THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    (* the real places *)
    X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
    ASM_CASES_TAC `p = 2` THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
        REAL_EMBEDDINGS_EMPTY_ROOT_OF_UNITY) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
        DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[NOT_IN_EMPTY]]] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `FST(x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      {ring_pow (infinite_adele_ring k) y 2 | y |
       ring_unit (infinite_adele_ring k) y}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [RING_UNIT_INFINITE_ADELE_RING]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN `real((w:(A->complex)->complex) g)` MP_TAC THENL
     [MATCH_MP_TAC INFINITE_ADELE_RING_REAL THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` ASSUME_TAC) THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING_POW; RESTRICTION] THEN
    REWRITE_TAC[GSYM CX_POW; RE_CX] THEN
    REWRITE_TAC[REAL_POW_2; REAL_LT_SQUARE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    ASM_REWRITE_TAC[CX_INJ]] THEN
  (* the finite places *)
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `SND(x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P IN
    ring_carrier(fraction_ring(adic_completion_ring
                                (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_HOMOMORPHISM_ADELE_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`;
      `fraction_ring(adic_completion_ring (ring_of_integers k)
                      (P:A->bool))`;
      `\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x P`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_CASES_TAC `(P:A->bool) IN S` THENL
   [(* P in S: x_P is a p-th power, hence a local norm *)
    USE_THEN "Spow" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_ELIM_THM]] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:num`; `a:A`; `b:B`]
      KUMMER_RADICAL_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:num` o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`;
                   `ring_pow (fraction_ring(adic_completion_ring
                               (ring_of_integers (k:A ring)) (P:A->bool)))
                     (t:(num->A->bool)#(num->A->bool)->bool) j`]
      NUMBER_FIELD_COMPLETION_POW_DEGREE_NORM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `v:(num->B->bool)#(num->B->bool)->bool` THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_POW; RING_UNIT_IN_CARRIER] THEN
    AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  ASM_CASES_TAC `(P:A->bool) IN T'` THENL
   [(* P in T': l splits completely at P *)
    MATCH_MP_TAC NUMBER_FIELD_COMPLETION_SPLIT_NORM THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `{b:B}`;
                   `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_KUMMER_DECOMPOSITION_TRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_SING] THEN MAP_EVERY X_GEN_TAC [`d:B`; `c:A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `c:A = a` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SMT_TAC[];
      USE_THEN "Tpow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* P outside S and T': l is unramified at P and x_P is a unit *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                 `Q:B->bool`;
                 `SND(x:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                     P`]
    NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NUMBER_FIELD_KUMMER_INERTIA_GROUP THEN
      MAP_EVERY EXISTS_TAC [`{b:B}`; `p:num`; `P:A->bool`] THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~((P:A->bool) IN S)` THEN
        REWRITE_TAC[] THEN USE_THEN "over" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `S UNION T':(A->bool)->bool`;
                     `SND(x:((A->complex)->complex)#
                            ((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool))`]
        FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; FINITE_UNION]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_UNION]];
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `v:(num->B->bool)#(num->B->bool)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                      (Q:B->bool))`;
      `IMAGE (ring_fractionate
               (adic_completion_ring (ring_of_integers (l:B ring)) Q)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) Q) a})
             (ring_carrier(adic_completion_ring (ring_of_integers l)
                            (Q:B->bool)))`]
      RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
    SET_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* D4: the index of the Kummer box.                                          *)
(* ------------------------------------------------------------------------- *)

(* For n <= h <= G abelian with G/n finite, [G:n] = [G:h] |h/n|.             *)
let ABELIAN_QUOTIENT_INDEX_TOWER = prove
 (`!G n h:A->bool.
        abelian_group G /\ n subgroup_of G /\ h subgroup_of G /\ n SUBSET h /\
        FINITE(group_carrier(quotient_group G n))
        ==> FINITE(group_carrier(quotient_group G h)) /\
            FINITE(IMAGE (right_coset G n) h) /\
            CARD(group_carrier(quotient_group G n)) =
            CARD(group_carrier(quotient_group G h)) *
            CARD(IMAGE (right_coset G n) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n:A->bool) normal_subgroup_of G /\ h normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset G n) (h:A->bool) subgroup_of quotient_group G n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `G:A group` THEN
    ASM_MESON_TAC[group_epimorphism; GROUP_EPIMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_group G (n:A->bool)`;
                 `IMAGE (right_coset G n) (h:A->bool)`]
    LAGRANGE_THEOREM_GROUP_COSETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_cosets (quotient_group G n) (IMAGE (right_coset G n) h) =_c
    group_carrier(quotient_group G (h:A->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP (CONJUNCT1 QUOTIENT_GROUP)
     (ASSUME `(h:A->bool) normal_subgroup_of G`)] THEN
    REWRITE_TAC[GSYM group_cosets] THEN
    MATCH_MP_TAC CARD_EQ_GROUP_COSETS_QUOTIENT_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_cosets (quotient_group G n)
                        (IMAGE (right_coset G n) (h:A->bool))) /\
    FINITE(IMAGE (right_coset G n) (h:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_GROUP_COSETS];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(quotient_group G (n:A->bool))` THEN
      ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[CARD_FINITE_CONG];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[CARD_EQ_CARD; CARD_FINITE_CONG]]);;

(* For B <= U, C U = G and U/B finite, [G : C B] [C n U : C n B] = [U : B].  *)
let ABELIAN_INDEX_SETMUL_BOX = prove
 (`!G C U B:A->bool.
        abelian_group G /\ C subgroup_of G /\ U subgroup_of G /\
        B subgroup_of G /\ B SUBSET U /\
        group_setmul G C U = group_carrier G /\
        FINITE(group_carrier(quotient_group (subgroup_generated G U) B))
        ==> FINITE(group_carrier(quotient_group G (group_setmul G C B))) /\
            CARD(group_carrier(quotient_group G (group_setmul G C B))) *
            CARD(group_carrier(quotient_group (subgroup_generated G (C INTER U))
                                               (C INTER B))) =
            CARD(group_carrier(quotient_group (subgroup_generated G U) B))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_setmul G C (B:A->bool) subgroup_of G /\
    group_setmul G C (B:A->bool) normal_subgroup_of G /\
    (B:A->bool) normal_subgroup_of G /\
    B SUBSET group_setmul G C B /\ C SUBSET group_setmul G C B /\
    C INTER (U:A->bool) subgroup_of G /\ C INTER B subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_SETMUL; ABELIAN_GROUP_NORMAL_SUBGROUP;
                 GROUP_SETMUL_INC; SUBGROUP_OF_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((U:A->bool) INTER group_setmul G C B) subgroup_of G /\
    B SUBSET ((U:A->bool) INTER group_setmul G C B) /\
    ((U:A->bool) INTER group_setmul G C B) SUBSET U`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER] THEN
    REWRITE_TAC[SUBSET_INTER; INTER_SUBSET] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (subgroup_generated G U) (B:A->bool) = right_coset G B /\
    group_carrier(subgroup_generated G (U:A->bool)) = U /\
    group_carrier(subgroup_generated G (C INTER U:A->bool)) = C INTER U`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  (* [U:B] = [U:K] |K/B| with K = U n C B *)
  MP_TAC(ISPECL [`subgroup_generated G (U:A->bool)`; `B:A->bool`;
                 `((U:A->bool) INTER group_setmul G C B):A->bool`]
    ABELIAN_QUOTIENT_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
                 SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  (* G/(C B) is U/((U:A->bool) INTER group_setmul G C B) *)
  SUBGOAL_THEN
   `group_carrier(quotient_group (subgroup_generated G U)
                   ((U:A->bool) INTER group_setmul G C B)) =_c
    group_carrier(quotient_group G (group_setmul G C B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (U:A->bool)`;
                   `quotient_group G (group_setmul G C (B:A->bool))`;
                   `right_coset G (group_setmul G C (B:A->bool))`]
      FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_MESON_TAC[group_epimorphism; GROUP_EPIMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_kernel (subgroup_generated G U,
                    quotient_group G (group_setmul G C B))
                   (right_coset G (group_setmul G C B)) =
      ((U:A->bool) INTER group_setmul G C B) /\
      group_image (subgroup_generated G U,
                   quotient_group G (group_setmul G C B))
                  (right_coset G (group_setmul G C (B:A->bool))) =
      group_carrier(quotient_group G (group_setmul G C B))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[group_kernel] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN
        X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
        ASM_CASES_TAC `(x:A) IN U` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        REWRITE_TAC[group_image] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
        REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
        MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [MATCH_MP_TAC IMAGE_SUBSET THEN ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET];
          ALL_TAC] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `?c u. c IN C /\ u IN U /\ x = group_mul G c (u:A)`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `group_setmul G C U = group_carrier(G:A group)` THEN
          REWRITE_TAC[EXTENSION; IN_GROUP_SETMUL] THEN
          DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
          MESON_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `u:A` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(c:A) IN group_carrier G /\ (u:A) IN group_carrier G`
        STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
        ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_RINV; GROUP_MUL_RID] THEN
        ASM SET_TAC[]];
      REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
      DISCH_THEN(MATCH_ACCEPT_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ)];
    ALL_TAC] THEN
  (* |((U:A->bool) INTER group_setmul G C B)/B| = [C n U : C n B] *)
  SUBGOAL_THEN
   `IMAGE (right_coset G B) ((U:A->bool) INTER group_setmul G C B) =
    IMAGE (right_coset G B) (C INTER U)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
      REWRITE_TAC[IN_INTER; IN_GROUP_SETMUL] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `c:A` THEN
      SUBGOAL_THEN
       `(c:A) IN group_carrier G /\ (b:A) IN group_carrier G /\
        (x:A) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
        SUBGOAL_THEN `group_mul G c b = group_mul G b (c:A)` SUBST1_TAC THENL
         [UNDISCH_TAC `abelian_group(G:A group)` THEN
          REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_RINV; GROUP_MUL_RID];
        REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `c = group_mul G x (group_inv G (b:A))` SUBST1_TAC THENL
         [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                       GROUP_MUL_RID];
          MATCH_MP_TAC IN_SUBGROUP_MUL THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
          ASM SET_TAC[]]];
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(quotient_group (subgroup_generated G (C INTER U))
                                 (C INTER B:A->bool)) =_c
    IMAGE (right_coset G B) (C INTER U:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (C INTER U:A->bool)`;
                   `quotient_group G (B:A->bool)`; `right_coset G (B:A->bool)`]
      FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_SMT_TAC[group_epimorphism; GROUP_EPIMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_kernel (subgroup_generated G (C INTER U),quotient_group G B)
                   (right_coset G B) = (C INTER B:A->bool) /\
      group_image (subgroup_generated G (C INTER U),quotient_group G B)
                  (right_coset G B) = IMAGE (right_coset G B) (C INTER U)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[group_kernel] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN
        X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
        ASM_CASES_TAC `(x:A) IN C` THEN ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `(x:A) IN U` THEN ASM_REWRITE_TAC[] THENL
         [MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
          ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
          ASM SET_TAC[]];
        ASM_REWRITE_TAC[group_image]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
    SUBGOAL_THEN
     `IMAGE (right_coset G B) (C INTER U:A->bool) subgroup_of
      quotient_group G B`
    (fun th -> SIMP_TAC[th; CARRIER_SUBGROUP_GENERATED_SUBGROUP]) THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `G:A group` THEN
    ASM_SMT_TAC[group_epimorphism; GROUP_EPIMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  (* combine *)
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group G (group_setmul G C (B:A->bool))))`
  ASSUME_TAC THENL [ASM_MESON_TAC[CARD_FINITE_CONG]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group G (group_setmul G C (B:A->bool)))) =
    CARD(group_carrier(quotient_group (subgroup_generated G U)
                        ((U:A->bool) INTER group_setmul G C B))) /\
    CARD(group_carrier(quotient_group (subgroup_generated G (C INTER U))
                                      (C INTER B:A->bool))) =
    CARD(IMAGE (right_coset G B) ((U:A->bool) INTER group_setmul G C B))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[CARD_EQ_CARD; CARD_EQ_SYM];
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[CARD_EQ_CARD; CARD_FINITE_CONG]];
    ASM_REWRITE_TAC[]]);;

(* The box of D1 is a subgroup of the ideles.                                *)
let NUMBER_FIELD_UNIT_IDELES_BOX_SUBGROUP = prove
 (`!k:A ring S H Hinf.
        number_field k /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 H P subgroup_of
                 unit_group(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P))) /\
        Hinf subgroup_of unit_group(infinite_adele_ring k)
        ==> {x | x IN unit_ideles_outside k S /\
                 (!P. P IN S ==> SND x P IN H P) /\ FST x IN Hinf}
            subgroup_of unit_group(adele_ring k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "S") ASSUME_TAC)) THEN
  (* the components are homomorphisms of the unit groups *)
  SUBGOAL_THEN
   `group_homomorphism(unit_group(adele_ring k),
                       unit_group(infinite_adele_ring (k:A ring))) FST /\
    !P. P IN S
        ==> group_homomorphism
             (unit_group(adele_ring k),
              unit_group(fraction_ring
                (adic_completion_ring (ring_of_integers k) P)))
             (\x. SND x P)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hom")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_ADELE_COMPONENTS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      MATCH_MP_TAC(CONJUNCT2(SPEC_ALL RING_HOMOMORPHISM_ADELE_COMPONENTS)) THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `unit_ideles_outside k S subgroup_of unit_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ASM_MESON_TAC[IN_SUBGROUP_ID];
    REPEAT STRIP_TAC THEN USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[IN_SUBGROUP_ID];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      check (fun th -> is_comb(concl th) &&
                       rand(concl th) = `FST:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
         (A->complex)->complex`)) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[IN_SUBGROUP_ID];
    X_GEN_TAC
     `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `x IN group_carrier(unit_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_INV];
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC
       `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[IN_SUBGROUP_INV];
      FIRST_ASSUM(MP_TAC o SPEC
       `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)` o MATCH_MP GROUP_HOMOMORPHISM_INV o
        check (fun th -> is_comb(concl th) &&
                         rand(concl th) = `FST:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
           (A->complex)->complex`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[IN_SUBGROUP_INV]];
    MAP_EVERY X_GEN_TAC
     [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)`;
      `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `x IN group_carrier(unit_group(adele_ring(k:A ring))) /\
      y IN group_carrier(unit_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_MUL];
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)`;
        `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)`] o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[IN_SUBGROUP_MUL];
      FIRST_ASSUM(MP_TAC o SPECL
       [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)`;
        `y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)`] o MATCH_MP GROUP_HOMOMORPHISM_MUL o
        check (fun th -> is_comb(concl th) &&
                         rand(concl th) = `FST:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
           (A->complex)->complex`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[IN_SUBGROUP_MUL]]]);;

(* The Kummer box has index p^(2s) in U_{S u T}.                             *)
let NUMBER_FIELD_KUMMER_BOX_INDEX = prove
 (`!k:A ring p S T'.
        number_field k /\ prime p /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        FINITE S /\ FINITE T' /\ DISJOINT S T' /\
        (!P. P IN S UNION T'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S)
        ==> {x | x IN unit_ideles_outside k (S UNION T') /\
                 (!P. P IN S
                      ==> SND x P IN
                          {ring_pow (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) P)) y p | y |
                           ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) y}) /\
                 FST x IN {ring_pow (infinite_adele_ring k) y p | y |
                           ring_unit (infinite_adele_ring k) y}}
            subgroup_of unit_group(adele_ring k) /\
            group_carrier
             (quotient_group
               (subgroup_generated (unit_group(adele_ring k))
                  (unit_ideles_outside k (S UNION T')))
               {x | x IN unit_ideles_outside k (S UNION T') /\
                    (!P. P IN S
                         ==> SND x P IN
                             {ring_pow (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) y p | y |
                              ring_unit (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)) y}) /\
                    FST x IN {ring_pow (infinite_adele_ring k) y p | y |
                              ring_unit (infinite_adele_ring k) y}})
            HAS_SIZE p EXP (2 * (CARD S + CARD(infinite_places k)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "prST") (LABEL_TAC "over")))))))) THEN
  (* the components of unit ideles outside S u T' are units *)
  SUBGOAL_THEN
   `!x P. x IN unit_ideles_outside (k:A ring) (S UNION T') /\ P IN S UNION T'
          ==> SND x P IN
              group_carrier(unit_group(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P)))`
  (LABEL_TAC "cu") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    USE_THEN "prST" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_HOMOMORPHISM_ADELE_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`;
      `fraction_ring(adic_completion_ring (ring_of_integers k)
                      (P:A->bool))`;
      `\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x P`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the box in the form *)
  SUBGOAL_THEN
   `{x | x IN unit_ideles_outside k (S UNION T') /\
         (!P. P IN S
              ==> SND x P IN
                  {ring_pow (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y p | y |
                   ring_unit (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) y}) /\
         FST x IN {ring_pow (infinite_adele_ring k) y p | y |
                   ring_unit (infinite_adele_ring k) y}} =
    {x | x IN unit_ideles_outside k (S UNION T') /\
         (!P. P IN S UNION T'
              ==> SND x P IN
                  (if P IN S
                   then {ring_pow (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) P)) y p | y |
                         ring_unit (fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P)) y}
                   else group_carrier(unit_group(fraction_ring
                          (adic_completion_ring (ring_of_integers k) P))))) /\
         FST x IN {ring_pow (infinite_adele_ring (k:A ring)) y p | y |
                   ring_unit (infinite_adele_ring k) y}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      unit_ideles_outside k (S UNION T')` THEN
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "cu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM]];
    ALL_TAC] THEN
  (* the local data *)
  SUBGOAL_THEN
   `!P. P IN S UNION T'
        ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            (if P IN S
             then {ring_pow (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y p | y |
                   ring_unit (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) y}
             else group_carrier(unit_group(fraction_ring
                    (adic_completion_ring (ring_of_integers k) P))))
            subgroup_of
            unit_group(fraction_ring
              (adic_completion_ring (ring_of_integers (k:A ring)) P)) /\
            FINITE(group_carrier
              (quotient_group
                (unit_group(fraction_ring
                  (adic_completion_ring (ring_of_integers k) P)))
                (if P IN S
                 then {ring_pow (fraction_ring(adic_completion_ring
                                  (ring_of_integers k) P)) y p | y |
                       ring_unit (fraction_ring(adic_completion_ring
                                   (ring_of_integers k) P)) y}
                 else group_carrier(unit_group(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))))))`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "prST" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_UNIT_POWERS_SUBGROUP; CARRIER_SUBGROUP_OF] THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`]
        NUMBER_FIELD_ADIC_COMPLETION_UNITS_MOD_POWERS) THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN ANTS_TAC THENL
       [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]; SIMP_TAC[HAS_SIZE]];
      MP_TAC(ISPEC `unit_group(fraction_ring
                       (adic_completion_ring (ring_of_integers k)
                         (P:A->bool)))` TRIVIAL_QUOTIENT_GROUP_SELF) THEN
      SIMP_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_pow (infinite_adele_ring k) y p | y |
     ring_unit (infinite_adele_ring (k:A ring)) y} subgroup_of
    unit_group(infinite_adele_ring k) /\
    FINITE(group_carrier(quotient_group (unit_group(infinite_adele_ring k))
      {ring_pow (infinite_adele_ring k) y p | y |
       ring_unit (infinite_adele_ring k) y}))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_UNIT_POWERS_SUBGROUP] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`]
      NUMBER_FIELD_INFINITE_ADELES_UNITS_MOD_POWERS) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; HAS_SIZE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_UNIT_IDELES_BOX_SUBGROUP THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `S UNION T':(A->bool)->bool`;
    `\P. if P IN S
         then {ring_pow (fraction_ring(adic_completion_ring
                          (ring_of_integers (k:A ring)) P)) y p | y |
               ring_unit (fraction_ring(adic_completion_ring
                           (ring_of_integers k) P)) y}
         else group_carrier(unit_group(fraction_ring
                (adic_completion_ring (ring_of_integers k) (P:A->bool))))`;
    `{ring_pow (infinite_adele_ring k) y p | y |
      ring_unit (infinite_adele_ring (k:A ring)) y}`]
   NUMBER_FIELD_UNIT_IDELES_BOX_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_TAC THEN USE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[NPRODUCT_UNION] THEN
  SUBGOAL_THEN
   `nproduct T'
     (\P. CARD(group_carrier(quotient_group
       (unit_group(fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) P)))
       (if P IN S
        then {ring_pow (fraction_ring(adic_completion_ring
                         (ring_of_integers k) P)) y p | y |
              ring_unit (fraction_ring(adic_completion_ring
                          (ring_of_integers k) P)) y}
        else group_carrier(unit_group(fraction_ring
               (adic_completion_ring (ring_of_integers k) P))))))) = 1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NPRODUCT_EQ_1 THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((P:A->bool) IN S)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `unit_group(fraction_ring
                     (adic_completion_ring (ring_of_integers k)
                       (P:A->bool)))` TRIVIAL_QUOTIENT_GROUP_SELF) THEN
    SIMP_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `S:(A->bool)->bool`]
    NUMBER_FIELD_LOCAL_UNITS_MOD_POWERS_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      USE_THEN "prST" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC NPRODUCT_EQ THEN
  SIMP_TAC[]);;

(* Its principal ideles are the p-th powers of the (S u T)-units, by C3.     *)
let NUMBER_FIELD_KUMMER_PRINCIPAL_BOX = prove
 (`!k:A ring p S T'.
        number_field k /\ prime p /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        FINITE S /\ FINITE T' /\ DISJOINT S T' /\
        (!P. P IN S UNION T'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S) /\
        (!c. c IN group_carrier(class_group(ring_of_integers k))
             ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_class (ring_of_integers k) j = c /\
                     !v. prime_ideal (ring_of_integers k) v /\
                         ~(v = {ring_0 k}) /\ j SUBSET v
                         ==> v IN S) /\
        (!x. x IN finite_unit_ideles_outside (ring_of_integers k) S
             ==> ?s. s IN group_carrier(s_unit_group k S) /\
                     !P. P IN T'
                         ==> ring_div
                              (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                              (x P) (SND(adele_map k s) P) IN
                             {ring_pow (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) y p | y |
                              ring_unit (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)) y})
        ==> principal_ideles k INTER
            {x | x IN unit_ideles_outside k (S UNION T') /\
                 (!P. P IN S
                      ==> SND x P IN
                          {ring_pow (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) P)) y p | y |
                           ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) y}) /\
                 FST x IN {ring_pow (infinite_adele_ring k) y p | y |
                           ring_unit (infinite_adele_ring k) y}} =
            IMAGE (adele_map k)
             {ring_pow k u p | u |
              u IN group_carrier(s_unit_group k (S UNION T'))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S UNION T':(A->bool)->bool`]
    PRINCIPAL_IDELES_INTER_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "piu") THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  REWRITE_TAC[IN_INTER] THEN EQ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      IMAGE (adele_map k) (group_carrier(s_unit_group k (S UNION T')))`
    MP_TAC THENL
     [USE_THEN "piu" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[IN_INTER];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(c:A) IN ring_carrier k /\ ~(c = ring_0 (k:A ring)) /\
      (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(P IN S UNION T')
           ==> dedekind_valuation (ring_of_integers k,k) I P c = &0)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(c:A) IN group_carrier(s_unit_group k (S UNION T'))` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `S:(A->bool)->bool`;
                   `T':(A->bool)->bool`; `c:A`] NUMBER_FIELD_KUMMER_LEMMA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_CASES_TAC `p = 2` THENL
       [ALL_TAC;
        MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
          REAL_EMBEDDINGS_EMPTY_ROOT_OF_UNITY) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
          DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[NOT_IN_EMPTY]]] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
        [RING_UNIT_INFINITE_ADELE_RING] o check (fun th ->
          concl th = `ring_unit (infinite_adele_ring k)
                        (y:(A->complex)->complex)`)) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ]; ALL_TAC] THEN
      SUBGOAL_THEN `(g:A->complex) c = (y:(A->complex)->complex) g pow 2`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o C AP_THM `g:A->complex` o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) = `FST(adele_map (k:A ring) c)`)) THEN
        ASM_SIMP_TAC[adele_map; infinite_adele_map; RESTRICTION;
                     INFINITE_ADELE_RING_POW; FST];
        ALL_TAC] THEN
      SUBGOAL_THEN `real((y:(A->complex)->complex) g)` MP_TAC THENL
       [MATCH_MP_TAC INFINITE_ADELE_RING_REAL THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` ASSUME_TAC) THEN
      ASM_REWRITE_TAC[GSYM CX_POW; RE_CX; REAL_POW_2; REAL_LT_SQUARE] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `Cx(&0)`)) (concl th))) THEN
      ASM_REWRITE_TAC[CX_INJ];
      DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `c:A` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(d = ring_0(k:A ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow k (ring_0 k) p = (c:A)` THEN
      ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `dedekind_valuation
            (ring_of_integers (k:A ring),k) I P c`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `c:A`)) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  (* the converse: p-th powers of (S u T')-units *)
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ ~(u = ring_0 (k:A ring)) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(P IN S UNION T')
         ==> dedekind_valuation (ring_of_integers k,k) I P u = &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A) IN group_carrier(s_unit_group k (S UNION T'))` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (u:A) p IN group_carrier(s_unit_group k (S UNION T'))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM; RING_POW] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; INT_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_map k (u:A) IN principal_ideles k INTER
                         unit_ideles_outside k (S UNION T') /\
    adele_map k (ring_pow k u p) IN principal_ideles k INTER
                                   unit_ideles_outside k (S UNION T')`
  MP_TAC THENL
   [USE_THEN "piu" SUBST1_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (u:A))` ASSUME_TAC THENL
   [UNDISCH_TAC `adele_map k (u:A) IN unit_ideles_outside k (S UNION T')` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_map k (ring_pow k (u:A) p) =
    ring_pow (adele_ring k) (adele_map k u) p`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o SPECL [`u:A`; `p:num`] o
      MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)})`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_UNION]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      RING_HOMOMORPHISM_ADELE_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `SND(adele_map k (u:A)) P` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`adele_ring(k:A ring)`;
        `fraction_ring(adic_completion_ring (ring_of_integers k)
                        (P:A->bool))`;
        `\x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND x P`;
        `adele_map k (u:A)`] RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o SPECL [`adele_map k (u:A)`; `p:num`] o
        MATCH_MP RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    EXISTS_TAC `FST(adele_map k (u:A))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `adele_ring(k:A ring)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_ADELE_COMPONENTS];
      MP_TAC(SPECL [`adele_map k (u:A)`; `p:num`]
       (MATCH_MP RING_HOMOMORPHISM_POW
         (CONJUNCT1(SPEC_ALL(ISPEC `k:A ring`
           RING_HOMOMORPHISM_ADELE_COMPONENTS))))) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]]);;

(* They have index p^(s + |T|) in C n U.                                     *)
let NUMBER_FIELD_KUMMER_PRINCIPAL_BOX_INDEX = prove
 (`!k:A ring p S T'.
        number_field k /\ prime p /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        FINITE S /\ FINITE T' /\ DISJOINT S T' /\
        (!P. P IN S UNION T'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S) /\
        (!c. c IN group_carrier(class_group(ring_of_integers k))
             ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_class (ring_of_integers k) j = c /\
                     !v. prime_ideal (ring_of_integers k) v /\
                         ~(v = {ring_0 k}) /\ j SUBSET v
                         ==> v IN S) /\
        (!x. x IN finite_unit_ideles_outside (ring_of_integers k) S
             ==> ?s. s IN group_carrier(s_unit_group k S) /\
                     !P. P IN T'
                         ==> ring_div
                              (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                              (x P) (SND(adele_map k s) P) IN
                             {ring_pow (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) y p | y |
                              ring_unit (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)) y})
        ==> group_carrier
             (quotient_group
               (subgroup_generated (unit_group(adele_ring k))
                 (principal_ideles k INTER
                  unit_ideles_outside k (S UNION T')))
               (principal_ideles k INTER
                {x | x IN unit_ideles_outside k (S UNION T') /\
                     (!P. P IN S
                          ==> SND x P IN
                              {ring_pow (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)) y p | y |
                               ring_unit (fraction_ring(adic_completion_ring
                                           (ring_of_integers k) P)) y}) /\
                     FST x IN {ring_pow (infinite_adele_ring k) y p | y |
                               ring_unit (infinite_adele_ring k) y}}))
            HAS_SIZE p EXP (CARD(S UNION T') + CARD(infinite_places k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP NUMBER_FIELD_KUMMER_PRINCIPAL_BOX) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S UNION T':(A->bool)->bool`]
    PRINCIPAL_IDELES_INTER_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S UNION T':(A->bool)->bool`; `p:num`; `z:A`]
    NUMBER_FIELD_S_UNITS_MOD_POWERS) THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  SUBGOAL_THEN
   `{P | P IN S UNION T' /\ prime_ideal (ring_of_integers k) P /\
         ~(P = {ring_0 (k:A ring)})} = S UNION T'`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(P:A->bool) IN S UNION T'` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MATCH_MP_TAC(SMT[HAS_SIZE; CARD_EQ_CARD; CARD_FINITE_CONG]
   `!(s:X->bool) (t:Y->bool). s =_c t ==> s HAS_SIZE n ==> t HAS_SIZE n`) THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
  (* the S-unit group maps isomorphically onto its principal ideles *)
  SUBGOAL_THEN
   `group_homomorphism(s_unit_group k (S UNION T'),unit_group(adele_ring k))
     (adele_map (k:A ring)) /\
    (!u v. u IN group_carrier(s_unit_group k (S UNION T')) /\
           v IN group_carrier(s_unit_group k (S UNION T')) /\
           adele_map k u = adele_map k v ==> u = v) /\
    abelian_group(s_unit_group k (S UNION T'))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ABELIAN_S_UNIT_GROUP] THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[s_unit_group] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(u:A) IN group_carrier(s_unit_group k (S UNION T'))` THEN
      UNDISCH_TAC
       `(v:A) IN group_carrier(s_unit_group k (S UNION T'))` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_pow k u p | u | u IN group_carrier(s_unit_group k (S UNION T'))}
    subgroup_of s_unit_group k (S UNION T':(A->bool)->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{ring_pow k u p | u | u IN group_carrier(s_unit_group k (S UNION T'))} =
      IMAGE (\x. group_pow (s_unit_group k (S UNION T')) x p)
            (group_carrier(s_unit_group k (S UNION T':(A->bool)->bool)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[S_UNIT_GROUP_POW; SIMPLE_IMAGE]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `s_unit_group k (S UNION T':(A->bool)->bool)` THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (adele_map k)
     (group_carrier(s_unit_group k (S UNION T'))) subgroup_of
    unit_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `s_unit_group k (S UNION T':(A->bool)->bool)` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  (* adele_map is an isomorphism onto its image; apply it to the quotient *)
  MATCH_MP_TAC FIRST_GROUP_ISOMORPHISM_THEOREM_GEN_ALT THEN
  EXISTS_TAC `adele_map (k:A ring)` THEN
  SUBGOAL_THEN
   `group_monomorphism
     (s_unit_group k (S UNION T'),
      subgroup_generated (unit_group(adele_ring k))
       (IMAGE (adele_map k)
         (group_carrier(s_unit_group k (S UNION T':(A->bool)->bool)))))
     (adele_map (k:A ring))`
  MP_TAC THENL
   [REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_MONOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[group_epimorphism; SING_SUBSET] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               ABELIAN_GROUP_NORMAL_SUBGROUP; IN_SUBGROUP_ID]);;

(* D4 given T: the norm index is finite and divides p.                       *)
let NUMBER_FIELD_KUMMER_NORM_INDEX_BOX = prove
 (`!k:A ring l:B ring h p S T' a b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime p /\ (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier l /\ ring_pow l b p = h a /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION {b}) = l /\
        FINITE S /\ FINITE T' /\ DISJOINT S T' /\
        (!P. P IN S UNION T'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S)
             ==> dedekind_valuation (ring_of_integers k,k) I P a = &0) /\
        (!c. c IN group_carrier(class_group(ring_of_integers k))
             ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                     ideal_class (ring_of_integers k) j = c /\
                     !v. prime_ideal (ring_of_integers k) v /\
                         ~(v = {ring_0 k}) /\ j SUBSET v
                         ==> v IN S) /\
        (!x. x IN finite_unit_ideles_outside (ring_of_integers k) S
             ==> ?s. s IN group_carrier(s_unit_group k S) /\
                     !P. P IN T'
                         ==> ring_div
                              (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                              (x P) (SND(adele_map k s) P) IN
                             {ring_pow (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) y p | y |
                              ring_unit (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P)) y}) /\
        (!P. P IN T'
             ==> SND(adele_map k a) P IN
                 {ring_pow (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y p | y |
                  ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y}) /\
        CARD T' + 1 = CARD S + CARD(infinite_places k)
        ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) /\
            CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) divides p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; PRIME_IMP_NZ]; ALL_TAC] THEN
  (* the box, [U : B] and [C n U : C n B] *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `S:(A->bool)->bool`;
                 `T':(A->bool)->bool`] NUMBER_FIELD_KUMMER_BOX_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Bsub") (LABEL_TAC "UB"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `S:(A->bool)->bool`;
                 `T':(A->bool)->bool`]
    NUMBER_FIELD_KUMMER_PRINCIPAL_BOX_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "CUB")] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A ring)`;
    `unit_ideles_outside k (S UNION T':(A->bool)->bool)`;
    `{x | x IN unit_ideles_outside (k:A ring) (S UNION T':(A->bool)->bool) /\
          (!P. P IN S
               ==> SND x P IN
                   {ring_pow (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) y p | y |
                    ring_unit (fraction_ring(adic_completion_ring
                                (ring_of_integers k) P)) y}) /\
          FST x IN {ring_pow (infinite_adele_ring k) y p | y |
                    ring_unit (infinite_adele_ring k) y}}`]
    ABELIAN_INDEX_SETMUL_BOX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; PRINCIPAL_IDELES_SUBGROUP;
                 UNIT_IDELES_OUTSIDE_SUBGROUP] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[SUBSET; IN_ELIM_THM];
      MATCH_MP_TAC IDELES_PRINCIPAL_UNIT_IDELES_OUTSIDE THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      SMT_TAC[IN_UNION];
      USE_THEN "UB" (fun th -> REWRITE_TAC[REWRITE_RULE[HAS_SIZE] th])];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "finCB") MP_TAC)] THEN
  USE_THEN "UB"
   (fun th -> REWRITE_TAC[CONJUNCT2(REWRITE_RULE[HAS_SIZE] th)]) THEN
  USE_THEN "CUB"
   (fun th -> REWRITE_TAC[CONJUNCT2(REWRITE_RULE[HAS_SIZE] th)]) THEN
  SUBGOAL_THEN `CARD(S UNION T':(A->bool)->bool) = CARD S + CARD T'`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_UNION THEN ASM_REWRITE_TAC[GSYM DISJOINT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `2 * (CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))) =
    SUC((CARD S + CARD(T':(A->bool)->bool)) + CARD(infinite_places k))`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `CARD(T':(A->bool)->bool) + 1 =
      CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN ASM_REWRITE_TAC[EQ_MULT_RCANCEL; EXP_EQ_0] THEN
  DISCH_THEN(LABEL_TAC "cardCB") THEN
  (* C B lies in the norm group *)
  SUBGOAL_THEN
   `IMAGE (idelic_norm (k,l) (h:A->B))
          (group_carrier(unit_group(adele_ring l))) subgroup_of
    unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring(l:B ring))` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`;
    `group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
      {x | x IN unit_ideles_outside (k:A ring) (S UNION T':(A->bool)->bool) /\
           (!P. P IN S
                ==> SND x P IN
                    {ring_pow (fraction_ring(adic_completion_ring
                                (ring_of_integers k) P)) y p | y |
                     ring_unit (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P)) y}) /\
           FST x IN {ring_pow (infinite_adele_ring k) y p | y |
                     ring_unit (infinite_adele_ring k) y}}`;
    `group_setmul (unit_group(adele_ring k)) (principal_ideles k)
      (IMAGE (idelic_norm (k,l) (h:A->B))
             (group_carrier(unit_group(adele_ring l))))`]
    ABELIAN_QUOTIENT_INDEX_TOWER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; SUBGROUP_SETMUL;
                 PRINCIPAL_IDELES_SUBGROUP] THEN
    MATCH_MP_TAC GROUP_SETMUL_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`;
                   `S:(A->bool)->bool`; `T':(A->bool)->bool`; `a:A`; `b:B`;
                   `x:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      NUMBER_FIELD_KUMMER_BOX_NORMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `y:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC
     `y:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  USE_THEN "cardCB" SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL]);;


(* ------------------------------------------------------------------------- *)
(* D2: the auxiliary primes.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The integral half of A2: [O_P^x : O_P^xn] = n N(P)^(v_P(n)).              *)
let NUMBER_FIELD_ADIC_INTEGERS_UNITS_MOD_POWERS = prove
 (`!k:A ring P n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(n = 0) /\
        (?z. z IN ring_carrier k /\ ring_order k z = n)
        ==> group_carrier
             (quotient_group
               (unit_group(adic_completion_ring (ring_of_integers k) P))
               {ring_pow (adic_completion_ring (ring_of_integers k) P) x n |
                x | ring_unit (adic_completion_ring (ring_of_integers k) P) x})
            HAS_SIZE
            n * ideal_norm (ring_of_integers k) P EXP
                ideal_valuation (ring_of_integers k) P
                  (ideal_generated (ring_of_integers k) {ring_of_num k n})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers k:A ring)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  (* the primitive root z is an integer of k of order n *)
  SUBGOAL_THEN
   `z IN ring_carrier(ring_of_integers k:A ring) /\
    ring_order (ring_of_integers k) z = n`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
      EXISTS_TAC `n:num` THEN ASM_MESON_TAC[RING_POW_RING_ORDER];
      REWRITE_TAC[ring_of_integers] THEN
      ASM_SIMP_TAC[RING_ORDER_SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers k) (P:A->bool)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(ring_of_integers k:A ring) = 0` ASSUME_TAC THENL
   [REWRITE_TAC[ring_of_integers; RING_CHAR_SUBRING_GENERATED] THEN
    ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (ring_of_integers k) n:A = ring_0(ring_of_integers k))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ring_of_num (ring_of_integers k) n:A`]
    DEDEKIND_ADIC_COMPLETION_VALUATION) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC `r = adic_completion_ring (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC
   `h = adic_completion_ring_map (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC `m = ideal_generated (r:(num->A->bool)ring)
                    (IMAGE (h:A->num->A->bool) P)` THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "val") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  (* the residue field of r is that of P *)
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring r (m:(num->A->bool)->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_RING_FINITENESS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring r (m:(num->A->bool)->bool))) =
    ideal_norm (ring_of_integers k) (P:A->bool)`
  (LABEL_TAC "q") THENL
   [REWRITE_TAC[ideal_norm] THEN ASM_SMT_TAC[ISOMORPHIC_RING_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(r:(num->A->bool)ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  (* n-th roots of unity in r *)
  SUBGOAL_THEN
   `{x | x IN ring_carrier(r:(num->A->bool)ring) /\
         ring_pow r x n = ring_1 r} HAS_SIZE n`
  (LABEL_TAC "roots") THENL
   [MP_TAC(ISPECL [`r:(num->A->bool)ring`; `(h:A->num->A->bool) z`; `n:num`]
      ROOTS_OF_UNITY_RING_ORDER) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[DVR; PID];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPECL [`h:A->num->A->bool`; `ring_of_integers k:A ring`;
                     `r:(num->A->bool)ring`; `z:A`]
        RING_ORDER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the image of n in r *)
  SUBGOAL_THEN
   `ring_of_num r n = (h:A->num->A->bool) (ring_of_num k n)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `n:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:(num->A->bool)ring`; `m:(num->A->bool)->bool`; `n:num`]
    DVR_UNITS_MOD_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring r
           (ideal_generated r {(h:A->num->A->bool) (ring_of_num k n)}))) =
    ideal_norm (ring_of_integers k) (P:A->bool) EXP
    ideal_valuation (ring_of_integers k) P
      (ideal_generated (ring_of_integers k) {ring_of_num k n})`
  SUBST1_TAC THENL
   [REMOVE_THEN "q" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "val" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DVR_CARD_QUOTIENT_IDEAL_GENERATED THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM;
                    RING_OF_INTEGERS];
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM; RING_OF_INTEGERS]];
    ALL_TAC] THEN
  REMOVE_THEN "roots" (SUBST1_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  REWRITE_TAC[]);;

(* For P not over p, any local unit is w^m times a p-th power, for any unit  *)
(* w that is not a p-th power.                                               *)
let NUMBER_FIELD_ADIC_UNITS_MOD_POWERS_GENERATOR = prove
 (`!k:A ring p P u w.
        number_field k /\ prime p /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(ring_of_num k p IN P) /\
        ring_unit
         (subring_generated
           (fraction_ring(adic_completion_ring (ring_of_integers k) P))
           (IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) P)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) P) a})
                  (ring_carrier(adic_completion_ring (ring_of_integers k) P))))
         u /\
        ring_unit
         (subring_generated
           (fraction_ring(adic_completion_ring (ring_of_integers k) P))
           (IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) P)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) P) a})
                  (ring_carrier(adic_completion_ring (ring_of_integers k) P))))
         w /\
        ~(w IN {ring_pow (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y p | y |
                ring_unit (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y})
        ==> ?m. ring_div
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 u (ring_pow (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) w m) IN
                {ring_pow (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y p | y |
                 ring_unit (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y}`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `r = adic_completion_ring (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC `kp = fraction_ring(r:(num->A->bool)ring)` THEN
  ABBREV_TAC
   `fr = ring_fractionate (r:(num->A->bool)ring) {a | ring_regular r a}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers k:A ring)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  (* v_P(p) = 0, so [O_P^x : O_P^xp] = p *)
  SUBGOAL_THEN
   `ideal_valuation (ring_of_integers k) P
     (ideal_generated (ring_of_integers k) {ring_of_num k p:A}) = 0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `ideal_generated (ring_of_integers k) {ring_of_num k p:A}`]
      IDEAL_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
     [REWRITE_TAC[IDEAL_GENERATED_EQ_0] THEN
      SUBGOAL_THEN
       `ring_of_num k p = ring_of_num (ring_of_integers k) p:A`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
      REWRITE_TAC[ring_of_integers; RING_CHAR_SUBRING_GENERATED] THEN
      ASM_SMT_TAC[number_field; DIVIDES_ZERO; PRIME_IMP_NZ];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num k p:A`) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    MESON_TAC[RING_OF_NUM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`]
    NUMBER_FIELD_ADIC_INTEGERS_UNITS_MOD_POWERS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; EXP; MULT_CLAUSES] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "card")] THEN
  (* O_P and K_P *)
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `r:(num->A->bool)ring`; `kp:((num->A->bool)#(num->A->bool)->bool)ring`]
    RING_ISOMORPHISM_ONTO_IMAGE) THEN
  ASM_REWRITE_TAC[ring_image] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE fr (ring_carrier(r:(num->A->bool)ring)) subring_of
    (kp:((num->A->bool)#(num->A->bool)->bool)ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:(num->A->bool)ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  (* units of the image ring come from units of O_P *)
  SUBGOAL_THEN
   `!v. ring_unit (subring_generated kp
                    (IMAGE fr (ring_carrier(r:(num->A->bool)ring)))) v
        ==> ?v'. ring_unit r v' /\
                 (fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) v' =
                 v`
  (LABEL_TAC "unit") THENL
   [X_GEN_TAC `v:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(v:(num->A->bool)#(num->A->bool)->bool) IN
      IMAGE fr (ring_carrier(r:(num->A->bool)ring))`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:num->A->bool`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `v1:num->A->bool` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:(num->A->bool)ring`;
      `subring_generated (kp:((num->A->bool)#(num->A->bool)->bool)ring)
        (IMAGE (fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
               (ring_carrier r))`;
      `fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `v1:num->A->bool`] RING_UNIT_ISOMORPHIC_IMAGE_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "unit" (MP_TAC o SPEC `u:(num->A->bool)#(num->A->bool)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:num->A->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  USE_THEN "unit" (MP_TAC o SPEC `w:(num->A->bool)#(num->A->bool)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:num->A->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  (* w1 is not a p-th power in O_P *)
  SUBGOAL_THEN
   `~((w1:num->A->bool) IN {ring_pow r x p | x | ring_unit r x})`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~((fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) w1 IN
        {ring_pow kp y p | y | ring_unit kp y})` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `(fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `r:(num->A->bool)ring` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                                         RING_UNIT_IN_CARRIER])];
    ALL_TAC] THEN
  (* the quotient O_P^x / O_P^xp of prime order p is generated by w1 *)
  SUBGOAL_THEN
   `{ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x}
    normal_subgroup_of unit_group r`
  ASSUME_TAC THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
             RING_UNIT_POWERS_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u1:num->A->bool) IN group_carrier(unit_group r) /\
    (w1:num->A->bool) IN group_carrier(unit_group r)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
     (u1:num->A->bool) IN
    group_carrier(quotient_group (unit_group r)
                   {ring_pow r x p | x | ring_unit r x}) /\
    right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
     (w1:num->A->bool) IN
    group_carrier(quotient_group (unit_group r)
                   {ring_pow r x p | x | ring_unit r x})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group (unit_group r)
             {ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x})) /\
    CARD(group_carrier(quotient_group (unit_group r)
             {ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x})) = p`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "card" (ACCEPT_TAC o REWRITE_RULE[HAS_SIZE]); ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order
     (quotient_group (unit_group r) {ring_pow r x p | x | ring_unit r x})
     (right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
       (w1:num->A->bool)) = p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_group (unit_group r)
        {ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x}`;
      `right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
        (w1:num->A->bool)`] GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime] o
      check (fun th -> concl th = `prime p`)) THEN
    DISCH_THEN(fun th -> DISCH_THEN(DISJ_CASES_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`quotient_group (unit_group r)
        {ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x}`;
      `right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
        (w1:num->A->bool)`] GROUP_ELEMENT_ORDER_EQ_1) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP;
                 NORMAL_SUBGROUP_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (quotient_group (unit_group r) {ring_pow r x p | x | ring_unit r x})
       {right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
          (w1:num->A->bool)}) =
    group_carrier
     (quotient_group (unit_group r) {ring_pow r x p | x | ring_unit r x})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    MP_TAC(ISPECL
     [`quotient_group (unit_group r)
        {ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x}`;
      `right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
        (w1:num->A->bool)`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `group_carrier(quotient_group (unit_group r)
        {ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x})` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m. right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
          (u1:num->A->bool) =
        group_pow
         (quotient_group (unit_group r) {ring_pow r x p | x | ring_unit r x})
         (right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x} w1)
         m`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_group (unit_group r)
        {ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x}`;
      `right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
        (w1:num->A->bool)`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC
     `right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
        (u1:num->A->bool)`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* back to O_P: u1 / w1^m is a p-th power *)
  SUBGOAL_THEN
   `ring_mul r u1 (ring_inv r (ring_pow r w1 m)) IN
    {ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x}`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(r:(num->A->bool)ring)`;
      `{ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x}`;
      `u1:num->A->bool`; `group_pow (unit_group r) (w1:num->A->bool) m`]
      RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP; GROUP_POW] THEN
    REWRITE_TAC[group_div; UNIT_GROUP; UNIT_GROUP_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      aconv (lhs(concl th))
       `right_coset (unit_group r) {ring_pow r x p | x | ring_unit r x}
         (u1:num->A->bool)`)) THEN
    MP_TAC(ISPECL
     [`unit_group(r:(num->A->bool)ring)`;
      `{ring_pow r x p | x | ring_unit (r:(num->A->bool)ring) x}`]
      GROUP_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[REWRITE_RULE[UNIT_GROUP_POW]
                                        (MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC
   `(fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:(num->A->bool)ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                                     RING_UNIT_IN_CARRIER]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `ring_pow r (y:num->A->bool) p`)) THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL
   [`r:(num->A->bool)ring`; `kp:((num->A->bool)#(num->A->bool)->bool)ring`;
    `fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `u1:num->A->bool`; `ring_pow r (w1:num->A->bool) m`]
    RING_HOMOMORPHISM_MUL_INV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_POW; RING_UNIT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                                     RING_UNIT_IN_CARRIER]));;

(* The component of the adele map at a finite place is a ring homomorphism.  *)
let NUMBER_FIELD_ADELE_MAP_COMPONENT = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_homomorphism
             (k,fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (\c. SND(adele_map k c) P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    RING_HOMOMORPHISM_ADELE_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF]);;

(* S-units are local units outside S.                                        *)
let NUMBER_FIELD_S_UNIT_ADIC_UNIT = prove
 (`!k:A ring S s P.
        number_field k /\ FINITE S /\ s IN group_carrier(s_unit_group k S) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN S)
        ==> ring_unit
             (subring_generated
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))
               (IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) P) a})
                      (ring_carrier
                        (adic_completion_ring (ring_of_integers k) P))))
             (SND(adele_map k s) P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `adele_map k (s:A) IN unit_ideles_outside k S` MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
      PRINCIPAL_IDELES_INTER_UNIT_IDELES_OUTSIDE) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_INTER] THEN
    DISCH_THEN(MP_TAC o SPEC `adele_map k (s:A)`) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `S:(A->bool)->bool`;
                 `SND(adele_map k (s:A))`]
    FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* The local units are closed under division and are units of K_P.           *)
let NUMBER_FIELD_ADIC_UNIT_DIV = prove
 (`!k:A ring P u v.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ring_unit
         (subring_generated
           (fraction_ring(adic_completion_ring (ring_of_integers k) P))
           (IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) P)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) P) a})
                  (ring_carrier
                    (adic_completion_ring (ring_of_integers k) P))))
         u /\
        ring_unit
         (subring_generated
           (fraction_ring(adic_completion_ring (ring_of_integers k) P))
           (IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) P)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) P) a})
                  (ring_carrier
                    (adic_completion_ring (ring_of_integers k) P))))
         v
        ==> ring_unit
             (subring_generated
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))
               (IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) P) a})
                      (ring_carrier
                        (adic_completion_ring (ring_of_integers k) P))))
             (ring_div (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) u v) /\
            ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) u`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `r = adic_completion_ring (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC `kp = fraction_ring(r:(num->A->bool)ring)` THEN
  ABBREV_TAC
   `fr = ring_fractionate (r:(num->A->bool)ring) {a | ring_regular r a}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE fr (ring_carrier(r:(num->A->bool)ring)) subring_of
    (kp:((num->A->bool)#(num->A->bool)->bool)ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:(num->A->bool)ring` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_OF; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_unit
      (subring_generated (kp:((num->A->bool)#(num->A->bool)->bool)ring)
        (IMAGE (fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
               (ring_carrier(r:(num->A->bool)ring))))
      (u:(num->A->bool)#(num->A->bool)->bool)`;
    `ring_unit
      (subring_generated (kp:((num->A->bool)#(num->A->bool)->bool)ring)
        (IMAGE (fr:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
               (ring_carrier(r:(num->A->bool)ring))))
      (v:(num->A->bool)#(num->A->bool)->bool)`] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ring_div] THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
    ASM_SIMP_TAC[RING_INV_MUL; RING_INV; RING_UNIT_IN_CARRIER;
                 RING_INV_INV] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

(* In an abelian group, h/n is the image of h under the coset map.           *)
let ABELIAN_QUOTIENT_SUBGROUP_IMAGE = prove
 (`!G n h:A->bool.
        abelian_group G /\ n subgroup_of G /\ h subgroup_of G /\ n SUBSET h
        ==> group_carrier(quotient_group (subgroup_generated G h) n) =
            IMAGE (right_coset G n) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n normal_subgroup_of subgroup_generated G (h:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[RIGHT_COSET_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SIMPLE_IMAGE; ETA_AX]);;

(* The S-units that are p-th powers at T form a subgroup containing the p-th *)
(* powers.                                                                   *)
let NUMBER_FIELD_S_UNITS_LOCAL_POWERS_SUBGROUP = prove
 (`!k:A ring S T' p.
        number_field k /\
        (!P. P IN T'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
        ==> {w:A | w IN group_carrier(s_unit_group k S) /\
                 !P. P IN T'
                     ==> SND(adele_map k w) P IN
                         {ring_pow
                           (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y p | y |
                          ring_unit
                           (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y}}
            subgroup_of s_unit_group k S /\
            {ring_pow (k:A ring) u p | u |
             u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}
            SUBSET
            {w:A | w IN group_carrier(s_unit_group k S) /\
                 !P. P IN T'
                     ==> SND(adele_map k w) P IN
                         {ring_pow
                           (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y p | y |
                          ring_unit
                           (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y}}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN T'
        ==> group_homomorphism
             (s_unit_group k S,
              unit_group(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P)))
             (\c. SND(adele_map k c) P) /\
            ring_homomorphism
             (k,fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (\c. SND(adele_map (k:A ring) c) P)`
  (LABEL_TAC "hom") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (k,fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (\c. SND(adele_map (k:A ring) c) P)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NUMBER_FIELD_ADELE_MAP_COMPONENT THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[s_unit_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`s_unit_group k (S:(A->bool)->bool)`;
      `\P. unit_group(fraction_ring(adic_completion_ring
                                     (ring_of_integers (k:A ring)) P))`;
      `\P c. SND(adele_map (k:A ring) c) P`;
      `\P:A->bool. {ring_pow
                    (fraction_ring(adic_completion_ring
                       (ring_of_integers k) P)) y p | y |
                   ring_unit
                    (fraction_ring(adic_completion_ring
                       (ring_of_integers k) P)) y}`;
      `T':(A->bool)->bool`] SUBGROUP_OF_FAMILY_PREIMAGES) THEN
    REWRITE_TAC[RING_UNIT_POWERS_SUBGROUP] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM S_UNIT_GROUP_POW] THEN ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `SND(adele_map (k:A ring) u) P` THEN
    SUBGOAL_THEN `ring_unit (k:A ring) u` ASSUME_TAC THENL
     [UNDISCH_TAC `(u:A) IN group_carrier(s_unit_group k S)` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT;
                   NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `fraction_ring(adic_completion_ring (ring_of_integers k)
                        (P:A->bool))`;
        `\c. SND(adele_map (k:A ring) c) P`; `u:A`]
        RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o SPECL [`u:A`; `p:num`] o
        MATCH_MP RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]]);;

(* The n-th powers of units are closed under a / b^m.                        *)
let RING_UNIT_POWERS_DIV_POW = prove
 (`!r:A ring n a b m.
        a IN {ring_pow r y n | y | ring_unit r y} /\
        b IN {ring_pow r y n | y | ring_unit r y}
        ==> ring_div r a (ring_pow r b m) IN
            {ring_pow r y n | y | ring_unit r y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`] RING_UNIT_POWERS_SUBGROUP) THEN
  DISCH_TAC THEN REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN
   `ring_mul r a (ring_inv r (ring_pow r b m)) =
    group_mul (unit_group r) a
     (group_inv (unit_group r) (group_pow (unit_group r) (b:A) m))`
  SUBST1_TAC THENL [REWRITE_TAC[UNIT_GROUP; UNIT_GROUP_POW]; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]);;

(* D2: the auxiliary primes T.                                               *)
let NUMBER_FIELD_KUMMER_AUXILIARY_PRIMES = prove
 (`!k:A ring p S a.
        number_field k /\ prime p /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ring_of_num k p IN P ==> P IN S) /\
        a IN group_carrier(s_unit_group k S) /\
        ~(?c. c IN ring_carrier k /\ ring_pow k c p = a)
        ==> ?T'. FINITE T' /\ DISJOINT S T' /\
                 (!P. P IN T'
                      ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})) /\
                 CARD T' + 1 = CARD S + CARD(infinite_places k) /\
                 (!P. P IN T'
                      ==> SND(adele_map k a) P IN
                          {ring_pow
                            (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) y p | y |
                           ring_unit
                            (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) y}) /\
                 (!x. x IN finite_unit_ideles_outside (ring_of_integers k) S
                      ==> ?s. s IN group_carrier(s_unit_group k S) /\
                              !P. P IN T'
                                  ==> ring_div
                                       (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P))
                                       (x P) (SND(adele_map k s) P) IN
                                      {ring_pow
                                        (fraction_ring(adic_completion_ring
                                           (ring_of_integers k) P)) y p | y |
                                       ring_unit
                                        (fraction_ring(adic_completion_ring
                                           (ring_of_integers k) P)) y})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Spr")
   (CONJUNCTS_THEN2 (LABEL_TAC "over") (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "notpow")))))))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ ~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; PRIME_IMP_NZ; PRIME_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a IN ring_carrier k /\ ~(a = ring_0 (k:A ring)) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(P IN S)
         ==> dedekind_valuation (ring_of_integers k,k) I P a = &0)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "aval"))) THENL
   [UNDISCH_TAC `(a:A) IN group_carrier(s_unit_group k S)` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* G = O_S^x, its p-th powers O and <a, O> *)
  SUBGOAL_THEN
   `{ring_pow (k:A ring) u p | u |
     u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}
    subgroup_of s_unit_group k (S:(A->bool)->bool) /\
    ~((a:A) IN
      {ring_pow (k:A ring) u p | u |
       u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}) /\
    group_pow (s_unit_group k S) a p IN
    {ring_pow (k:A ring) u p | u |
     u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `{ring_pow (k:A ring) u p | u |
         u IN group_carrier(s_unit_group k (S:(A->bool)->bool))} =
        IMAGE (\x. group_pow (s_unit_group k S) x p)
              (group_carrier(s_unit_group k (S:(A->bool)->bool)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[S_UNIT_GROUP_POW; SIMPLE_IMAGE]; ALL_TAC] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `s_unit_group k (S:(A->bool)->bool)` THEN
      SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; CARRIER_SUBGROUP_OF;
               ABELIAN_S_UNIT_GROUP];
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
      USE_THEN "notpow" MP_TAC THEN REWRITE_TAC[] THEN
      EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(u:A) IN group_carrier(s_unit_group k S)` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
      REWRITE_TAC[S_UNIT_GROUP_POW; IN_ELIM_THM] THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `1 <= CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(b = 0) ==> 1 <= a + b`) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_INFINITE_PLACES] THEN
    REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (quotient_group
       (subgroup_generated (s_unit_group k S)
         ((a:A) INSERT
          {ring_pow (k:A ring) u p | u |
           u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}))
       {ring_pow (k:A ring) u p | u |
        u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}) HAS_SIZE p`
  (LABEL_TAC "A'") THENL
   [MP_TAC(ISPECL
     [`s_unit_group k (S:(A->bool)->bool)`;
      `{ring_pow (k:A ring) u p | u |
        u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}`;
      `{ring_pow (k:A ring) u p | u |
        u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}`;
      `a:A`; `p:num`; `1`]
      HAS_SIZE_QUOTIENT_SUBGROUP_GENERATED_INSERT_PRIME) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; MULT_CLAUSES; ABELIAN_S_UNIT_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ABELIAN_QUOTIENT_SUBGROUP_IMAGE; SUBSET_REFL;
                 ABELIAN_S_UNIT_GROUP] THEN
    SUBGOAL_THEN
     `IMAGE (right_coset (s_unit_group k S)
              {ring_pow (k:A ring) u p | u |
               u IN group_carrier(s_unit_group k (S:(A->bool)->bool))})
            {ring_pow (k:A ring) u p | u |
             u IN group_carrier(s_unit_group k (S:(A->bool)->bool))} =
      {{ring_pow (k:A ring) u p | u |
        u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}:A->bool}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_SING] THEN
      X_GEN_TAC `c:A->bool` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(y:A) IN group_carrier(s_unit_group k S)` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
          ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
        DISCH_THEN SUBST1_TAC THEN
        EXISTS_TAC `group_id(s_unit_group k (S:(A->bool)->bool))` THEN
        ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN CONV_TAC SYM_CONV THEN
        ASM_SIMP_TAC[IN_SUBGROUP_ID; RIGHT_COSET_EQ_SUBGROUP; GROUP_ID]];
      REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING]];
    ALL_TAC] THEN
  (* the induction *)
  SUBGOAL_THEN
   `!j. j < CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))
        ==> ?T'. FINITE T' /\ CARD T' = j /\ DISJOINT S T' /\
                 (!P. P IN T'
                      ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})) /\
                 (!P. P IN T'
                      ==> SND(adele_map k a) P IN
                          {ring_pow
                            (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) y p | y |
                           ring_unit
                            (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)) y}) /\
                 (!x. x IN finite_unit_ideles_outside (ring_of_integers k) S
                      ==> ?s. s IN group_carrier(s_unit_group k S) /\
                              !P. P IN T'
                                  ==> ring_div
                                       (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P))
                                       (x P) (SND(adele_map k s) P) IN
                                      {ring_pow
                                        (fraction_ring(adic_completion_ring
                                           (ring_of_integers k) P)) y p | y |
                                       ring_unit
                                        (fraction_ring(adic_completion_ring
                                           (ring_of_integers k) P)) y}) /\
                 group_carrier
                  (quotient_group
                    (subgroup_generated (s_unit_group k S)
                      {w:A | w IN group_carrier(s_unit_group k S) /\
                           !P. P IN T'
                               ==> SND(adele_map k w) P IN
                                   {ring_pow
                                     (fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P)) y p | y |
                                    ring_unit
                                     (fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P)) y}})
                    {ring_pow (k:A ring) u p | u |
                     u IN group_carrier(s_unit_group k (S:(A->bool)->bool))})
                 HAS_SIZE p EXP ((CARD S + CARD(infinite_places k)) - j)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `{}:(A->bool)->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; DISJOINT_EMPTY; NOT_IN_EMPTY;
                  SUB_0] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        DISCH_TAC THEN EXISTS_TAC `ring_1(k:A ring)` THEN
        MP_TAC(ISPEC `s_unit_group k (S:(A->bool)->bool)` GROUP_ID) THEN
        ASM_SIMP_TAC[S_UNIT_GROUP];
        ALL_TAC] THEN
      REWRITE_TAC[SET_RULE `{y:A | y IN s} = s`;
                  SUBGROUP_GENERATED_GROUP_CARRIER] THEN
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`; `z:A`]
        NUMBER_FIELD_S_UNITS_MOD_POWERS) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `{P | P IN S /\ prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 (k:A ring)})} = S`
      (fun th -> REWRITE_TAC[th]) THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "ih") THEN DISCH_TAC THEN
    USE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
     [UNDISCH_TAC
       `SUC j < CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `T0:(A->bool)->bool` (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "T0pr") (CONJUNCTS_THEN2 (LABEL_TAC "T0a")
      (CONJUNCTS_THEN2 (LABEL_TAC "surj") (LABEL_TAC "card")))))))) THEN
    (* the subgroups W(T0) and W(P0 INSERT T0) come later; first an x *)
    SUBGOAL_THEN
     `{w:A | w IN group_carrier(s_unit_group k S) /\
           !P. P IN T0
               ==> SND(adele_map k w) P IN
                   {ring_pow
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)) y p | y |
                    ring_unit
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)) y}}
      subgroup_of s_unit_group k S /\
      {ring_pow (k:A ring) u p | u |
       u IN group_carrier(s_unit_group k (S:(A->bool)->bool))} SUBSET
      {w:A | w IN group_carrier(s_unit_group k S) /\
           !P. P IN T0
               ==> SND(adele_map k w) P IN
                   {ring_pow
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)) y p | y |
                    ring_unit
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)) y}}`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC NUMBER_FIELD_S_UNITS_LOCAL_POWERS_SUBGROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{ring_pow (k:A ring) u p | u |
       u IN group_carrier(s_unit_group k (S:(A->bool)->bool))} SUBSET
      group_carrier(subgroup_generated (s_unit_group k S)
                     ((a:A) INSERT
                      {ring_pow (k:A ring) u p | u |
                      u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_CARRIER_SUBGROUP_GENERATED THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?x. x IN {w:A | w IN group_carrier(s_unit_group k S) /\
                    !P. P IN T0
                        ==> SND(adele_map k w) P IN
                            {ring_pow
                              (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P)) y p | y |
                             ring_unit
                              (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P)) y}} /\
          ~(x IN group_carrier(subgroup_generated (s_unit_group k S)
                                ((a:A) INSERT
                                 {ring_pow (k:A ring) u p | u |
                     u IN group_carrier(s_unit_group k (S:(A->bool)->bool))})))`
    (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "xA"))) THENL
     [MATCH_MP_TAC(SET_RULE `~(s SUBSET t) ==> ?x:A. x IN s /\ ~(x IN t)`) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`s_unit_group k (S:(A->bool)->bool)`;
        `{ring_pow (k:A ring) u p | u |
          u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}`;
        `group_carrier(subgroup_generated (s_unit_group k S)
                        ((a:A) INSERT
                         {ring_pow (k:A ring) u p | u |
                     u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}))`]
        ABELIAN_QUOTIENT_SUBGROUP_IMAGE) THEN
      ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP; SUBGROUP_SUBGROUP_GENERATED;
                      SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN
      DISCH_THEN(fun th1 ->
        MP_TAC(ISPECL
         [`s_unit_group k (S:(A->bool)->bool)`;
          `{ring_pow (k:A ring) u p | u |
            u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}`;
          `{w:A | w IN group_carrier(s_unit_group k S) /\
                !P. P IN T0
                    ==> SND(adele_map k w) P IN
                        {ring_pow
                          (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y p | y |
                         ring_unit
                          (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y}}`]
          ABELIAN_QUOTIENT_SUBGROUP_IMAGE) THEN
        ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP] THEN
        DISCH_THEN(fun th2 ->
          USE_THEN "card" (MP_TAC o REWRITE_RULE[th2; HAS_SIZE]) THEN
          USE_THEN "A'" (MP_TAC o REWRITE_RULE[th1; HAS_SIZE]))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cA")) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cW")) THEN
      MATCH_MP_TAC(ARITH_RULE `!a b c:num. b < a /\ a <= c /\ c = b ==> F`) THEN
      EXISTS_TAC `p EXP ((CARD(S:(A->bool)->bool) +
                          CARD(infinite_places(k:A ring))) - j)` THEN
      EXISTS_TAC `p:num` THEN
      EXISTS_TAC
       `CARD(IMAGE (right_coset (s_unit_group k S)
                     {ring_pow (k:A ring) u p | u |
                      u IN group_carrier(s_unit_group k (S:(A->bool)->bool))})
               (group_carrier(subgroup_generated (s_unit_group k S)
                               ((a:A) INSERT
                                {ring_pow (k:A ring) u p | u |
               u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}))))` THEN
      REPEAT CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
        ASM_REWRITE_TAC[LT_EXP] THEN
        UNDISCH_TAC
         `SUC j < CARD(S:(A->bool)->bool) +
                  CARD(infinite_places(k:A ring))` THEN
        ARITH_TAC;
        USE_THEN "cW" (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[IMAGE_SUBSET];
        USE_THEN "cA" ACCEPT_TAC];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xT0")) THEN
    SUBGOAL_THEN
     `x IN ring_carrier k /\ ~(x = ring_0 (k:A ring)) /\
      (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(P IN S)
           ==> dedekind_valuation (ring_of_integers k,k) I P x = &0)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "xval"))) THENL
     [UNDISCH_TAC `(x:A) IN group_carrier(s_unit_group k S)` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    (* C2: a prime P0 outside S u T0 with a a p-th power there, x not *)
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `a:A`; `x:A`;
                   `S UNION T0:(A->bool)->bool`]
      NUMBER_FIELD_KUMMER_SPLIT_NONSPLIT_PRIME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION; IN_UNION] THEN REPEAT CONJ_TAC THENL
       [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[NOT_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`i:num`; `c:A`] THEN STRIP_TAC THEN
        USE_THEN "xA" MP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `~(c = ring_0(k:A ring))` ASSUME_TAC THENL
         [DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC `~(x = ring_0(k:A ring))` THEN
          ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_RZERO; RING_POW];
          ALL_TAC] THEN
        SUBGOAL_THEN `(c:A) IN group_carrier(s_unit_group k S)`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
          X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
          USE_THEN "xval" (MP_TAC o SPEC `P:A->bool`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          USE_THEN "aval" (MP_TAC o SPEC `P:A->bool`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
            is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
          ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
                       RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                       FIELD_IMP_INTEGRAL_DOMAIN] THEN
          REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID; INT_ENTIRE;
                      INT_OF_NUM_EQ] THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
        SUBGOAL_THEN
         `ring_mul k (ring_pow k a i) (ring_pow k c p) =
          group_mul (s_unit_group k S)
           (group_pow (s_unit_group k S) (a:A) i)
           (group_pow (s_unit_group k (S:(A->bool)->bool)) c p)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[S_UNIT_GROUP; S_UNIT_GROUP_POW]; ALL_TAC] THEN
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN
        REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_POW THEN
          REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
          MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN
          ASM_REWRITE_TAC[IN_INSERT];
          MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN
          ASM_SIMP_TAC[GROUP_POW; IN_INSERT; S_UNIT_GROUP_POW] THEN
          DISJ2_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `c:A` THEN
          ASM_REWRITE_TAC[]];
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THENL
         [USE_THEN "Spr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "T0pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        REPEAT STRIP_TAC THEN DISJ1_TAC THEN
        USE_THEN "over" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[DE_MORGAN_THM] THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [USE_THEN "aval" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "xval" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xP0")))))) THEN
    SUBGOAL_THEN `~((P0:A->bool) IN S) /\ ~(P0 IN T0)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k p IN (P0:A->bool))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((P0:A->bool) IN S)` THEN
      REWRITE_TAC[] THEN USE_THEN "over" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `(P0:A->bool) INSERT T0` THEN
    ASM_SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; FORALL_IN_INSERT] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `DISJOINT S (T0:(A->bool)->bool)` THEN
      UNDISCH_TAC `~((P0:A->bool) IN S)` THEN SET_TAC[];
      ALL_TAC] THEN
    (* components of S-units at a finite place *)
    SUBGOAL_THEN
     `!Q c. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
            c IN ring_carrier (k:A ring)
            ==> SND(adele_map k c) Q IN
                ring_carrier(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) Q))`
    (LABEL_TAC "cin") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`]
        NUMBER_FIELD_ADELE_MAP_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `fraction_ring(adic_completion_ring (ring_of_integers k)
                        (Q:A->bool))`;
        `\c. SND(adele_map (k:A ring) c) Q`; `c:A`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q c d n. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
                c IN ring_carrier k /\ d IN ring_carrier k /\
                ~(d = ring_0 (k:A ring))
                ==> SND(adele_map k (ring_mul k c (ring_pow k d n))) Q =
                    ring_mul (fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))
                     (SND(adele_map k c) Q)
                     (ring_pow (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q))
                       (SND(adele_map k d) Q) n) /\
                    SND(adele_map k
                         (ring_mul k c (ring_inv k (ring_pow k d n)))) Q =
                    ring_div (fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))
                     (SND(adele_map k c) Q)
                     (ring_pow (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q))
                       (SND(adele_map k d) Q) n)`
    (LABEL_TAC "cmul") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`]
        NUMBER_FIELD_ADELE_MAP_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit k (ring_pow k (d:A) n)` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                     BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th);
                     BETA_RULE(MATCH_MP RING_HOMOMORPHISM_INV th);
                     RING_POW; RING_INV; ring_div]);
      ALL_TAC] THEN
    (* surjectivity at P0 INSERT T0: adjust s0 by x^m *)
    CONJ_TAC THENL
     [X_GEN_TAC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `S:(A->bool)->bool`;
                     `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (LABEL_TAC "yunit" o CONJUNCT2 o
         REWRITE_RULE[cartesian_product; IN_ELIM_THM; RING_OF_INTEGERS])
        (LABEL_TAC "yloc" o REWRITE_RULE[RING_OF_INTEGERS])) THEN
      USE_THEN "surj" (MP_TAC o SPEC
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `s0:A`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0"))) THEN
      SUBGOAL_THEN `(s0:A) IN ring_carrier k /\ ~(s0 = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(s0:A) IN group_carrier(s_unit_group k S)` THEN
        ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `p:num`; `P0:A->bool`;
        `ring_div (fraction_ring(adic_completion_ring (ring_of_integers k) P0))
          ((y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P0)
          (SND(adele_map k (s0:A)) P0)`;
        `SND(adele_map k (x:A)) P0`]
        NUMBER_FIELD_ADIC_UNITS_MOD_POWERS_GENERATOR) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "yloc" (MP_TAC o SPEC `P0:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `s0:A`;
                       `P0:A->bool`] NUMBER_FIELD_S_UNIT_ADIC_UNIT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `x:A`;
                       `P0:A->bool`] NUMBER_FIELD_S_UNIT_ADIC_UNIT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        ASM_SIMP_TAC[NUMBER_FIELD_ADIC_UNIT_DIV];
        DISCH_THEN(X_CHOOSE_TAC `m:num`)] THEN
      EXISTS_TAC `ring_mul k (s0:A) (ring_pow k x m)` THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `ring_mul k (s0:A) (ring_pow k x m) =
          group_mul (s_unit_group k S) s0
           (group_pow (s_unit_group k (S:(A->bool)->bool)) x m)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[S_UNIT_GROUP; S_UNIT_GROUP_POW];
          ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]];
        ALL_TAC] THEN
      USE_THEN "cmul" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "cin" (fun th -> ASM_SIMP_TAC[RING_DIV_DIV_MUL; th; RING_POW;
                                             RING_UNIT_IN_CARRIER]) THEN
      X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 (k:A ring)})`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "T0pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`fraction_ring(adic_completion_ring (ring_of_integers k)
                        (Q:A->bool))`;
        `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q`;
        `SND(adele_map k (s0:A)) Q`;
        `ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k)
                                  (Q:A->bool)))
                  (SND(adele_map k (x:A)) Q) m`] RING_DIV_DIV_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POW; RING_UNIT_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_UNIT_POWERS_DIV_POW THEN CONJ_TAC THENL
       [USE_THEN "s0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "xT0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    (* [W(P0 INSERT T0) : O] = p^(s - SUC j) *)
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
                   `(P0:A->bool) INSERT T0`; `p:num`]
      NUMBER_FIELD_S_UNITS_LOCAL_POWERS_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_IN_INSERT];
      REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated (s_unit_group k S)
        ((x:A) INSERT
         {w:A | w IN group_carrier(s_unit_group k S) /\
              SND(adele_map k w) P0 IN
              {ring_pow
                (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P0)) y p | y |
               ring_unit
                (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P0)) y} /\
              (!P. P IN T0
                   ==> SND(adele_map k w) P IN
                       {ring_pow
                         (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y p | y |
                        ring_unit
                         (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y})})) =
      {w:A | w IN group_carrier(s_unit_group k S) /\
           !P. P IN T0
               ==> SND(adele_map k w) P IN
                   {ring_pow
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)) y p | y |
                    ring_unit
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)) y}}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
        ASM_REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
         [GEN_REWRITE_TAC I [IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:A` THEN
      GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wT0")) THEN
      SUBGOAL_THEN `(w:A) IN ring_carrier k /\ ~(w = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(w:A) IN group_carrier(s_unit_group k S)` THEN
        ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`; `P0:A->bool`;
                     `SND(adele_map k (w:A)) P0`;
                     `SND(adele_map k (x:A)) P0`]
        NUMBER_FIELD_ADIC_UNITS_MOD_POWERS_GENERATOR) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC NUMBER_FIELD_S_UNIT_ADIC_UNIT THEN
          EXISTS_TAC `S:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC NUMBER_FIELD_S_UNIT_ADIC_UNIT THEN
          EXISTS_TAC `S:(A->bool)->bool` THEN ASM_REWRITE_TAC[]];
        DISCH_THEN(X_CHOOSE_TAC `m:num`)] THEN
      SUBGOAL_THEN `ring_unit k (ring_pow k (x:A) m)` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k (w:A) (ring_inv k (ring_pow k x m)) IN
        group_carrier(s_unit_group k S)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_mul k (w:A) (ring_inv k (ring_pow k x m)) =
          group_mul (s_unit_group k S) w
           (group_inv (s_unit_group k S)
             (group_pow (s_unit_group k (S:(A->bool)->bool)) x m))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[S_UNIT_GROUP; S_UNIT_GROUP_POW];
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `w = group_mul (s_unit_group k S)
             (ring_mul k w (ring_inv k (ring_pow k x m)))
             (group_pow (s_unit_group k (S:(A->bool)->bool)) (x:A) m)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[S_UNIT_GROUP; S_UNIT_GROUP_POW] THEN
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_POW;
                     RING_MUL_LINV; RING_MUL_RID];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT] THEN DISJ2_TAC THEN
        GEN_REWRITE_TAC I [IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "cmul" (fun th -> ASM_SIMP_TAC[th]) THEN
        X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_UNIT_POWERS_DIV_POW THEN CONJ_TAC THENL
         [USE_THEN "wT0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "xT0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC IN_SUBGROUP_POW THEN
        REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
        MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `subgroup_generated (s_unit_group k S)
        ((x:A) INSERT
         {w:A | w IN group_carrier(s_unit_group k S) /\
              SND(adele_map k w) P0 IN
              {ring_pow
                (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P0)) y p | y |
               ring_unit
                (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P0)) y} /\
              (!P. P IN T0
                   ==> SND(adele_map k w) P IN
                       {ring_pow
                         (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y p | y |
                        ring_unit
                         (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y})}) =
      subgroup_generated (s_unit_group k S)
       {w:A | w IN group_carrier(s_unit_group k S) /\
            !P. P IN T0
                ==> SND(adele_map k w) P IN
                    {ring_pow
                      (fraction_ring(adic_completion_ring
                         (ring_of_integers k) P)) y p | y |
                     ring_unit
                      (fraction_ring(adic_completion_ring
                         (ring_of_integers k) P)) y}}`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(quotient_group
        (subgroup_generated (s_unit_group k S)
          {w:A | w IN group_carrier(s_unit_group k S) /\
               SND(adele_map k w) P0 IN
               {ring_pow
                 (fraction_ring(adic_completion_ring
                    (ring_of_integers k) P0)) y p | y |
                ring_unit
                 (fraction_ring(adic_completion_ring
                    (ring_of_integers k) P0)) y} /\
               (!P. P IN T0
                    ==> SND(adele_map k w) P IN
                        {ring_pow
                          (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y p | y |
                         ring_unit
                          (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y})})
        {ring_pow (k:A ring) u p | u |
         u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`s_unit_group k (S:(A->bool)->bool)`;
        `{ring_pow (k:A ring) u p | u |
          u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}`;
        `{w:A | w IN group_carrier(s_unit_group k S) /\
              SND(adele_map k w) P0 IN
              {ring_pow
                (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P0)) y p | y |
               ring_unit
                (fraction_ring(adic_completion_ring
                   (ring_of_integers k) P0)) y} /\
              (!P. P IN T0
                   ==> SND(adele_map k w) P IN
                       {ring_pow
                         (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y p | y |
                        ring_unit
                         (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)) y})}`]
        ABELIAN_QUOTIENT_SUBGROUP_IMAGE) THEN
      ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (right_coset (s_unit_group k S)
                {ring_pow (k:A ring) u p | u |
                 u IN group_carrier(s_unit_group k (S:(A->bool)->bool))})
              {w:A | w IN group_carrier(s_unit_group k S) /\
                   !P. P IN T0
                       ==> SND(adele_map k w) P IN
                           {ring_pow
                             (fraction_ring(adic_completion_ring
                                (ring_of_integers k) P)) y p | y |
                            ring_unit
                             (fraction_ring(adic_completion_ring
                                (ring_of_integers k) P)) y}}` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`s_unit_group k (S:(A->bool)->bool)`;
          `{ring_pow (k:A ring) u p | u |
            u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}`;
          `{w:A | w IN group_carrier(s_unit_group k S) /\
                !P. P IN T0
                    ==> SND(adele_map k w) P IN
                        {ring_pow
                          (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y p | y |
                         ring_unit
                          (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) y}}`]
          ABELIAN_QUOTIENT_SUBGROUP_IMAGE) THEN
        ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "card" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE]);
        MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s_unit_group k (S:(A->bool)->bool)`;
      `{ring_pow (k:A ring) u p | u |
        u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}`;
      `{w:A | w IN group_carrier(s_unit_group k S) /\
            SND(adele_map k w) P0 IN
            {ring_pow
              (fraction_ring(adic_completion_ring
                 (ring_of_integers k) P0)) y p | y |
             ring_unit
              (fraction_ring(adic_completion_ring
                 (ring_of_integers k) P0)) y} /\
            (!P. P IN T0
                 ==> SND(adele_map k w) P IN
                     {ring_pow
                       (fraction_ring(adic_completion_ring
                          (ring_of_integers k) P)) y p | y |
                      ring_unit
                       (fraction_ring(adic_completion_ring
                          (ring_of_integers k) P)) y})}`;
      `x:A`; `p:num`;
      `CARD(group_carrier(quotient_group
         (subgroup_generated (s_unit_group k S)
           {w:A | w IN group_carrier(s_unit_group k S) /\
                SND(adele_map k w) P0 IN
                {ring_pow
                  (fraction_ring(adic_completion_ring
                     (ring_of_integers k) P0)) y p | y |
                 ring_unit
                  (fraction_ring(adic_completion_ring
                     (ring_of_integers k) P0)) y} /\
                (!P. P IN T0
                     ==> SND(adele_map k w) P IN
                         {ring_pow
                           (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y p | y |
                          ring_unit
                           (fraction_ring(adic_completion_ring
                              (ring_of_integers k) P)) y})})
         {ring_pow (k:A ring) u p | u |
          u IN group_carrier(s_unit_group k (S:(A->bool)->bool))}))`]
      HAS_SIZE_QUOTIENT_SUBGROUP_GENERATED_INSERT_PRIME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP; HAS_SIZE] THEN CONJ_TAC THENL
       [REWRITE_TAC[S_UNIT_GROUP_POW; IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN
        ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC RAND_CONV [IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[HAS_SIZE]) THEN
    USE_THEN "card" (fun th ->
      REWRITE_TAC[CONJUNCT2(REWRITE_RULE[HAS_SIZE] th)]) THEN
    SUBGOAL_THEN
     `(CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))) - j =
      SUC((CARD S + CARD(infinite_places k)) - SUC j)`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `SUC j < CARD(S:(A->bool)->bool) +
                CARD(infinite_places(k:A ring))` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXP] THEN ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[HAS_SIZE];
    ALL_TAC] THEN
  (* conclusion at j = s - 1 *)
  DISCH_THEN(MP_TAC o SPEC
   `(CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))) - 1`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `1 <= CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `T':(A->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `1 <= CARD(S:(A->bool)->bool) + CARD(infinite_places(k:A ring))` THEN
  ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* D4: the Kummer norm index.                                                *)
(* ------------------------------------------------------------------------- *)

(* D4: for l = k(b), b^p in h(k), b not in h(k) and mu_p in k, the norm      *)
(* index is finite and divides p.                                            *)
let NUMBER_FIELD_KUMMER_NORM_INDEX = prove
 (`!k:A ring l:B ring h p a b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime p /\ (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier l /\ ring_pow l b p = h a /\
        ~(b IN IMAGE h (ring_carrier k)) /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION {b}) = l
        ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) /\
            CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) divides p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B) /\
    ~(p = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; PRIME_IMP_NZ] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  (* a is not a p-th power in k, since b is not in h(k) *)
  SUBGOAL_THEN `~(?c. c IN ring_carrier k /\ ring_pow k c p = (a:A))`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~((b:B) IN IMAGE (h:A->B) (ring_carrier k))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(c = ring_0(k:A ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow k (ring_0 k) p = (a:A)` THEN
      ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit l ((h:A->B) c) /\ ring_unit l (h a) /\ h c IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:num`]
      FIELD_EXTENSION_ROOTS_OF_UNITY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mul l b (ring_inv l ((h:A->B) c))`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW
        (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th))]) THEN
      ASM_SIMP_TAC[RING_MUL_RINV];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul k (w:A) c` THEN ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(h:A->B) w`)) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  (* S: the class group primes, the primes over p and those of a *)
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_CLASS_GROUP_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S0:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `S = S0 UNION
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             (ring_of_num k p IN P \/
              ~(dedekind_valuation (ring_of_integers k,k) I P (a:A) =
                &0))}` THEN
  SUBGOAL_THEN
   `FINITE(S:(A->bool)->bool) /\
    (!P. P IN S
         ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ring_of_num k p IN P ==> P IN S) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(P IN S)
         ==> dedekind_valuation (ring_of_integers k,k) I P a = &0) /\
    (!c. c IN group_carrier(class_group(ring_of_integers k))
         ==> ?j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                 ideal_class (ring_of_integers k) j = c /\
                 !v. prime_ideal (ring_of_integers k) v /\
                     ~(v = {ring_0 k}) /\ j SUBSET v
                     ==> v IN S)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FINITE_UNION; IN_UNION; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{P | prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P} UNION
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(dedekind_valuation (ring_of_integers k,k) I P (a:A) = &0)}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNION] THEN
        ASM_SIMP_TAC[NUMBER_FIELD_PRIME_DECOMPOSITION_Q;
                     NUMBER_FIELD_PRODUCT_FORMULA];
        REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]];
      ASM_SMT_TAC[];
      MESON_TAC[];
      MESON_TAC[];
      X_GEN_TAC `c:(A->bool)->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:(A->bool)->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `class_group(ring_of_integers (k:A ring))`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN group_carrier(s_unit_group k S)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  (* D2, then D4 given T' *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `S:(A->bool)->bool`; `a:A`]
    NUMBER_FIELD_KUMMER_AUXILIARY_PRIMES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `T':(A->bool)->bool` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC NUMBER_FIELD_KUMMER_NORM_INDEX_BOX THEN
  MAP_EVERY EXISTS_TAC
   [`S:(A->bool)->bool`; `T':(A->bool)->bool`; `a:A`; `b:B`] THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SMT_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* E2: the second inequality in prime degree.                                *)
(* ------------------------------------------------------------------------- *)

(* E2: for l/k Galois of prime degree p, the norm index is finite and        *)
(* divides p.                                                                *)
let NUMBER_FIELD_NORM_INDEX_PRIME_DEGREE = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime p /\ extension_degree(k,l) h = p
        ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) /\
            CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) divides p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ~(p = 0) /\ 1 < p /\
    ring_monomorphism(k,l) (h:A->B) /\ ring_char(l:B ring) = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; PRIME_IMP_NZ] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ASM_MESON_TAC[number_field]];
    ALL_TAC] THEN
  (* an algebraic closure c of l with a primitive p-th root of unity *)
  MP_TAC(ISPEC `l:B ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B#num)ring` (X_CHOOSE_THEN `g:B->B#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field_extension(l,c) (g:B->B#num) /\ ring_homomorphism(l,c) g /\
    ring_monomorphism(l,c) g /\ field c /\ ring_char c = 0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r /\ s /\ t)
                       ==> p /\ q /\ r /\ s /\ t`) THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ASM_MESON_TAC[field_extension];
      ASM_SMT_TAC[field_extension];
      ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:(B#num)ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `zr:B#num` STRIP_ASSUME_TAC)) THEN
  (* the subfields of c: e0 = g(h(k)) and m = g(l) *)
  SUBGOAL_THEN
   `ring_homomorphism(k,c) ((g:B->B#num) o (h:A->B)) /\
    ring_monomorphism(k,c) (g o h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k,c) ((g:B->B#num) o (h:A->B))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((g:B->B#num) o (h:A->B)) (ring_carrier k) SUBSET
    IMAGE g (ring_carrier l)`
  MP_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
    SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(g:B->B#num) o (h:A->B)`; `k:A ring`; `c:(B#num)ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  MP_TAC(ISPECL [`g:B->B#num`; `l:B ring`; `c:(B#num)ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  MP_TAC(ISPECL [`h:A->B`; `g:B->B#num`; `k:A ring`; `l:B ring`;
                 `c:(B#num)ring`] GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`h:A->B`; `g:B->B#num`; `k:A ring`; `l:B ring`;
                 `c:(B#num)ring`] FINITE_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  ABBREV_TAC `e0 = IMAGE ((g:B->B#num) o (h:A->B)) (ring_carrier k)` THEN
  ABBREV_TAC `m = IMAGE (g:B->B#num) (ring_carrier l)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated c (e0:B#num->bool)) = e0 /\
    ring_carrier(subfield_generated c (m:B#num->bool)) = m /\
    e0 SUBSET ring_carrier c /\ m SUBSET ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  (* l/k as e0 SUBSET m: Galois of degree p *)
  MP_TAC(ISPECL [`(g:B->B#num) o (h:A->B)`; `I:B#num->B#num`; `k:A ring`;
                 `subfield_generated c (e0:B#num->bool)`;
                 `subfield_generated c (m:B#num->bool)`]
    GALOIS_EXTENSION_EQ_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  (* k(zr) = t over e0: finite, Galois, degree < p *)
  MP_TAC(ISPECL [`c:(B#num)ring`; `e0:B#num->bool`; `zr:B#num`; `p:num`]
    EXTENSION_DEGREE_ROOT_OF_UNITY_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM(ISPECL [`c:(B#num)ring`; `(zr:B#num) INSERT e0`]
    SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED)] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated c ((zr:B#num) INSERT e0)) subfield_of c /\
    e0 SUBSET ring_carrier(subfield_generated c ((zr:B#num) INSERT e0)) /\
    zr IN ring_carrier(subfield_generated c ((zr:B#num) INSERT e0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `(zr:B#num) INSERT e0` THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_REWRITE_TAC[INSERT_SUBSET];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = ring_carrier(subfield_generated c ((zr:B#num) INSERT e0))` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  (* the compositum e' = m t over k' = t *)
  MP_TAC(ISPECL [`c:(B#num)ring`; `e0:B#num->bool`; `m:B#num->bool`;
                 `t:B#num->bool`; `p:num`] GALOIS_COMPOSITUM_PRIME_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[DIVIDES_LE; NOT_LE]
     `!d. d < p /\ ~(d = 0) ==> ~(p divides d)`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `field_extension(subfield_generated c (e0:B#num->bool),
                      subfield_generated c (t:B#num->bool)) I`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
      ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0]];
    STRIP_TAC] THEN
  (* k' = <t> contains mu_p; e' = <m u t> = k'(b) by Kummer theory *)
  SUBGOAL_THEN
   `ring_order (subfield_generated c (t:B#num->bool)) zr = p /\
    zr IN ring_carrier(subfield_generated c t) /\
    field(subfield_generated c t) /\
    field(subfield_generated c ((m:B#num->bool) UNION t)) /\
    ring_carrier(subfield_generated c t) = t /\
    t SUBSET ring_carrier(subfield_generated c (m UNION t)) /\
    m SUBSET ring_carrier(subfield_generated c (m UNION t))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 RING_ORDER_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:B#num->bool) UNION t SUBSET u ==> t SUBSET u /\ s SUBSET u`) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier(subfield_generated c (t:B#num->bool)) /\
         ring_pow (subfield_generated c t) y p =
         ring_1 (subfield_generated c t)} HAS_SIZE p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated c (t:B#num->bool)`; `zr:B#num`;
                   `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated c (t:B#num->bool),
                    subfield_generated c ((m:B#num->bool) UNION t)) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B#num->B#num`; `subfield_generated c (t:B#num->bool)`;
                 `subfield_generated c ((m:B#num->bool) UNION t)`; `p:num`]
    KUMMER_CYCLIC_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `CARD(group_carrier(galois_group
       (subfield_generated c (t:B#num->bool),
        subfield_generated c ((m:B#num->bool) UNION t)) I)) = p`
    (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
     [ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD]; ALL_TAC] THEN
    MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP];
    REWRITE_TAC[IMAGE_I] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B#num` STRIP_ASSUME_TAC)] THEN
  (* b is not in k' *)
  SUBGOAL_THEN `~((b:B#num) IN t)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `subfield_generated c ((m:B#num->bool) UNION t) =
      subfield_generated c t`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `(b:B#num) INSERT t`)) (lhs(concl th)))) THEN
      ASM_SIMP_TAC[SET_RULE `(b:B#num) IN t ==> b INSERT t = t`;
                   SUBFIELD_GENERATED_IDEMPOT_GEN];
      ALL_TAC] THEN
    UNDISCH_TAC
     `extension_degree(subfield_generated c (t:B#num->bool),
                       subfield_generated c ((m:B#num->bool) UNION t)) I =
      p` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[EXTENSION_DEGREE_ISOMORPHISM; RING_ISOMORPHISM_I] THEN
    ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  (* number fields k' and e', and the maps of the square *)
  SUBGOAL_THEN
   `field_extension(k,subfield_generated c (t:B#num->bool))
                   ((g:B->B#num) o (h:A->B)) /\
    field_extension(l,subfield_generated c ((m:B#num->bool) UNION t))
                   (g:B->B#num)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B#num->B#num`; `(g:B->B#num) o (h:A->B)`;
                 `subfield_generated c (e0:B#num->bool)`; `k:A ring`;
                 `subfield_generated c (t:B#num->bool)`]
    GALOIS_EXTENSION_EQ_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated c (t:B#num->bool)) /\
    number_field(subfield_generated c ((m:B#num->bool) UNION t))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`(g:B->B#num) o (h:A->B)`; `k:A ring`;
                     `subfield_generated c (t:B#num->bool)`]
        PRIME_SUBFIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
      ASM_SIMP_TAC[number_field];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`I:B#num->B#num`; `subfield_generated c (t:B#num->bool)`;
                     `subfield_generated c ((m:B#num->bool) UNION t)`]
        PRIME_SUBFIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
      ASM_SIMP_TAC[number_field]];
    ALL_TAC] THEN
  (* D4 for e'/k' *)
  MP_TAC(ISPECL [`subfield_generated c (t:B#num->bool)`;
                 `subfield_generated c ((m:B#num->bool) UNION t)`;
                 `I:B#num->B#num`; `p:num`;
                 `ring_pow c (b:B#num) p`; `b:B#num`]
    NUMBER_FIELD_KUMMER_NORM_INDEX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; IMAGE_I;
                 RING_POW_SUBFIELD_GENERATED; I_THM] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `zr:B#num` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `ring_pow (subfield_generated c ((m:B#num->bool) UNION t))
                    b p IN t` THEN
      REWRITE_TAC[RING_POW_SUBFIELD_GENERATED];
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `b = ring_0(c:(B#num)ring)` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[FIELD_POW_EQ_0; RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                      SUBSET];
        UNDISCH_TAC `~(ring_0 c IN (t:B#num->bool))` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBFIELD_0 THEN ASM_REWRITE_TAC[]];
      ONCE_REWRITE_TAC[SET_RULE `s UNION {b:B#num} = b INSERT s`] THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  (* the descent *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                 `subfield_generated c (t:B#num->bool)`;
                 `subfield_generated c ((m:B#num->bool) UNION t)`;
                 `h:A->B`; `(g:B->B#num) o (h:A->B)`; `g:B->B#num`;
                 `I:B#num->B#num`] NUMBER_FIELD_NORM_INDEX_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; I_O_ID] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `field_extension(subfield_generated c (e0:B#num->bool),
                      subfield_generated c (t:B#num->bool)) I`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
      ASM_SIMP_TAC[LT_NZ; EXTENSION_DEGREE_EQ_0]];
    ASM_SMT_TAC[DIVIDES_TRANS]]);;
