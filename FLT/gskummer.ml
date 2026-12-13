(* ========================================================================= *)
(* Kummer theory for the Galois groups G_S(L) of the maximal extension Q_S   *)
(* of Q unramified outside a finite set S of primes containing p, the input  *)
(* to the global Euler characteristic (gseuler.ml) and to the reciprocity    *)
(* sequence (gsreciprocity.ml). The setting is that of CFT_S_UNIT_BRAUER and *)
(* gsbase: k = Qbar, an algebraically closed field of characteristic 0 and   *)
(* Galois over its prime field Q0; S a set of nonzero primes of the integers *)
(* of Q0; Q_S = maximal_unramified_outside (Q0,k) I S; and L =               *)
(* subfield_generated k e a number field inside Q_S. This part has generic   *)
(* lemmas for profinite groups (Kummer sequences, and restriction in degrees *)
(* 1 and 2), a reduction lemma for finite modules over groups of order prime *)
(* to p, the module E of S-units of Q_S, the finiteness of H^1(G_S(L), E),   *)
(* the lemmas for the finiteness of H^2(G_S(L), mu_p) and for the finiteness *)
(* of H^2(G_S, M) for finite modules M of exponent p, which are proved in    *)
(* FLT/gseuler.ml behind the reciprocity law; and, for the vanishing of      *)
(* H^3, the injectivity on p^m-torsion of H^2(G_S(L), E) -> H^2(G_S(L),      *)
(* Q_S^x) (inj_m) and the vanishing of H^3(G_S(L), mu_p) given its two       *)
(* inputs; and the vanishing of H^3 reduced to the levels: H^3(G_S, M) = 0   *)
(* for finite modules M of exponent p when H^3(G_S(e), mu_p) = 0 at every    *)
(* level e inside Q_S containing mu_p. It also has local-global              *)
(* compatibilities of the localization maps used for Brauer reciprocity, by  *)
(* brauer_reciprocity.ml and by gssurjm.ml, which proves surj_m and          *)
(* LOCAL_IMAGE on top of this file. The Kummer-Brauer sequence, the inputs   *)
(* of the vanishing of H^3(G_S(L), mu_p) and the global consequences follow  *)
(* in later parts.                                                           *)
(*                                                                           *)
(* Kummer sequences. If x |-> x^n is onto on a discrete module M, the Kummer *)
(* sequence 0 -> mu_n -> M -> M -> 0 of kummer.ml (kummer_roots M n,         *)
(* KUMMER_SHORT_EXACT_SEQUENCE) cuts the long exact sequence of continuous   *)
(* cohomology (GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) into short   *)
(* exact sequences 0 -> H^i(M)/n -> H^(i+1)(mu_n) -> H^(i+1)(M)[n] -> 0      *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_KUMMER_SEQUENCE): the image of H^(i+1)(mu_n) *)
(* in H^(i+1)(M) is the n-torsion, the connecting map on H^i(M) has kernel   *)
(* the n-th powers, and its image is the kernel of H^(i+1)(mu_n) ->          *)
(* H^(i+1)(M). The map induced by x |-> x^n is the n-th power on cohomology  *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_MAP_POW). kummer.ml's                        *)
(* GROUP_CONTINUOUS_COHOMOLOGY_2_KUMMER is the case i = 1 with H^1(M)        *)
(* trivial.                                                                  *)
(*                                                                           *)
(* Restriction to an open normal subgroup. For N open and normal in G with   *)
(* index a unit of the coefficient ring and M finite, restriction H^1(G,M)   *)
(* -> H^1(N,M) is injective with image the classes fixed by the conjugation  *)
(* action of G (GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANTS).          *)
(* Injectivity is GROUP_CONTINUOUS_RESTRICTION_INJECTIVE (corestriction      *)
(* after restriction is the index); the image is the invariants by           *)
(* inflation-restriction (GROUP_CONTINUOUS_RESTRICTION_1_INVARIANT and       *)
(* _INVARIANT_SURJECTIVE) because H^2 of the finite quotient G/N is trivial: *)
(* it is the discrete cohomology (GROUP_CONTINUOUS_COHOMOLOGY_FINITE),       *)
(* killed by the unit |G/N| (TRIVIAL_GROUP_COHOMOLOGY_UNIT_CARD).            *)
(*                                                                           *)
(* Restriction in degree 2. For a finite coefficient ring r, N open and      *)
(* normal in G with index a unit of r, and any discrete M, restriction       *)
(* H^2(G,M) -> H^2(N,M) is injective with image the classes fixed by the     *)
(* conjugation action of G                                                   *)
(* (GROUP_CONTINUOUS_RESTRICTION_2_COPRIME_INVARIANTS). The route is         *)
(* dimension shifting along the coinduced sequence 0 -> M -> C -> C/M -> 0   *)
(* (GROUP_CONTINUOUS_COINDUCED_SHORT_EXACT). C is acyclic for G              *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_CONTINUOUS_COINDUCED) and for every  *)
(* open subgroup N                                                           *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_CONTINUOUS_COINDUCED_OPEN:           *)
(* restricted to N, C is isomorphic to the module coinduced from N with      *)
(* values in the product of copies of M over the left cosets of N). So the   *)
(* connecting maps are isomorphisms over G and over N, and they commute with *)
(* restriction and with the conjugation action                               *)
(* (GROUP_CONTINUOUS_CONNECTING_MAP_COMPATIBLE). Hence if the image of       *)
(* restriction is the invariants in degree n for C/M, it is so in degree n + *)
(* 1 for M (GROUP_CONTINUOUS_RESTRICTION_INVARIANTS_DIMENSION_SHIFT, stated  *)
(* for any short exact sequence whose middle term is acyclic in degrees n    *)
(* and n + 1 over G and over N). Degree 1 for C/M, which is infinite, uses   *)
(* the finiteness of r: a class of H^1(N,M) fixed by G comes from a finite   *)
(* G-submodule (FINITE_GROUP_SUBMODULE_SUPERSET, from FINITE_MODULE_SPAN and *)
(* FINITE_DISCRETE_GROUP_MODULE_ORBIT) that holds the values of a cocycle    *)
(* and of the conjugation witnesses at coset representatives, and there the  *)
(* finite case applies                                                       *)
(* (GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANT_SURJECTIVE_FINITE_RING  *)
(* and GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANTS_FINITE_RING). Only  *)
(* degrees 1 and 2 are used; a fixed higher degree is one more instance of   *)
(* the shift. Each shift changes the HOL type of the module, so no statement *)
(* for all n is made.                                                        *)
(*                                                                           *)
(* The S-units of Q_S. E is the union of the S-unit groups of                *)
(* subfield_generated k e' over the finite Galois subfields e' of k inside   *)
(* Q_S, with S read at e' as the primes of its integers that contain a       *)
(* member of S; with the subgroup it generates in unit_group Q_S and zpow it *)
(* is exactly the module of CFT_S_UNIT_BRAUER. For L inside Q_S, E is a      *)
(* subgroup of the units of Q_S and a discrete G_S(L)-module whose           *)
(* invariants are the S-units of L, p-th powers are onto on E, and the       *)
(* kernel of the p-th power on E is mu_p of k                                *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS).                                *)
(*                                                                           *)
(* The S-unit groups of number fields e SUBSET e' agree on e                 *)
(* (S_UNIT_GROUP_SUBFIELD: valuations multiply by ramification indices, and  *)
(* every prime of e lies below one of e'). So E is a directed union: two     *)
(* levels lie in their compositum, which is unramified outside S             *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND), and every number field inside   *)
(* Q_S lies in a finite Galois one                                           *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_SUPERSET). Hence E is a         *)
(* subgroup of the units of Q_S                                              *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBGROUP) that meets L in the S-units *)
(* of L (MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBFIELD). Galois automorphisms  *)
(* permute the primes above S (GALOIS_GROUP_PRIMES_ABOVE_IMAGE) and so       *)
(* preserve S-units (S_UNIT_GROUP_GALOIS_IMAGE, from                         *)
(* GROUP_MODULE_S_UNIT_GROUP_GALOIS; QBAR_S_UNIT_GROUP_CONJUGATE and         *)
(* MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_GALOIS for automorphisms of k and of   *)
(* Q_S). So E is a Galois submodule of the discrete module of units of Q_S,  *)
(* hence discrete, and its invariants come from those of the units           *)
(* (GROUP_INVARIANTS_GALOIS_UNIT_GROUP).                                     *)
(*                                                                           *)
(* Kummer roots of S-units (QBAR_KUMMER_ROOT_S_UNIT). Let u be an S-unit of  *)
(* a finite Galois e inside Q_S, all of whose conjugates are S-units of e,   *)
(* and alpha^p = u. The compositum e' of e with the Galois orbit of alpha is *)
(* finite Galois (FINITE_GALOIS_SUBFIELDS_ORBIT_COMPOSITUM). At a prime P    *)
(* not in S, an element of the inertia group of e' over Q fixes e            *)
(* (INERTIA_GROUP_UNRAMIFIED_SUBFIELD), so lies in the inertia group of e'   *)
(* over e, which is trivial by NUMBER_FIELD_KUMMER_INERTIA_GROUP             *)
(* (kummerfinite.ml): the radicands are the conjugates of u, which are units *)
(* at the prime of e below, and p is not in P because (p) is in S. So e' is  *)
(* unramified outside S and lies in Q_S, and alpha is an S-unit of e' since  *)
(* alpha^p = u is one. Over the algebraically closed k this gives the        *)
(* surjectivity of p-th powers on E                                          *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT) and, with u = 1, that mu_p lies *)
(* in E.                                                                     *)
(*                                                                           *)
(* Kummer roots of elements with valuations divisible by p^m. If u is a      *)
(* nonzero element of a finite Galois level inside Q_S whose valuations at   *)
(* the primes outside S are divisible by p^m, every p^m-th root of u lies in *)
(* Q_S (QBAR_KUMMER_ROOT_DIVIDES). The prime case, a local lemma of the      *)
(* proof, is QBAR_KUMMER_ROOT_S_UNIT for non-units: the conjugates of u have *)
(* the same property (GALOIS_GROUP_DEDEKIND_VALUATION_DIVIDES_IMAGE), and    *)
(* the inertia criterion holds for radicands whose valuation at P is         *)
(* divisible by p, not only for units at P                                   *)
(* (NUMBER_FIELD_KUMMER_INERTIA_GROUP_DIVIDES). The step from p^m to         *)
(* p^(m+1): for a p^(m+1)-th root a of u, b = a^(p^m) has b^p = u, so b lies *)
(* in Q_S by the prime case, and at a common finite Galois level its         *)
(* valuations outside S are those of u divided by p (the valuation transfer  *)
(* MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD, which the theorem *)
(* therefore follows in the file, ahead of its first user                    *)
(* MAXIMAL_UNRAMIFIED_OUTSIDE_DIVISOR_CLASS_KUMMER_ROOT).                    *)
(*                                                                           *)
(* Reduction of finite modules. If G is finite of order prime to p and A is  *)
(* a finite Z[G]-module, A/pA and its p-torsion A[p] are isomorphic          *)
(* F_p[G]-modules (GROUP_MODULE_REDUCTION_FINITE_COPRIME;                    *)
(* Library/representations.ml's GROUP_MODULE_REDUCTION_CYCLIC is the case of *)
(* a cyclic A, for any G). The submodule form                                *)
(* GROUP_SUBMODULE_REDUCTION_FINITE_COPRIME is proved by strong induction on *)
(* the order. If A[p] = 0 then pA = A and both sides are trivial. Otherwise  *)
(* B = pA is smaller, and with Q the image of A[p] in A/pA the sequences 0   *)
(* -> B[p] -> A[p] -> Q -> 0 and 0 -> Q -> A/pA -> B/pB -> 0 (the second map *)
(* is multiplication by p) split equivariantly over F_p                      *)
(* (Library/representations.ml's GROUP_MODULE_SHORT_EXACT_SPLIT), so B[p] ~  *)
(* B/pB gives A[p] ~ A/pA. Subquotients killed by p are F_p[G]-modules       *)
(* (GROUP_SUBMODULE_QUOTIENT_INTEGER_MOD_RING,                               *)
(* GROUP_SUBMODULE_INTEGER_MOD_RING_KILLED), and equivariant isomorphisms    *)
(* compose (GROUP_MODULE_ISOMORPHISM_COMPOSE).                               *)
(*                                                                           *)
(* Divisor classes. For a Dedekind domain r with fraction field k, the       *)
(* divisor symbol of ideal_class maps divisor_group r onto class_group r     *)
(* with kernel the principal divisors, so divisors modulo principal divisors *)
(* are isomorphic to the class group (DIVISOR_SYMBOL_IDEAL_CLASS, from       *)
(* FINITE_IDELE_CONTENT_CLASS), and for a number field the quotient is       *)
(* finite (FINITE_DIVISOR_CLASS_GROUP).                                      *)
(*                                                                           *)
(* H^1 of the S-units. H^1(G_S(L), E) is finite                              *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_S_UNITS_COHOMOLOGY_1). By continuous    *)
(* Hilbert 90 a continuous crossed homomorphism c of G_S(L) into E is c(f) = *)
(* f(b)/b with b in a finite Galois level inside Q_S                         *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_HILBERT_90). Valuations at       *)
(* primes outside S do not change along levels inside Q_S, which are         *)
(* unramified there                                                          *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD), and since each  *)
(* f(b)/b is an S-unit, v_Q(b) depends only on the prime of L below Q        *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_VALUATION). So the valuations of b *)
(* outside S descend to a divisor D of L                                     *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_DIVISOR,                           *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_DIVISOR). If two crossed          *)
(* homomorphisms give divisors with the same class in class_group(O_L), then *)
(* D - D' is the divisor of some x in L, b/(b'x) is an S-unit at a common    *)
(* level, and the two are cohomologous                                       *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_DIVISOR_CLASS). A map from the   *)
(* crossed homomorphisms to a finite set whose equal values give             *)
(* cohomologous ones makes H^1 finite                                        *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED_MAP); the class of D is     *)
(* such a map, with the divisors chosen by Skolemization. No homomorphism    *)
(* H^1 -> Cl_S(L) is constructed: only the finiteness is needed.             *)
(*                                                                           *)
(* H^2 of mu_p. For L = subfield_generated k e inside Q_S, with S finite,    *)
(* (p) in S and p odd, H^2(G_S(L), mu_p) is finite                           *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_2 of            *)
(* FLT/gseuler.ml), where mu_p                                               *)
(* = kummer_roots of the units of Q_S; mu_p in L is not assumed. The         *)
(* proof uses CFT_BRAUER_RECIPROCITY (FLT/brauer_reciprocity.ml)             *)
(* at e, with its                                                            *)
(* local data q, c, hq, j, f at the primes W of L as parameters satisfying   *)
(* the text's per-W conditions. Inflation along the restriction G_L ->       *)
(* G_S(L) (\f x. if x IN Q_S then f x else x) has a finite kernel and a      *)
(* finite image, so the group is finite (FINITE_GROUP_KERNEL_IMAGE). Of the  *)
(* text only the injectivity conjunct is used, with the local data; no       *)
(* capitulation and no surjectivity are needed.                              *)
(*                                                                           *)
(* The kernel. Inflation of units is injective in degree 2 at intermediate   *)
(* levels: for Galois m/L inside a Galois k/L, H^2(Gal(m/L), m^x) ->         *)
(* H^2(Gal(k/L), k^x) is injective                                           *)
(* (GALOIS_GROUP_INTERMEDIATE_INFLATION_2_UNIT_GROUP_INJECTIVE). A class of  *)
(* the source comes from a finite Galois level e1 (localfield_brauerunr's    *)
(* GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL), Gal(k/L)/Gal(k/e1) and         *)
(* Gal(m/L)/Gal(m/e1) are isomorphic and act on the same invariants e1^x,    *)
(* and GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2 applies; restriction is    *)
(* continuous for the Krull topologies                                       *)
(* (CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION). So the kernel   *)
(* of inflation on H^2(G_S(L), mu_p) lies in the kernel of H^2(G_S(L), mu_p) *)
(* -> H^2(G_S(L), Q_S^x)                                                     *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_INFLATION_2_KERNEL), which *)
(* by the Kummer sequence 0 -> mu_p -> Q_S^x -> (Q_S^x)^p -> 0 is the image  *)
(* of H^1(G_S(L), (Q_S^x)^p) under the connecting map                        *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_2_KERNEL). That *)
(* H^1 is finite (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_POWERS_COHOMOLOGY_1) by   *)
(* the argument for H^1 of the S-units with valuations taken modulo p: a     *)
(* continuous crossed homomorphism into (Q_S^x)^p is f(b)/b with b in a      *)
(* finite Galois level inside Q_S                                            *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_HILBERT_90; levels are mapped     *)
(* into themselves, MAXIMAL_UNRAMIFIED_OUTSIDE_GALOIS_LEVEL); p divides the  *)
(* valuations of f(b)/b outside S, so v_Q(b) modulo p depends only on the    *)
(* prime of L below Q                                                        *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_VALUATION_DIVIDES) and descends to *)
(* a divisor D of L (MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_DIVISOR_DIVIDES,  *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR); and two crossed          *)
(* homomorphisms whose divisors have the same class in class_group(O_L) are  *)
(* cohomologous (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR_CLASS,       *)
(* through MAXIMAL_UNRAMIFIED_OUTSIDE_DIVISOR_CLASS_KUMMER_ROOT). These two  *)
(* hold at p^m (the same proofs, with the p^m-th root theorem); here they    *)
(* are used at m = 1.                                                        *)
(*                                                                           *)
(* The image. Let W be a prime of L not over S, with local data q, c, hq, j, *)
(* and let KW be the field generated in c by the images of Q_q and L. The    *)
(* localization of any class of H^2(G_S(L), M) along res o L2G(j) into a     *)
(* finite discrete Gal(c/KW)-module vanishes                                 *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LEVEL_LOCAL_COHOMOLOGY_2_UNRAMIFIED;     *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_COHOMOLOGY_2_UNRAMIFIED in          *)
(* gsreciprocity.ml is the case L = Q): L2G(j) is a continuous homomorphism  *)
(* Gal(c/KW) -> Gal(Qbar/L) with j(L2G(t)(x)) = t(j x)                       *)
(* (LOCAL_GALOIS_TO_GLOBAL_LEVEL); the inertia group of KW acts trivially on *)
(* Q_S (PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA_FINITE,                       *)
(* PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA over a finite extension k of Q_p   *)
(* instead of Q_p, used with k := KW, a finite extension of Q_q by           *)
(* PADIC_NUMBER_FIELD_COMPOSITUM_FINITE_EXTENSION); and H^2 of the           *)
(* unramified quotient with finite coefficients is trivial                   *)
(* (localfield_euler's PADIC_GALOIS_INERTIA_QUOTIENT_COHOMOLOGY_2). Hence an *)
(* inflated class restricts to 0 at every W not over S                       *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_INFLATION_LOCAL_2_UNRAMIFIED, for *)
(* mu_n with any n ~= 0; the local restriction is a homomorphism of          *)
(* Z-modules, GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_ROOTS_HOMOMORPHISM). By  *)
(* the text's injectivity conjunct an inflated class is then determined by   *)
(* the values of the isomorphisms f W onto integer_mod_group p at the        *)
(* finitely many primes W of L over S                                        *)
(* (NUMBER_FIELD_FINITE_PRIMES_OVER_FINITE_SET, with                         *)
(* RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL_GENERATED_SUBSET), so the image of  *)
(* inflation is finite                                                       *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_INFLATION_2_IMAGE).        *)
(*                                                                           *)
(* For p odd, S finite with (p)                                              *)
(* in S and M a finite discrete G_S-module of exponent p, H^2(G_S, M) is     *)
(* finite, where G_S = Gal(Q_S/Q) with its Krull topology                    *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2 of FLT/gseuler.ml;         *)
(* FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2_CHAR is the form for an     *)
(* r-module M with ring_char r = p). CFT_BRAUER_RECIPROCITY is used          *)
(* at the type instance C := ((num->int->bool)#(num->int->bool)->bool)#num   *)
(* of the place data;                                                        *)
(* its local data are no longer parameters. Some finite Galois               *)
(* level e inside Q_S contains mu_p, and G_S(e) acts trivially on M          *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_TRIVIALIZING_LEVEL: the kernel of the action  *)
(* is open, OPEN_IN_KRULL_TOPOLOGY_UNRAMIFIED_OUTSIDE). The text's local     *)
(* data q, c, hq, j, f exist at every prime of e                             *)
(* (QBAR_PADIC_EMBEDDING_LOCAL_BRAUER_INVARIANTS, from                       *)
(* QBAR_PADIC_EMBEDDING_PRIME_IDEALS and                                     *)
(* LOCAL_BRAUER_INVARIANTS_KUMMER_ROOTS), so H^2(G_S(e), mu_p) is finite     *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_2). Over        *)
(* G_S(e), mu_p is trivial of order p                                        *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_UNIT_GROUP: its carrier is the   *)
(* set of p-th roots of unity of k), so H^2(G_S(e), M) is finite by          *)
(* devissage along subgroups of index p, whose quotients are isomorphic to   *)
(* mu_p (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_DEVISSAGE). By gsbase's  *)
(* Shapiro isomorphism H^2(G_S, Coind M) is finite; the cokernel of M ->     *)
(* Coind M is finite of exponent p (FINITE_GROUP_COINDUCED), so its H^1 is   *)
(* finite (pfiniteness, with kummerfinite's p-finiteness condition for G_S), *)
(* and H^2(G_S, M) is finite                                                 *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_2_COINDUCED).                         *)
(*                                                                           *)
(* Generic lemmas for the vanishing of H^3. In a finite group every element  *)
(* is y.z^(p^m) with y of p-power order (GROUP_ELEMENT_PPART_DECOMPOSITION); *)
(* in an abelian group of torsion elements whose p-power torsion is          *)
(* p-divisible every element is a p-th power                                 *)
(* (ABELIAN_GROUP_POW_SURJECTIVE_PPART); a group between two trivial groups  *)
(* in an exact sequence is trivial (TRIVIAL_GROUP_EXACT_MIDDLE). For G       *)
(* profinite and M discrete every class of H^n(G,M), n >= 1, has finite      *)
(* order (GROUP_CONTINUOUS_COHOMOLOGY_TORSION: it is inflated from a finite  *)
(* quotient, GROUP_CONTINUOUS_COHOMOLOGY_LIMIT, and killed by the order of   *)
(* that quotient, GROUP_COHOMOLOGY_POW_CARD); and H^1(G,M) -> H^1(G,N) is    *)
(* onto when every continuous crossed homomorphism into N is cohomologous to *)
(* the image of one into M (GROUP_CONTINUOUS_COHOMOLOGY_1_MAP_SURJECTIVE). A *)
(* divisor D of a number field is D1 + p^m Dz with D1 in the class of a      *)
(* divisor Dy whose p^a-th multiple is principal                             *)
(* (DIVISOR_CLASS_PPART_DECOMPOSITION: DIVISOR_SYMBOL_IDEAL_CLASS and the    *)
(* p-part decomposition in the finite class group).                          *)
(*                                                                           *)
(* inj_m. For L inside Q_S, (p) in S and p prime, a class x of H^2(G_S(L),   *)
(* E) with p^m x = 0 whose image in H^2(G_S(L), Q_S^x) is 0 is 0             *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_COHOMOLOGY_2_TORSION_INJECTIVE); *)
(* with GALOIS_GROUP_INTERMEDIATE_INFLATION_2_UNIT_GROUP_INJECTIVE this is   *)
(* the injectivity of H^2(G_S(L), E)[p^m] -> Br(L). Roots of S-units of Q_S  *)
(* of p-power order are S-units                                              *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT_POW), so p^m-th powers are onto  *)
(* on E, mu_(p^m) lies in E, and x = i_E(y) for y in H^2 of mu_(p^m) (the    *)
(* Kummer sequences). The image of y in H^2(G_S(L), Q_S^x) is 0, so y =      *)
(* delta(w) for w in H^1(G_S(L), (Q_S^x)^(p^m)) by the Kummer sequence of    *)
(* Q_S^x, and every such w comes from H^1(G_S(L), E)                         *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_MAP_SURJECTIVE with                        *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_COHOMOLOGOUS_S_UNITS): a           *)
(* continuous crossed homomorphism into (Q_S^x)^(p^m) is f(b)/b with a       *)
(* divisor D of L recording v(b) modulo p^m                                  *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR at p^m); D is moved       *)
(* modulo p^m to D1 in the class of Dy with p^a Dy = div(alpha)              *)
(* (DIVISOR_CLASS_PPART_DECOMPOSITION); Dy capitulates in Q_S, a p^a-th root *)
(* lm of alpha lying in a finite Galois level inside Q_S with valuations Dy  *)
(* outside S (MAXIMAL_UNRAMIFIED_OUTSIDE_KUMMER_CAPITULATION, from           *)
(* QBAR_KUMMER_ROOT_DIVIDES at p^a); f |-> f(lm)/lm is a p^a-th root of      *)
(* unity, so E-valued (the S-units are a G_S(L)-submodule of Q_S^x,          *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_SUBMODULE), and it is             *)
(* cohomologous to f |-> f(b)/b in (Q_S^x)^(p^m)                             *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR_CLASS at p^m). The        *)
(* connecting maps of the Kummer sequences of E and of Q_S^x agree along the *)
(* inclusion (GROUP_CONTINUOUS_CONNECTING_MAP_COMPATIBLE at the identity),   *)
(* so y is in the image of the connecting map of E and x = i_E(y) = 0.       *)
(*                                                                           *)
(* If every class of H^2(G_S(L), E) is a p-th power and the p-torsion of     *)
(* H^3(G_S(L), E) is trivial, then H^3(G_S(L), mu_p) is trivial              *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_3_TRIVIAL; the   *)
(* Kummer sequences at i = 2). The first input will come from the            *)
(* p-divisibility of the p-power torsion of H^2(G_S(L), E), with             *)
(* GROUP_CONTINUOUS_COHOMOLOGY_TORSION and                                   *)
(* ABELIAN_GROUP_POW_SURJECTIVE_PPART; the second is S_UNIT_H3_NO_P_TORSION. *)
(* Both follow in later parts.                                               *)
(*                                                                           *)
(* Devissage for the vanishing of H^m. Let r be a field of characteristic p, *)
(* G a profinite group, M a finite discrete r-module of G, and actp an       *)
(* action of G on the line ring_module r. If actp is trivial on G and G acts *)
(* on M through a finite p-group G/n, the vanishing of H^m(G, line) implies  *)
(* that of H^m(G, M) (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_PGROUP_DEVISSAGE:  *)
(* by induction on the index along contduality's                             *)
(* GROUP_SUBMODULE_PGROUP_LINE, every proper submodule lies in a larger one  *)
(* with quotient the line, and TRIVIAL_GROUP_EXACT_MIDDLE). If r is finite   *)
(* and H^m(S, line) vanishes for every open subgroup S on which actp is      *)
(* trivial, then H^m(G, M) vanishes                                          *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_SYLOW_DEVISSAGE): contduality's      *)
(* PROFINITE_GROUP_SYLOW_LEVEL gives an open S of index prime to p on which  *)
(* actp is trivial, with n open and normal in S fixing M and S/n a finite    *)
(* p-group; the first devissage applies over S, and restriction to S is      *)
(* injective (GROUP_CONTINUOUS_RESTRICTION_INJECTIVE). A discrete r-module   *)
(* is a discrete Z-module with zpow as scalars and the same action           *)
(* (DISCRETE_GROUP_MODULE_INTEGER_RING_ZPOW).                                *)
(*                                                                           *)
(* The vanishing of H^3 reduced to the levels. An open subgroup S0 of G_S is *)
(* G_S(e), as a group and as a topological group, for a number field e       *)
(* inside Q_S, the fixed field of S0                                         *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_OPEN_SUBGROUP, from                      *)
(* INFINITE_GALOIS_CORRESPONDENCE_KRULL, OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE *)
(* and GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD). If H^3(G_S(e), mu_p) = 0   *)
(* for every number field e inside Q_S that contains mu_p (the conclusion of *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_3_TRIVIAL), then  *)
(* H^3(G_S, M) = 0 for every finite discrete G_S-module M of exponent p      *)
(* (TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_LEVELWISE;                *)
(* TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_LEVELWISE_CHAR is the form *)
(* for an r-module M with ring_char r = p). The Sylow devissage applies with *)
(* r = F_p and actp the mod-p cyclotomic character of G_S (gsbase's          *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER: a homomorphism to   *)
(* the units of F_p with open kernel, so the line is discrete,               *)
(* GROUP_MODULE_RING_CHARACTER). An open subgroup on which the character is  *)
(* trivial is G_S(e) for some e and fixes the p-th roots of unity, so mu_p   *)
(* lies in e (FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE). Over G_S(e) both mu_p  *)
(* and the line are trivial modules of order p, hence isomorphic             *)
(* (ISOMORPHIC_FINITE_CYCLIC_GROUPS; the carrier of mu_p is the set of p-th  *)
(* roots of unity of k, by the argument of kummerlocal's                     *)
(* KUMMER_ROOTS_UNIT_GROUP, repeated inside the proof), and isomorphic       *)
(* discrete modules have isomorphic cohomology (contduality's                *)
(* GROUP_CONTINUOUS_COHOMOLOGY_MAP_ISOMORPHISM; the scalars are changed by   *)
(* GROUP_CONTINUOUS_COHOMOLOGY_SCALARS). With                                *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_3_TRIVIAL and its *)
(* two inputs this gives TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3 of   *)
(* FLT/gseuler.ml.                                                           *)
(*                                                                           *)
(* Local-global compatibilities for Brauer reciprocity (used by              *)
(* CFT_BRAUER_RECIPROCITY_PPOW and by surj_m). Conjugation by an element of  *)
(* a profinite group is the identity on H^2                                  *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_CONJUGATION_2_SELF, the degree-2 sibling of  *)
(* gsbase's _0_SELF and _1_SELF; the explicit 1-cochain is locally constant  *)
(* by continuity of conjugation). For a permutation sg of k,                 *)
(* local_galois_to_global along j o sg is local_galois_to_global along j     *)
(* conjugated by sg (LOCAL_GALOIS_TO_GLOBAL_CONJUGATE), so for sg in G_L the *)
(* localization of H^2(G_L, mu_n) along j o sg equals the one along j        *)
(* (GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_ROOTS_CONJUGATE). For number       *)
(* fields e SUBSET e' and one embedding j, the localization at e' of the     *)
(* restriction of a class to G_e' is the local restriction of its            *)
(* localization at e                                                         *)
(* (GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_ROOTS_INTERMEDIATE: both are the   *)
(* compatible map along L2G(j) from the local Galois group of the larger     *)
(* local field, LOCAL_GALOIS_TO_GLOBAL_LEVEL at e and e'). A normalized      *)
(* invariant g on Br(E)[p^m] as in LOCAL_BRAUER_INVARIANTS gives the         *)
(* invariant g o kappa on H^2(G_E, mu_(p^m)) normalized as in                *)
(* CFT_BRAUER_RECIPROCITY_PPOW, kappa being the map induced by mu_(p^m) ->   *)
(* E^x (LOCAL_BRAUER_INVARIANTS_KUMMER_ROOTS_POW_COMPOSE, from the proof of  *)
(* LOCAL_BRAUER_INVARIANTS_KUMMER_ROOTS_POW), and the restriction formula    *)
(* holds in that form: g'(kappa'(res y)) = [E':E] g(kappa y) mod p^m         *)
(* (LOCAL_BRAUER_INVARIANTS_RESTRICTION_KUMMER_ROOTS_POW). Four lemmas,      *)
(* stated as in brauer_reciprocity.ml and cited by it and by gssurjm.ml: for *)
(* local fields E SUBSET E' inside c with c Galois over E and E' finite over *)
(* E, restriction from G_E to G_E' is a homomorphism of Z-modules H^2(G_E,   *)
(* mu_n) -> H^2(G_E', mu_n)                                                  *)
(* (GALOIS_GROUP_CONTINUOUS_RESTRICTION_KUMMER_ROOTS_HOMOMORPHISM and _IN,   *)
(* the proofs: GROUP_CONTINUOUS_RESTRICTION with                             *)
(* KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP); the localization commutes with the *)
(* maps induced by mu_n -> k^x and mu_n -> c^x                               *)
(* (GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_INCLUSION,                         *)
(* GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE twice); and for number *)
(* fields e SUBSET eF SUBSET e' with e' finite Galois over e, a nonzero      *)
(* prime w of eF whose contraction to e is the prime induced by j is the     *)
(* prime induced by j o sg for some sg in G_e                                *)
(* (NUMBER_FIELD_INTERMEDIATE_PLACE_CONJUGATE: lying over to e', the         *)
(* transitivity of Gal(e'/e) on the primes of e' over a prime of e, and a    *)
(* lift of the element of Gal(e'/e) to G_e).                                 *)
(*                                                                           *)
(* FINITE_MODULE_SPAN is in Library/modules.ml; TRIVIAL_GROUP_EXACT_MIDDLE   *)
(* is in Library/grouptheory.ml; GROUP_MODULE_ISOMORPHISM_COMPOSE and        *)
(* FINITE_GROUP_COINDUCED are in Library/group_cohomology.ml;                *)
(* GROUP_CONTINUOUS_COHOMOLOGY_1_MAP_SURJECTIVE,                             *)
(* GROUP_CONTINUOUS_COHOMOLOGY_TORSION and                                   *)
(* GROUP_CONTINUOUS_COHOMOLOGY_CONJUGATION_2_SELF are in                     *)
(* FLT/contcohomology.ml. The proof of                                       *)
(* NUMBER_FIELD_INTERMEDIATE_PLACE_CONJUGATE has its case eF = e' as a       *)
(* proof-local lemma.                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 88 of the 89 theorems of this file are kept.  *)

needs "FLT/gsbase.ml";;
needs "FLT/kummer.ml";;
needs "FLT/kummerfinite.ml";;
needs "FLT/sunitgalois.ml";;
needs "FLT/localfield_l2g.ml";;
needs "ANT/unramified_outside.ml";;
needs "FLT/localfield_brauerinv.ml";;
needs "FLT/gslocal.ml";;
needs "FLT/contduality.ml";;

(* ------------------------------------------------------------------------- *)
(* The Kummer sequence in every degree, for a discrete module on which the   *)
(* n-th power map is onto.                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COHOMOLOGY_KUMMER_SEQUENCE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n i.
    profinite_group G top /\ discrete_group_module r G top M act /\
    (!y. y IN group_carrier(FST M)
         ==> ?x. x IN group_carrier(FST M) /\ group_pow (FST M) x n = y)
    ==> IMAGE (group_continuous_cohomology_map G top M act (SUC i) (\x. x))
              (group_carrier(FST(group_continuous_cohomology G top
                                   (kummer_roots M n) act (SUC i)))) =
        {y | y IN group_carrier
                    (FST(group_continuous_cohomology G top M act (SUC i))) /\
             group_pow (FST(group_continuous_cohomology G top M act (SUC i)))
               y n =
             group_id(FST(group_continuous_cohomology G top M act (SUC i)))} /\
        {x | x IN group_carrier
                    (FST(group_continuous_cohomology G top M act i)) /\
             group_continuous_connecting_map G top (kummer_roots M n,M)
               (act,act) ((\x. x),(\x. group_pow (FST M) x n)) i x =
             group_id(FST(group_continuous_cohomology G top
                            (kummer_roots M n) act (SUC i)))} =
        {group_pow (FST(group_continuous_cohomology G top M act i)) x n | x |
         x IN group_carrier(FST(group_continuous_cohomology G top M act i))} /\
        {y | y IN group_carrier(FST(group_continuous_cohomology G top
                                      (kummer_roots M n) act (SUC i))) /\
             group_continuous_cohomology_map G top M act (SUC i) (\x. x) y =
             group_id(FST(group_continuous_cohomology G top M act (SUC i)))} =
        IMAGE (group_continuous_connecting_map G top (kummer_roots M n,M)
                 (act,act) ((\x. x),(\x. group_pow (FST M) x n)) i)
              (group_carrier(FST(group_continuous_cohomology G top M act i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`] KUMMER_SHORT_EXACT_SEQUENCE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
                KUMMER_DISCRETE_GROUP_MODULE) THEN
  ASM_SIMP_TAC[KUMMER_POWERS_DIVISIBLE] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `kummer_roots (M:B group#(A->B->B)) n`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x:B. x`; `\x. group_pow (FST(M:B group#(A->B->B))) x n`]
                GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `SUC i` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `i:num` (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(SPEC `i:num` (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) =
      `IMAGE (group_continuous_cohomology_map G (top:K topology)
                (M:B group#(A->B->B)) (act:K->B->B) (SUC i) (\x. x))
             (group_carrier(FST(group_continuous_cohomology G top
                (kummer_roots M n) act (SUC i))))`)) THEN
    MATCH_MP_TAC(SET_RULE
     `!s (f:A->B) g a. (!x. x IN s ==> f x = g x)
      ==> {x | x IN s /\ f x = a} = {x | x IN s /\ g x = a}`) THEN
    X_GEN_TAC `y:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_MAP_POW THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      is_comb(lhs(concl th)) &&
      can (find_term ((=) `\x. group_pow (FST(M:B group#(A->B->B))) x n`))
          (lhs(concl th)) &&
      can (find_term ((=) `i:num`)) (lhs(concl th)) &&
      not(can (find_term ((=) `SUC i`)) (lhs(concl th))))) THEN
    MATCH_MP_TAC(SET_RULE
     `!s (f:A->B) g. (!x. x IN s ==> f x = g x)
      ==> IMAGE f s = {g x | x | x IN s}`) THEN
    X_GEN_TAC `y:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_MAP_POW THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "group_continuous_connecting_map"))
          (lhs(concl th)) &&
      fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE")) THEN
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Degree 1: restriction to an open normal subgroup of index prime to the    *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANTS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) N.
    profinite_group G top /\ discrete_group_module r G top M act /\
    N normal_subgroup_of G /\ open_in top N /\ FINITE(group_carrier(FST M)) /\
    ring_unit r
     (ring_of_num r (CARD {left_coset G g N |g| g IN group_carrier G}))
    ==> module_monomorphism r
         (group_continuous_cohomology G top M act 1,
          group_continuous_cohomology (subgroup_generated G N)
            (subtopology top N) M act 1)
         (group_continuous_restriction G top N M act 1) /\
        IMAGE (group_continuous_restriction G top N M act 1)
              (group_carrier(FST(group_continuous_cohomology G top M act 1))) =
        {y | y IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G N) (subtopology top N) M act 1)) /\
             !g. g IN group_carrier G
                 ==> group_continuous_compatible_cohomology_map
                       (subgroup_generated G N) (subtopology top N) M act 1
                       (\x. group_mul G (group_inv G g) (group_mul G x g))
                       (act g) y = y}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `closed_in top (N:K->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN EXISTS_TAC `G:K group` THEN
    ASM_SMT_TAC[profinite_group];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_INJECTIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`;
                   `x:((num->K)->B)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_1_INVARIANT) THEN
    ASM_REWRITE_TAC[group_invariants; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `y:((num->K)->B)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`;
                 `y:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_RESTRICTION_1_INVARIANT_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  SUBGOAL_THEN `FINITE(group_carrier(quotient_group G (N:K->bool))) /\
                profinite_group (quotient_group G N)
                  (quotient_topology (top,right_coset G N))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GROUP_FINITE_QUOTIENT THEN
      EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PROFINITE_GROUP_QUOTIENT_GROUP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group G (N:K->bool)`;
                 `quotient_topology (top:K topology,right_coset G N)`;
                 `(subgroup_generated (FST(M:B group#(A->B->B)))
                    (group_invariants (subgroup_generated (G:K group) N) M
                       (act:K->B->B)),SND M)`;
                 `group_quotient_action (act:K->B->B)`; `2`]
    GROUP_CONTINUOUS_COHOMOLOGY_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_UNIT_CARD THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group G (N:K->bool))) =
    CARD {left_coset G g N |g| g IN group_carrier G}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER; group_cosets] THEN
    MATCH_MP_TAC(MESON[CARD_EQ_CARD]
     `!s:(K->bool)->bool t:(K->bool)->bool.
        FINITE s /\ FINITE t /\ t =_c s ==> CARD s = CARD t`) THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `FINITE(group_carrier(quotient_group G (N:K->bool)))` THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER; group_cosets];
      MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
      EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARD_EQ_LEFT_RIGHT_COSETS THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Degree 2: restriction to an open normal subgroup of index a unit of a     *)
(* finite coefficient ring, by dimension shifting along the coinduced        *)
(* sequence.                                                                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_DISCRETE_GROUP_MODULE_ORBIT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        x IN group_carrier(FST M)
        ==> FINITE {act g x | g IN group_carrier G}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [discrete_group_module]) THEN
  SUBGOAL_THEN `group_action G (group_carrier(FST(M:B group#(A->B->B))))
                  (act:K->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `group_stabilizer G (act:K->B->B) x subgroup_of G /\
                open_in top (group_stabilizer G (act:K->B->B) x)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_GROUP_STABILIZER]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\X. (act:K->B->B) (@g. g IN X) x)
          {left_coset G g (group_stabilizer G act x) |g| g IN
           group_carrier G}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  EXISTS_TAC `left_coset G (g:K) (group_stabilizer G (act:K->B->B) (x:B))` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `(@h:K. h IN left_coset G g
                          (group_stabilizer G (act:K->B->B) (x:B))) IN
                left_coset G g (group_stabilizer G act x)`
  MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:K` THEN
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`@h:K. h IN left_coset G g (group_stabilizer G (act:K->B->B) (x:B))`,
           `t:K`) THEN
  X_GEN_TAC `t:K` THEN
  REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
  REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':K` (X_CHOOSE_THEN `s:K` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  ASM_MESON_TAC[]);;

let FINITE_GROUP_SUBMODULE_SUPERSET = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) s.
        FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top M act /\
        FINITE s /\ s SUBSET group_carrier(FST M)
        ==> ?t. group_submodule r G M act t /\ FINITE t /\ s SUBSET t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:K group`; `top:K topology`;
                       `V:B group`; `e:A->B->B`; `act:K->B->B`;
                       `s:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [discrete_group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action] o check
    (fun th -> can (term_match [] `group_action G s (a:K->B->B)`)
     (concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  ABBREV_TAC `O = {(act:K->B->B) g x | g IN group_carrier G /\ x IN s}` THEN
  SUBGOAL_THEN `(O:B->bool) SUBSET group_carrier V` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(O:B->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `O = UNIONS
                  (IMAGE (\x. {(act:K->B->B) g x | g IN group_carrier G}) s)`
    SUBST1_TAC THENL
     [EXPAND_TAC "O" THEN REWRITE_TAC[UNIONS_IMAGE] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_DISCRETE_GROUP_MODULE_ORBIT THEN
    MAP_EVERY EXISTS_TAC
      [`r:A ring`; `top:K topology`; `(V:B group,e:A->B->B)`] THEN
    ASM_REWRITE_TAC[FST] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `module_span r (V:B group,e:A->B->B) O` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_submodule] THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(act:K->B->B) g y IN
                  IMAGE (act g) (module_span (r:A ring)
                                 (V:B group,e:A->B->B) O)`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V:B group`;
                   `e:A->B->B`; `(act:K->B->B) g`; `O:B->bool`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(SET_RULE `(s:B->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN EXPAND_TAC "O" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`h:K`; `x:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`group_mul G g (h:K)`; `x:B`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    MATCH_MP_TAC FINITE_MODULE_SPAN THEN ASM_REWRITE_TAC[FST];
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `O:B->bool` THEN CONJ_TAC THENL
     [EXPAND_TAC "O" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`group_id G:K`; `x:B`] THEN
      ASM_SIMP_TAC[GROUP_ID] THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]]]);;

let TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_CONTINUOUS_COINDUCED_OPEN = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) N n.
        profinite_group G top /\ module r M /\
        N subgroup_of G /\ open_in top N /\ ~(n = 0)
        ==> trivial_group(FST(group_continuous_cohomology
              (subgroup_generated G N) (subtopology top N)
              (group_continuous_coinduced G top M)
              (group_coinduced_action G) n))`,
  (REPEAT STRIP_TAC) THEN
  (SUBGOAL_THEN `profinite_group (subgroup_generated G N)
                  (subtopology top (N:K->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_OPEN_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `FINITE {left_coset G g N |g| g IN group_carrier(G:K group)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated G (N:K->bool)`;
    `subtopology top (N:K->bool)`;
    `product_module {left_coset G g N |g| g IN group_carrier(G:K group)}
                    (\X:K->bool. (M:B group#(A->B->B)))`; `n:num`]
   TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_CONTINUOUS_COINDUCED)) THEN
  (ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`)) THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_TRIVIALITY THEN EXISTS_TAC `r:A ring` THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  EXISTS_TAC
   `group_continuous_compatible_cohomology_map
      (subgroup_generated G (N:K->bool)) (subtopology top N)
      (group_continuous_coinduced (subgroup_generated G N) (subtopology top N)
        (product_module {left_coset G g N |g| g IN group_carrier G}
                        (\X:K->bool. (M:B group#(A->B->B)))))
      (group_coinduced_action (subgroup_generated G N)) n (I:K->K)
      (\f:K->B. RESTRICTION N
        (\x:K. RESTRICTION {left_coset G g N |g| g IN group_carrier G}
                 (\X:K->bool. f(group_mul G (@t. t IN X) x))))` THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`I:K->K`;
    `\F:K->(K->bool)->B. RESTRICTION (group_carrier G)
       (\x:K. F (group_mul G (group_inv G (@t. t IN left_coset G x N)) x)
                (left_coset G x (N:K->bool)))`] THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID; I_THM]) THEN
  (REWRITE_TAC[I_DEF; GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
  SUBGOAL_THEN
   `module r (product_module {left_coset G g N |g| g IN group_carrier G}
                (\X:K->bool. (M:B group#(A->B->B))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_SUBGROUP THEN
    ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_CONTINUOUS_COINDUCED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_CONTINUOUS_COINDUCED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `topological_group (G:K group) top /\
                topological_group (subgroup_generated G N)
                  (subtopology top (N:K->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G N) = (N:K->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`] GROUP_CONTINUOUS_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `subtopology top (N:K->bool)`;
                 `product_module {left_coset G g N |g| g IN group_carrier G}
                    (\X:K->bool. (M:B group#(A->B->B)))`]
    GROUP_CONTINUOUS_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; FST; SND] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `(N:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!X. X IN {left_coset G g N |g| g IN group_carrier G}
        ==> (@t:K. t IN X) IN group_carrier G /\
            left_coset G (@t:K. t IN X) N = X`
  ASSUME_TAC THENL
   [(REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:K) IN left_coset G g N` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_LEFT_COSET_SELF]; ALL_TAC] THEN
    SUBGOAL_THEN `(@t:K. t IN left_coset G g N) IN left_coset G g N`
    MP_TAC THENL [CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`@t:K. t IN left_coset G g N`,`t:K`) THEN
    X_GEN_TAC `t:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[LEFT_COSET; SUBSET]; ALL_TAC]) THEN
    (ASM_REWRITE_TAC[]) THEN
    (CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[LEFT_COSET_EQ]) THEN
    (ASM_SMT_TAC[IN_LEFT_COSET]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> left_coset G x N IN {left_coset G g N |g| g IN group_carrier G} /\
              group_mul G (group_inv G (@t. t IN left_coset G x N)) x IN N`
  ASSUME_TAC THENL
   [(X_GEN_TAC `x:K` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:K) IN left_coset G x N` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_LEFT_COSET_SELF]; ALL_TAC] THEN
    SUBGOAL_THEN `(@t:K. t IN left_coset G x N) IN left_coset G x N`
    MP_TAC THENL [CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`@t:K. t IN left_coset G x N`,`t:K`) THEN
    X_GEN_TAC `t:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[LEFT_COSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G x) (t:K) IN N` MP_TAC THENL
     [ASM_SMT_TAC[IN_LEFT_COSET]; ALL_TAC]) THEN
    (DISCH_TAC THEN
    SUBGOAL_THEN `group_mul G (group_inv G t) (x:K) =
                  group_inv G (group_mul G (group_inv G x) t)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(t:K) IN group_carrier G` THEN
      UNDISCH_TAC `(x:K) IN group_carrier G` THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN GROUP_TAC;
      ASM_SMT_TAC[IN_SUBGROUP_INV]]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!X x:K. X IN {left_coset G g N |g| g IN group_carrier G} /\ x IN N
            ==> left_coset G (group_mul G (@t. t IN X) x) N = X`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(@t:K. t IN X) IN group_carrier G /\
                  left_coset G (@t:K. t IN X) N = X`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
      [SYM(check (fun t -> is_eq(concl t) && rhs(concl t) = `X:K->bool`) th)])
    THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G (@t:K. t IN X) x)) (@t. t IN X) =
      group_inv G x`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(@t:K. t IN X) IN group_carrier G` THEN
      UNDISCH_TAC `(x:K) IN group_carrier G` THEN
      SPEC_TAC(`@t:K. t IN X`,`t:K`) THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN GROUP_TAC;
      ASM_SMT_TAC[IN_SUBGROUP_INV]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!f:K->B. f IN group_carrier(FST(group_continuous_coinduced G top M))
             ==> RESTRICTION N
                  (\x:K. RESTRICTION {left_coset G g N |g| g IN group_carrier G}
                           (\X:K->bool. f(group_mul G (@t. t IN X) x))) IN
                 group_carrier
                  (FST(group_continuous_coinduced (subgroup_generated G N)
                    (subtopology top N)
                    (product_group {left_coset G g N |g| g IN group_carrier G}
                       (\i. FST(M:B group#(A->B->B))),
                     (\a x. RESTRICTION
                      {left_coset G g N |g| g IN group_carrier G}
                              (\i. SND M a (x i))))))`
  ASSUME_TAC THENL
   [(X_GEN_TAC `f:K->B` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:K. y IN group_carrier G ==> f y IN
                group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `f:K->B`]
    PROFINITE_GROUP_LOCALLY_CONSTANT_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:K->bool` STRIP_ASSUME_TAC)) THEN
    (CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  EXISTS_TAC `N INTER right_coset G u (x:K)` THEN
  SUBGOAL_THEN `(x:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `right_coset G u (x:K)` THEN
    REWRITE_TAC[INTER_COMM] THEN
    MP_TAC(ISPECL [`G:K group`; `top:K topology`; `x:K`; `u:K->bool`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SMT_TAC[normal_subgroup_of];
    ALL_TAC]) THEN
    (X_GEN_TAC `y:K` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[normal_subgroup_of; subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (y:K) (group_inv G x) IN u` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RIGHT_COSET]; ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(@t:K. t IN X) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `right_coset G (u:K->bool)`)) (concl th))) THEN
  ASM_SIMP_TAC[GROUP_MUL; IN_RIGHT_COSET] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (@t:K. t IN X) y)
                (group_inv G (group_mul G (@t. t IN X) x)) =
    group_mul G (group_inv G (group_inv G (@t. t IN X)))
      (group_mul G (group_mul G y (group_inv G x)) (group_inv G (@t. t IN X)))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(@t:K. t IN X) IN group_carrier G` THEN
    UNDISCH_TAC `(x:K) IN group_carrier G` THEN
    UNDISCH_TAC `(y:K) IN group_carrier G` THEN
    SPEC_TAC(`@t:K. t IN X`,`t:K`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN GROUP_TAC;
    MATCH_MP_TAC NORMAL_SUBGROUP_CONJUGATE_ELEMENT THEN
    ASM_SIMP_TAC[GROUP_INV]]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!FF:K->(K->bool)->B.
      FF IN group_carrier
            (FST(group_continuous_coinduced (subgroup_generated G N)
               (subtopology top N)
               (product_group {left_coset G g N |g| g IN group_carrier G}
                  (\i. FST(M:B group#(A->B->B))),
                (\a x. RESTRICTION {left_coset G g N |g| g IN group_carrier G}
                         (\i. SND M a (x i))))))
      ==> RESTRICTION (group_carrier G)
           (\x. FF (group_mul G (group_inv G (@t. t IN left_coset G x N)) x)
                  (left_coset G x N)) IN
          group_carrier(FST(group_continuous_coinduced G top M))`
  ASSUME_TAC THENL
   [(X_GEN_TAC `FF:K->(K->bool)->B` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x X. x IN N /\ X IN {left_coset G g N |g| g IN group_carrier G}
          ==> (FF:K->(K->bool)->B) x X IN
            group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC]) THEN
    (MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `subtopology top (N:K->bool)`;
                 `(product_group
                     {left_coset (G:K group) g (N:K->bool) |g|
                      g IN group_carrier G}
                    (\i. FST(M:B group#(A->B->B))),
                   (\(a:A) (x:(K->bool)->B).
                       RESTRICTION {left_coset G g N |g| g IN group_carrier G}
                         (\i. SND M a (x i))))`;
                 `FF:K->(K->bool)->B`]
                   PROFINITE_GROUP_LOCALLY_CONSTANT_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRODUCT_GROUP; FST] THEN (CONJ_TAC THENL
   [MP_TAC(ASSUME `module (r:A ring)
      (product_module {left_coset G g N |g| g IN group_carrier G}
                      (\X:K->bool. (M:B group#(A->B->B))))`) THEN
    REWRITE_TAC[product_module];
    UNDISCH_TAC `(FF:K->(K->bool)->B) IN
      cartesian_product N
       (\x. cartesian_product {left_coset G g N |g| g IN group_carrier G}
              (\i. group_carrier(FST(M:B group#(A->B->B)))))` THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN SIMP_TAC[]]);
    DISCH_THEN(X_CHOOSE_THEN `u:K->bool` STRIP_ASSUME_TAC)]) THEN
    (X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:K->bool) subgroup_of G /\ u SUBSET N` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in top (u:K->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `open_in (subtopology top N) (u:K->bool)` THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[OPEN_IN_INTER];
    ALL_TAC] THEN
  EXISTS_TAC `left_coset G (x:K) u` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `top:K topology`; `x:K`; `u:K->bool`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
    (X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:K->bool) subgroup_of G` THEN SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `u:K->bool`; `x:K`] LEFT_COSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (group_inv G x) (y:K) IN u` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `u:K->bool`; `y:K`; `x:K`] IN_LEFT_COSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G (y:K) N = left_coset G x N` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
    UNDISCH_TAC `(u:K->bool) SUBSET N` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN AP_THM_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `right_coset (subgroup_generated G (N:K->bool))`))
        (concl th))) THEN
  ASM_REWRITE_TAC[]) THEN
    (SUBGOAL_THEN
   `group_mul G (group_inv G (@t:K. t IN left_coset G x N)) x IN N /\
    group_mul G (group_inv G (@t:K. t IN left_coset G x N)) y IN N`
  STRIP_ASSUME_TAC THENL
   [(UNDISCH_TAC `left_coset G (y:K) N = left_coset G x N` THEN
  UNDISCH_TAC `(y:K) IN group_carrier G` THEN
  UNDISCH_TAC `(x:K) IN group_carrier G` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_inv G (@t:K. t IN left_coset G x N)`))
             (concl th) &&
      length(fst(strip_forall(concl th))) = 1 &&
      type_of(fst(dest_forall(concl th))) = `:K`))) THEN
    (DISCH_THEN(fun th -> REPEAT DISCH_TAC THEN
    MP_TAC(SPEC `x:K` th) THEN MP_TAC(SPEC `y:K` th)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);
    ALL_TAC]) THEN
    (ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subgroup_generated G (N:K->bool)`; `u:K->bool`;
                 `group_mul G (group_inv G (@t:K. t IN left_coset G x N)) y`;
                 `group_mul G (group_inv G (@t:K. t IN left_coset G x N)) x`]
    IN_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[]) THEN
    (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED]) THEN
    (SUBGOAL_THEN `(@t:K. t IN left_coset G x N) IN group_carrier G`
     ASSUME_TAC THENL
   [FIRST_ASSUM(fun th1 ->
      if is_forall(concl th1) && length(fst(strip_forall(concl th1))) = 1 &&
         type_of(fst(dest_forall(concl th1))) = `:K->bool`
      then FIRST_ASSUM(fun th2 ->
        if is_forall(concl th2) && length(fst(strip_forall(concl th2))) = 1 &&
           type_of(fst(dest_forall(concl th2))) = `:K` &&
           can (find_term ((=) `group_inv G (@t:K. t IN left_coset G x N)`))
               (concl th2)
        then ACCEPT_TAC(CONJUNCT1(MP (SPEC `left_coset G (x:K) N` th1)
               (CONJUNCT1(MP (SPEC `x:K` th2)
                 (ASSUME `(x:K) IN group_carrier G`)))))
        else NO_TAC)
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_inv G (@t:K. t IN left_coset G x N)) y)
      (group_inv G (group_mul G (group_inv G (@t. t IN left_coset G x N)) x)) =
    group_mul G
      (group_inv G (group_inv G
        (group_mul G (group_inv G (@t. t IN left_coset G x N)) x)))
      (group_mul G (group_mul G (group_inv G x) y)
        (group_inv G
          (group_mul G (group_inv G (@t. t IN left_coset G x N)) x)))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(@t:K. t IN left_coset G x N) IN group_carrier G` THEN
    UNDISCH_TAC `(x:K) IN group_carrier G` THEN
    UNDISCH_TAC `(y:K) IN group_carrier G` THEN
    SPEC_TAC(`@t:K. t IN left_coset G x N`,`t:K`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (N:K->bool)`; `u:K->bool`;
     `group_inv G (group_mul G (group_inv G (@t:K. t IN left_coset G x N)) x)`;
     `group_mul G (group_inv G x) (y:K)`]
       NORMAL_SUBGROUP_CONJUGATE_ELEMENT) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]);
    ALL_TAC]) THEN
  REPEAT CONJ_TAC THENL
   [(SUBGOAL_THEN
   `!X x:K. X IN {left_coset G g N |g| g IN group_carrier G} /\ x IN N
            ==> group_mul G (@t. t IN X) x IN group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
           type_of(fst(dest_forall(concl th))) = `:K->bool`
        then ACCEPT_TAC(CONJUNCT1(MP (SPEC `X:K->bool` th)
               (ASSUME `X IN {left_coset G g N |g| g IN
                              group_carrier(G:K group)}`)))
        else NO_TAC);
      UNDISCH_TAC `(N:K->bool) SUBSET group_carrier G` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`f:K->B`; `f':K->B`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:K->B`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);
    (REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `FF:K->(K->bool)->B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`FF:K->(K->bool)->B`; `FF':K->(K->bool)->B`] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:A`; `FF:K->(K->bool)->B`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);
    ((X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z:K. ~(z IN group_carrier G) ==> f z = (ARB:B)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `(f:K->B) IN group_carrier(FST(group_continuous_coinduced G top
                    (M:B group#(A->B->B))))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:K` THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]]) THEN (FIRST_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
       type_of(fst(dest_forall(concl th))) = `:K` &&
       can (find_term ((=) `group_inv G (@t:K. t IN left_coset G x N)`))
           (concl th)
    then STRIP_ASSUME_TAC(MP (SPEC `z:K` th)
                          (ASSUME `(z:K) IN group_carrier G`))
    else NO_TAC) THEN
  SUBGOAL_THEN `(@t:K. t IN left_coset G z N) IN group_carrier G`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
         type_of(fst(dest_forall(concl th))) = `:K->bool`
      then ACCEPT_TAC(CONJUNCT1(MP (SPEC `left_coset G (z:K) N` th)
             (ASSUME `left_coset G (z:K) N IN
                      {left_coset G g N |g| g IN group_carrier G}`)))
      else NO_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]));
    ((X_GEN_TAC `FF:K->(K->bool)->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x:K. ~(x IN N) ==> (FF:K->(K->bool)->B) x = ARB) /\
    (!x X. x IN N /\ ~(X IN {left_coset G g N |g| g IN group_carrier G})
           ==> FF x X = (ARB:B))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(FF:K->(K->bool)->B) IN group_carrier
      (FST(group_continuous_coinduced (subgroup_generated G N)
         (subtopology top N)
         (product_group {left_coset G g N |g| g IN group_carrier G}
            (\i. FST(M:B group#(A->B->B))),
          (\a x. RESTRICTION {left_coset G g N |g| g IN group_carrier G}
                   (\i. SND M a (x i))))))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `X:K->bool` THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]]) THEN
   (SUBGOAL_THEN `(@t:K. t IN X) IN group_carrier G /\ (x:K) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
           type_of(fst(dest_forall(concl th))) = `:K->bool`
        then ACCEPT_TAC(CONJUNCT1(MP (SPEC `X:K->bool` th)
               (ASSUME `X IN {left_coset G g N |g| g IN
                              group_carrier(G:K group)}`)))
        else NO_TAC);
      UNDISCH_TAC `(N:K->bool) SUBSET group_carrier G` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (@t:K. t IN X) x IN group_carrier G /\
    left_coset G (group_mul G (@t:K. t IN X) x) N = X`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        if is_forall(concl th) && length(fst(strip_forall(concl th))) = 2
        then ACCEPT_TAC(MP (SPECL [`X:K->bool`; `x:K`] th)
               (CONJ (ASSUME `X IN
                              {left_coset G g N |g| g IN
                               group_carrier(G:K group)}`)
                     (ASSUME `(x:K) IN N`)))
        else NO_TAC)];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]));
    (MAP_EVERY X_GEN_TAC [`h:K`; `f:K->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:K) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(N:K->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_coinduced_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:K) IN group_carrier G /\ group_mul G x h IN N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(N:K->bool) SUBSET group_carrier G` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `X:K->bool` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(@t:K. t IN X) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
         type_of(fst(dest_forall(concl th))) = `:K->bool`
      then ACCEPT_TAC(CONJUNCT1(MP (SPEC `X:K->bool` th)
             (ASSUME `X IN {left_coset G g N |g| g IN
                            group_carrier(G:K group)}`)))
      else NO_TAC);
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC])]);;

let GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANT_SURJECTIVE_FINITE_RING =
  prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) N y.
    FINITE(ring_carrier r) /\
    profinite_group G top /\ discrete_group_module r G top M act /\
    N normal_subgroup_of G /\ open_in top N /\
    ring_unit r
     (ring_of_num r (CARD {left_coset G g N |g| g IN group_carrier G})) /\
    y IN group_carrier(FST(group_continuous_cohomology
           (subgroup_generated G N) (subtopology top N) M act 1)) /\
    (!g. g IN group_carrier G
         ==> group_continuous_compatible_cohomology_map
              (subgroup_generated G N) (subtopology top N) M act 1
              (\x. group_mul G (group_inv G g) (group_mul G x g)) (act g)
              y = y)
    ==> ?x. x IN group_carrier(FST(group_continuous_cohomology G top
                                   M act 1)) /\
            group_continuous_restriction G top N M act 1 x = y`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `closed_in top (N:K->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN EXISTS_TAC `G:K group` THEN
    ASM_SMT_TAC[profinite_group];
    ALL_TAC] THEN
  SUBGOAL_THEN `profinite_group (subgroup_generated G N)
                  (subtopology top (N:K->bool)) /\
                discrete_group_module r (subgroup_generated G N)
                  (subtopology top N) (M:B group#(A->B->B)) act`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `subtopology top (N:K->bool)`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `1`] CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    UNDISCH_TAC `y IN group_carrier(FST(group_continuous_cohomology
           (subgroup_generated G (N:K->bool)) (subtopology top N)
           (M:B group#(A->B->B)) (act:K->B->B) 1))` THEN
    REWRITE_TAC[th; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B` STRIP_ASSUME_TAC)) THEN
  (FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y:((num->K)->B)->bool`)) THEN
  SUBGOAL_THEN
   `?mw:K->B.
      !g. g IN group_carrier G
          ==> mw g IN group_carrier(FST(M:B group#(A->B->B))) /\
              !x. x IN N
                  ==> group_mul (FST M)
                       ((act:K->B->B) g
                         ((f:(num->K)->B)
                           (\i:num. group_mul G (group_inv G g)
                                                (group_mul G x g))))
                       (group_inv (FST M) (f(\i. x))) =
                      group_mul (FST M) (act x (mw g))
                                (group_inv (FST M) (mw g))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_1_CONJUGATION_WITNESS THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `top:K topology`] THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(f:(num->K)->B) IN group_continuous_cochains (subgroup_generated G N)
                         (subtopology top N) M 1 /\
    (!t. t IN group_tuples (subgroup_generated G N) 1
         ==> f t IN group_carrier(FST(M:B group#(A->B->B))))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(num->K)->B) IN group_continuous_cocycles
                    (subgroup_generated G N) (subtopology top N)
                    (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
    REWRITE_TAC[group_continuous_cocycles; IN_INTER] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(f:(num->K)->B) IN group_continuous_cochains
                    (subgroup_generated G N) (subtopology top N)
                    (M:B group#(A->B->B)) 1` THEN
    REWRITE_TAC[group_continuous_cochains; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `module r (M:B group#(A->B->B))` MP_TAC THENL
     [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS th]) THEN
    SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!X. X IN {left_coset G g N |g| g IN group_carrier G}
        ==> (@t:K. t IN X) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@t:K. t IN left_coset G g N) IN left_coset G g N`
      MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:K` THEN
      MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`G:K group`; `N:K->bool`; `g:K`] LEFT_COSET) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of]; SET_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `act:K->B->B`;
    `IMAGE (f:(num->K)->B) (group_tuples (subgroup_generated G N) 1) UNION
     IMAGE (\X. (mw:K->B) (@t. t IN X))
           {left_coset G g N |g| g IN group_carrier G}`]
   FINITE_GROUP_SUBMODULE_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_GROUP_CONTINUOUS_COCHAIN THEN
      MAP_EVERY EXISTS_TAC [`subtopology top (N:K->bool)`;
                            `M:B group#(A->B->B)`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
      EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN
   `(Q:B->bool) subgroup_of FST(M:B group#(A->B->B)) /\
    group_carrier(subgroup_generated (FST M) Q) = Q /\
    discrete_group_module r G top (subgroup_generated (FST M) Q,SND M)
      (act:K->B->B) /\
    discrete_group_module r (subgroup_generated G N) (subtopology top N)
      (subgroup_generated (FST M) Q,SND M) act /\
    group_submodule r (subgroup_generated G N) M act Q /\
    group_module_homomorphism r G ((subgroup_generated (FST M) Q,SND M),M)
      (act,act) (\x. x) /\
    group_module_homomorphism r (subgroup_generated G N)
      ((subgroup_generated (FST M) Q,SND M),M) (act,act) (\x. x)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(Q:B->bool) subgroup_of FST(M:B group#(A->B->B))`
    ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    SUBGOAL_THEN `discrete_group_module (r:A ring) (G:K group) (top:K topology)
                    (subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)
                    (act:K->B->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_GROUP_SUBMODULE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP] THEN
    SUBGOAL_THEN `module_homomorphism (r:A ring)
                   ((subgroup_generated (FST M) Q,SND M),
                    (M:B group#(A->B->B))) (\x:B. x)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `Q:B->bool`]
        MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
      SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; FST; SND] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[group_module_homomorphism] THEN
    UNDISCH_TAC `group_submodule (r:A ring) (G:K group) (M:B group#(A->B->B))
                   (act:K->B->B) Q` THEN
    REWRITE_TAC[group_submodule] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(N:K->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(f:(num->K)->B) IN group_continuous_cocycles (subgroup_generated G N)
      (subtopology top N)
        (subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)
      (act:K->B->B) 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                   `subtopology top (N:K->bool)`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `Q:B->bool`; `f:(num->K)->B`]
      GROUP_CONTINUOUS_COCYCLES_1_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    UNDISCH_TAC `IMAGE (f:(num->K)->B) (group_tuples (subgroup_generated G N) 1)
       UNION IMAGE (\X. (mw:K->B) (@t. t IN X))
             {left_coset G g N |g| g IN group_carrier G} SUBSET Q` THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> group_continuous_compatible_cohomology_map
              (subgroup_generated G N) (subtopology top N)
              (subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)
              (act:K->B->B) 1
              (\x. group_mul G (group_inv G g) (group_mul G x g)) (act g)
              (right_coset
                (subgroup_generated
                  (FST(group_cochains (subgroup_generated G N)
                         (subgroup_generated (FST M) Q,SND M) 1))
                  (group_continuous_cocycles (subgroup_generated G N)
                     (subtopology top N) (subgroup_generated (FST M) Q,SND M)
                     act 1))
                (group_continuous_coboundaries (subgroup_generated G N)
                   (subtopology top N) (subgroup_generated (FST M) Q,SND M)
                   act 1)
                (f:(num->K)->B)) =
            right_coset
              (subgroup_generated
                (FST(group_cochains (subgroup_generated G N)
                       (subgroup_generated (FST M) Q,SND M) 1))
                (group_continuous_cocycles (subgroup_generated G N)
                   (subtopology top N) (subgroup_generated (FST M) Q,SND M)
                   act 1))
              (group_continuous_coboundaries (subgroup_generated G N)
                 (subtopology top N) (subgroup_generated (FST M) Q,SND M)
                 act 1)
              f`
  ASSUME_TAC THENL
   [(X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `left_coset G (g:K) N IN
                {left_coset G g N |g| g IN group_carrier G}`
  ASSUME_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(@t:K. t IN left_coset G g N) IN group_carrier G /\
                (@t:K. t IN left_coset G g N) IN left_coset G g N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
           type_of(fst(dest_forall(concl th))) = `:K->bool`
        then ACCEPT_TAC(MP (SPEC `left_coset G (g:K) N` th)
               (ASSUME `left_coset G (g:K) N IN
                        {left_coset G g N |g| g IN group_carrier G}`))
        else NO_TAC);
      CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:K` THEN
      MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
    (SUBGOAL_THEN
   `group_mul G (g:K) (group_inv G (@t:K. t IN left_coset G g N)) IN N`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `group_mul G (group_inv G g)
                  (@t:K. t IN left_coset G g N) IN N`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `N:K->bool`;
                     `@t:K. t IN left_coset G g N`; `g:K`] IN_LEFT_COSET) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (g:K) (group_inv G (@t:K. t IN left_coset G g N)) =
      group_mul G (group_inv G (group_inv G g))
        (group_mul G (group_inv G (group_mul G (group_inv G g)
                                    (@t:K. t IN left_coset G g N)))
           (group_inv G g))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(@t:K. t IN left_coset G g N) IN group_carrier G` THEN
      UNDISCH_TAC `(g:K) IN group_carrier G` THEN
      SPEC_TAC(`@t:K. t IN left_coset G g N`,`t:K`) THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN GROUP_TAC;
      MATCH_MP_TAC NORMAL_SUBGROUP_CONJUGATE_ELEMENT THEN
      ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
    (MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_CONJUGATION_1_FIXED THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `group_mul (FST(M:B group#(A->B->B)))
       ((f:(num->K)->B)
          (\i:num. group_mul G g (group_inv G (@t:K. t IN left_coset G g N))))
       ((act:K->B->B) (group_mul G g
                       (group_inv G (@t:K. t IN left_coset G g N)))
         ((mw:K->B) (@t:K. t IN left_coset G g N)))`] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED]) THEN
    (SUBGOAL_THEN
   `(mw:K->B) (@t:K. t IN left_coset G g N) IN
    group_carrier(FST(M:B group#(A->B->B))) /\
    (!x. x IN N
         ==> group_mul (FST M)
              ((act:K->B->B) (@t:K. t IN left_coset G g N)
                ((f:(num->K)->B)
                  (\i:num. group_mul G
                   (group_inv G (@t:K. t IN left_coset G g N))
                             (group_mul G x (@t:K. t IN left_coset G g N)))))
              (group_inv (FST M) (f(\i. x))) =
             group_mul (FST M) (act x (mw (@t:K. t IN left_coset G g N)))
               (group_inv (FST M) (mw (@t:K. t IN left_coset G g N))))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
         can (find_term ((=) `mw:K->B`)) (concl th)
      then ACCEPT_TAC(MP (SPEC `@t:K. t IN left_coset G g N` th)
             (ASSUME `(@t:K. t IN left_coset G g N) IN group_carrier G`))
      else NO_TAC);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `IMAGE (f:(num->K)->B)
                   (group_tuples (subgroup_generated G N) 1)
         UNION IMAGE (\X. (mw:K->B) (@t. t IN X))
               {left_coset G g N |g| g IN group_carrier G} SUBSET Q` THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      UNDISCH_TAC `group_submodule (r:A ring) (G:K group) (M:B group#(A->B->B))
                     (act:K->B->B) Q` THEN
      REWRITE_TAC[group_submodule] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(N:K->bool) subgroup_of G` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[];
        UNDISCH_TAC `IMAGE (f:(num->K)->B)
                     (group_tuples (subgroup_generated G N) 1)
           UNION IMAGE (\X. (mw:K->B) (@t. t IN X))
                 {left_coset G g N |g| g IN group_carrier G} SUBSET Q` THEN
        REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC]) THEN
    (SUBGOAL_THEN
   `group_mul G (group_mul G g (group_inv G (@t:K. t IN left_coset G g N)))
                (@t:K. t IN left_coset G g N) = g`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(@t:K. t IN left_coset G g N) IN group_carrier G` THEN
    UNDISCH_TAC `(g:K) IN group_carrier G` THEN
    SPEC_TAC(`@t:K. t IN left_coset G g N`,`t:K`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:K->bool`; `f:(num->K)->B`;
                 `group_mul G g (group_inv G (@t:K. t IN left_coset G g N))`;
                 `@t:K. t IN left_coset G g N`;
                 `(mw:K->B) (@t:K. t IN left_coset G g N)`]
    GROUP_COCYCLES_1_CONJUGATE_WITNESS_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[discrete_group_module];
      UNDISCH_TAC `(f:(num->K)->B) IN group_continuous_cocycles
                     (subgroup_generated G N) (subtopology top N)
                     (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
      SIMP_TAC[group_continuous_cocycles; IN_INTER]];
    ASM_REWRITE_TAC[]]);
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `(subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)`;
                 `act:K->B->B`; `N:K->bool`]
    GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE o
    REWRITE_RULE[IN_IMAGE; IN_ELIM_THM] o SPEC
   `right_coset
     (subgroup_generated
       (FST(group_cochains (subgroup_generated G N)
              (subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M) 1))
       (group_continuous_cocycles (subgroup_generated G N)
          (subtopology top N) (subgroup_generated (FST M) Q,SND M)
          (act:K->B->B) 1))
     (group_continuous_coboundaries (subgroup_generated G N)
        (subtopology top N) (subgroup_generated (FST M) Q,SND M) act 1)
     (f:(num->K)->B)` o GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                   `subtopology top (N:K->bool)`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)`;
                   `act:K->B->B`; `1`] CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:(num->K)->B` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x':((num->K)->B)->bool` STRIP_ASSUME_TAC)]) THEN
  (MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `(subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)`;
                 `act:K->B->B`; `1`] CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `x' IN group_carrier(FST(group_continuous_cohomology G top
       (subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)
       (act:K->B->B) 1))` THEN
    REWRITE_TAC[th; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `cF:(num->K)->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x':((num->K)->B)->bool`)) THEN
  SUBGOAL_THEN `(cF:(num->K)->B) IN group_continuous_cocycles G top
                  (M:B group#(A->B->B)) (act:K->B->B) 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `Q:B->bool`;
                   `cF:(num->K)->B`]
      GROUP_CONTINUOUS_COCYCLES_1_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC]) THEN
  (EXISTS_TAC
   `right_coset
     (subgroup_generated (FST(group_cochains G (M:B group#(A->B->B)) 1))
        (group_continuous_cocycles G top M (act:K->B->B) 1))
     (group_continuous_coboundaries G top M act 1) (cF:(num->K)->B)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
      CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `cF:(num->K)->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M' (act':K->B->B).
      discrete_group_module r G top M' act' /\
      cF IN group_continuous_cocycles G top M' act' 1
      ==> group_continuous_restriction G top N M' act' 1
           (right_coset
             (subgroup_generated
              (FST(group_cochains G (M':B group#(A->B->B)) 1))
                (group_continuous_cocycles G top M' act' 1))
             (group_continuous_coboundaries G top M' act' 1) cF) =
          right_coset
           (subgroup_generated
             (FST(group_cochains (subgroup_generated G N) M' 1))
             (group_continuous_cocycles (subgroup_generated G N)
                (subtopology top N) M' act' 1))
           (group_continuous_coboundaries (subgroup_generated G N)
              (subtopology top N) M' act' 1)
           (RESTRICTION (group_tuples (subgroup_generated G N) 1) cF) /\
          RESTRICTION (group_tuples (subgroup_generated G N) 1) cF IN
          group_continuous_cocycles (subgroup_generated G N)
             (subtopology top N) M' act' 1`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M':B group#(A->B->B)`; `act':K->B->B`; `N:K->bool`; `1`]
        GROUP_CONTINUOUS_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_COCYCLES THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
       can (find_term ((=) `cF:(num->K)->B`)) (concl th)
    then MP_TAC(SPECL
                [`(subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)`;
                       `act:K->B->B`] th) THEN
         MP_TAC(SPECL [`M:B group#(A->B->B)`; `act:K->B->B`] th)
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `right_coset
     (subgroup_generated
       (FST(group_cochains (subgroup_generated G N)
              (subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M) 1))
       (group_continuous_cocycles (subgroup_generated G N)
          (subtopology top N) (subgroup_generated (FST M) Q,SND M)
          (act:K->B->B) 1))
     (group_continuous_coboundaries (subgroup_generated G N)
        (subtopology top N) (subgroup_generated (FST M) Q,SND M) act 1)
     (RESTRICTION (group_tuples (subgroup_generated G N) 1) (cF:(num->K)->B)) =
    right_coset
     (subgroup_generated
       (FST(group_cochains (subgroup_generated G N)
              (subgroup_generated (FST M) Q,SND M) 1))
       (group_continuous_cocycles (subgroup_generated G N)
          (subtopology top N) (subgroup_generated (FST M) Q,SND M) act 1))
     (group_continuous_coboundaries (subgroup_generated G N)
        (subtopology top N) (subgroup_generated (FST M) Q,SND M) act 1)
     (f:(num->K)->B)`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `subtopology top (N:K->bool)`;
                 `(subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)`;
                 `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x:B. x`; `1`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `!c. c IN group_continuous_cocycles (subgroup_generated G N)
               (subtopology top N)
               (subgroup_generated (FST(M:B group#(A->B->B))) Q,SND M)
               (act:K->B->B) 1
        ==> group_cochain_map (subgroup_generated G N) 1 (\x:B. x) c = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(num->K)->B` THEN
    REWRITE_TAC[group_continuous_cocycles; group_continuous_cochains; IN_INTER;
                IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_COCHAIN_MAP_ID THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[discrete_group_module; group_module];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "group_continuous_cohomology_map")) (concl th)
    then MP_TAC(SPEC `f:(num->K)->B` th) THEN
         MP_TAC(SPEC `RESTRICTION (group_tuples (subgroup_generated G N) 1)
                        (cF:(num->K)->B)` th)
    else NO_TAC) THEN
  ASM_SIMP_TAC[]));;

let GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANTS_FINITE_RING = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) N.
    FINITE(ring_carrier r) /\
    profinite_group G top /\ discrete_group_module r G top M act /\
    N normal_subgroup_of G /\ open_in top N /\
    ring_unit r
     (ring_of_num r (CARD {left_coset G g N |g| g IN group_carrier G}))
    ==> module_monomorphism r
         (group_continuous_cohomology G top M act 1,
          group_continuous_cohomology (subgroup_generated G N)
            (subtopology top N) M act 1)
         (group_continuous_restriction G top N M act 1) /\
        IMAGE (group_continuous_restriction G top N M act 1)
              (group_carrier(FST(group_continuous_cohomology G top M act 1))) =
        {y | y IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G N) (subtopology top N) M act 1)) /\
             !g. g IN group_carrier G
                 ==> group_continuous_compatible_cohomology_map
                       (subgroup_generated G N) (subtopology top N) M act 1
                       (\x. group_mul G (group_inv G g) (group_mul G x g))
                       (act g) y = y}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `closed_in top (N:K->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN EXISTS_TAC `G:K group` THEN
    ASM_SMT_TAC[profinite_group];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_INJECTIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`;
                   `x:((num->K)->B)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_1_INVARIANT) THEN
    ASM_REWRITE_TAC[group_invariants; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `y:((num->K)->B)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`;
                 `y:((num->K)->B)->bool`]
   GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANT_SURJECTIVE_FINITE_RING) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let GROUP_CONTINUOUS_RESTRICTION_INVARIANTS_DIMENSION_SHIFT = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (act1:K->B->B)
    (M2:C group#(A->C->C)) (act2:K->C->C) (M3:D group#(A->D->D))
    (act3:K->D->D) u v N n.
        profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        N normal_subgroup_of G /\ closed_in top N /\
        trivial_group(FST(group_continuous_cohomology G top M2 act2 n)) /\
        trivial_group
         (FST(group_continuous_cohomology G top M2 act2 (SUC n))) /\
        trivial_group(FST(group_continuous_cohomology (subgroup_generated G N)
                           (subtopology top N) M2 act2 n)) /\
        trivial_group(FST(group_continuous_cohomology (subgroup_generated G N)
                           (subtopology top N) M2 act2 (SUC n))) /\
        IMAGE (group_continuous_restriction G top N M3 act3 n)
         (group_carrier(FST(group_continuous_cohomology G top M3 act3 n))) =
        {y | y IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G N) (subtopology top N) M3 act3 n)) /\
             !g. g IN group_carrier G
                 ==> group_continuous_compatible_cohomology_map
                       (subgroup_generated G N) (subtopology top N) M3 act3 n
                       (\x. group_mul G (group_inv G g) (group_mul G x g))
                       (act3 g) y = y}
        ==> IMAGE (group_continuous_restriction G top N M1 act1 (SUC n))
             (group_carrier
               (FST(group_continuous_cohomology G top M1 act1 (SUC n)))) =
            {y | y IN group_carrier(FST(group_continuous_cohomology
                        (subgroup_generated G N) (subtopology top N) M1 act1
                        (SUC n))) /\
                 !g. g IN group_carrier G
                     ==> group_continuous_compatible_cohomology_map
                           (subgroup_generated G N) (subtopology top N) M1 act1
                           (SUC n)
                           (\x. group_mul G (group_inv G g) (group_mul G x g))
                           (act1 g) y = y}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "IH")))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `profinite_group (subgroup_generated G N) (subtopology top (N:K->bool)) /\
    topological_group (G:K group) top /\
    group_module r G (M1:B group#(A->B->B)) (act1:K->B->B) /\
    group_module r G (M2:C group#(A->C->C)) (act2:K->C->C) /\
    group_module r G (M3:D group#(A->D->D)) (act3:K->D->D) /\
    discrete_group_module r (subgroup_generated G N) (subtopology top N)
      M1 act1 /\
    discrete_group_module r (subgroup_generated G N) (subtopology top N)
      M2 act2 /\
    discrete_group_module r (subgroup_generated G N) (subtopology top N)
      M3 act3 /\
    group_module_homomorphism r (subgroup_generated G N) (M1,M2) (act1,act2)
      (u:B->C) /\
    group_module_homomorphism r (subgroup_generated G N) (M2,M3) (act2,act3)
      (v:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_CLOSED_SUBGROUP;
                 DISCRETE_GROUP_MODULE_SUBGROUP;
                 GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED] THEN
    ASM_SMT_TAC[profinite_group; discrete_group_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`;
                 `u:B->C`; `v:C->D`; `n:num`]
                GROUP_CONTINUOUS_CONNECTING_MAP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(fun th ->
   SUBGOAL_THEN
    `(!x. x IN group_carrier(FST(group_continuous_cohomology G top
                (M3:D group#(A->D->D)) (act3:K->D->D) n))
          ==> group_continuous_connecting_map G top
                (M1:B group#(A->B->B),M2:C group#(A->C->C))
                (act1:K->B->B,act2:K->C->C) (u:B->C,v:C->D) n x IN
              group_carrier(FST(group_continuous_cohomology G top M1 act1
                                  (SUC n)))) /\
     (!x. x IN group_carrier(FST(group_continuous_cohomology G top M1 act1
                                   (SUC n)))
          ==> ?x'. x' IN group_carrier(FST(group_continuous_cohomology G top
                          M3 act3 n)) /\
                   group_continuous_connecting_map G top (M1,M2) (act1,act2)
                     (u,v) n x' = x)`
   (CONJUNCTS_THEN2 (LABEL_TAC "dG1") (LABEL_TAC "dG2")) THENL
   [MP_TAC th THEN SET_TAC[]; ALL_TAC]) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `subtopology top (N:K->bool)`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`;
                 `u:B->C`; `v:C->D`; `n:num`]
                GROUP_CONTINUOUS_CONNECTING_MAP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(fun th ->
   SUBGOAL_THEN
    `(!z. z IN group_carrier(FST(group_continuous_cohomology
                (subgroup_generated G N) (subtopology top N)
                (M3:D group#(A->D->D)) (act3:K->D->D) n))
          ==> group_continuous_connecting_map (subgroup_generated G N)
                (subtopology top N)
                (M1:B group#(A->B->B),M2:C group#(A->C->C))
                (act1:K->B->B,act2:K->C->C) (u:B->C,v:C->D) n z IN
              group_carrier(FST(group_continuous_cohomology
                (subgroup_generated G N) (subtopology top N) M1 act1
                (SUC n)))) /\
     (!y. y IN group_carrier(FST(group_continuous_cohomology
                (subgroup_generated G N) (subtopology top N) M1 act1
                (SUC n)))
          ==> ?z. z IN group_carrier(FST(group_continuous_cohomology
                         (subgroup_generated G N) (subtopology top N)
                         M3 act3 n)) /\
                  group_continuous_connecting_map (subgroup_generated G N)
                    (subtopology top N) (M1,M2) (act1,act2) (u,v) n z = y) /\
     (!z z'. z IN group_carrier(FST(group_continuous_cohomology
                     (subgroup_generated G N) (subtopology top N) M3 act3 n)) /\
             z' IN group_carrier(FST(group_continuous_cohomology
                     (subgroup_generated G N) (subtopology top N) M3 act3 n)) /\
             group_continuous_connecting_map (subgroup_generated G N)
               (subtopology top N) (M1,M2) (act1,act2) (u,v) n z =
             group_continuous_connecting_map (subgroup_generated G N)
               (subtopology top N) (M1,M2) (act1,act2) (u,v) n z'
             ==> z = z')`
   (CONJUNCTS_THEN2 (LABEL_TAC "dN1")
     (CONJUNCTS_THEN2 (LABEL_TAC "dN2") (LABEL_TAC "dN3"))) THENL
   [MP_TAC th THEN SET_TAC[]; ALL_TAC]) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(group_continuous_cohomology G top
                (M3:D group#(A->D->D)) (act3:K->D->D) n))
        ==> group_continuous_connecting_map (subgroup_generated G N)
              (subtopology top N)
              (M1:B group#(A->B->B),M2:C group#(A->C->C))
              (act1:K->B->B,act2:K->C->C) (u:B->C,v:C->D) n
              (group_continuous_restriction G top N M3 act3 n y) =
            group_continuous_restriction G top N M1 act1 (SUC n)
              (group_continuous_connecting_map G top (M1,M2) (act1,act2)
                 (u,v) n y)`
  (LABEL_TAC "rsnat") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_continuous_restriction] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `top:K topology`;
      `subgroup_generated G (N:K->bool)`; `subtopology top (N:K->bool)`;
      `M1:B group#(A->B->B)`; `act1:K->B->B`;
      `M2:C group#(A->C->C)`; `act2:K->C->C`;
      `M3:D group#(A->D->D)`; `act3:K->D->D`;
      `M1:B group#(A->B->B)`; `act1:K->B->B`;
      `M2:C group#(A->C->C)`; `act2:K->C->C`;
      `M3:D group#(A->D->D)`; `act3:K->D->D`;
      `u:B->C`; `v:C->D`; `u:B->C`; `v:C->D`;
      `\x:K. x`; `\x:B. x`; `\x:C. x`; `\x:D. x`; `n:num`;
      `y:((num->K)->D)->bool`] GROUP_CONTINUOUS_CONNECTING_MAP_COMPATIBLE) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID;
                 CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier G /\
          z IN group_carrier(FST(group_continuous_cohomology
                 (subgroup_generated G N) (subtopology top N)
                 (M3:D group#(A->D->D)) (act3:K->D->D) n))
          ==> group_continuous_compatible_cohomology_map
                (subgroup_generated G N) (subtopology top N) M3 act3 n
                (\x. group_mul G (group_inv G g) (group_mul G x g))
                (act3 g) z IN
              group_carrier(FST(group_continuous_cohomology
                 (subgroup_generated G N) (subtopology top N) M3 act3 n))`
  (LABEL_TAC "cj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M3:D group#(A->D->D)`; `act3:K->D->D`; `N:K->bool`;
                   `n:num`; `g:K`] GROUP_CONTINUOUS_COHOMOLOGY_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\
          y IN group_carrier(FST(group_continuous_cohomology
                 (subgroup_generated G N) (subtopology top N)
                 (M3:D group#(A->D->D)) (act3:K->D->D) n))
          ==> group_continuous_connecting_map (subgroup_generated G N)
                (subtopology top N)
                (M1:B group#(A->B->B),M2:C group#(A->C->C))
                (act1:K->B->B,act2:K->C->C) (u:B->C,v:C->D) n
                (group_continuous_compatible_cohomology_map
                   (subgroup_generated G N) (subtopology top N) M3 act3 n
                   (\x. group_mul G (group_inv G g) (group_mul G x g))
                   (act3 g) y) =
              group_continuous_compatible_cohomology_map
                (subgroup_generated G N) (subtopology top N) M1 act1 (SUC n)
                (\x. group_mul G (group_inv G g) (group_mul G x g))
                (act1 g)
                (group_continuous_connecting_map (subgroup_generated G N)
                   (subtopology top N) (M1,M2) (act1,act2) (u,v) n y)`
  (LABEL_TAC "cjnat") THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `y:((num->K)->D)->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M1:B group#(A->B->B)`; `act1:K->B->B`; `N:K->bool`; `g:K`]
                  GROUP_CONJUGATION_COMPATIBLE_SUBGROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M2:C group#(A->C->C)`; `act2:K->C->C`; `N:K->bool`; `g:K`]
                  GROUP_CONJUGATION_COMPATIBLE_SUBGROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M3:D group#(A->D->D)`; `act3:K->D->D`; `N:K->bool`; `g:K`]
                  GROUP_CONJUGATION_COMPATIBLE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
           ==> (act2:K->C->C) g ((u:B->C) x) = u((act1:K->B->B) g x)) /\
      (!x. x IN group_carrier(FST(M2:C group#(A->C->C)))
           ==> (act3:K->D->D) g ((v:C->D) x) = v(act2 g x))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_module_homomorphism r (G:K group)
        (M1:B group#(A->B->B),M2:C group#(A->C->C)) (act1,act2) (u:B->C)` THEN
      UNDISCH_TAC `group_module_homomorphism r (G:K group)
        (M2:C group#(A->C->C),M3:D group#(A->D->D)) (act2,act3) (v:C->D)` THEN
      REWRITE_TAC[group_module_homomorphism] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `subgroup_generated G (N:K->bool)`;
      `subtopology top (N:K->bool)`;
      `subgroup_generated G (N:K->bool)`; `subtopology top (N:K->bool)`;
      `M1:B group#(A->B->B)`; `act1:K->B->B`;
      `M2:C group#(A->C->C)`; `act2:K->C->C`;
      `M3:D group#(A->D->D)`; `act3:K->D->D`;
      `M1:B group#(A->B->B)`; `act1:K->B->B`;
      `M2:C group#(A->C->C)`; `act2:K->C->C`;
      `M3:D group#(A->D->D)`; `act3:K->D->D`;
      `u:B->C`; `v:C->D`; `u:B->C`; `v:C->D`;
      `\x. group_mul G (group_inv G g) (group_mul G x (g:K))`;
      `(act1:K->B->B) g`; `(act2:K->C->C) g`; `(act3:K->D->D) g`; `n:num`;
      `y:((num->K)->D)->bool`] GROUP_CONTINUOUS_CONNECTING_MAP_COMPATIBLE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `y:((num->K)->B)->bool` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:((num->K)->B)->bool`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "dG2" (MP_TAC o SPEC `x:((num->K)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x':((num->K)->D)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    USE_THEN "rsnat" (MP_TAC o SPEC `x':((num->K)->D)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "IH" (MP_TAC o SPEC
      `group_continuous_restriction G top N (M3:D group#(A->D->D))
         (act3:K->D->D) n x'` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `x':((num->K)->D)->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zinv"))] THEN
    CONJ_TAC THENL
     [USE_THEN "dN1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    USE_THEN "cjnat" (MP_TAC o SPECL
     [`g:K`; `group_continuous_restriction G top N (M3:D group#(A->D->D))
                (act3:K->D->D) n x'`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN USE_THEN "zinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yinv")) THEN
  USE_THEN "dN2" (MP_TAC o SPEC `y:((num->K)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((num->K)->D)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> group_continuous_compatible_cohomology_map
              (subgroup_generated G N) (subtopology top N)
              (M3:D group#(A->D->D)) (act3:K->D->D) n
              (\x. group_mul G (group_inv G g) (group_mul G x g))
              (act3 g) z = z`
  (LABEL_TAC "zinv") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    USE_THEN "dN3" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "cj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "cjnat" (MP_TAC o SPECL [`g:K`; `z:((num->K)->D)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "yinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "IH" (MP_TAC o SPEC `z:((num->K)->D)->bool` o
                 GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':((num->K)->D)->bool`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `group_continuous_connecting_map G top
      (M1:B group#(A->B->B),M2:C group#(A->C->C))
      (act1:K->B->B,act2:K->C->C) (u:B->C,v:C->D) n x'` THEN
  CONJ_TAC THENL
   [USE_THEN "rsnat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "dG1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GROUP_CONTINUOUS_RESTRICTION_2_COPRIME_INVARIANTS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) N.
    FINITE(ring_carrier r) /\
    profinite_group G top /\ discrete_group_module r G top M act /\
    N normal_subgroup_of G /\ open_in top N /\
    ring_unit r
     (ring_of_num r (CARD {left_coset G g N |g| g IN group_carrier G}))
    ==> module_monomorphism r
         (group_continuous_cohomology G top M act 2,
          group_continuous_cohomology (subgroup_generated G N)
            (subtopology top N) M act 2)
         (group_continuous_restriction G top N M act 2) /\
        IMAGE (group_continuous_restriction G top N M act 2)
              (group_carrier(FST(group_continuous_cohomology G top M act 2))) =
        {y | y IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G N) (subtopology top N) M act 2)) /\
             !g. g IN group_carrier G
                 ==> group_continuous_compatible_cohomology_map
                       (subgroup_generated G N) (subtopology top N) M act 2
                       (\x. group_mul G (group_inv G g) (group_mul G x g))
                       (act g) y = y}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `closed_in top (N:K->bool) /\ module (r:A ring) (M:B group#(A->B->B))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN EXISTS_TAC `G:K group` THEN
      ASM_SMT_TAC[profinite_group];
      ASM_SMT_TAC[discrete_group_module; group_module]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_INJECTIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
                GROUP_CONTINUOUS_COINDUCED_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`;
    `quotient_module
      (group_continuous_coinduced (G:K group) top (M:B group#(A->B->B)))
      (group_image (FST M,FST(group_continuous_coinduced G top M))
                   (group_coinduced_embedding G (act:K->B->B)))`;
    `group_quotient_module_action
      (group_continuous_coinduced (G:K group) top (M:B group#(A->B->B)))
      (group_image (FST M,FST(group_continuous_coinduced G top M))
                   (group_coinduced_embedding G (act:K->B->B)))
      (group_coinduced_action G)`; `N:K->bool`]
   GROUP_CONTINUOUS_RESTRICTION_1_COPRIME_INVARIANTS_FINITE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBST1_TAC(ARITH_RULE `2 = SUC 1`) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `group_continuous_coinduced (G:K group) top (M:B group#(A->B->B))`;
    `(group_coinduced_action (G:K group)):K->(K->B)->(K->B)`;
    `quotient_module
      (group_continuous_coinduced (G:K group) top (M:B group#(A->B->B)))
      (group_image (FST M,FST(group_continuous_coinduced G top M))
                   (group_coinduced_embedding G (act:K->B->B)))`;
    `group_quotient_module_action
      (group_continuous_coinduced (G:K group) top (M:B group#(A->B->B)))
      (group_image (FST M,FST(group_continuous_coinduced G top M))
                   (group_coinduced_embedding G (act:K->B->B)))
      (group_coinduced_action G)`;
    `group_coinduced_embedding (G:K group) (act:K->B->B)`;
    `right_coset
       (FST(group_continuous_coinduced (G:K group) top
              (M:B group#(A->B->B))))
       (group_image (FST M,FST(group_continuous_coinduced G top M))
                    (group_coinduced_embedding G (act:K->B->B)))`;
    `N:K->bool`; `1`]
   GROUP_CONTINUOUS_RESTRICTION_INVARIANTS_DIMENSION_SHIFT) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_CONTINUOUS_COINDUCED ORELSE
   MATCH_MP_TAC
     TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_CONTINUOUS_COINDUCED_OPEN) THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[NOT_SUC; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo p of a finite module over a finite group of order prime  *)
(* to p: A/pA and A[p] are isomorphic F_p[G]-modules.                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUBMODULE_QUOTIENT_INTEGER_MOD_RING = prove
 (`!p G (V:B group) (e:int->B->B) (act:K->B->B) X Y.
     group_module integer_ring G (V,e) act /\
     group_submodule integer_ring G (V,e) act X /\
     group_submodule integer_ring G (V,e) act Y /\
     X SUBSET Y /\ IMAGE (e (&p)) Y SUBSET X
     ==> group_module (integer_mod_ring p) G
          (quotient_module (subgroup_generated V Y,e) X)
          (group_quotient_module_action (subgroup_generated V Y,e) X act)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_QUOTIENT_INTEGER_MOD_RING THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                 `act:K->B->B`; `Y:B->bool`]
                   GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                 `act:K->B->B`; `Y:B->bool`] GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[FST; SND; GROUP_SUBMODULE_OF_SUBMODULE;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let GROUP_SUBMODULE_INTEGER_MOD_RING_KILLED = prove
 (`!p G (V:B group) (e:int->B->B) (act:K->B->B) X.
     group_module integer_ring G (V,e) act /\
     group_submodule integer_ring G (V,e) act X /\
     (!x. x IN X ==> e (&p) x = group_id V)
     ==> group_module (integer_mod_ring p) G (subgroup_generated V X,e) act`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `G:K group`;
                 `(subgroup_generated V X,e):B group#(int->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_INTEGER_MOD_RING_KILLED) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                 `act:K->B->B`; `X:B->bool`]
                   GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                 `act:K->B->B`; `X:B->bool`] GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[FST; SND; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED]);;

let GROUP_SUBMODULE_REDUCTION_FINITE_COPRIME =
  let quotient_carrier = prove
   (`!(V:B group) X n.
       abelian_group V /\ X subgroup_of V /\ n subgroup_of V /\ n SUBSET X
       ==> n normal_subgroup_of subgroup_generated V X /\
           group_carrier(quotient_group (subgroup_generated V X) n) =
           {right_coset V n x | x | x IN X} /\
           group_id(quotient_group (subgroup_generated V X) n) = n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `n normal_subgroup_of subgroup_generated (V:B group) X`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
                   ABELIAN_SUBGROUP_GENERATED] THEN
      MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 RIGHT_COSET_SUBGROUP_GENERATED])
  and div_mul_linv = prove
   (`!G x y:A. x IN group_carrier G /\ y IN group_carrier G
               ==> group_div G x (group_mul G (group_inv G y) x) = y`,
    SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL] THEN
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID])
  and homomorphism_linv = prove
   (`!G H (f:A->B) x y.
       group_homomorphism(G,H) f /\ x IN group_carrier G /\
       y IN group_carrier G /\ f x = f y
       ==> f(group_mul G (group_inv G y) x) = group_id H`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                       MATCH_MP GROUP_HOMOMORPHISM_INV th;
                                       GROUP_INV]) THEN
    MATCH_MP_TAC GROUP_MUL_LINV THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [group_homomorphism]) THEN
    ASM SET_TAC[]) in
  prove
   (`!p G (V:B group) (e:int->B->B) (act:K->B->B).
       prime p /\ FINITE(group_carrier G) /\ coprime(CARD(group_carrier G),p) /\
       group_module integer_ring G (V,e) act
       ==> !W. group_submodule integer_ring G (V,e) act W /\ FINITE W
               ==> ?h. group_module_homomorphism (integer_mod_ring p) G
                        (quotient_module (subgroup_generated V W,e)
                           (IMAGE (e (&p)) W),
                         (subgroup_generated V
                            {x | x IN W /\ e (&p) x = group_id V},e))
                        (group_quotient_module_action (subgroup_generated V W,e)
                           (IMAGE (e (&p)) W) act,act) h /\
                       module_isomorphism (integer_mod_ring p)
                        (quotient_module (subgroup_generated V W,e)
                           (IMAGE (e (&p)) W),
                         (subgroup_generated V
                            {x | x IN W /\ e (&p) x = group_id V},e)) h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(integer_mod_ring p) /\
                  ~(ring_of_num (integer_mod_ring p)
                    (CARD(group_carrier(G:K group))) =
                    ring_0 (integer_mod_ring p))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_OF_NUM;
                      INTEGER_MOD_RING_CLAUSES; INT_REM_EQ_0;
                      GSYM num_divides] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ_NONDIVISIBLE; COPRIME_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module_homomorphism integer_ring (G:K group)
        ((V:B group,e:int->B->B),(V,e)) (act:K->B->B,act) (e (&p))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                     `act:K->B->B`; `&p:int`]
                       GROUP_MODULE_HOMOMORPHISM_SMUL) THEN
      ASM_REWRITE_TAC[SND; INTEGER_RING; IN_UNIV];
      ALL_TAC] THEN
    GEN_TAC THEN WF_INDUCT_TAC `CARD(W:B->bool)` THEN STRIP_TAC THEN
    ABBREV_TAC `PW = IMAGE ((e:int->B->B) (&p)) W` THEN
    ABBREV_TAC `KW = {x | x IN W /\ (e:int->B->B) (&p) x = group_id V}` THEN
    SUBGOAL_THEN `(W:B->bool) SUBSET group_carrier V` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                       `act:K->B->B`; `W:B->bool`]
                         GROUP_SUBMODULE_IMP_SUBGROUP) THEN
        ASM_REWRITE_TAC[FST] THEN SIMP_TAC[subgroup_of];
        ALL_TAC] THEN
    SUBGOAL_THEN `PW SUBSET (W:B->bool)` ASSUME_TAC THENL
         [EXPAND_TAC "PW" THEN
          UNDISCH_TAC
           `group_submodule integer_ring (G:K group) (V:B group,e:int->B->B)
              (act:K->B->B) W` THEN
          REWRITE_TAC[group_submodule; submodule] THEN
          DISCH_THEN(MP_TAC o SPEC `&p:int` o CONJUNCT2 o CONJUNCT1) THEN
          REWRITE_TAC[INTEGER_RING; IN_UNIV; SUBSET; FORALL_IN_IMAGE] THEN
          MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_submodule integer_ring (G:K group)
                  (V:B group,e:int->B->B)
        (act:K->B->B) PW` ASSUME_TAC THENL
         [EXPAND_TAC "PW" THEN MATCH_MP_TAC GROUP_SUBMODULE_IMAGE_SUBMODULE THEN
          MAP_EVERY EXISTS_TAC [`(V:B group,e:int->B->B)`; `act:K->B->B`] THEN
          ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_submodule integer_ring (G:K group)
                  (V:B group,e:int->B->B)
        (act:K->B->B) KW /\ KW SUBSET W /\ FINITE(PW:B->bool) /\ FINITE KW`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `KW = (W:B->bool) INTER
                         group_kernel (V,V) ((e:int->B->B) (&p))`
                           SUBST1_TAC THENL
       [EXPAND_TAC "KW" THEN REWRITE_TAC[group_kernel] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[INTER_SUBSET] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUBMODULE_INTER THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                       `(V:B group,e:int->B->B)`; `act:K->B->B`; `act:K->B->B`;
                       `(e:int->B->B) (&p)`] GROUP_SUBMODULE_KERNEL) THEN
        ASM_REWRITE_TAC[FST];
        EXPAND_TAC "PW" THEN MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_INTER THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN W /\ y IN W /\ (e:int->B->B) (&p) x = e (&p) y
            ==> group_mul V x (group_inv V y) IN KW`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "KW" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `group_homomorphism (V,V) ((e:int->B->B) (&p))` ASSUME_TAC
      THENL
       [UNDISCH_TAC
         `group_module_homomorphism integer_ring (G:K group)
            ((V:B group,e:int->B->B),(V,e)) (act:K->B->B,act) (e (&p))` THEN
        SIMP_TAC[group_module_homomorphism; module_homomorphism];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                       `act:K->B->B`; `W:B->bool`]
                         GROUP_SUBMODULE_IMP_SUBGROUP) THEN
        ASM_REWRITE_TAC[FST] THEN REWRITE_TAC[subgroup_of] THEN
        ASM_SMT_TAC[];
        SUBGOAL_THEN `(x:B) IN group_carrier V /\ (y:B) IN group_carrier V`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                           MATCH_MP GROUP_HOMOMORPHISM_INV th;
                                           GROUP_INV]) THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          concl th = `(e:int->B->B) (&p) x = e (&p) y`)) THEN
        MATCH_MP_TAC GROUP_MUL_RINV THEN
        FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [group_homomorphism]) THEN
        ASM SET_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `KW = {group_id(V:B group)}` THENL
     [(SUBGOAL_THEN `PW = (W:B->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "PW" THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `KW:B->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[IN_SING] THEN
      REWRITE_TAC[GSYM group_div] THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
      MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
      UNDISCH_TAC `(W:B->bool) SUBSET group_carrier V` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> CONJ_TAC THEN
        MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MODULE_ISOMORPHISM_TRIVIAL THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUBMODULE_QUOTIENT_INTEGER_MOD_RING THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      MATCH_MP_TAC GROUP_SUBMODULE_INTEGER_MOD_RING_KILLED THEN
      ASM_REWRITE_TAC[IN_SING] THEN
      REWRITE_TAC[FORALL_UNWIND_THM2] THEN
      MP_TAC(ISPECL [`integer_ring`; `V:B group`; `e:int->B->B`]
             MODULE_SMUL_ID) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[group_module];
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[INTEGER_RING; IN_UNIV]];
      REWRITE_TAC[quotient_module; FST] THEN
      MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                     `act:K->B->B`; `W:B->bool`]
                       GROUP_SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
      SUBGOAL_THEN `group_carrier(subgroup_generated V W) = (W:B->bool)`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THENL
       [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
      SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ; CARRIER_NORMAL_SUBGROUP_OF];
      ASM_REWRITE_TAC[FST] THEN
      MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
      REWRITE_TAC[SUBSET_REFL]]);
   (SUBGOAL_THEN `group_id V IN (W:B->bool) /\ group_id V IN (KW:B->bool) /\
                  (e:int->B->B) (&p) (group_id V) = group_id V`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                     `act:K->B->B`; `W:B->bool`]
                       GROUP_SUBMODULE_IMP_SUBGROUP) THEN
      MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                     `act:K->B->B`; `KW:B->bool`]
                       GROUP_SUBMODULE_IMP_SUBGROUP) THEN
      ASM_SIMP_TAC[FST; subgroup_of] THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`integer_ring`; `V:B group`; `e:int->B->B`]
             MODULE_SMUL_ID) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `group_module integer_ring (G:K group)
                       (V:B group,e:int->B->B) (act:K->B->B)` THEN
        SIMP_TAC[group_module];
        DISCH_THEN(MP_TAC o SPEC `&p:int`) THEN
        REWRITE_TAC[INTEGER_RING; IN_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `CARD(PW:B->bool) < CARD(W:B->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `(a:num) <= b /\ ~(a = b) ==> a < b`) THEN
      CONJ_TAC THENL
       [EXPAND_TAC "PW" THEN MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "PW" THEN ASM_SIMP_TAC[CARD_IMAGE_EQ_INJ] THEN
        SUBGOAL_THEN `?x:B. x IN KW /\ ~(x = group_id V)` STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `~(KW = {group_id(V:B group)})` THEN
          UNDISCH_TAC `group_id V IN (KW:B->bool)` THEN SET_TAC[];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`x:B`; `group_id V:B`]) THEN
        UNDISCH_TAC `(x:B) IN KW` THEN EXPAND_TAC "KW" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `PW:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "CARD"))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `PPW = IMAGE ((e:int->B->B) (&p)) PW` THEN
    ABBREV_TAC `KPW = {x | x IN PW /\ (e:int->B->B) (&p) x = group_id V}` THEN
    DISCH_THEN(X_CHOOSE_THEN `g2:(B->bool)->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `KPW = KW INTER (PW:B->bool) /\ PPW SUBSET (PW:B->bool) /\
      group_submodule integer_ring (G:K group) (V:B group,e:int->B->B)
        (act:K->B->B) PPW /\
      group_submodule integer_ring G (V,e) act KPW`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p ==> s) ==> p /\ q /\ r /\ s`) THEN
      REPEAT CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["KPW"; "KW"] THEN ASM SET_TAC[];
        EXPAND_TAC "PPW" THEN
        UNDISCH_TAC
         `group_submodule integer_ring (G:K group) (V:B group,e:int->B->B)
            (act:K->B->B) PW` THEN
        REWRITE_TAC[group_submodule; submodule] THEN
        DISCH_THEN(MP_TAC o SPEC `&p:int` o CONJUNCT2 o CONJUNCT1) THEN
        REWRITE_TAC[INTEGER_RING; IN_UNIV; SUBSET; FORALL_IN_IMAGE] THEN
        MESON_TAC[];
        EXPAND_TAC "PPW" THEN MATCH_MP_TAC GROUP_SUBMODULE_IMAGE_SUBMODULE THEN
        MAP_EVERY EXISTS_TAC [`(V:B group,e:int->B->B)`; `act:K->B->B`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUBMODULE_INTER THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module (integer_mod_ring p) (G:K group)
        (subgroup_generated V KW,e:int->B->B) (act:K->B->B) /\
      group_module (integer_mod_ring p) G (subgroup_generated V KPW,e) act /\
      group_module (integer_mod_ring p) G
        (quotient_module (subgroup_generated V KW,e) KPW)
        (group_quotient_module_action (subgroup_generated V KW,e) KPW act) /\
      group_module (integer_mod_ring p) G
        (quotient_module (subgroup_generated V W,e) PW)
        (group_quotient_module_action (subgroup_generated V W,e) PW act) /\
      group_module (integer_mod_ring p) G
        (quotient_module (subgroup_generated V PW,e) PPW)
        (group_quotient_module_action (subgroup_generated V PW,e) PPW act)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `!x:B. x IN KW ==> (e:int->B->B) (&p) x = group_id V`
      ASSUME_TAC THENL
       [EXPAND_TAC "KW" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUBMODULE_INTEGER_MOD_RING_KILLED THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_SUBMODULE_INTEGER_MOD_RING_KILLED THEN
        ASM_REWRITE_TAC[] THEN
        ASM SET_TAC[];
        MATCH_MP_TAC GROUP_SUBMODULE_QUOTIENT_INTEGER_MOD_RING THEN
        ASM_REWRITE_TAC[INTER_SUBSET] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
        ASM_SIMP_TAC[] THEN ASM SET_TAC[];
        MATCH_MP_TAC GROUP_SUBMODULE_QUOTIENT_INTEGER_MOD_RING THEN
        ASM_REWRITE_TAC[SUBSET_REFL];
        MATCH_MP_TAC GROUP_SUBMODULE_QUOTIENT_INTEGER_MOD_RING THEN
        ASM_REWRITE_TAC[SUBSET_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!X Y. group_submodule integer_ring (G:K group) (V:B group,e:int->B->B)
              (act:K->B->B) X /\ X SUBSET Y
            ==> group_module_homomorphism (integer_mod_ring p) G
                  ((subgroup_generated V X,e),(subgroup_generated V Y,e))
                  (act,act) (\x:B. x) /\
                module_monomorphism (integer_mod_ring p)
                  ((subgroup_generated V X,e),(subgroup_generated V Y,e))
                  (\x:B. x)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_module_homomorphism (integer_mod_ring p) (G:K group)
          ((subgroup_generated V X,e),(subgroup_generated V Y,e))
          (act:K->B->B,act) (\x:B. x)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
                       `(subgroup_generated V X,e):B group#(int->B->B)`;
                       `(V:B group,e:int->B->B)`; `act:K->B->B`; `act:K->B->B`;
                       `Y:B->bool`; `\x:B. x`]
          GROUP_MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
        REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
                         `(V:B group,e:int->B->B)`; `(V:B group,e:int->B->B)`;
                         `act:K->B->B`; `act:K->B->B`; `X:B->bool`; `\x:B. x`]
            GROUP_MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
          REWRITE_TAC[FST; SND; GROUP_MODULE_HOMOMORPHISM_ID];
          MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                         `act:K->B->B`; `X:B->bool`]
            GROUP_SUBMODULE_IMP_SUBGROUP) THEN
          ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID]];
        UNDISCH_TAC
         `group_module_homomorphism (integer_mod_ring p) (G:K group)
            ((subgroup_generated V X,e),(subgroup_generated V Y,e))
            (act:K->B->B,act) (\x:B. x)` THEN
        SIMP_TAC[group_module_homomorphism; module_homomorphism;
                 module_monomorphism; group_monomorphism]];
      ALL_TAC] THEN
    SUBGOAL_THEN `KPW SUBSET (KW:B->bool) /\ KPW SUBSET (PW:B->bool) /\
                  KPW subgroup_of (V:B group)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INTER_SUBSET] THEN
      MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                     `act:K->B->B`; `KPW:B->bool`]
                       GROUP_SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[FST];
      ALL_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      concl th = `KPW = KW INTER (PW:B->bool)`)) THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
                   `(subgroup_generated V KPW,e):B group#(int->B->B)`;
                   `(subgroup_generated V KW,e):B group#(int->B->B)`;
                   `act:K->B->B`; `act:K->B->B`; `\x:B. x`]
      GROUP_MODULE_SHORT_EXACT_QUOTIENT) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[group_image; FST; IMAGE_ID] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
                   `(subgroup_generated V KPW,e):B group#(int->B->B)`;
                   `act:K->B->B`;
                   `(subgroup_generated V KW,e):B group#(int->B->B)`;
                   `act:K->B->B`;
                   `quotient_module (subgroup_generated V KW,e:int->B->B) KPW`;
                   `group_quotient_module_action
                      (subgroup_generated V KW,e:int->B->B) KPW (act:K->B->B)`;
                   `\x:B. x`; `right_coset
                               (subgroup_generated (V:B group) KW) KPW`]
      GROUP_MODULE_SHORT_EXACT_SPLIT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f1:B#(B->bool)->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `group_module integer_ring (G:K group) (subgroup_generated V W,e:int->B->B)
        (act:K->B->B) /\
      group_module integer_ring G (subgroup_generated V PW,e) act /\
      group_module integer_ring G (subgroup_generated V KW,e) act /\
      group_submodule integer_ring G (subgroup_generated V W,e) act PW /\
      group_submodule integer_ring G (subgroup_generated V PW,e) act PPW /\
      group_submodule integer_ring G (subgroup_generated V W,e) act KW /\
      W subgroup_of V /\ PW subgroup_of V /\ KW subgroup_of V /\
      PPW subgroup_of V`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun t ->
        MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                       `act:K->B->B`; t] GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
        MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                       `act:K->B->B`; t] GROUP_SUBMODULE_IMP_SUBGROUP))
       [`W:B->bool`; `PW:B->bool`; `KW:B->bool`; `PPW:B->bool`] THEN
      ASM_SIMP_TAC[FST; SND; GROUP_SUBMODULE_OF_SUBMODULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:K group`;
                   `(subgroup_generated V W,e):B group#(int->B->B)`;
                   `(subgroup_generated V PW,e):B group#(int->B->B)`;
                   `act:K->B->B`; `act:K->B->B`; `PW:B->bool`; `PPW:B->bool`;
                   `(e:int->B->B) (&p)`] GROUP_MODULE_QUOTIENT_MAP) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`integer_ring`; `G:K group`;
                       `(subgroup_generated V W,e):B group#(int->B->B)`;
                       `(V:B group,e:int->B->B)`; `act:K->B->B`; `act:K->B->B`;
                       `PW:B->bool`; `(e:int->B->B) (&p)`]
          GROUP_MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
        REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                         `(V:B group,e:int->B->B)`; `act:K->B->B`;
                         `act:K->B->B`;
                         `W:B->bool`; `(e:int->B->B) (&p)`]
            GROUP_MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
          ASM_REWRITE_TAC[FST; SND];
          ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
          EXPAND_TAC "PW" THEN REWRITE_TAC[SUBSET_REFL]];
        EXPAND_TAC "PPW" THEN REWRITE_TAC[FUN_IN_IMAGE]];
      ALL_TAC] THEN
    ABBREV_TAC
     `pmap = \X. right_coset (subgroup_generated V PW) PPW
                   ((e:int->B->B) (&p) (@x:B. x IN X))` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC `p:num`
                                     MODULE_MAPS_INTEGER_MOD_RING))))
      o check (fun th -> can (find_term ((=) `pmap:(B->bool)->(B->bool)`))
                             (concl th) &&
                         not(is_forall(concl th)))) THEN
    SUBGOAL_THEN
     `group_module_homomorphism integer_ring (G:K group)
        ((subgroup_generated V KW,e:int->B->B),(subgroup_generated V W,e))
        (act:K->B->B,act) (\x:B. x)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `G:K group`;
                     `(subgroup_generated V KW,e):B group#(int->B->B)`;
                     `(V:B group,e:int->B->B)`; `act:K->B->B`; `act:K->B->B`;
                     `W:B->bool`; `\x:B. x`]
        GROUP_MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                       `(V:B group,e:int->B->B)`; `act:K->B->B`; `act:K->B->B`;
                       `KW:B->bool`; `\x:B. x`]
          GROUP_MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        REWRITE_TAC[FST; SND; GROUP_MODULE_HOMOMORPHISM_ID];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:K group`;
                   `(subgroup_generated V KW,e):B group#(int->B->B)`;
                   `(subgroup_generated V W,e):B group#(int->B->B)`;
                   `act:K->B->B`; `act:K->B->B`; `KPW:B->bool`; `PW:B->bool`;
                   `\x:B. x`] GROUP_MODULE_QUOTIENT_MAP) THEN
    ASM_SIMP_TAC[FST; SND; GROUP_SUBMODULE_OF_SUBMODULE] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `imap = \X. right_coset (subgroup_generated V W) PW (@x:B. x IN X)` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC `p:num`
                                     MODULE_MAPS_INTEGER_MOD_RING))))
      o check (fun th -> can (find_term ((=) `imap:(B->bool)->(B->bool)`))
                             (concl th) &&
                         not(is_forall(concl th)))) THEN
    SUBGOAL_THEN `abelian_group (V:B group)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `V:B group`; `e:int->B->B`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `group_module integer_ring (G:K group)
                     (V:B group,e:int->B->B) (act:K->B->B)` THEN
      SIMP_TAC[group_module];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:B group`; `KW:B->bool`; `KPW:B->bool`]
           quotient_carrier) THEN
    MP_TAC(ISPECL [`V:B group`; `W:B->bool`; `PW:B->bool`]
           quotient_carrier) THEN
    MP_TAC(ISPECL [`V:B group`; `PW:B->bool`; `PPW:B->bool`]
           quotient_carrier) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN W
           ==> pmap(right_coset V PW x) =
               right_coset V PPW ((e:int->B->B) (&p) x)) /\
      (!x. x IN KW ==> imap(right_coset V KPW x) = right_coset V PW (x:B))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THENL
       [EXPAND_TAC "pmap" THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `PPW:B->bool`)) (concl th) &&
          not(can (find_term ((=) `pmap:(B->bool)->(B->bool)`)) (concl th))));
        EXPAND_TAC "imap" THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `KPW:B->bool`)) (concl th) &&
          can (find_term ((=) `PW:B->bool`)) (concl th) &&
          not(can (find_term ((=) `imap:(B->bool)->(B->bool)`))
              (concl th))))] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   RIGHT_COSET_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism (V,V) ((e:int->B->B) (&p))`
      ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_module_homomorphism integer_ring (G:K group)
          ((V:B group,e:int->B->B),(V,e)) (act:K->B->B,act) (e (&p))` THEN
      SIMP_TAC[group_module_homomorphism; module_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:B. x IN KW /\ y IN KW /\
              right_coset V PW x = right_coset V PW y
              ==> right_coset V KPW x = right_coset V KPW y`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier V /\ (y:B) IN group_carrier V`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `right_coset V PW (x:B) = right_coset V PW y` THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `KW INTER PW = (KPW:B->bool)`)) THEN
      ASM_SIMP_TAC[IN_INTER; IN_SUBGROUP_DIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:B. x IN W /\ pmap(right_coset V PW x) = (PPW:B->bool)
            ==> ?z. z IN KW /\ right_coset V PW x = right_coset V PW z`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier V /\ (e:int->B->B) (&p) x IN PW /\
                    e (&p) x IN group_carrier V`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `(e:int->B->B) (&p) x IN PW` ASSUME_TAC THENL
         [EXPAND_TAC "PW" THEN ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(e:int->B->B) (&p) x IN PPW` MP_TAC THENL
       [MP_TAC(ISPECL [`V:B group`; `PPW:B->bool`; `(e:int->B->B) (&p) x`]
          RIGHT_COSET_EQ_SUBGROUP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `pmap(right_coset V PW (x:B)) = (PPW:B->bool)` THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if concl th = `IMAGE ((e:int->B->B) (&p)) PW = PPW`
        then SUBST1_TAC(SYM th) else NO_TAC) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(y:B) IN group_carrier V /\ y IN W` STRIP_ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `group_mul V (group_inv V y) (x:B)` THEN CONJ_TAC THENL
       [EXPAND_TAC "KW" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
          ASM_SIMP_TAC[IN_SUBGROUP_INV];
          MATCH_MP_TAC homomorphism_linv THEN ASM_REWRITE_TAC[]];
        ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; GROUP_INV; div_mul_linv]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (integer_mod_ring p)
        (quotient_module (subgroup_generated V KW,e:int->B->B) KPW,
         quotient_module (subgroup_generated V W,e) PW) imap /\
      module_homomorphism (integer_mod_ring p)
        (quotient_module (subgroup_generated V W,e:int->B->B) PW,
         quotient_module (subgroup_generated V PW,e) PPW) pmap`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(fun th ->
        let c = concl th in
        if is_comb c &&
           is_const(fst(strip_comb c)) &&
           fst(dest_const(fst(strip_comb c))) = "group_module_homomorphism" &&
           can (find_term ((=) `integer_mod_ring p`)) c &&
           (can (find_term ((=) `imap:(B->bool)->(B->bool)`)) c ||
            can (find_term ((=) `pmap:(B->bool)->(B->bool)`)) c)
        then ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
                          [group_module_homomorphism] th))
        else NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `short_exact_module_sequence (integer_mod_ring p)
        (quotient_module (subgroup_generated V KW,e:int->B->B) KPW,
         quotient_module (subgroup_generated V W,e) PW,
         quotient_module (subgroup_generated V PW,e) PPW) (imap,pmap)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN;
                      MODULE_MONOMORPHISM_GEN; MODULE_EPIMORPHISM_GEN] THEN
      REWRITE_TAC[quotient_module; FST; group_image] THEN
      ASM_REWRITE_TAC[group_kernel] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Y:B->bool` THEN
        REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
        EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `X:B->bool` (CONJUNCTS_THEN2 SUBST1_TAC
            (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
          ASM_SIMP_TAC[] THEN CONJ_TAC THENL
           [EXISTS_TAC `x:B` THEN ASM SET_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(x:B) IN W /\ (e:int->B->B) (&p) x = group_id V`
          STRIP_ASSUME_TAC THENL
           [UNDISCH_TAC `(x:B) IN KW` THEN EXPAND_TAC "KW" THEN
            SIMP_TAC[IN_ELIM_THM];
            ALL_TAC] THEN
          ASM_SIMP_TAC[] THEN MATCH_MP_TAC RIGHT_COSET_ID THEN
          ASM_SMT_TAC[subgroup_of];
          DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
            ASSUME_TAC) THEN
          FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
            concl th = `Y = right_coset V PW (x:B)`)) THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `PPW:B->bool`)) (concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "?")) (concl th))) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
          EXISTS_TAC `right_coset V KPW (z:B)` THEN ASM_SIMP_TAC[] THEN
          EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[]];
        GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Y:B->bool` THEN
        REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
        EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `X:B->bool` (CONJUNCTS_THEN2 SUBST1_TAC
            (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
          ASM_SIMP_TAC[] THEN EXISTS_TAC `(e:int->B->B) (&p) x` THEN
          REWRITE_TAC[] THEN
          FIRST_ASSUM(fun th ->
            if concl th = `IMAGE ((e:int->B->B) (&p)) W = PW`
            then SUBST1_TAC(SYM th) else NO_TAC) THEN
          ASM_SIMP_TAC[FUN_IN_IMAGE];
          DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
          SUBGOAL_THEN `?x:B. x IN W /\ y = (e:int->B->B) (&p) x`
          STRIP_ASSUME_TAC THENL
           [UNDISCH_TAC `(y:B) IN PW` THEN
            FIRST_ASSUM(fun th ->
              if concl th = `IMAGE ((e:int->B->B) (&p)) W = PW`
              then SUBST1_TAC(SYM th) else NO_TAC) THEN
            REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
            ALL_TAC] THEN
          EXISTS_TAC `right_coset V PW (x:B)` THEN ASM_SIMP_TAC[] THEN
          EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
     `quotient_module (subgroup_generated V KW,e:int->B->B) KPW`;
     `group_quotient_module_action (subgroup_generated V KW,e:int->B->B) KPW
        (act:K->B->B)`;
     `quotient_module (subgroup_generated V W,e:int->B->B) PW`;
     `group_quotient_module_action (subgroup_generated V W,e:int->B->B) PW
        (act:K->B->B)`;
     `quotient_module (subgroup_generated V PW,e:int->B->B) PPW`;
     `group_quotient_module_action (subgroup_generated V PW,e:int->B->B) PPW
        (act:K->B->B)`;
     `imap:(B->bool)->(B->bool)`; `pmap:(B->bool)->(B->bool)`]
     GROUP_MODULE_SHORT_EXACT_SPLIT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f2:(B->bool)#(B->bool)->(B->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
     `quotient_module (subgroup_generated V KW,e:int->B->B) KPW`;
     `quotient_module (subgroup_generated V PW,e:int->B->B) PPW`;
     `group_quotient_module_action (subgroup_generated V KW,e:int->B->B) KPW
        (act:K->B->B)`;
     `group_quotient_module_action (subgroup_generated V PW,e:int->B->B) PPW
        (act:K->B->B)`] GROUP_MODULE_PROD_MODULE_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
     `prod_module (quotient_module (subgroup_generated V KW,e:int->B->B) KPW)
        (quotient_module (subgroup_generated V PW,e:int->B->B) PPW)`;
     `quotient_module (subgroup_generated V W,e:int->B->B) PW`;
     `\g z. group_quotient_module_action (subgroup_generated V KW,e:int->B->B)
             KPW (act:K->B->B) g (FST z),
            group_quotient_module_action (subgroup_generated V PW,e) PPW act g
             (SND z)`;
     `group_quotient_module_action (subgroup_generated V W,e:int->B->B) PW
        (act:K->B->B)`;
     `f2:(B->bool)#(B->bool)->(B->bool)`] GROUP_MODULE_ISOMORPHISM_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f2i:(B->bool)->(B->bool)#(B->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
     `quotient_module (subgroup_generated V KW,e:int->B->B) KPW`;
     `quotient_module (subgroup_generated V KW,e:int->B->B) KPW`;
     `quotient_module (subgroup_generated V PW,e:int->B->B) PPW`;
     `(subgroup_generated (V:B group) KPW,e:int->B->B)`;
     `group_quotient_module_action (subgroup_generated V KW,e:int->B->B) KPW
        (act:K->B->B)`;
     `group_quotient_module_action (subgroup_generated V KW,e:int->B->B) KPW
        (act:K->B->B)`;
     `group_quotient_module_action (subgroup_generated V PW,e:int->B->B) PPW
        (act:K->B->B)`;
     `act:K->B->B`; `\x:B->bool. x`; `g2:(B->bool)->B`]
     GROUP_MODULE_ISOMORPHISM_PROD_MODULE) THEN
    ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID; MODULE_ISOMORPHISM_ID] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `G:K group`;
     `quotient_module (subgroup_generated V KW,e:int->B->B) KPW`;
     `(subgroup_generated (V:B group) KPW,e:int->B->B)`;
     `group_quotient_module_action (subgroup_generated V KW,e:int->B->B) KPW
        (act:K->B->B)`;
     `act:K->B->B`] GROUP_MODULE_ISOMORPHISM_PROD_MODULE_SWAP) THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `(f1:B#(B->bool)->B) o (\(x:B->bool,y:B). y,x) o
      (\(x:B->bool,y:B->bool). (\x:B->bool. x) x,(g2:(B->bool)->B) y) o
      (f2i:(B->bool)->(B->bool)#(B->bool))` THEN
    MATCH_MP_TAC GROUP_MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `prod_module (subgroup_generated (V:B group) KPW,e:int->B->B)
                 (quotient_module (subgroup_generated V KW,e) KPW)` THEN
    EXISTS_TAC `\g z. (act:K->B->B) g (FST z),
                      group_quotient_module_action
                       (subgroup_generated V KW,e:int->B->B) KPW act g
                         (SND z)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `prod_module (quotient_module (subgroup_generated V KW,e) KPW)
                 (subgroup_generated (V:B group) KPW,e:int->B->B)` THEN
    EXISTS_TAC `\g z. group_quotient_module_action
                       (subgroup_generated V KW,e:int->B->B) KPW (act:K->B->B)
                       g (FST z),
                      act g (SND z)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `prod_module (quotient_module (subgroup_generated V KW,e) KPW)
                 (quotient_module
                  (subgroup_generated V PW,e:int->B->B) PPW)` THEN
    EXISTS_TAC `\g z. group_quotient_module_action
                       (subgroup_generated V KW,e:int->B->B) KPW (act:K->B->B)
                       g (FST z),
                      group_quotient_module_action
                       (subgroup_generated V PW,e) PPW act g (SND z)` THEN
    ASM_REWRITE_TAC[])]);;

let GROUP_MODULE_REDUCTION_FINITE_COPRIME = prove
 (`!p G (M:B group#(int->B->B)) (act:K->B->B).
        prime p /\ FINITE(group_carrier G) /\
        coprime(CARD(group_carrier G),p) /\
        group_module integer_ring G M act /\ FINITE(group_carrier(FST M))
        ==> ?h. group_module_homomorphism (integer_mod_ring p) G
                 (quotient_module M
                   (IMAGE (SND M (&p)) (group_carrier(FST M))),
                  (subgroup_generated (FST M)
                    {x | x IN group_carrier(FST M) /\
                         SND M (&p) x = group_id(FST M)},SND M))
                 (group_quotient_module_action M
                   (IMAGE (SND M (&p)) (group_carrier(FST M))) act,act) h /\
                module_isomorphism (integer_mod_ring p)
                 (quotient_module M
                   (IMAGE (SND M (&p)) (group_carrier(FST M))),
                  (subgroup_generated (FST M)
                    {x | x IN group_carrier(FST M) /\
                         SND M (&p) x = group_id(FST M)},SND M)) h`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`p:num`; `G:K group`; `V:B group`; `e:int->B->B`; `act:K->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `G:K group`; `V:B group`; `e:int->B->B`;
                 `act:K->B->B`] GROUP_SUBMODULE_REDUCTION_FINITE_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `group_carrier(V:B group)`) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `(V:B group,e:int->B->B)`;
                 `act:K->B->B`] GROUP_SUBMODULE_TRIVIAL) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas for the vanishing of H^3: the p-part of an element of      *)
(* finite order, p-th roots in a torsion abelian group with p-divisible      *)
(* p-power torsion, exactness with trivial ends, classes of continuous       *)
(* cohomology have finite order, a criterion for H^1(M) -> H^1(N) to be      *)
(* onto, the devissage of the vanishing of H^m for finite modules over a     *)
(* field of characteristic p to the line (over a p-group quotient and over   *)
(* Sylow levels), and discrete r-modules as discrete Z-modules.              *)
(* ------------------------------------------------------------------------- *)

let GROUP_ELEMENT_PPART_DECOMPOSITION = prove
 (`!G (x:A) p m.
     FINITE(group_carrier G) /\ prime p /\ x IN group_carrier G
     ==> ?y z a. y IN group_carrier G /\ z IN group_carrier G /\
                 group_pow G y (p EXP a) = group_id G /\
                 x = group_mul G y (group_pow G z (p EXP m))`,
  REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(group_element_order G (x:A) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THEN
      DISCH_THEN(MP_TAC o SPEC `CARD(group_carrier(G:A group))`) THEN
      ASM_SIMP_TAC[GROUP_POW_GROUP_ORDER; CARD_EQ_0] THEN
      ASM_MESON_TAC[MEMBER_NOT_EMPTY];
      ALL_TAC] THEN
    MP_TAC(SPECL [`group_element_order G (x:A)`; `p:num`]
           INDEX_DECOMPOSITION_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `a = index p (group_element_order G (x:A))` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `coprime(p EXP a,t)` ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_LEXP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `p EXP a`; `t:num`]
      GROUP_ELEMENT_ORDER_COPRIME_DECOMP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `coprime(p EXP m,t)` MP_TAC THENL
     [ASM_MESON_TAC[COPRIME_LEXP]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP CONG_SOLVE) THEN
    DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
    MAP_EVERY EXISTS_TAC [`y:A`; `group_pow G (w:A) s`; `a:num`] THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_EQ_ID; DIVIDES_REFL] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th -> concl th = `group_mul G (y:A) w = x`)) THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_POW_POW] THEN
    GEN_REWRITE_TAC LAND_CONV
      [GSYM(MATCH_MP GROUP_POW_1 (ASSUME `(w:A) IN group_carrier G`))] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ONCE_REWRITE_TAC[CONG_SYM] THEN
    ASM_REWRITE_TAC[]);;

let ABELIAN_GROUP_POW_SURJECTIVE_PPART = prove
 (`!(G:A group) p.
     abelian_group G /\ prime p /\
     (!x. x IN group_carrier G
          ==> ?N. ~(N = 0) /\ group_pow G x N = group_id G) /\
     (!x a. x IN group_carrier G /\ group_pow G x (p EXP a) = group_id G
            ==> ?z. z IN group_carrier G /\ group_pow G z p = x)
     ==> !x. x IN group_carrier G
             ==> ?z. z IN group_carrier G /\ group_pow G z p = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G {x:A}`; `x:A`; `p:num`; `1`]
    GROUP_ELEMENT_PPART_DECOMPOSITION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP; SUBGROUP_GENERATED_INC; IN_SING;
                 SING_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[EXP_1; GROUP_POW_SUBGROUP_GENERATED;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `z:A`
    (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G /\ (z:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:A`; `a:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `group_mul G (w:A) z` THEN
  ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW]);;

let TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_PGROUP_DEVISSAGE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (actp:K->A->A)
    n p m.
     field r /\ prime p /\ ring_char r = p /\
     profinite_group G top /\
     discrete_group_module r G top M act /\ FINITE(group_carrier(FST M)) /\
     discrete_group_module r G top (ring_module r) actp /\
     (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a) /\
     n normal_subgroup_of G /\
     (!g x. g IN n /\ x IN group_carrier(FST M) ==> act g x = x) /\
     FINITE(group_carrier(quotient_group G n)) /\
     pgroup {p} (quotient_group G n) /\
     trivial_group(FST(group_continuous_cohomology G top
                       (ring_module r) actp m))
     ==> trivial_group(FST(group_continuous_cohomology G top M act m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\
    group_module r G (ring_module r) (actp:K->A->A) /\
    module r (M:B group#(A->B->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  SUBGOAL_THEN
   `!k s. group_submodule r G (M:B group#(A->B->B)) (act:K->B->B) s /\
          CARD(group_carrier(FST M)) - CARD s = k /\
          trivial_group(FST(group_continuous_cohomology G (top:K topology)
            (subgroup_generated (FST M) s,SND M) act m))
          ==> trivial_group(FST(group_continuous_cohomology G top M act m))`
  MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `s = group_carrier(FST(M:B group#(A->B->B)))` THENL
       [UNDISCH_TAC
         `trivial_group(FST(group_continuous_cohomology G (top:K topology)
            (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
            (act:K->B->B) m))` THEN
        ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `actp:K->A->A`; `n:K->bool`; `p:num`;
                     `s:B->bool`] GROUP_SUBMODULE_PGROUP_LINE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (X_CHOOSE_THEN `l:B->A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `s subgroup_of FST(M:B group#(A->B->B)) /\ t subgroup_of FST M /\
        s SUBSET group_carrier(FST M) /\ t SUBSET group_carrier(FST M) /\
        FINITE s /\ FINITE t`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                      FINITE_SUBSET];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `CARD(group_carrier(FST(M:B group#(A->B->B)))) - CARD(t:B->bool)` o
        check (fun th -> try rand(fst(dest_imp(snd(dest_forall(concl th))))) =
                             `k:num` with Failure _ -> false)) THEN
      ANTS_TAC THENL
       [SUBGOAL_THEN
         `CARD(s:B->bool) < CARD(t:B->bool) /\
          CARD t <= CARD(group_carrier(FST(M:B group#(A->B->B))))`
        MP_TAC THENL
         [CONJ_TAC THENL [MATCH_MP_TAC CARD_PSUBSET; MATCH_MP_TAC
                          CARD_SUBSET] THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC
         `CARD(group_carrier(FST(M:B group#(A->B->B)))) -
          CARD(s:B->bool) = k` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN
       `discrete_group_module r G (top:K topology)
          (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
            (act:K->B->B) /\
        discrete_group_module r G top
          (subgroup_generated (FST M) t,SND M) act`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GROUP_SUBMODULE]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
                     `act:K->B->B`;
                     `(subgroup_generated (FST(M:B group#(A->B->B))) t,SND M)`;
                     `act:K->B->B`; `ring_module (r:A ring)`; `actp:K->A->A`;
                     `\x:B. x`; `l:B->A`]
        GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT1) THEN
      REWRITE_TAC[MODULE_EXACTNESS_GEN; MODULE_HOMOMORPHISM_GEN] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`FST(group_continuous_cohomology G (top:K topology)
           (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
           (act:K->B->B) m)`;
        `FST(group_continuous_cohomology G (top:K topology)
           (subgroup_generated (FST(M:B group#(A->B->B))) t,SND M)
           (act:K->B->B) m)`;
        `FST(group_continuous_cohomology G (top:K topology)
             (ring_module(r:A ring))
           (actp:K->A->A) m)`;
        `group_continuous_cohomology_map G (top:K topology)
           (subgroup_generated (FST(M:B group#(A->B->B))) t,SND M)
           (act:K->B->B) m (\x:B. x)`;
        `group_continuous_cohomology_map G (top:K topology)
         (ring_module(r:A ring))
           (actp:K->A->A) m (l:B->A)`] TRIVIAL_GROUP_EXACT_MIDDLE) THEN
      ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL
     [`CARD(group_carrier(FST(M:B group#(A->B->B)))) - 1`;
      `{group_id(FST(M:B group#(A->B->B)))}`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CARD_SING] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_submodule; IN_SING] THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_MODULE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[FST] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
      REWRITE_TAC[SUBSET_REFL]] THEN
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_GROUP_SUBMODULE THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_submodule; IN_SING] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_SYLOW_DEVISSAGE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (actp:K->A->A)
    p m.
     field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
     profinite_group G top /\
     discrete_group_module r G top M act /\ FINITE(group_carrier(FST M)) /\
     discrete_group_module r G top (ring_module r) actp /\
     (!S. S subgroup_of G /\ open_in top S /\
          (!g a. g IN S /\ a IN ring_carrier r ==> actp g a = a)
          ==> trivial_group(FST(group_continuous_cohomology
                (subgroup_generated G S) (subtopology top S)
                (ring_module r) actp m)))
     ==> trivial_group(FST(group_continuous_cohomology G top M act m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `actp:K->A->A`; `p:num`]
    PROFINITE_GROUP_SYLOW_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:K->bool` (X_CHOOSE_THEN `n:K->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `S:K->bool`; `m:num`]
    GROUP_CONTINUOUS_RESTRICTION_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_KERNEL_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `trivial_group(FST(group_continuous_cohomology (subgroup_generated G S)
      (subtopology (top:K topology) S) (M:B group#(A->B->B)) (act:K->B->B) m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_PGROUP_DEVISSAGE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `actp:K->A->A`; `n:K->bool`; `p:num`] THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[trivial_group] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN REWRITE_TAC[IN_SING] THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [trivial_group]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM IN_SING; GSYM th]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "module_homomorphism" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[]);;

let DISCRETE_GROUP_MODULE_INTEGER_RING_ZPOW = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
     discrete_group_module r G top M act
     ==> discrete_group_module integer_ring G top
           (FST M,\n x. group_zpow (FST M) x n) act`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `top:K topology`; `V:B group`; `e:A->B->B`;
    `act:K->B->B`] THEN
  REWRITE_TAC[discrete_group_module; group_module; FST] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "module_homomorphism"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW]]);;

(* ------------------------------------------------------------------------- *)
(* Galois theory and number fields inside Qbar: the compositum of a          *)
(* finite Galois subfield with a Galois orbit, number subfields as finite    *)
(* extensions of the prime field, and finite Galois subfields inside Q_S.    *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION = prove
 (`!(k:A ring) e.
        e subfield_of k /\ number_field(subfield_generated k e)
        ==> finite_extension(subfield_generated k {},
                             subfield_generated k e) I`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
  REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; RING_0_IN_SUBFIELD_GENERATED]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND = prove
 (`!(k:A ring) (S:(A->bool)->bool) e1 e2.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     e1 IN finite_galois_subfields(subfield_generated k {},k) I /\
     e1 SUBSET maximal_unramified_outside
       (subfield_generated k {},k) I S /\
     e2 IN finite_galois_subfields(subfield_generated k {},k) I /\
     e2 SUBSET maximal_unramified_outside
       (subfield_generated k {},k) I S
     ==> ?e. e IN finite_galois_subfields(subfield_generated k {},k) I /\
             e SUBSET
             maximal_unramified_outside
               (subfield_generated k {},k) I S /\
             e1 SUBSET e /\ e2 SUBSET e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!e. e IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I
        ==> (e SUBSET maximal_unramified_outside
                       (subfield_generated k {},k) I
                       (S:(A->bool)->bool) <=>
             unramified_outside (subfield_generated k {},k) I S e)`
  (fun th -> RULE_ASSUM_TAC(fun a -> try REWRITE_RULE[MATCH_MP th
     (ASSUME(lhand(lhand(concl a))))] a with Failure _ -> a) THEN
     ASSUME_TAC th) THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`; `e2:A->bool`]
    UNRAMIFIED_OUTSIDE_COMPOSITUM) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `ring_carrier(subfield_generated k ((e1:A->bool) UNION e2))` THEN
  ASM_MESON_TAC[]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_SUPERSET = prove
 (`!(k:A ring) (S:(A->bool)->bool) e.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e SUBSET maximal_unramified_outside (subfield_generated k {},k) I S
     ==> ?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
              e' SUBSET
              maximal_unramified_outside
                (subfield_generated k {},k) I S /\
              e SUBSET e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_SUBEXTENSION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION;
               NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
    UNDISCH_TAC `(e:A->bool) subfield_of k` THEN
    SIMP_TAC[subfield_of; subring_of];
    DISCH_THEN(X_CHOOSE_THEN `e':A->bool` STRIP_ASSUME_TAC o CONJUNCT1)] THEN
  EXISTS_TAC `e':A->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`; `e':A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* S-units in subfields and under Galois automorphisms.                      *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INTEGERS_PRIME_SUBFIELD_IDEALS_SUBSET = prove
 (`!(k:A ring) (S:(A->bool)->bool) e.
     field k /\ e subfield_of k /\
     ring_carrier(subfield_generated k {}) SUBSET e /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {})) s)
     ==> !s. s IN S
             ==> s SUBSET ring_carrier(ring_of_integers(subfield_generated k
                                                        e))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated k {},
                      subfield_generated k e) (I:A->A)`
  MP_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
  REWRITE_TAC[ring_homomorphism; IMAGE_I] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(SET_RULE
   `!s t u:A->bool. u SUBSET s ==> s SUBSET t ==> u SUBSET t`) THEN
  MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN ASM_SIMP_TAC[]);;

let RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL_GENERATED_SUBSET = prove
 (`!(k:A ring) e t W.
        field k /\ ring_char k = 0 /\
        ring_ideal (ring_of_integers(subfield_generated k e)) W /\
        ring_of_num k t IN W
        ==> ideal_generated (ring_of_integers(subfield_generated k {}))
              {ring_of_num k t} SUBSET W`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num k t IN
    ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) {})`;
                   `t:num`] RING_OF_NUM) THEN
    REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; SUBSET; IN_ELIM_THM; ring_divides] THEN
  X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(y:A) IN
    ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))` THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; IN_ELIM_THM;
               IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
  REWRITE_TAC[RING_OF_INTEGERS; SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring) (ring_of_num k t) (ring_of_int k n) =
    ring_mul (ring_of_integers(subfield_generated k e)) (ring_of_num k t)
             (ring_of_int (ring_of_integers(subfield_generated k e)) n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS; SUBFIELD_GENERATED] THEN
    REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED;
                RING_OF_INT_SUBFIELD_GENERATED];
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[RING_OF_INT]]);;

let NUMBER_FIELD_FINITE_PRIMES_OVER_FINITE_SET = prove
 (`!(k:A ring) S e (q:(A->bool)->num).
        field k /\ ring_char k = 0 /\
        e subfield_of k /\ number_field(subfield_generated k e) /\ FINITE S /\
        (!s. s IN S
             ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
                 ~(s = {ring_0 k})) /\
        (!W. W IN {W | prime_ideal
                   (ring_of_integers (subfield_generated k e)) W /\
                       ~(W = {ring_0 (subfield_generated k e)})}
             ==> ring_of_num k (q W) IN W)
        ==> FINITE {W | W IN {W | prime_ideal
                                   (ring_of_integers
                                    (subfield_generated k e)) W /\
                                  ~(W = {ring_0 (subfield_generated k e)})} /\
                        ideal_generated
                          (ring_of_integers(subfield_generated k {}))
                          {ring_of_num k (q W)} IN S}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(subfield_generated (k:A ring) {}) /\
    ring_homomorphism(subfield_generated k {},subfield_generated k e) I`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e:A->bool`]
      NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\s. {P | prime_ideal
                             (ring_of_integers
                              (subfield_generated (k:A ring) e)) P /\
                           IMAGE I s SUBSET P}) S)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`;
                   `subfield_generated (k:A ring) e`; `I:A->A`; `s:A->bool`]
      NUMBER_FIELD_PRIME_DECOMPOSITION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBFIELD_GENERATED] THEN ASM_SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  X_GEN_TAC `W:A->bool` THEN STRIP_TAC THEN
  EXISTS_TAC `ideal_generated
                (ring_of_integers(subfield_generated (k:A ring) {}))
                {ring_of_num k ((q:(A->bool)->num) W)}` THEN
  ASM_REWRITE_TAC[IMAGE_I; IN_ELIM_THM] THEN
  MATCH_MP_TAC RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL_GENERATED_SUBSET THEN
  EXISTS_TAC `e:A->bool` THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let S_UNIT_GROUP_SUBFIELD = prove
 (`!(k:A ring) (S:(A->bool)->bool) e e' x.
     field k /\ e subfield_of k /\ e' subfield_of k /\ e SUBSET e' /\
     number_field(subfield_generated k e) /\
     number_field(subfield_generated k e') /\
     (!s. s IN S
          ==> s SUBSET ring_carrier(ring_of_integers(subfield_generated k
                                                     e))) /\
     x IN e
     ==> (x IN group_carrier(s_unit_group (subfield_generated k e)
               {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
                    ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}) <=>
          x IN group_carrier(s_unit_group (subfield_generated k e')
               {P | prime_ideal (ring_of_integers(subfield_generated k e')) P /\
                    ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
               CONJUNCT2 SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN `(x:A) IN e'` (fun th -> REWRITE_TAC[th]) THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `x = ring_0(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TAUT `p /\ q /\ ~(p /\ q /\ r) <=> p /\ q /\ ~r`] THEN
  SUBGOAL_THEN `field(subfield_generated k (e:A->bool)) /\
                field(subfield_generated k (e':A->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(subfield_generated k e,
                                  subfield_generated k e') (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
        ~(Q = {ring_0 k})
        ==> dedekind_valuation (ring_of_integers(subfield_generated k e'),
                                subfield_generated k e') I Q x =
            &(ramification_index (ring_of_integers(subfield_generated k e),
                                  ring_of_integers(subfield_generated k e'))
                                 I Q) *
            dedekind_valuation (ring_of_integers(subfield_generated k e),
                                subfield_generated k e) I
              {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                      e)) /\
                   (y:A) IN Q} x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`; `I:A->A`;
                   `Q:A->bool`; `x:A`]
       NUMBER_FIELD_VALUATION_RAMIFICATION_INDEX) THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
        ~(Q = {ring_0 k})
        ==> prime_ideal (ring_of_integers(subfield_generated k e))
              {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                      e)) /\
                   (y:A) IN Q} /\
            ~({y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                      e)) /\
                   (y:A) IN Q} = {ring_0 k}) /\
            ~(ramification_index (ring_of_integers(subfield_generated k e),
                                  ring_of_integers(subfield_generated k e'))
                                 I Q = 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`; `I:A->A`;
                   `Q:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`; `I:A->A`;
                   `p:A->bool`; `Q:A->bool`]
       RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I; I_THM] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DEDEKIND_RAMIFICATION_INDEX_NONZERO THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 RING_MONOMORPHISM_RING_OF_INTEGERS;
                 CONJUNCT2 SUBFIELD_GENERATED; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers(subfield_generated k e)) p /\
        ~(p = {ring_0 k})
        ==> ?Q. prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
                ~(Q = {ring_0 k}) /\
                {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                        e)) /\
                     (y:A) IN Q} = p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`; `I:A->A`;
                   `p:A->bool`] NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`;
                   `p:A->bool`; `Q:A->bool`]
       NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I; I_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`; `I:A->A`;
                   `p:A->bool`; `Q:A->bool`]
       RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I; I_THM];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
           (y:A) IN Q}`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[INT_MUL_RZERO]];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?Q. prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
          ~(Q = {ring_0 k}) /\
          {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
               (y:A) IN Q} = p`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_ENTIRE; INT_OF_NUM_EQ]]);;

let GALOIS_GROUP_PRIMES_ABOVE_IMAGE = prove
 (`!(k:A ring) (S:(A->bool)->bool) e f Q.
     field k /\ e subfield_of k /\
     (!s. s IN S ==> s SUBSET ring_carrier(subfield_generated k {})) /\
     f IN group_carrier(galois_group(subfield_generated k {},
                                     subfield_generated k e) I) /\
     Q IN {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
               ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}
     ==> IMAGE f Q IN
         {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
              ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(Q:A->bool) SUBSET
                ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k (e:A->bool)`;
                 `ring_of_integers(subfield_generated k (e:A->bool))`;
                 `f:A->A`; `Q:A->bool`] GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
  ANTS_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated k e,
                                  subfield_generated k e) (f:A->A)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier(subfield_generated k {}) ==> f x = x`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},
                                             subfield_generated k e) I)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(Q = {ring_0(k:A ring)})` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:A->A) y IN {ring_0 k}` MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
      SUBGOAL_THEN `(f:A->A)(ring_0 k) = ring_0 k` MP_TAC THENL
       [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
         `ring_homomorphism(subfield_generated k e,
                            subfield_generated k e) (f:A->A)`)) THEN
        REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(y:A) IN ring_carrier(subfield_generated k e) /\
        ring_0 k IN ring_carrier(subfield_generated k e)`
      MP_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
          REWRITE_TAC[RING_0_IN_SUBFIELD_GENERATED]];
        ASM_SMT_TAC[PERMUTES_INJECTIVE]];
      REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      MP_TAC(ISPECL [`ring_of_integers(subfield_generated k (e:A->bool))`;
                     `Q:A->bool`] IN_RING_IDEAL_0) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS;
                   CONJUNCT2 SUBFIELD_GENERATED]];
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `x:A` THEN ASM SET_TAC[]]);;

let S_UNIT_GROUP_GALOIS_IMAGE = prove
 (`!(k:A ring) (S:(A->bool)->bool) e f u.
     field k /\ e subfield_of k /\ number_field(subfield_generated k e) /\
     (!s. s IN S ==> s SUBSET ring_carrier(subfield_generated k {})) /\
     f IN group_carrier(galois_group(subfield_generated k {},
                                     subfield_generated k e) I) /\
     u IN group_carrier(s_unit_group (subfield_generated k e)
            {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
                 ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})
     ==> f u IN group_carrier(s_unit_group (subfield_generated k e)
            {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
                 ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                 `subfield_generated k (e:A->bool)`; `I:A->A`;
                 `{P | prime_ideal
                   (ring_of_integers(subfield_generated k e)) P /\
                       ~(P = {ring_0 k}) /\
                       ?s. (s:A->bool) IN S /\ s SUBSET P}`]
    GROUP_MODULE_S_UNIT_GROUP_GALOIS) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `Q:A->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_PRIMES_ABOVE_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module; group_action] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:A->A`; `u:A`] o
             CONJUNCT1 o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let QBAR_S_UNIT_GROUP_CONJUGATE = prove
 (`!(k:A ring) (S:(A->bool)->bool) e f u.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S ==> s SUBSET ring_carrier(subfield_generated k {})) /\
     e IN finite_galois_subfields(subfield_generated k {},k) I /\
     f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
     u IN group_carrier(s_unit_group (subfield_generated k e)
            {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
                 ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})
     ==> f u IN group_carrier(s_unit_group (subfield_generated k e)
            {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
                 ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism; group_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `f:A->A` o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
             CONJUNCT1 o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                 `\x:A. if x IN e then (f:A->A) x else x`; `u:A`]
    S_UNIT_GROUP_GALOIS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A) IN e` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC
   `(u:A) IN group_carrier(s_unit_group (subfield_generated k e)
      {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
           ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})` THEN
  ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kummer roots of S-units: the field they generate is unramified            *)
(* outside S.                                                                *)
(* ------------------------------------------------------------------------- *)

let QBAR_KUMMER_ROOT_S_UNIT = prove
 (`!p (k:A ring) (S:(A->bool)->bool) e u a.
   prime p /\ ring_char k = 0 /\
   galois_extension(subfield_generated k {},k) I /\
   (!s. s IN S
        ==> prime_ideal (ring_of_integers
                         (subfield_generated k {})) s /\
            ~(s = {ring_0 k})) /\
   ideal_generated (ring_of_integers (subfield_generated k {}))
                   {ring_of_num k p} IN S /\
   e IN finite_galois_subfields(subfield_generated k {},k) I /\
   e SUBSET maximal_unramified_outside
     (subfield_generated k {},k) I S /\
   (!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> f u IN group_carrier(s_unit_group (subfield_generated k e)
                 {P | prime_ideal
                  (ring_of_integers(subfield_generated k e)) P /\
                      ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})) /\
   a IN ring_carrier k /\ ring_pow k a p = u
   ==> ?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
            e' SUBSET
            maximal_unramified_outside
              (subfield_generated k {},k) I S /\
            a IN group_carrier(s_unit_group (subfield_generated k e')
                 {P | prime_ideal
                  (ring_of_integers(subfield_generated k e')) P /\
                      ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `C = {f (a:A) | f IN group_carrier(galois_group
                    (subfield_generated k {},k) I)}` THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e:A->bool`; `a:A`]
                   FINITE_GALOIS_SUBFIELDS_ORBIT_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f x. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
          x IN ring_carrier k ==> (f:A->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN C /\ C SUBSET ring_carrier k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `I:A->A` THEN
      REWRITE_TAC[GALOIS_GROUP_I; I_THM];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->bool) UNION C SUBSET ring_carrier(subfield_generated k (e UNION C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[UNION_SUBSET; SUBFIELD_OF_IMP_SUBSET] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e' =
              ring_carrier(subfield_generated k ((e:A->bool) UNION C))` THEN
  EXISTS_TAC `e':A->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNION_SUBSET]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
    concl th = `(e:A->bool) SUBSET e' /\ (C:A->bool) SUBSET e'`)) THEN
SUBGOAL_THEN
   `!e1. e1 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I
         ==> !s. s IN (S:(A->bool)->bool)
                 ==> s SUBSET
                     ring_carrier(ring_of_integers(subfield_generated k e1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e1:A->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `e1:A->bool`]
      FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
    REWRITE_TAC[ring_homomorphism; IMAGE_I] THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
SUBGOAL_THEN
   `(u:A) IN group_carrier(s_unit_group (subfield_generated k e)
      {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
           ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `I:A->A` o check (fun th ->
      can (find_term ((=) `u:A`)) (concl th) && is_forall(concl th))) THEN
    REWRITE_TAC[GALOIS_GROUP_I; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN e /\ ~(u = ring_0 k)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(u:A) IN group_carrier(s_unit_group (subfield_generated k e)
        {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
             ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN group_carrier(s_unit_group (subfield_generated k e')
      {P | prime_ideal (ring_of_integers(subfield_generated k e')) P /\
           ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                   `e':A->bool`; `u:A`] S_UNIT_GROUP_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `e1:A->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN e'` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a = ring_0(k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(u = ring_0(k:A ring))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_pow k a p = (u:A)`)) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated k e,
                                  subfield_generated k e') (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(u:A) IN group_carrier(s_unit_group (subfield_generated k e')
        {P | prime_ideal (ring_of_integers(subfield_generated k e')) P /\
             ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_pow k a p = (u:A)`)) THEN
    MP_TAC(ISPECL [`subfield_generated k (e':A->bool)`; `Q:A->bool`; `a:A`;
                   `p:num`] NUMBER_FIELD_VALUATION_POW) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!e1. e1 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I
         ==> (e1 SUBSET maximal_unramified_outside
                         (subfield_generated k {},k) I
                         (S:(A->bool)->bool) <=>
              unramified_outside (subfield_generated k {},k) I S e1)`
  (fun th ->
     MP_TAC(MATCH_MP th (ASSUME
       `e IN finite_galois_subfields(subfield_generated (k:A ring)
                                       {},k) I`)) THEN
     MP_TAC(MATCH_MP th (ASSUME
       `e' IN finite_galois_subfields(subfield_generated (k:A ring)
                                        {},k) I`))) THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED;
               GALOIS_IMP_FIELD_EXTENSION] THEN
  REWRITE_TAC[RING_OF_INTEGERS; CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REWRITE_TAC[weakly_unramified; IMAGE_I] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
SUBGOAL_THEN `!s. s IN (S:(A->bool)->bool) /\ s SUBSET P ==> F`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `maximal_ideal (ring_of_integers(subfield_generated (k:A ring) {})) s`
    MP_TAC THENL
     [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[maximal_ideal] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[] THEN EXISTS_TAC `P:A->bool` THEN
    ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL; PSUBSET] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k (e':A->bool)`;
                 `P:A->bool`; `Q:A->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; IMAGE_I; CONJUNCT2 SUBFIELD_GENERATED;
               I_THM] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `e':A->bool`]
      FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e':A->bool`]
      FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k (e':A->bool)`;
                 `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; IMAGE_I; CONJUNCT2
               SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `P' = {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
              (y:A) IN Q}` THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k e)) P' /\
    ~(P' = {ring_0(k:A ring)})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`; `I:A->A`;
                   `Q:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; CONJUNCT2 SUBFIELD_GENERATED;
                 IMAGE_I] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`; `I:A->A`;
                   `P0:A->bool`; `Q:A->bool`]
       RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; CONJUNCT2 SUBFIELD_GENERATED;
                 IMAGE_I; I_THM] THEN
    DISCH_TAC THEN EXPAND_TAC "P'" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN
   `group_carrier(inertia_group(subfield_generated k e,subfield_generated k e')
       I (ring_of_integers(subfield_generated k e')) Q) = {I:A->A}`
  ASSUME_TAC THENL
[(MATCH_MP_TAC NUMBER_FIELD_KUMMER_INERTIA_GROUP THEN
  MAP_EVERY EXISTS_TAC [`C:A->bool`; `p:num`; `P':A->bool`] THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I;
               RING_OF_NUM_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
               I_THM] THEN
SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_homomorphism(k,k) (f:A->A) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ f x = f y
                   ==> x = y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    ASM_SMT_TAC[PERMUTES_INJECTIVE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
[(EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN
  X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:A->A` o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "ring_homomorphism")) (concl th) &&
    is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(a = ring_0(k:A ring))` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0]);
 (SUBGOAL_THEN
   `!s. s IN (S:(A->bool)->bool)
        ==> s SUBSET ring_carrier(subfield_generated k {})`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))` THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
    MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "prime_ideal")) (concl th) &&
      not(can (find_term ((=) `e1:A->bool`)) (concl th)) &&
      not(can (find_term ((=) `P:A->bool`)) (concl th)))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:A` THEN X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
  EXISTS_TAC `(f:A->A) u` THEN
  FIRST_X_ASSUM(fun fth ->
    if concl fth = `(f:A->A) IN group_carrier(galois_group
                      (subfield_generated (k:A ring) {},k) I)`
    then
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP fth o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_homomorphism")) (concl th) &&
        is_forall(concl th))) THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP fth o check (fun th ->
        can (find_term ((=) `u:A`)) (concl th) && is_forall(concl th)))
    else NO_TAC) THEN
  ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM; CONJUNCT2 SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_pow k a p = (u:A)`)) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(k:A ring,k) f`)) THEN
    ASM_REWRITE_TAC[];
    (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
      snd(strip_forall(concl th)) =
        `(s:A->bool) IN S /\ s SUBSET P ==> F`)) THEN
  ASM_REWRITE_TAC[] THEN
FIRST_ASSUM(fun th ->
      if aconv (concl th)
        `{a | a IN ring_carrier(subfield_generated k {}) /\
                          (a:A) IN Q} = P`
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
      snd(strip_forall(concl th)) =
      `(s:A->bool) IN S
       ==> s SUBSET ring_carrier(subfield_generated k {})`)) THEN
    ASM SET_TAC[];
    UNDISCH_TAC `(s:A->bool) SUBSET P'` THEN EXPAND_TAC "P'" THEN
    ASM SET_TAC[]])]);
 (MP_TAC(ISPECL [`k:A ring`; `(e:A->bool) UNION C`; `e':A->bool`]
    SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
  ASM_REWRITE_TAC[UNION_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    if aconv (concl th)
       `ring_carrier(subfield_generated k ((e:A->bool) UNION C)) = e'`
    then GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th] else NO_TAC) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]);
 (DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                    {ring_of_num k p}` o check (fun th ->
      snd(strip_forall(concl th)) =
        `(s:A->bool) IN S /\ s SUBSET P ==> F`)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET; EMPTY_SUBSET] THEN
  FIRST_ASSUM(fun th ->
      if aconv (concl th)
         `{a | a IN ring_carrier(subfield_generated k {}) /\
               (a:A) IN Q} = P`
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k {}:A ring`; `p:num`]
      RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
    UNDISCH_TAC `ring_of_num k p IN (P':A->bool)` THEN EXPAND_TAC "P'" THEN
    SET_TAC[]]);
 (EXPAND_TAC "P'" THEN SET_TAC[])]);
 (MATCH_MP_TAC(SET_RULE
   `!s t (x:B). x IN s /\ (!y. y IN s ==> y IN t) /\ t = {x} ==> s = {x}`) THEN
  EXISTS_TAC
   `group_carrier(inertia_group(subfield_generated k e,subfield_generated k e')
       I (ring_of_integers(subfield_generated k e')) (Q:A->bool))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPEC
     `inertia_group(subfield_generated k {},subfield_generated k e')
       I (ring_of_integers(subfield_generated (k:A ring) e'))
       (Q:A->bool)` GROUP_ID) THEN
    REWRITE_TAC[INERTIA_GROUP];
    ALL_TAC] THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:A. x IN e ==> f x = x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `e:A->bool`; `e':A->bool`; `P:A->bool`;
                   `Q:A->bool`; `f:A->A`]
                     INERTIA_GROUP_UNRAMIFIED_SUBFIELD) THEN
    ASM_SIMP_TAC[IMAGE_I; CONJUNCT2 SUBFIELD_GENERATED;
                 NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED;
                 FIELD_SUBFIELD_GENERATED; PRIME_IMP_RING_IDEAL;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM; GALOIS_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(f:A->A) IN
    group_carrier(inertia_group(subfield_generated k {},
                                subfield_generated k e')
       I (ring_of_integers(subfield_generated k e')) Q)` THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`I:A->A`; t; `subfield_generated k (e':A->bool)`;
                   `ring_of_integers(subfield_generated k (e':A->bool))`;
                   `Q:A->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN CONJ_TAC THENL
       [MESON_TAC[DECOMPOSITION_GROUP_RING_OF_INTEGERS];
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
      DISCH_THEN SUBST1_TAC])
   [`subfield_generated k {}:A ring`;
    `subfield_generated k (e:A->bool)`] THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
  ASM_SIMP_TAC[] THEN
STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `{I:A->A}` &&
       can (find_term ((=) `subfield_generated k (e:A->bool)`)) (concl th)
    then SUBST1_TAC(SYM th) else NO_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k (e:A->bool)`;
                 `subfield_generated k (e':A->bool)`;
                 `ring_of_integers(subfield_generated k (e':A->bool))`;
                 `Q:A->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN CONJ_TAC THENL
     [MESON_TAC[DECOMPOSITION_GROUP_RING_OF_INTEGERS];
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
  ASM_SIMP_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* The inputs of the Kummer criterion for elements whose valuations at the   *)
(* primes outside S are divisible by p (the inertia criterion and the        *)
(* Galois conjugates); the criterion, at p^m, is QBAR_KUMMER_ROOT_DIVIDES,   *)
(* after the valuation transfer.                                             *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_KUMMER_INERTIA_GROUP_DIVIDES = prove
 (`!(h:A->B) k l s p P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        s SUBSET ring_carrier l /\ ~(ring_0 l IN s) /\
        (!a. a IN s
             ==> ?c. c IN ring_carrier k /\ ring_pow l a p = h c /\
                     &p divides
                     dedekind_valuation (ring_of_integers k,k) I P c) /\
        subfield_generated l (IMAGE h (ring_carrier k) UNION s) = l /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(ring_of_num k p IN P) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "int_divides"))
        (concl th))) THEN
  REWRITE_TAC[int_divides; LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:B->A`; `d:B->int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a:B. a IN s
          ==> ?t. t IN ring_carrier(k:A ring) /\ ~(t = ring_0 k) /\
                  dedekind_valuation (ring_of_integers k,k) I (P:A->bool) t =
                  (d:B->int) a`
  MP_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                   `{P:A->bool}`; `\Q:A->bool. (d:B->int) a`]
       DEDEKIND_VALUATION_WEAK_APPROXIMATION) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2;
                    RING_OF_INTEGERS] THEN
    MESON_TAC[];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `t:B->A` THEN DISCH_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN s
          ==> a IN ring_carrier l /\ ~(a = ring_0 l) /\
              (h:A->B)((t:B->A) a) IN ring_carrier l /\
              ~(h(t a) = ring_0 l) /\
              ~((c:B->A) a = ring_0 k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(t:B->A) a`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(c:B->A) a`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier l /\ ~(a = ring_0 l)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `ring_pow l (a:B) p = (h:A->B)((c:B->A) a)` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC NUMBER_FIELD_KUMMER_INERTIA_GROUP THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (\a:B. ring_mul l a (ring_inv l ((h:A->B)((t:B->A) a)))) s`;
    `p:num`; `P:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a:B. a IN s
          ==> ring_mul l a (ring_inv l ((h:A->B)((t:B->A) a))) IN
              ring_carrier l /\
              ~(ring_mul l a (ring_inv l (h(t a))) = ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(c:B->A) a = ring_0 k`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    (X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(c:B->A) a IN ring_carrier k /\ ring_pow l a p = (h:A->B)(c a) /\
        dedekind_valuation (ring_of_integers k,k) I P (c a) = &p *
          (d:B->int) a /\
        (t:B->A) a IN ring_carrier k /\ ~(t a = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P (t a) = d a /\
        a IN ring_carrier l /\ ~(c a = ring_0 k) /\ h(t a) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXISTS_TAC
       `ring_mul k ((c:B->A) a) (ring_inv k (ring_pow k ((t:B->A) a) p))` THEN
      SUBGOAL_THEN
       `ring_pow k ((t:B->A) a) p IN ring_carrier k /\
        ~(ring_pow k (t a) p = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_INV];
        ASM_SIMP_TAC[RING_MUL_POW; RING_INV; RING_POW_INV; RING_POW;
          MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism(k:A ring,l:B ring) h`);
          MATCH_MP RING_HOMOMORPHISM_POW
            (ASSUME `ring_homomorphism(k:A ring,l:B ring) h`);
          MATCH_MP FIELD_HOMOMORPHISM_INV
            (CONJ (ASSUME `field(k:A ring)`)
                  (ASSUME `ring_homomorphism(k:A ring,l:B ring) h`))];
        ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_INV;
                     NUMBER_FIELD_VALUATION_POW; RING_INV; FIELD_INV_EQ_0] THEN
        INT_ARITH_TAC]);
    (ABBREV_TAC
       `X' = IMAGE (h:A->B) (ring_carrier k) UNION
             IMAGE (\a:B. ring_mul l a (ring_inv l (h((t:B->A) a)))) s` THEN
      SUBGOAL_THEN `(X':B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
       [EXPAND_TAC "X'" THEN
        REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN `(X':B->bool) SUBSET ring_carrier(subfield_generated l X')`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBFIELD_OF_IMP_SUBSET THEN
        ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `l:B ring` &&
           can (find_term (fun t -> t = `s:B->bool`)) (concl th)
        then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th] else NO_TAC) THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
      REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `X':B->bool` THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "X'" THEN REWRITE_TAC[SUBSET_UNION];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(a:B) IN ring_carrier l /\ (h:A->B)((t:B->A) a) IN ring_carrier l /\
        ~(h(t a) = ring_0 l)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l a (ring_inv l ((h:A->B)((t:B->A) a))) IN
          ring_carrier(subfield_generated l X') /\
        h(t a) IN ring_carrier(subfield_generated l X')`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          concl th = `(X':B->bool) SUBSET
                      ring_carrier(subfield_generated l X')`))
        THEN EXPAND_TAC "X'" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THENL
         [DISJ2_TAC THEN EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[];
          DISJ1_TAC THEN EXISTS_TAC `(t:B->A) a` THEN ASM_SMT_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(a:B) = ring_mul l (ring_mul l a (ring_inv l ((h:A->B)((t:B->A) a))))
                           (h(t a))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                     RING_MUL_RID];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated l (X':B->bool)`;
                     `ring_mul l a (ring_inv l ((h:A->B)((t:B->A) a)))`;
                     `(h:A->B)((t:B->A) a)`] RING_MUL) THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED])]);;

let GALOIS_GROUP_DEDEKIND_VALUATION_DIVIDES_IMAGE = prove
 (`!(k:A ring) (S:(A->bool)->bool) e f u p.
     field k /\ e subfield_of k /\ number_field(subfield_generated k e) /\
     (!s. s IN S ==> s SUBSET ring_carrier(subfield_generated k {})) /\
     f IN group_carrier(galois_group(subfield_generated k {},
                                     subfield_generated k e) I) /\
     u IN e /\ ~(u = ring_0 k) /\
     (!P. prime_ideal (ring_of_integers(subfield_generated k e)) P /\
          ~(P = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET P)
          ==> &p divides
              dedekind_valuation (ring_of_integers(subfield_generated k e),
                                  subfield_generated k e) I P u)
     ==> f u IN e /\ ~(f u = ring_0 k) /\
         (!P. prime_ideal (ring_of_integers(subfield_generated k e)) P /\
              ~(P = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET P)
              ==> &p divides
                  dedekind_valuation (ring_of_integers(subfield_generated k e),
                                      subfield_generated k e) I P (f u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated k e,
                                  subfield_generated k e) (f:A->A)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated k e) = (e:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) u IN e /\ ~(f u = ring_0 k)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(u = ring_0(k:A ring))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:A->A)(ring_0 k) = ring_0 k` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism(subfield_generated k e,
                          subfield_generated k e) (f:A->A)`)) THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 k IN (e:A->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_carrier(subfield_generated k e) = (e:A->bool)`)) THEN
      REWRITE_TAC[RING_0_IN_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    ASM_SMT_TAC[PERMUTES_INJECTIVE];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ABBREV_TAC `Q = IMAGE (inverse(f:A->A)) P` THEN
  SUBGOAL_THEN `IMAGE (f:A->A) Q = P` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `IMAGE (\x:A. x) P` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IMAGE_ID]] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. (f:A->A) x = g x) ==> IMAGE f (s:A->bool) = IMAGE g s`) THEN
    ASM_SMT_TAC[PERMUTES_INVERSES; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inverse(f:A->A) IN group_carrier(galois_group(subfield_generated k
                                {},subfield_generated k e) I)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k (e:A->bool)`;
                 `ring_of_integers(subfield_generated k (e:A->bool))`;
                 `inverse(f:A->A)`; `P:A->bool`]
    GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                  RING_IDEAL_IMP_SUBSET];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(Q = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(P = {ring_0 (k:A ring)})` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `IMAGE (f:A->A) Q = P`)) THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
      `ring_homomorphism(subfield_generated k e,
                         subfield_generated k e) (f:A->A)`)) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?s. (s:A->bool) IN S /\ s SUBSET Q)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                   `f:A->A`; `Q:A->bool`] GALOIS_GROUP_PRIMES_ABOVE_IMAGE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `IMAGE (f:A->A) Q = P`)) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k (e:A->bool)`; `f:A->A`;
                 `Q:A->bool`; `u:A`]
    NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The S-units of Q_S: a Galois-stable subgroup of the units, meeting a      *)
(* number field L inside Q_S in the S-units of L, closed under p-th roots,   *)
(* and a discrete G_S(L)-module with invariants the S-units of L.            *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBFIELD = prove
 (`!(k:A ring) (S:(A->bool)->bool) e x.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {})) s) /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e SUBSET maximal_unramified_outside
       (subfield_generated k {},k) I S /\
     x IN e
     ==> ((?e'. e' IN
           finite_galois_subfields(subfield_generated k {},k) I /\
                e' SUBSET
                maximal_unramified_outside
                  (subfield_generated k {},k) I S /\
                x IN group_carrier(s_unit_group (subfield_generated k e')
                  {P | prime_ideal
                   (ring_of_integers(subfield_generated k e')) P /\
                       ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})) <=>
          x IN group_carrier(s_unit_group (subfield_generated k e)
                  {P | prime_ideal
                   (ring_of_integers(subfield_generated k e)) P /\
                       ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated k {}) SUBSET
                (e:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
    UNDISCH_TAC `(e:A->bool) subfield_of k` THEN
    SIMP_TAC[subfield_of; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e1. e1 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I
         ==> e1 subfield_of k /\ number_field(subfield_generated k e1) /\
             !s. s IN (S:(A->bool)->bool)
                 ==> s SUBSET
                     ring_carrier(ring_of_integers(subfield_generated k e1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e1:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_PRIME_SUBFIELD_IDEALS_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
   `e2 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN (S:(A->bool)->bool)
        ==> s SUBSET ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_PRIME_SUBFIELD_IDEALS_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `e1 IN finite_galois_subfields(subfield_generated (k:A ring)
                                      {},k) I`)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`;
                   `e2:A->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e3:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `e3 IN finite_galois_subfields(subfield_generated (k:A ring)
                                      {},k) I`)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN e1` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:A) IN group_carrier(s_unit_group (subfield_generated k e1)
          {P | prime_ideal (ring_of_integers(subfield_generated k e1)) P /\
               ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`]
        CARRIER_SUBFIELD_GENERATED_SUBFIELD) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                   `e3:A->bool`; `x:A`] S_UNIT_GROUP_SUBFIELD) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`;
                   `e3:A->bool`; `x:A`] S_UNIT_GROUP_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN EXISTS_TAC `e2:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                   `e2:A->bool`; `x:A`] S_UNIT_GROUP_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBGROUP = prove
 (`!(k:A ring) (S:(A->bool)->bool).
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {})) s)
     ==> {x | ?e'. e' IN
          finite_galois_subfields(subfield_generated k {},k) I /\
                   e' SUBSET
                   maximal_unramified_outside
                     (subfield_generated k {},k) I S /\
                   x IN group_carrier(s_unit_group (subfield_generated k e')
                     {P | prime_ideal
                      (ring_of_integers(subfield_generated k e')) P /\
                          ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}
         subgroup_of
         unit_group(subfield_generated k
           (maximal_unramified_outside
            (subfield_generated k {},k) I S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
  ABBREV_TAC `K = maximal_unramified_outside
                   (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool)` THEN
  SUBGOAL_THEN `field(subfield_generated k (K:A->bool)) /\
                ring_carrier(subfield_generated k K) = K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e1. e1 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I
         ==> e1 subfield_of k /\ number_field(subfield_generated k e1) /\
             ring_carrier(subfield_generated k e1) = e1 /\
             field(subfield_generated k e1) /\
             !s. s IN (S:(A->bool)->bool)
                 ==> s SUBSET
                     ring_carrier(ring_of_integers(subfield_generated k e1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e1:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_PRIME_SUBFIELD_IDEALS_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e1 x. e1 IN finite_galois_subfields(subfield_generated (k:A ring)
                                           {},k) I /\
           x IN group_carrier(s_unit_group (subfield_generated k e1)
                  {P | prime_ideal
                   (ring_of_integers(subfield_generated k e1)) P /\
                       ~(P = {ring_0 k}) /\ ?s. s IN (S:(A->bool)->bool) /\
                                                s SUBSET P})
           ==> x IN e1 /\ ~(x = ring_0 k) /\
               ring_inv k x IN
               group_carrier(s_unit_group (subfield_generated k e1)
                  {P | prime_ideal
                   (ring_of_integers(subfield_generated k e1)) P /\
                       ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `e1 IN finite_galois_subfields(subfield_generated (k:A ring)
                                      {},k) I`)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e1:A->bool)`;
                   `{P | prime_ideal
                     (ring_of_integers(subfield_generated k e1)) P /\
                         ~(P = {ring_0 k}) /\
                         ?s. (s:A->bool) IN S /\ s SUBSET P}`]
                           S_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s_unit_group (subfield_generated k (e1:A->bool))
                   {P | prime_ideal
                    (ring_of_integers(subfield_generated k e1)) P /\
                         ~(P = {ring_0 k}) /\
                         ?s. (s:A->bool) IN S /\ s SUBSET P}`; `x:A`]
                           GROUP_INV) THEN
    UNDISCH_TAC
     `(x:A) IN group_carrier(s_unit_group (subfield_generated k e1)
        {P | prime_ideal (ring_of_integers(subfield_generated k e1)) P /\
             ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN
  ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e1:A->bool`; `x:A`]) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
                   `ring_carrier(subfield_generated k {}):A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_SUPERSET) THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e1:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `s_unit_group (subfield_generated k (e1:A->bool))
                   {P | prime_ideal
                    (ring_of_integers(subfield_generated k e1)) P /\
                         ~(P = {ring_0 k}) /\
                         ?s. (s:A->bool) IN S /\ s SUBSET P}` GROUP_ID) THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `e1 IN finite_galois_subfields(subfield_generated (k:A ring)
                                      {},k) I`)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e1:A->bool)`;
                   `{P | prime_ideal
                     (ring_of_integers(subfield_generated k e1)) P /\
                         ~(P = {ring_0 k}) /\
                         ?s. (s:A->bool) IN S /\ s SUBSET P}`]
                           S_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`e1:A->bool`; `x:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(x:A) IN K` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED] THEN
    EXISTS_TAC `e1:A->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`;
                   `e2:A->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e3:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME t)))
     [`e1 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I`;
      `e2 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I`;
      `e3 IN finite_galois_subfields(subfield_generated (k:A ring)
                                       {},k) I`] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`;
                   `e3:A->bool`; `x:A`] S_UNIT_GROUP_SUBFIELD) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e2:A->bool`;
                   `e3:A->bool`; `y:A`] S_UNIT_GROUP_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN e1 /\ (y:A) IN e2` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`e1:A->bool`; `x:A`] o check (fun th ->
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_inv")) (concl th)));
        FIRST_ASSUM(MP_TAC o SPECL [`e2:A->bool`; `y:A`] o check (fun th ->
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_inv")) (concl th)))] THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
      ASM_REWRITE_TAC[]] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`s_unit_group (subfield_generated k (e3:A->bool))
                   {P | prime_ideal
                    (ring_of_integers(subfield_generated k e3)) P /\
                         ~(P = {ring_0 k}) /\
                         ?s. (s:A->bool) IN S /\ s SUBSET P}`; `x:A`; `y:A`]
      GROUP_MUL) THEN
    MP_TAC(ISPECL [`subfield_generated k (e3:A->bool)`;
                   `{P | prime_ideal
                     (ring_of_integers(subfield_generated k e3)) P /\
                         ~(P = {ring_0 k}) /\
                         ?s. (s:A->bool) IN S /\ s SUBSET P}`]
                           S_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_GALOIS = prove
 (`!(k:A ring) (S:(A->bool)->bool) g x.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {})) s) /\
     g IN group_carrier(galois_group(subfield_generated k {},
            subfield_generated k
             (maximal_unramified_outside
              (subfield_generated k {},k) I S))
            I) /\
     (?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
           e' SUBSET
           maximal_unramified_outside (subfield_generated k {},k) I S /\
           x IN group_carrier(s_unit_group (subfield_generated k e')
             {P | prime_ideal (ring_of_integers(subfield_generated k e')) P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}))
     ==> ?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
              e' SUBSET
              maximal_unramified_outside
                (subfield_generated k {},k) I S /\
              g x IN group_carrier(s_unit_group (subfield_generated k e')
                {P | prime_ideal
                 (ring_of_integers(subfield_generated k e')) P /\
                     ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `e1:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = maximal_unramified_outside
                   (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated k K) e1 =
    subfield_generated k (e1:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k (K:A->bool)`; `e1:A->bool`]
    GALOIS_GROUP_RESTRICTION_NORMAL) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; GALOIS_IMP_NORMAL_EXTENSION;
               SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `g:A->A`)
    (MP_TAC o SPEC `g:A->A` o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
     CONJUNCT1 o REWRITE_RULE[group_homomorphism] o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`;
                 `\y:A. if y IN e1 then g y else y`; `x:A`]
    S_UNIT_GROUP_GALOIS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))` THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
    MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN e1` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC
   `(x:A) IN group_carrier(s_unit_group (subfield_generated k e1)
      {P | prime_ideal (ring_of_integers(subfield_generated k e1)) P /\
           ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})` THEN
  ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT = prove
 (`!p (k:A ring) (S:(A->bool)->bool) u a.
     prime p /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers
                           (subfield_generated k {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers (subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     (?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
           e' SUBSET
           maximal_unramified_outside (subfield_generated k {},k) I S /\
           u IN group_carrier(s_unit_group (subfield_generated k e')
             {P | prime_ideal (ring_of_integers(subfield_generated k e')) P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})) /\
     a IN ring_carrier k /\ ring_pow k a p = u
     ==> ?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
              e' SUBSET
              maximal_unramified_outside
                (subfield_generated k {},k) I S /\
              a IN group_carrier(s_unit_group (subfield_generated k e')
                {P | prime_ideal
                 (ring_of_integers(subfield_generated k e')) P /\
                     ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC QBAR_KUMMER_ROOT_S_UNIT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `e':A->bool`; `u:A`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC QBAR_S_UNIT_GROUP_CONJUGATE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))` THEN
  REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
  MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN ASM_SIMP_TAC[]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT_POW = prove
 (`!p m (k:A ring) (S:(A->bool)->bool) a.
     prime p /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers
                           (subfield_generated k {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers (subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     a IN ring_carrier k /\
     (?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
           e' SUBSET
           maximal_unramified_outside (subfield_generated k {},k) I S /\
           ring_pow k a (p EXP m) IN
           group_carrier(s_unit_group (subfield_generated k e')
             {P | prime_ideal (ring_of_integers(subfield_generated k e')) P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}))
     ==> ?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
              e' SUBSET
              maximal_unramified_outside
                (subfield_generated k {},k) I S /\
              a IN group_carrier(s_unit_group (subfield_generated k e')
                {P | prime_ideal
                 (ring_of_integers(subfield_generated k e')) P /\
                     ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `e':A->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> t = `p EXP 0`)) (concl th))) THEN
    ASM_SIMP_TAC[EXP; RING_POW_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`k:A ring`; `S:(A->bool)->bool`; `ring_pow k (a:A) p`]) THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN ANTS_TAC THENL
   [EXISTS_TAC `e':A->bool` THEN ASM_REWRITE_TAC[GSYM(CONJUNCT2 EXP)];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
                 `ring_pow k (a:A) p`; `a:A`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT) THEN
  ASM_REWRITE_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS = prove
 (`!p (k:A ring) S K OS e.
    prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
    galois_extension(subfield_generated k {},k) I /\
    (!s. s IN S
         ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers(subfield_generated k {}))
                    {ring_of_num k p} IN S /\
    K = maximal_unramified_outside (subfield_generated k {},k) I S /\
    OS = {x | ?e'. e' IN finite_galois_subfields
                           (subfield_generated k {},k) I /\
                   e' SUBSET K /\
                   x IN group_carrier(s_unit_group (subfield_generated k e')
                     {P | prime_ideal
                      (ring_of_integers(subfield_generated k e'))
                            P /\
                          ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})} /\
    e subfield_of k /\ number_field(subfield_generated k e) /\ e SUBSET K
    ==> OS subgroup_of unit_group(subfield_generated k K) /\
        discrete_group_module integer_ring
         (galois_group(subfield_generated k e,subfield_generated k K) I)
         (krull_topology(subfield_generated k e,subfield_generated k K) I)
         (subgroup_generated (unit_group(subfield_generated k K)) OS,
          \n x. group_zpow (unit_group(subfield_generated k K)) x n)
         (\f x. f x) /\
        group_invariants
         (galois_group(subfield_generated k e,subfield_generated k K) I)
         (subgroup_generated (unit_group(subfield_generated k K)) OS,
          \n x. group_zpow (unit_group(subfield_generated k K)) x n)
         (\f x. f x) =
        group_carrier(s_unit_group (subfield_generated k e)
          {W | prime_ideal (ring_of_integers(subfield_generated k e)) W /\
               ~(W = {ring_0 (subfield_generated k e)}) /\
               ?s. s IN S /\ s SUBSET W}) /\
        (!y. y IN group_carrier(FST(subgroup_generated
                    (unit_group(subfield_generated k K)) OS,
                    \n x. group_zpow (unit_group(subfield_generated k K)) x n))
             ==> ?x. x IN group_carrier(FST(subgroup_generated
                          (unit_group(subfield_generated k K)) OS,
                          \n x. group_zpow (unit_group(subfield_generated k K))
                                 x n)) /\
                     group_pow (FST(subgroup_generated
                       (unit_group(subfield_generated k K)) OS,
                       \n x. group_zpow (unit_group(subfield_generated k K))
                              x n)) x p = y) /\
        group_carrier(FST(kummer_roots
          (subgroup_generated (unit_group(subfield_generated k K)) OS,
           \n x. group_zpow (unit_group(subfield_generated k K)) x n) p)) =
        {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k}`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    (fst(dest_var(lhs(concl th))) = "K" ||
     fst(dest_var(lhs(concl th))) = "OS")))) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
         MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated k {}) SUBSET
                (e:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
    UNDISCH_TAC `(e:A->bool) subfield_of k` THEN
    SIMP_TAC[subfield_of; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated k
          (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I
           (S:(A->bool)->bool))) /\
    ring_carrier(subfield_generated k
                 (maximal_unramified_outside
                  (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) = maximal_unramified_outside
      (subfield_generated k {},k) I S /\
    subfield_generated
      (subfield_generated k
       (maximal_unramified_outside (subfield_generated (k:A ring) {},k)
        I (S:(A->bool)->bool))) e = subfield_generated k e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated k e,
                                 subfield_generated k
                                   (maximal_unramified_outside
                                    (subfield_generated (k:A ring) {},k)
                                    I (S:(A->bool)->bool))) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated (k:A ring) {},k) I
                     (S:(A->bool)->bool))`; `e:A->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
CONJ_TAC THENL
[(MP_TAC(ISPECL [`integer_ring`;
     `galois_group(subfield_generated k e,subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool))) I`;
     `krull_topology(subfield_generated k e,subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool))) I`;
     `(unit_group(subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool))),
       \n x. group_zpow (unit_group(subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool)))) x n)`;
     `\f:A->A x:A. f x`;
     `{x | ?e'. e' IN finite_galois_subfields(subfield_generated (k:A ring)
                                                {},k) I /\
               e' SUBSET
               maximal_unramified_outside (subfield_generated k {},k) I
                 (S:(A->bool)->bool) /\
               x IN group_carrier(s_unit_group (subfield_generated k e')
                 {P | prime_ideal
                  (ring_of_integers(subfield_generated k e')) P /\
                      ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`]
    DISCRETE_GROUP_MODULE_GROUP_SUBMODULE) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[group_submodule; submodule] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:int`; `x:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (unit_group(subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool))))
       {x | ?e'. e' IN finite_galois_subfields(subfield_generated (k:A ring)
                                                  {},k) I /\
                 e' SUBSET
                 maximal_unramified_outside (subfield_generated k {},k)
                   I S /\
                 x IN group_carrier(s_unit_group (subfield_generated k e')
                   {P | prime_ideal (ring_of_integers(subfield_generated k e'))
                          P /\
                        ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`;
      `x:A`; `n:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_ZPOW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_GALOIS THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of] o
    check (fun th -> can (find_term ((=) `subfield_generated (k:A ring) e`))
                       (concl th) &&
                     is_comb(concl th) &&
                     is_const(fst(strip_comb(concl th))) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "subgroup_of")) THEN
  ASM SET_TAC[]);
 ALL_TAC] THEN
CONJ_TAC THENL
[(REWRITE_TAC[group_invariants; FST; CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated k e) = (e:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A) IN group_carrier(s_unit_group (subfield_generated k e)
          {P | prime_ideal (ring_of_integers(subfield_generated k e)) P /\
               ~(P = {ring_0 k}) /\ ?s. (s:A->bool) IN S /\ s SUBSET P})
    ==> x IN e /\ ~(x = ring_0 k)`
  MP_TAC THENL
   [ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM; CONJUNCT2 SUBFIELD_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(?e'. e' IN finite_galois_subfields(subfield_generated (k:A ring)
                                              {},k) I /\
              e' SUBSET
              maximal_unramified_outside (subfield_generated k {},k) I
                (S:(A->bool)->bool) /\
              x IN group_carrier(s_unit_group (subfield_generated k e')
                {P | prime_ideal
                 (ring_of_integers(subfield_generated k e')) P /\
                     ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}))
    ==> x IN maximal_unramified_outside (subfield_generated k {},k)
                   I S /\
        ~(x = ring_0 k)`
  MP_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:A` o GEN_REWRITE_RULE I [SUBSET] o
      CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_comb(concl th) &&
        is_const(fst(strip_comb(concl th))) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "subgroup_of" &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "unit_group")) (concl th))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP] THEN
    ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A) IN maximal_unramified_outside (subfield_generated k {},k)
               I (S:(A->bool)->bool) /\ ~(x = ring_0 k)
    ==> ((!g. g IN group_carrier
                (galois_group(subfield_generated k e,
                  subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I)
              ==> g x = x) <=>
         x IN e)`
  MP_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k (e:A->bool)`;
                   `subfield_generated (k:A ring)
                     (maximal_unramified_outside
                        (subfield_generated k {},k) I
                        (S:(A->bool)->bool))`]
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[group_invariants] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. (x:A) IN s`) THEN
    REWRITE_TAC[IN_ELIM_THM; IMAGE_I; IN_DELETE; UNIT_GROUP] THEN
    ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:A) IN e` THENL
   [MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `x:A`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBFIELD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(x:A) IN maximal_unramified_outside (subfield_generated k {},k)
                 I S`
    (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]);
 ALL_TAC] THEN
SUBGOAL_THEN
   `!y. (?e'. e' IN finite_galois_subfields(subfield_generated (k:A ring)
                                              {},k) I /\
              e' SUBSET
              maximal_unramified_outside (subfield_generated k {},k) I
                (S:(A->bool)->bool) /\
              y IN group_carrier(s_unit_group (subfield_generated k e')
                {P | prime_ideal
                 (ring_of_integers(subfield_generated k e')) P /\
                     ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}))
        ==> y IN ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(y:A) IN group_carrier(s_unit_group (subfield_generated k e1)
        {P | prime_ideal (ring_of_integers(subfield_generated k e1)) P /\
             ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED;
                 UNIT_GROUP_POW; RING_POW_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:A`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `y:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
REWRITE_TAC[kummer_roots; FST] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (unit_group(subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool))))
     {x | ?e'. e' IN finite_galois_subfields(subfield_generated (k:A ring)
                                                {},k) I /\
               e' SUBSET
               maximal_unramified_outside (subfield_generated k {},k)
                 I S /\
               x IN group_carrier(s_unit_group (subfield_generated k e')
                 {P | prime_ideal (ring_of_integers(subfield_generated k e'))
                        P /\
                      ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`;
    `p:num`] ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
  SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_GROUP_KERNEL) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  REWRITE_TAC[group_kernel] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED;
               UNIT_GROUP_POW; RING_POW_SUBFIELD_GENERATED;
               CONJUNCT2 SUBGROUP_GENERATED;
               UNIT_GROUP; CONJUNCT2 SUBFIELD_GENERATED] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `e':A->bool` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `ring_1 k:A`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_comb(concl th) &&
        is_const(fst(strip_comb(concl th))) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "subgroup_of" &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "unit_group")) (concl th))) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; CONJUNCT2 SUBFIELD_GENERATED]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_SUBMODULE = prove
 (`!(k:A ring) (S:(A->bool)->bool) e.
    ring_char k = 0 /\ algebraically_closed_field k /\
    galois_extension(subfield_generated k {},k) I /\
    (!s. s IN S
         ==> prime_ideal (ring_of_integers(subfield_generated k {})) s) /\
    e subfield_of k /\ number_field(subfield_generated k e) /\
    e SUBSET maximal_unramified_outside (subfield_generated k {},k) I S
    ==> group_submodule integer_ring
          (galois_group(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
          (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n)
          (\f x. f x)
          {x | ?e'. e' IN finite_galois_subfields
                           (subfield_generated k {},k) I /\
                    e' SUBSET maximal_unramified_outside
                                (subfield_generated k {},k) I S /\
                    x IN group_carrier(s_unit_group (subfield_generated k e')
                      {P | prime_ideal
                             (ring_of_integers(subfield_generated k e')) P /\
                           ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
         MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_submodule; submodule] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:int`; `x:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (unit_group(subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool))))
       {x | ?e'. e' IN finite_galois_subfields(subfield_generated (k:A ring)
                                                  {},k) I /\
                 e' SUBSET
                 maximal_unramified_outside (subfield_generated k {},k)
                   I S /\
                 x IN group_carrier(s_unit_group (subfield_generated k e')
                   {P | prime_ideal (ring_of_integers(subfield_generated k e'))
                          P /\
                        ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`;
      `x:A`; `n:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_ZPOW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_GALOIS THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of] o
    check (fun th -> can (find_term ((=) `subfield_generated (k:A ring) e`))
                       (concl th) &&
                     is_comb(concl th) &&
                     is_const(fst(strip_comb(concl th))) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "subgroup_of")) THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Divisors of a Dedekind domain modulo principal divisors and the           *)
(* class group.                                                              *)
(* ------------------------------------------------------------------------- *)

let DIVISOR_SYMBOL_IDEAL_CLASS = prove
 (`!r k (h:A->B).
        dedekind_domain r /\ field_of_fractions (r,k) h
        ==> group_epimorphism(divisor_group r,class_group r)
              (divisor_symbol r (class_group r) (ideal_class r)) /\
            group_kernel(divisor_group r,class_group r)
              (divisor_symbol r (class_group r) (ideal_class r)) =
            {principal_divisor (r,k) h x | x |
             x IN ring_carrier k /\ ~(x = ring_0 k)} /\
            quotient_group (divisor_group r)
              {principal_divisor (r,k) h x | x |
               x IN ring_carrier k /\ ~(x = ring_0 k)}
            isomorphic_group class_group r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
    FINITE_IDELE_CONTENT_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GROUP_EPIMORPHISM_FINITE_IDELE_CLASS) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism(divisor_group r,class_group r)
      (divisor_symbol r (class_group r) (ideal_class (r:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIVISOR_SYMBOL_HOMOMORPHISM THEN
    ASM_SIMP_TAC[ABELIAN_CLASS_GROUP; IDEAL_CLASS_IN_CLASS_GROUP;
                 PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier k /\ ~(x = ring_0 k)
          ==> ring_unit (finite_adele_ring r)
                        (finite_adele_map (r,k) (h:A->B) x) /\
              finite_idele_content r (finite_adele_map (r,k) h x) =
              principal_divisor (r,k) h x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit k (x:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(divisor_group r)
        ==> ?a. ring_unit (finite_adele_ring r) a /\
                finite_idele_content (r:A ring) a = d`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:(A->bool)frag` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `IMAGE (finite_idele_content r)
        (group_carrier(unit_group(finite_adele_ring (r:A ring)))) =
      group_carrier(divisor_group r)` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `d:(A->bool)frag`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel(divisor_group r,class_group r)
      (divisor_symbol r (class_group r) (ideal_class (r:A ring))) =
    {principal_divisor (r,k) (h:A->B) x | x |
     x IN ring_carrier k /\ ~(x = ring_0 k)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `d:(A->bool)frag` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `d:(A->bool)frag`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
        `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
        STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                     `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        FINITE_IDELE_CLASS_EQ_ID) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN
       `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
       STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_unit (finite_adele_ring r)
                      (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) /\
                    finite_idele_content (r:A ring) u = frag_0`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`finite_adele_ring (r:A ring)`;
                       `integral_finite_adeles (r:A ring)`;
                       `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
          RING_UNIT_SUBRING_GENERATED) THEN
        ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[FINITE_IDELE_CONTENT_EQ_0];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        fst(dest_var(lhs(concl th))) = "a")) THEN
      UNDISCH_TAC
       `group_homomorphism(unit_group(finite_adele_ring r),divisor_group r)
                          (finite_idele_content (r:A ring))` THEN
      REWRITE_TAC[group_homomorphism; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`finite_adele_map (r,k) (h:A->B) y`;
        `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] o
       last o CONJUNCTS) THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP; divisor_group; FRAG_MODULE
        `frag_add (x:(A->bool)frag) frag_0 = x`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        fst(dest_var(lhs(concl th))) = "d")) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(rhs(concl th)) &&
        is_const(fst(strip_comb(rhs(concl th)))) &&
        fst(dest_const(fst(strip_comb(rhs(concl th)))))
          = "principal_divisor")) THEN
      ASM_SIMP_TAC[FINITE_IDELE_CONTENT_DIVISOR] THEN
      MP_TAC(SPEC `finite_adele_map (r,k) (h:A->B) y`
       (ASSUME `!x. ring_unit (finite_adele_ring r) x
          ==> finite_idele_class r x =
              divisor_symbol r (class_group r) (ideal_class r)
                (finite_idele_content (r:A ring) x)`)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                     `finite_adele_map (r,k) (h:A->B) y`]
        FINITE_IDELE_CLASS_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`y:B`; `ring_1(finite_adele_ring (r:A ring))`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPEC `subring_generated (finite_adele_ring (r:A ring))
                         (integral_finite_adeles r)` RING_UNIT_1) THEN
        REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN
        ASM_SMT_TAC[RING_UNIT_IN_CARRIER]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[group_epimorphism] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    X_GEN_TAC `c:(A->bool)->bool` THEN EQ_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `IMAGE (finite_idele_class r)
        (group_carrier(unit_group(finite_adele_ring (r:A ring)))) =
      group_carrier(class_group r)` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:(A->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `finite_idele_content r
                  (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_SIMP_TAC[FINITE_IDELE_CONTENT_DIVISOR];
    DISCH_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      is_const(fst(strip_comb(lhs(concl th)))) &&
      fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel")) THEN
    MATCH_MP_TAC FIRST_GROUP_EPIMORPHISM_THEOREM THEN
    ASM_REWRITE_TAC[group_epimorphism]]);;

let DIVISOR_CLASS_PPART_DECOMPOSITION = prove
 (`!(K:A ring) p m D.
     number_field K /\ prime p /\
     D IN group_carrier(divisor_group(ring_of_integers K))
     ==> ?D1 Dy alpha a.
           D1 IN group_carrier(divisor_group(ring_of_integers K)) /\
           Dy IN group_carrier(divisor_group(ring_of_integers K)) /\
           divisor_symbol (ring_of_integers K) (class_group(ring_of_integers K))
             (ideal_class(ring_of_integers K)) D1 =
           divisor_symbol (ring_of_integers K) (class_group(ring_of_integers K))
             (ideal_class(ring_of_integers K)) Dy /\
           alpha IN ring_carrier K /\ ~(alpha = ring_0 K) /\
           !P. prime_ideal (ring_of_integers K) P /\ ~(P = {ring_0 K})
               ==> &(p EXP m) divides (dest_frag D P - dest_frag D1 P) /\
                   dedekind_valuation (ring_of_integers K,K) I P alpha =
                   &(p EXP a) * dest_frag Dy P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x P. x IN ring_carrier K /\ ~(x = ring_0 K) /\
          prime_ideal (ring_of_integers K) P /\ ~(P = {ring_0 K})
          ==> dest_frag (principal_divisor (ring_of_integers K,K) I x) P =
              dedekind_valuation (ring_of_integers K,K) I P (x:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[principal_divisor; RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL [`K:A ring`; `x:A`] NUMBER_FIELD_VALUATION_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FINITE {P:A->bool | ~((\P. if prime_ideal (ring_of_integers K) P /\
                                     ~(P = {ring_0 K})
                                  then dedekind_valuation
                                         (ring_of_integers K,K) I P (x:A)
                                  else &0) P = &0)}`
    (fun th -> REWRITE_TAC[REWRITE_RULE[CONJUNCT2 frag_tybij] th]) THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers K:A ring`; `K:A ring`; `I:A->A`]
    DIVISOR_SYMBOL_IDEAL_CLASS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN
  ABBREV_TAC `dsym = divisor_symbol (ring_of_integers K:A ring)
                (class_group (ring_of_integers K))
                (ideal_class (ring_of_integers K))` THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`class_group(ring_of_integers K:A ring)`;
                 `(dsym:(A->bool)frag->(A->bool)->bool) D`; `p:num`; `m:num`]
    GROUP_ELEMENT_PPART_DECOMPOSITION) THEN
  ASM_SIMP_TAC[FINITE_CLASS_GROUP] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:(A->bool)->bool`; `z:(A->bool)->bool`; `a:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?Dy Dz. Dy IN group_carrier(divisor_group(ring_of_integers (K:A ring))) /\
            Dz IN group_carrier(divisor_group(ring_of_integers K)) /\
            (dsym:(A->bool)frag->(A->bool)->bool) Dy = y /\
            dsym Dz = (z:(A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(y:(A->bool)->bool) IN
      IMAGE (dsym:(A->bool)frag->(A->bool)->bool)
            (group_carrier (divisor_group (ring_of_integers (K:A ring)))) /\
      (z:(A->bool)->bool) IN
      IMAGE dsym (group_carrier (divisor_group (ring_of_integers K)))`
    MP_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let ths = map (fun t -> MATCH_MP t th)
      [GROUP_HOMOMORPHISM_POW; GROUP_HOMOMORPHISM_DIV] in
    ASSUME_TAC(end_itlist CONJ ths)) THEN
  SUBGOAL_THEN
   `group_pow (divisor_group(ring_of_integers (K:A ring))) Dy (p EXP a) IN
    group_kernel (divisor_group (ring_of_integers K),
                  class_group (ring_of_integers (K:A ring))) dsym`
  MP_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `alpha:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`group_div (divisor_group(ring_of_integers (K:A ring))) D
      (group_pow (divisor_group(ring_of_integers K)) Dz (p EXP m))`;
    `Dy:(A->bool)frag`; `alpha:A`; `a:num`] THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_POW] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
      AP_TERM `\d:(A->bool)frag. dest_frag d P` o
      check (fun th -> is_eq(concl th) && is_comb(rand(concl th)) &&
                       rand(rand(concl th)) = `alpha:A`)) THEN
  ASM_SIMP_TAC[group_div; divisor_group; FREE_ABELIAN_GROUP;
               FREE_ABELIAN_GROUP_POW; DEST_FRAG_ADD; DEST_FRAG_NEG;
               DEST_FRAG_CMUL] THEN
  DISCH_TAC THEN REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `dest_frag (Dz:(A->bool)frag) P` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cohomology group H^1(G_S(L),E) of the S-units of Q_S is finite.       *)
(* ------------------------------------------------------------------------- *)

let FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED_MAP = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (h:(K->B)->C) s.
        profinite_group G top /\ discrete_group_module r G top M act /\
        FINITE s /\
        (!c. c IN continuous_crossed_homomorphisms G top M act
             ==> h c IN s) /\
        (!c c'. c IN continuous_crossed_homomorphisms G top M act /\
                c' IN continuous_crossed_homomorphisms G top M act /\
                h c = h c'
                ==> group_div (FST(product_module (group_carrier G) (\g:K. M)))
                              c c' IN
                    principal_crossed_homomorphisms G M act)
        ==> FINITE(group_carrier
                    (FST(group_continuous_cohomology G top M act 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!z z'. z IN group_continuous_cocycles (G:K group) (top:K topology)
                  (M:B group#(A->B->B)) (act:K->B->B) 1 /\
           z' IN group_continuous_cocycles G top M act 1 /\
           (h:(K->B)->C)
             (RESTRICTION (group_carrier G) (\g. z(\i:num. g))) =
           h (RESTRICTION (group_carrier G) (\g. z'(\i:num. g)))
           ==> right_coset
                 (subgroup_generated (FST(group_cochains G M 1))
                    (group_continuous_cocycles G top M act 1))
                 (group_continuous_coboundaries G top M act 1) z =
               right_coset
                 (subgroup_generated (FST(group_cochains G M 1))
                    (group_continuous_cocycles G top M act 1))
                 (group_continuous_coboundaries G top M act 1) z'`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:(num->K)->B`; `z':(num->K)->B`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`;
                   `z':(num->K)->B`]
      GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GROUP_CONTINUOUS_COCYCLE_1_CROSSED];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\y. right_coset
                (subgroup_generated
                   (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
                   (group_continuous_cocycles G top M act 1))
                (group_continuous_coboundaries G (top:K topology) M
                   (act:K->B->B) 1)
                (@w. w IN group_continuous_cocycles G top M act 1 /\
                     (h:(K->B)->C)
                       (RESTRICTION (group_carrier G) (\g. w(\i:num. g))) =
                     y))
          (s:C->bool)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
  X_GEN_TAC `z:(num->K)->B` THEN DISCH_TAC THEN
  EXISTS_TAC
   `(h:(K->B)->C)
      (RESTRICTION (group_carrier(G:K group)) (\g. z(\i:num. g)))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(RAND_CONV SYM_CONV) THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `z:(num->K)->B` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[GROUP_CONTINUOUS_COCYCLE_1_CROSSED]]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD = prove
 (`!(k:A ring) (S:(A->bool)->bool) e1 e2 Q x.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     e1 subfield_of k /\ e2 subfield_of k /\ e1 SUBSET e2 /\
     number_field(subfield_generated k e2) /\
     e2 SUBSET maximal_unramified_outside
                 (subfield_generated k {},k) I S /\
     prime_ideal (ring_of_integers(subfield_generated k e2)) Q /\
     ~(Q = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q) /\
     x IN e1 /\ ~(x = ring_0 k)
     ==> dedekind_valuation (ring_of_integers(subfield_generated k e2),
                             subfield_generated k e2) I Q x =
         dedekind_valuation (ring_of_integers(subfield_generated k e1),
                             subfield_generated k e1) I
           {y | y IN ring_carrier(ring_of_integers(subfield_generated k e1)) /\
                y IN Q} x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k e1) = (e1:A->bool) /\
    ring_carrier(subfield_generated k e2) = (e2:A->bool) /\
    ring_carrier(subfield_generated k {}) SUBSET e1 /\
    ring_0(subfield_generated k e1) = ring_0 k /\
    ring_0(subfield_generated k e2) = ring_0 k /\
    ring_0(subfield_generated k {}) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
    UNDISCH_TAC `(e1:A->bool) subfield_of k` THEN
    SIMP_TAC[subfield_of; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated k e1) /\
    field(subfield_generated k {}) /\
    number_field(subfield_generated (k:A ring) e1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN `subfield_generated k e1 =
                  subfield_generated (subfield_generated k e2) (e1:A->bool)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated k {},
                      subfield_generated k e1) (I:A->A) /\
    ring_homomorphism(subfield_generated k {},
                      subfield_generated k e2) (I:A->A) /\
    ring_homomorphism(subfield_generated k e1,
                      subfield_generated k e2) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                 `subfield_generated k e2:A ring`; `I:A->A`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC o
             CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  MP_TAC(ISPECL [`subfield_generated k e1:A ring`;
                 `subfield_generated k e2:A ring`; `I:A->A`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:A->bool` STRIP_ASSUME_TAC o
             CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  MP_TAC(ISPECL [`subfield_generated k e1:A ring`;
                 `subfield_generated k e2:A ring`; `I:A->A`;
                 `P1:A->bool`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ramification_index
      (ring_of_integers(subfield_generated k {}),
       ring_of_integers(subfield_generated k e2)) (I:A->A) Q = 1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `unramified_outside (subfield_generated k {},k) (I:A->A) S e2`
    MP_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`; `e2:A->bool`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_SUBEXTENSION) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION;
                     IMAGE_I] THEN ASM SET_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[unramified_outside] THEN
    DISCH_THEN(MP_TAC o SPEC `p0:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(?s:A->bool. s IN S /\ s SUBSET Q)` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `p0:A->bool` THEN
      ASM_SMT_TAC[IMAGE_I];
      DISCH_THEN(MP_TAC o MATCH_MP UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED) THEN
      REWRITE_TAC[weakly_unramified] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                 `subfield_generated k e1:A ring`;
                 `subfield_generated k e2:A ring`; `I:A->A`; `I:A->A`;
                 `P1:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_RAMIFICATION_INDEX_TOWER) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[MULT_EQ_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k e1:A ring`;
                 `subfield_generated k e2:A ring`; `I:A->A`;
                 `Q:A->bool`; `x:A`]
    NUMBER_FIELD_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_REWRITE_TAC[I_THM; INT_MUL_LID]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_VALUATION = prove
 (`!(k:A ring) (S:(A->bool)->bool) e e' b Q Q'.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                          s) /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e' IN finite_galois_subfields(subfield_generated k {},k) I /\
     e' SUBSET (maximal_unramified_outside
                (subfield_generated k {},k) I S) /\
     e SUBSET e' /\ b IN e' /\ ~(b = ring_0 k) /\
     (!f. f IN group_carrier(galois_group(subfield_generated k e,
                                          subfield_generated k
                                          (maximal_unramified_outside
                                           (subfield_generated k {},k) I S)) I)
          ==> ?e''. e'' IN finite_galois_subfields
                             (subfield_generated k {},k) I /\
                    e'' SUBSET (maximal_unramified_outside
                                (subfield_generated k {},k) I S) /\
                    ring_mul k (f b) (ring_inv k b) IN
                    group_carrier(s_unit_group (subfield_generated k e'')
                      {P | prime_ideal
                            (ring_of_integers(subfield_generated k e'')) P /\
                           ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})) /\
     prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
     ~(Q = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q) /\
     prime_ideal (ring_of_integers(subfield_generated k e')) Q' /\
     ~(Q' = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q') /\
     {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
          y IN Q} =
     {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
          y IN Q'}
     ==> dedekind_valuation (ring_of_integers(subfield_generated k e'),
                             subfield_generated k e') I Q' b =
         dedekind_valuation (ring_of_integers(subfield_generated k e'),
                             subfield_generated k e') I Q b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(e':A->bool) IN
    finite_galois_subfields(subfield_generated k {},k) I` THEN
  REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; IMAGE_I] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e':A->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k {}) SUBSET (e:A->bool) /\
    ring_carrier(subfield_generated k e) = e /\
    ring_carrier(subfield_generated k
                 (maximal_unramified_outside (subfield_generated k {},k)
                  I S)) = (maximal_unramified_outside
                           (subfield_generated k {},k) I S) /\
    ring_0(subfield_generated k e) = ring_0 k /\
    ring_0(subfield_generated k e') = ring_0 k /\
    ring_mul(subfield_generated k e') = ring_mul k /\
    subfield_generated (subfield_generated k e') e = subfield_generated k e /\
    subfield_generated
      (subfield_generated k
       (maximal_unramified_outside (subfield_generated k {},k) I S)) e =
      subfield_generated k e /\
    subfield_generated
      (subfield_generated k
       (maximal_unramified_outside (subfield_generated k {},k) I S))
      e' = subfield_generated k e' /\
    field(subfield_generated k e) /\
    e' subfield_of subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      UNDISCH_TAC `(e:A->bool) subfield_of k` THEN
      SIMP_TAC[subfield_of; subring_of];
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e':A->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated k e,subfield_generated k e') (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated k e,subfield_generated k e') (I:A->A) /\
    galois_extension(subfield_generated k e,subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k) I S)) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `subfield_generated k e':A ring`; `e:A->bool`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED);
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `subfield_generated (k:A ring)
                      (maximal_unramified_outside
                       (subfield_generated (k:A ring) {},k) I
                       (S:(A->bool)->bool))`; `e:A->bool`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED)] THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`; `I:A->A`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` STRIP_ASSUME_TAC o
             CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  SUBGOAL_THEN `IMAGE (I:A->A) P0 SUBSET Q'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e':A ring`; `I:A->A`;
                   `P0:A->bool`; `Q:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e':A ring`; `I:A->A`;
                   `P0:A->bool`; `Q':A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`;
                 `P0:A->bool`; `Q:A->bool`; `Q':A->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e:A ring`;
                 `subfield_generated (k:A ring)
                  (maximal_unramified_outside
                   (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))`; `e':A->bool`]
    GALOIS_GROUP_RESTRICTION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[group_epimorphism] o
             CONJUNCT1) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->A`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y:A. y IN e' ==> (t:A->A) y = (f:A->A) y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "t")) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A) b IN e'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `t:A->A`; `subfield_generated k e:A ring`;
                   `subfield_generated k e':A ring`]
      GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A) b = (f:A->A) b /\ (f:A->A) b IN e'`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:A->A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun u -> is_const u && fst(dest_const u) = "ring_inv"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e':A->bool`;
                 `ring_mul k ((f:A->A) b) (ring_inv k b)`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; IN_SUBFIELD_INV];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q':A->bool` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:A->A) b = ring_mul k (ring_mul k ((f:A->A) b) (ring_inv k b)) b`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(f:A->A) b IN ring_carrier k /\ b IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; FIELD_UNIT;
                 RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`; `t:A->A`;
                 `Q:A->bool`; `b:A`]
    NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`subfield_generated k e':A ring`; `Q':A->bool`;
                 `ring_mul k ((f:A->A) b) (ring_inv k b)`; `b:A`]
    NUMBER_FIELD_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ASM_SMT_TAC[]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_DIVISOR = prove
 (`!(k:A ring) (S:(A->bool)->bool) e e' b.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                          s) /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e' IN finite_galois_subfields(subfield_generated k {},k) I /\
     e' SUBSET (maximal_unramified_outside
                (subfield_generated k {},k) I S) /\
     e SUBSET e' /\ b IN e' /\ ~(b = ring_0 k) /\
     (!f. f IN group_carrier(galois_group(subfield_generated k e,
                                          subfield_generated k
                                          (maximal_unramified_outside
                                           (subfield_generated k {},k) I S)) I)
          ==> ?e''. e'' IN finite_galois_subfields
                             (subfield_generated k {},k) I /\
                    e'' SUBSET (maximal_unramified_outside
                                (subfield_generated k {},k) I S) /\
                    ring_mul k (f b) (ring_inv k b) IN
                    group_carrier(s_unit_group (subfield_generated k e'')
                      {P | prime_ideal
                            (ring_of_integers(subfield_generated k e'')) P /\
                           ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P}))
     ==> (mk_frag (\P. if prime_ideal (ring_of_integers(subfield_generated k e))
                   P /\ ~(P = {ring_0 k}) /\
                   (?Q. prime_ideal (ring_of_integers(subfield_generated k e'))
                    Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                    ~(?s. s IN S /\ s SUBSET Q)) then dedekind_valuation
                   (ring_of_integers(subfield_generated k e'),subfield_generated
                    k e') I (@Q. prime_ideal
                             (ring_of_integers(subfield_generated k e')) Q /\
                             ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                             ~(?s. s IN S /\ s SUBSET Q)) b else &0)) IN
         group_carrier(divisor_group(ring_of_integers(subfield_generated k
                                                      e))) /\
         !e3 Q3. e3 subfield_of k /\ number_field(subfield_generated k e3) /\
                 e3 SUBSET (maximal_unramified_outside
                            (subfield_generated k {},k) I S) /\
                   e' SUBSET e3 /\
                 prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
                 ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
                 ==> dest_frag (mk_frag
                                (\P. if prime_ideal
                                 (ring_of_integers(subfield_generated k e)) P /\
                                 ~(P = {ring_0 k}) /\
                                 (?Q. prime_ideal
                                  (ring_of_integers(subfield_generated k e'))
                                  Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                                  ~(?s. s IN S /\ s SUBSET Q)) then
                                 dedekind_valuation
                                 (ring_of_integers(subfield_generated k e'),
                                  subfield_generated k e') I
                                 (@Q. prime_ideal
                                  (ring_of_integers(subfield_generated k e'))
                                  Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                                  ~(?s. s IN S /\ s SUBSET Q)) b else &0))
                       {y | y IN ring_carrier(ring_of_integers
                                   (subfield_generated k e)) /\ y IN Q3} =
                     dedekind_valuation
                       (ring_of_integers(subfield_generated k e3),
                        subfield_generated k e3) I Q3 b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME
   `(e':A->bool) IN
    finite_galois_subfields(subfield_generated k {},k) I`) THEN
  REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; IMAGE_I] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e':A->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k e) = (e:A->bool) /\
    ring_0(subfield_generated k e) = ring_0 k /\
    ring_0(subfield_generated k e') = ring_0 k /\
    field(subfield_generated k e) /\
    ring_0(ring_of_integers(subfield_generated k e)) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; RING_OF_INTEGERS;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
                 RING_OF_INTEGERS_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated k e,subfield_generated k e') (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  ABBREV_TAC
   `fv = \P:A->bool.
      if prime_ideal (ring_of_integers(subfield_generated k e)) P /\
         ~(P = {ring_0 k}) /\
         (?Q. prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
          ~(Q = {ring_0 k}) /\ P SUBSET Q /\ ~(?s. s IN S /\ s SUBSET Q))
      then dedekind_valuation (ring_of_integers(subfield_generated k e'),
                               subfield_generated k e') I
                                 (@Q. prime_ideal
                                  (ring_of_integers(subfield_generated k e'))
                                  Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                                  ~(?s. s IN S /\ s SUBSET Q)) b
      else &0` THEN
  SUBGOAL_THEN `FINITE {P | ~((fv:(A->bool)->int) P = &0)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\Q. {y | y IN ring_carrier(ring_of_integers
                                (subfield_generated (k:A ring) e)) /\ y IN Q})
        {Q | prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
             ~(Q = {ring_0 k}) /\
             ~(dedekind_valuation (ring_of_integers(subfield_generated k e'),
                                   subfield_generated k e') I Q b = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      MP_TAC(ISPECL [`subfield_generated k e':A ring`; `b:A`]
        NUMBER_FIELD_VALUATION_FINITE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "fv" THEN GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `P:A->bool` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o SELECT_RULE)) o
      check (is_conj o concl)) THEN
    EXISTS_TAC `@Q:A->bool. prime_ideal
                (ring_of_integers(subfield_generated k e')) Q /\
                ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                ~(?s. s IN S /\ s SUBSET Q)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e':A ring`; `I:A->A`;
                   `P:A->bool`; `@Q:A->bool. prime_ideal
                                 (ring_of_integers(subfield_generated k e'))
                                 Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                                 ~(?s. s IN S /\ s SUBSET Q)`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[divisor_group; FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[CONJUNCT2 frag_tybij] th]) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "fv" THEN
    GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e3:A->bool`; `Q3:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->bool) SUBSET e3` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e':A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k e3) = (e3:A->bool) /\
    ring_0(subfield_generated k e3) = ring_0 k /\
    field(subfield_generated k e') /\
    ring_homomorphism(subfield_generated k e,subfield_generated k
                      e3) (I:A->A) /\
    ring_homomorphism(subfield_generated k e',subfield_generated k e3) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k e))
    {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
     (y:A) IN Q3} /\
    ~({y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
       (y:A) IN Q3} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`; `Q3:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o
               CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`;
                   `p:A->bool`; `Q3:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?s. s IN S /\ s SUBSET
      {y | y IN ring_carrier(ring_of_integers(subfield_generated k e')) /\
       (y:A) IN Q3}) /\
    prime_ideal (ring_of_integers(subfield_generated k e'))
      {y | y IN ring_carrier(ring_of_integers(subfield_generated k e')) /\
       (y:A) IN Q3} /\
    ~({y | y IN ring_carrier(ring_of_integers(subfield_generated k e')) /\
       (y:A) IN Q3} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~(?s:A->bool. s IN S /\ s SUBSET Q3)` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated k e':A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`; `Q3:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o
               CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    MP_TAC(ISPECL [`subfield_generated k e':A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`;
                   `p:A->bool`; `Q3:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?Q:A->bool. prime_ideal
                (ring_of_integers(subfield_generated k e')) Q /\
                ~(Q = {ring_0 k}) /\
                {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                        e)) /\ (y:A) IN
                 Q3} SUBSET Q /\ ~(?s. s IN S /\ s SUBSET Q)` ASSUME_TAC THENL
   [EXISTS_TAC `{y | y IN
                 ring_carrier(ring_of_integers(subfield_generated k e')) /\
                 (y:A) IN Q3}` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    UNDISCH_TAC `(e:A->bool) SUBSET e'` THEN SET_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "fv" THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SELECT_RULE o
                check (is_exists o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e':A->bool`;
                 `e3:A->bool`; `Q3:A->bool`; `b:A`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `e':A->bool`;
                 `b:A`; `{y | y IN
                          ring_carrier(ring_of_integers(subfield_generated k
                                                        e')) /\ (y:A) IN Q3}`;
                 `@Q:A->bool. prime_ideal
                  (ring_of_integers(subfield_generated k e')) Q /\
                  ~(Q = {ring_0 k}) /\
                  {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                          e)) /\ (y:A) IN
                   Q3} SUBSET Q /\ ~(?s. s IN S /\ s SUBSET Q)`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`; `I:A->A`;
                 `{y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                          e)) /\ (y:A) IN Q3}`;
                 `@Q:A->bool. prime_ideal
                  (ring_of_integers(subfield_generated k e')) Q /\
                  ~(Q = {ring_0 k}) /\
                  {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                          e)) /\ (y:A) IN
                   Q3} SUBSET Q /\ ~(?s. s IN S /\ s SUBSET Q)`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  UNDISCH_TAC `(e:A->bool) SUBSET e'` THEN SET_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_HILBERT_90 = prove
 (`!(k:A ring) (S:(A->bool)->bool) e c.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e SUBSET (maximal_unramified_outside
               (subfield_generated k {},k) I S) /\
     {x | ?e'. e' IN finite_galois_subfields(subfield_generated k {},k)
      I /\ e' SUBSET (maximal_unramified_outside
                      (subfield_generated k {},k) I S) /\ x IN
      group_carrier(s_unit_group (subfield_generated k e')
                    {P | prime_ideal (ring_of_integers(subfield_generated k e'))
                     P /\ ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}
       subgroup_of unit_group(subfield_generated k
                              (maximal_unramified_outside
                               (subfield_generated k {},k) I S)) /\
     c IN continuous_crossed_homomorphisms
            (galois_group(subfield_generated k e,subfield_generated k
                          (maximal_unramified_outside
                           (subfield_generated k {},k) I S)) I)
            (krull_topology(subfield_generated k e,subfield_generated k
                            (maximal_unramified_outside
                             (subfield_generated k {},k) I S)) I)
            (subgroup_generated
             (unit_group(subfield_generated k
                         (maximal_unramified_outside
                          (subfield_generated k {},k) I S)))
             {x | ?e'. e' IN finite_galois_subfields(subfield_generated k
                                                     {},k) I /\
              e' SUBSET (maximal_unramified_outside
                         (subfield_generated k {},k) I S) /\ x IN
              group_carrier(s_unit_group (subfield_generated k e')
                            {P | prime_ideal
                             (ring_of_integers(subfield_generated k e')) P /\
                             ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})},
             \n x. group_zpow
               (unit_group(subfield_generated k
                           (maximal_unramified_outside
                            (subfield_generated k {},k) I S))) x
               n) (\f x. f x)
     ==> ?b e'. e' IN finite_galois_subfields
                        (subfield_generated k {},k) I /\
                e' SUBSET (maximal_unramified_outside
                           (subfield_generated k {},k) I S) /\ e SUBSET
                  e' /\ b IN e' /\ ~(b = ring_0 k) /\
                !f. f IN group_carrier
                          (galois_group(subfield_generated k e,
                                        subfield_generated k
                                        (maximal_unramified_outside
                                         (subfield_generated k {},k) I S)) I)
                    ==> c f = ring_mul k (f b) (ring_inv k b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k {}) SUBSET (e:A->bool) /\
    ring_carrier(subfield_generated k
                 (maximal_unramified_outside (subfield_generated k {},k)
                  I S)) = (maximal_unramified_outside
                           (subfield_generated k {},k) I S) /\
    ring_0(subfield_generated k
           (maximal_unramified_outside (subfield_generated k {},k) I
            S)) = ring_0 k /\
      ring_mul(subfield_generated k
               (maximal_unramified_outside (subfield_generated k {},k) I
                S)) = ring_mul k /\
    field(subfield_generated k
          (maximal_unramified_outside
           (subfield_generated k {},k) I S)) /\
    subfield_generated
      (subfield_generated k
       (maximal_unramified_outside (subfield_generated k {},k) I S)) e =
      subfield_generated k e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      UNDISCH_TAC `(e:A->bool) subfield_of k` THEN
      SIMP_TAC[subfield_of; subring_of];
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated k e,subfield_generated k
                                 (maximal_unramified_outside
                                  (subfield_generated k {},k) I
                                  S)) (I:A->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated (k:A ring)
                    (maximal_unramified_outside
                     (subfield_generated (k:A ring) {},k) I
                     (S:(A->bool)->bool))`; `e:A->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group
    (galois_group(subfield_generated (k:A ring) e,subfield_generated k
                  (maximal_unramified_outside
                   (subfield_generated k {},k) I S)) I)
                      (krull_topology(subfield_generated k e,subfield_generated
                                      k (maximal_unramified_outside
                                         (subfield_generated k {},
                                          k) I S)) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                   `subfield_generated (k:A ring)
                    (maximal_unramified_outside
                     (subfield_generated (k:A ring) {},k) I
                     (S:(A->bool)->bool))`]
      PROFINITE_GALOIS_GROUP) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; profinite_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(A->A)->A) IN continuous_crossed_homomorphisms
      (galois_group(subfield_generated k e,subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
      (krull_topology(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S)) I)
      (unit_group(subfield_generated k
                  (maximal_unramified_outside
                   (subfield_generated k {},k) I S)),\n x. group_zpow
       (unit_group(subfield_generated k
                   (maximal_unramified_outside
                    (subfield_generated k {},k) I S))) x n)
      (\f x. f x)`
  MP_TAC THENL
   [UNDISCH_TAC
     `(c:(A->A)->A) IN continuous_crossed_homomorphisms
        (galois_group(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S)) I)
        (krull_topology(subfield_generated k e,subfield_generated k
                        (maximal_unramified_outside
                         (subfield_generated k {},k) I S)) I)
        (subgroup_generated
         (unit_group(subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k) I S)))
         {x | ?e'. e' IN finite_galois_subfields(subfield_generated k
                                                 {},k) I /\ e' SUBSET
          (maximal_unramified_outside (subfield_generated k {},k) I
           S) /\ x IN group_carrier(s_unit_group (subfield_generated k e')
                                    {P | prime_ideal
                                     (ring_of_integers(subfield_generated k e'))
                                     P /\ ~(P = {ring_0 k}) /\ ?s. s IN S /\
                                     s SUBSET P})},
         \n x. group_zpow
           (unit_group(subfield_generated k
                       (maximal_unramified_outside
                        (subfield_generated k {},k) I S))) x n)
           (\f x. f x)` THEN
    ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                 `subfield_generated (k:A ring)
                  (maximal_unramified_outside
                   (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))`]
    GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(x:A) IN
               group_carrier(unit_group(subfield_generated k
                                        (maximal_unramified_outside
                                         (subfield_generated k {},k)
                                         I S)))` THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(x:A) IN
                 (maximal_unramified_outside
                  (subfield_generated k {},k) I S)`) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [maximal_unramified_outside] THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e2:A->bool) SUBSET
                (maximal_unramified_outside (subfield_generated k {},k)
                 I S)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`; `e2:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`; `e2:A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':A->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `e':A->bool`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e1:A->bool` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `(e2:A->bool) SUBSET e'` THEN
    UNDISCH_TAC `(x:A) IN e2` THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[UNIT_GROUP] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_DIVISOR = prove
 (`!(k:A ring) (S:(A->bool)->bool) K OS e.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                          s) /\
     K = maximal_unramified_outside (subfield_generated k {},k) I S /\
     OS = {x | ?e'. e' IN finite_galois_subfields
                            (subfield_generated k {},k) I /\
                    e' SUBSET K /\
                    x IN group_carrier(s_unit_group (subfield_generated k e')
                      {P | prime_ideal
                             (ring_of_integers(subfield_generated k e')) P /\
                           ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})} /\
     e subfield_of k /\ number_field(subfield_generated k e) /\ e SUBSET K /\
     OS subgroup_of unit_group(subfield_generated k K)
     ==> !c. c IN continuous_crossed_homomorphisms
               (galois_group(subfield_generated k e,subfield_generated k K) I)
               (krull_topology(subfield_generated k e,subfield_generated k K)
                  I)
               (subgroup_generated (unit_group(subfield_generated k K)) OS,
                \n x. group_zpow (unit_group(subfield_generated k K)) x n)
               (\f x. f x)
             ==> ?b e' D.
                   e' IN finite_galois_subfields
                           (subfield_generated k {},k) I /\
                   e' SUBSET K /\ e SUBSET e' /\ b IN e' /\ ~(b = ring_0 k) /\
                   (!f. f IN group_carrier
                               (galois_group(subfield_generated k e,
                                             subfield_generated k K) I)
                        ==> c f = ring_mul k (f b) (ring_inv k b)) /\
                   D IN group_carrier
                          (divisor_group
                            (ring_of_integers(subfield_generated k e))) /\
                   (!e3 Q3.
                      e3 subfield_of k /\
                      number_field(subfield_generated k e3) /\
                      e3 SUBSET K /\ e' SUBSET e3 /\
                      prime_ideal (ring_of_integers(subfield_generated k e3))
                                  Q3 /\
                      ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
                      ==> dest_frag D
                            {y | y IN ring_carrier
                                        (ring_of_integers
                                          (subfield_generated k e)) /\
                                 y IN Q3} =
                          dedekind_valuation
                            (ring_of_integers(subfield_generated k e3),
                             subfield_generated k e3) I Q3 b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    mem (fst(dest_var(lhs(concl th)))) ["K"; "OS"]))) THEN
  X_GEN_TAC `c:(A->A)->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                 `c:(A->A)->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_HILBERT_90) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `e':A->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                 `e':A->bool`; `b:A`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_DIVISOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:(A->A)->A) f IN OS` MP_TAC THENL
     [UNDISCH_TAC
       `(c:(A->A)->A) IN continuous_crossed_homomorphisms
          (galois_group(subfield_generated k e,subfield_generated k K) I)
          (krull_topology(subfield_generated k e,subfield_generated k K) I)
          (subgroup_generated (unit_group(subfield_generated k K)) OS,
           \n x. group_zpow (unit_group(subfield_generated k K)) x n)
          (\f x. f x)` THEN
      REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                  IN_ELIM_THM; FST] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && rhs(concl th) = `OS:A->bool`
        then REWRITE_TAC[SYM th] else NO_TAC) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MAP_EVERY EXISTS_TAC
       [`b:A`; `e':A->bool`; lhand(concl(CONJUNCT1 th))] THEN
      STRIP_ASSUME_TAC th) THEN
    ASM_REWRITE_TAC[]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_DIVISOR_CLASS =
  let lemma = prove
   (`!k:A ring fb fb' b b' x.
       field k /\ fb IN ring_carrier k /\ fb' IN ring_carrier k /\
       b IN ring_carrier k /\ b' IN ring_carrier k /\ x IN ring_carrier k /\
       ~(fb = ring_0 k) /\ ~(fb' = ring_0 k) /\ ~(b = ring_0 k) /\
       ~(b' = ring_0 k) /\ ~(x = ring_0 k)
       ==> ring_mul k (ring_mul k fb (ring_inv k b))
                      (ring_inv k (ring_mul k fb' (ring_inv k b'))) =
           ring_mul k (ring_mul k (ring_mul k fb (ring_inv k fb'))
                                  (ring_inv k x))
                      (ring_inv k (ring_mul k (ring_mul k b (ring_inv k b'))
                                              (ring_inv k x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIELD_TAC) in
  prove
   (`!(k:A ring) (S:(A->bool)->bool) K OS e.
       ring_char k = 0 /\
       galois_extension(subfield_generated k {},k) I /\
       (!s. s IN S
            ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                            s) /\
       K = maximal_unramified_outside (subfield_generated k {},k) I S /\
       OS = {x | ?e'. e' IN finite_galois_subfields
                              (subfield_generated k {},k) I /\
                      e' SUBSET K /\
                      x IN group_carrier(s_unit_group (subfield_generated k e')
                        {P | prime_ideal
                               (ring_of_integers(subfield_generated k e')) P /\
                             ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})} /\
       e subfield_of k /\ number_field(subfield_generated k e) /\ e SUBSET K /\
       OS subgroup_of unit_group(subfield_generated k K)
       ==> !c c' b b' e1 e2 D D'.
             (e1 IN finite_galois_subfields
                     (subfield_generated k {},k) I /\
              e1 SUBSET K /\ e SUBSET e1 /\ b IN e1 /\ ~(b = ring_0 k) /\
              (!f. f IN group_carrier(galois_group(subfield_generated k e,
                                                   subfield_generated k K) I)
                   ==> c f = ring_mul k (f b) (ring_inv k b)) /\
              D IN group_carrier(divisor_group
                                   (ring_of_integers(subfield_generated k
                                                     e))) /\
              (!e3 Q3.
                 e3 subfield_of k /\ number_field(subfield_generated k e3) /\
                 e3 SUBSET K /\ e1 SUBSET e3 /\
                 prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
                 ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
                 ==> dest_frag D
                       {y | y IN ring_carrier
                                   (ring_of_integers(subfield_generated k e)) /\
                            y IN Q3} =
                     dedekind_valuation
                       (ring_of_integers(subfield_generated k e3),
                        subfield_generated k e3) I Q3 b)) /\
             (e2 IN finite_galois_subfields
                     (subfield_generated k {},k) I /\
              e2 SUBSET K /\ e SUBSET e2 /\ b' IN e2 /\ ~(b' = ring_0 k) /\
              (!f. f IN group_carrier(galois_group(subfield_generated k e,
                                                   subfield_generated k K) I)
                   ==> c' f = ring_mul k (f b') (ring_inv k b')) /\
              D' IN group_carrier(divisor_group
                                    (ring_of_integers(subfield_generated k
                                                      e))) /\
              (!e3 Q3.
                 e3 subfield_of k /\ number_field(subfield_generated k e3) /\
                 e3 SUBSET K /\ e2 SUBSET e3 /\
                 prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
                 ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
                 ==> dest_frag D'
                       {y | y IN ring_carrier
                                   (ring_of_integers(subfield_generated k e)) /\
                            y IN Q3} =
                     dedekind_valuation
                       (ring_of_integers(subfield_generated k e3),
                        subfield_generated k e3) I Q3 b')) /\
             divisor_symbol (ring_of_integers(subfield_generated k e))
               (class_group(ring_of_integers(subfield_generated k e)))
               (ideal_class(ring_of_integers(subfield_generated k e))) D =
             divisor_symbol (ring_of_integers(subfield_generated k e))
               (class_group(ring_of_integers(subfield_generated k e)))
               (ideal_class(ring_of_integers(subfield_generated k e))) D'
             ==> group_div
                   (FST(product_module
                     (group_carrier(galois_group(subfield_generated k e,
                                                 subfield_generated k K) I))
                     (\g. (subgroup_generated
                             (unit_group(subfield_generated k K)) OS,
                           \n x. group_zpow (unit_group(subfield_generated k K))
                                            x n))))
                   c c' IN
                 principal_crossed_homomorphisms
                   (galois_group(subfield_generated k e,
                                 subfield_generated k K) I)
                   (subgroup_generated (unit_group(subfield_generated k K)) OS,
                    \n x. group_zpow (unit_group(subfield_generated k K)) x n)
                   (\f x. f x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      mem (fst(dest_var(lhs(concl th)))) ["K"; "OS"]))) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated k
                   (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) =
      (maximal_unramified_outside (subfield_generated k {},k) I S) /\
      ring_mul(subfield_generated k
               (maximal_unramified_outside (subfield_generated k {},k) I
                S)) = ring_mul k /\
      field(subfield_generated k
            (maximal_unramified_outside (subfield_generated k {},k) I
             S)) /\ ring_carrier(subfield_generated k e) = (e:A->bool) /\
      ring_0(subfield_generated k e) = ring_0 k /\
      ring_0(ring_of_integers(subfield_generated k e)) = ring_0 k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; RING_OF_INTEGERS;
                   CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated k e):A ring`;
                   `subfield_generated k e:A ring`; `I:A->A`]
                     DIVISOR_SYMBOL_IDEAL_CLASS) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; group_epimorphism] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `divisor_symbol (ring_of_integers(subfield_generated k e))
                  (class_group(ring_of_integers(subfield_generated k e)))
                  (ideal_class(ring_of_integers(subfield_generated k e)))
                  (D':(A->bool)frag) IN
                  group_carrier(class_group(ring_of_integers(subfield_generated
                                                             k e)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism
        (divisor_group(ring_of_integers(subfield_generated (k:A ring) e)),
         class_group(ring_of_integers(subfield_generated k e)))
           (divisor_symbol (ring_of_integers(subfield_generated k e))
            (class_group(ring_of_integers(subfield_generated k e)))
            (ideal_class(ring_of_integers(subfield_generated k e))))` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div (divisor_group(ring_of_integers(subfield_generated k e)))
      (D:(A->bool)frag) D' IN
      group_kernel (divisor_group(ring_of_integers(subfield_generated k e)),
                    class_group(ring_of_integers(subfield_generated k e)))
                   (divisor_symbol (ring_of_integers(subfield_generated k e))
                    (class_group(ring_of_integers(subfield_generated k e)))
                    (ideal_class(ring_of_integers(subfield_generated k e))))`
    MP_TAC THENL
     [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_DIV] THEN
      MP_TAC(ISPECL
       [`divisor_group(ring_of_integers(subfield_generated (k:A ring) e))`;
        `class_group(ring_of_integers(subfield_generated (k:A ring) e))`;
        `divisor_symbol (ring_of_integers(subfield_generated (k:A ring) e))
         (class_group(ring_of_integers(subfield_generated k e)))
         (ideal_class(ring_of_integers(subfield_generated k e)))`]
          GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
       [`D:(A->bool)frag`; `D':(A->bool)frag`]) THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`; `e2:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e3:A->bool` STRIP_ASSUME_TAC) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[finite_galois_subfields; IN_ELIM_THM; IMAGE_I]
     (ASSUME `(e3:A->bool) IN
      finite_galois_subfields(subfield_generated k {},k) I`)) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `e3:A->bool`]
      FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_0(subfield_generated k e3) = ring_0 k /\
      ring_mul(subfield_generated k e3) = ring_mul k /\
      (b:A) IN e3 /\ (b':A) IN e3 /\ (x:A) IN e3 /\ e SUBSET e3 /\
      e3 SUBSET ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET] THEN
      MAP_EVERY UNDISCH_TAC [`(b:A) IN e1`; `(b':A) IN e2`; `(x:A) IN e`;
        `(e:A->bool) SUBSET e1`; `(e1:A->bool) SUBSET e3`;
        `(e2:A->bool) SUBSET e3`] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:A. u IN e3 /\ ~(u = ring_0 k)
            ==> ring_inv (subfield_generated k e3) u = ring_inv k u /\
                ring_inv k u IN e3 /\ ~(ring_inv k u = ring_0 k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                      (fun th -> concl th =
                       `(e3:A->bool) SUBSET ring_carrier k`)) THEN
          ASM_REWRITE_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `ring_inv k (u:A) = ring_0 k` THEN
        ASM_SIMP_TAC[FIELD_INV_EQ_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u v:A. u IN e3 /\ v IN e3 /\ ~(u = ring_0 k) /\ ~(v = ring_0 k)
              ==> ring_mul k u v IN e3 /\ ~(ring_mul k u v = ring_0 k)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
        SUBGOAL_THEN `(u:A) IN ring_carrier k /\ v IN ring_carrier k`
        MP_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                                    (fun th -> concl th =
                                     `(e3:A->bool) SUBSET ring_carrier k`)) THEN
          ASM_REWRITE_TAC[]; ASM_SIMP_TAC[FIELD_MUL_EQ_0]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (k:A ring) (ring_mul k b (ring_inv k b')) (ring_inv k x) IN
      {x | ?e'. e' IN finite_galois_subfields(subfield_generated k {},k)
       I /\ e' SUBSET (maximal_unramified_outside
                       (subfield_generated k {},k) I S) /\ x IN
       group_carrier(s_unit_group (subfield_generated k e')
                     {P | prime_ideal
                      (ring_of_integers(subfield_generated k e')) P /\
                      ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `e3:A->bool` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                     `subfield_generated k e3:A ring`; `I:A->A`; `P:A->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN ANTS_TAC THENL
       [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
        MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o
                 CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
      MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                     `subfield_generated k e3:A ring`; `I:A->A`;
                     `p:A->bool`; `P:A->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_SIMP_TAC[I_THM; FIELD_SUBFIELD_GENERATED] THEN ANTS_TAC THENL
       [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
        MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
        DISCH_TAC] THEN
      SUBGOAL_THEN `~(?s:A->bool. s IN S /\ s SUBSET P)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `P:A->bool`;
                     `ring_mul k b (ring_inv k (b':A))`; `ring_inv k (x:A)`]
        NUMBER_FIELD_VALUATION_MUL) THEN
      MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `P:A->bool`;
                     `b:A`; `ring_inv k (b':A)`]
        NUMBER_FIELD_VALUATION_MUL) THEN
      MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `P:A->bool`; `b':A`]
        NUMBER_FIELD_VALUATION_INV) THEN
      MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `P:A->bool`; `x:A`]
        NUMBER_FIELD_VALUATION_INV) THEN
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `e3:A->bool`;
                     `P:A->bool`; `x:A`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`e3:A->bool`; `P:A->bool`] o
        check (fun th -> is_forall(concl th) &&
               can (find_term (fun t -> t = `b':A`)) (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`e3:A->bool`; `P:A->bool`] o
        check (fun th -> is_forall(concl th) &&
               can (find_term (fun t -> t = `D:(A->bool)frag`))
                 (concl th))) THEN
      ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `\d:(A->bool)frag. dest_frag d p` o
        check (fun th -> is_eq(concl th) &&
               can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "principal_divisor")) (concl th))) THEN
      REWRITE_TAC[group_div; divisor_group; FREE_ABELIAN_GROUP; DEST_FRAG_ADD;
                  DEST_FRAG_NEG; principal_divisor] THEN
      REWRITE_TAC[ASSUME
                  `ring_0(ring_of_integers(subfield_generated (k:A ring) e)) =
                          ring_0 k`] THEN
      SUBGOAL_THEN
       `dest_frag(mk_frag
                  (\P. if prime_ideal
                   (ring_of_integers(subfield_generated k e)) P /\
                                  ~(P = {ring_0 k})
                               then dedekind_valuation
                                 (ring_of_integers(subfield_generated k e),
                                                        subfield_generated k e)
                                                          I P x
                               else &0)) p =
        dedekind_valuation (ring_of_integers(subfield_generated k e),
                            subfield_generated k e) I p (x:A)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`subfield_generated k e:A ring`; `x:A`]
          NUMBER_FIELD_VALUATION_FINITE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `FINITE
                      {P:A->bool | ~((\P. if prime_ideal
                                      (ring_of_integers(subfield_generated k e))
                                      P /\
                                  ~(P = {ring_0 k})
                               then dedekind_valuation
                                 (ring_of_integers(subfield_generated k e),
                                                        subfield_generated k e)
                                                          I P x
                               else &0) P = &0)}`
        (fun th -> REWRITE_TAC[REWRITE_RULE[CONJUNCT2 frag_tybij] th]) THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
                        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
          ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
          ASM_REWRITE_TAC[]];
        DISCH_TAC THEN
        FIRST_ASSUM(fun th ->
          if is_eq(concl th) && is_var(rhs(concl th)) &&
             fst(dest_var(rhs(concl th))) = "p"
          then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) THEN
        POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
          filter (fun th -> is_eq(concl th) &&
                            type_of(lhs(concl th)) = `:int`)) THEN
        INT_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
    EXISTS_TAC `ring_mul k (ring_mul k b (ring_inv k b'))
                (ring_inv k (x:A))` THEN
    MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; group_div; FST] THEN
    BETA_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; CONJUNCT2 SUBGROUP_GENERATED;
                UNIT_GROUP] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated k
                                    (maximal_unramified_outside
                                     (subfield_generated k {},k) I S),
                                    subfield_generated k
                                    (maximal_unramified_outside
                                     (subfield_generated k {},k) I S))
                  (g:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `(maximal_unramified_outside
                   (subfield_generated k {},k) I S) SUBSET
                  ring_carrier(k:A ring) /\
                  (b:A) IN (maximal_unramified_outside
                            (subfield_generated k {},k) I S) /\
                    (b':A) IN (maximal_unramified_outside
                               (subfield_generated k {},k) I S) /\
                    (x:A) IN (maximal_unramified_outside
                              (subfield_generated k {},k) I S)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET] THEN
      MAP_EVERY UNDISCH_TAC [`(b:A) IN e3`; `(b':A) IN e3`; `(x:A) IN e3`;
        `(e3:A->bool) SUBSET
         (maximal_unramified_outside (subfield_generated k {},k) I
          S)`] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y z:A. y IN (maximal_unramified_outside
                     (subfield_generated k {},k) I S) /\ z IN
       (maximal_unramified_outside (subfield_generated k {},k) I S)
              ==> ring_mul k y z IN
                (maximal_unramified_outside
                 (subfield_generated k {},k) I S) /\
                  (g:A->A)(ring_mul k y z) = ring_mul k (g y) (g z)) /\
      (!y z:A. y IN (maximal_unramified_outside
                     (subfield_generated k {},k) I S) /\ z IN
       (maximal_unramified_outside (subfield_generated k {},k) I S) /\
       ~(y = ring_0 k) /\ ~(z = ring_0 k)
               ==> ~(ring_mul k y z = ring_0 k)) /\
      (!y:A. y IN (maximal_unramified_outside
                   (subfield_generated k {},k) I S) /\ ~(y = ring_0 k)
             ==> g y IN (maximal_unramified_outside
                         (subfield_generated k {},k) I S) /\
               ~(g y = ring_0 k) /\ ring_inv k y IN
               (maximal_unramified_outside
                (subfield_generated k {},k) I S) /\
                 ~(ring_inv k y = ring_0 k) /\
                 g(ring_inv k y) = ring_inv k (g y) /\
                 ring_inv (subfield_generated k
                           (maximal_unramified_outside
                            (subfield_generated k {},k) I S)) y =
                   ring_inv k y) /\
      g x = x`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_MUL THEN
          ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
          MP_TAC(ISPECL [`subfield_generated (k:A ring)
                          (maximal_unramified_outside
                           (subfield_generated (k:A ring) {},k) I
                           (S:(A->bool)->bool))`;
                         `subfield_generated (k:A ring)
                          (maximal_unramified_outside
                           (subfield_generated (k:A ring) {},k) I
                           (S:(A->bool)->bool))`; `g:A->A`]
                 RING_HOMOMORPHISM_MUL) THEN
          ASM_SIMP_TAC[]];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `(y:A) IN ring_carrier k /\ z IN ring_carrier k`
          MP_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                                    (fun th -> concl th =
                                     `(maximal_unramified_outside
                                       (subfield_generated k {},k) I
                                       S) SUBSET ring_carrier(k:A ring)`)) THEN
          ASM_SIMP_TAC[]; ASM_SIMP_TAC[FIELD_MUL_EQ_0]];
        GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `ring_unit
                      (subfield_generated k
                       (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) (y:A)`
          ASSUME_TAC THENL
         [ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_unit
                      (subfield_generated k
                       (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) ((g:A->A) y)`
          MP_TAC THENL
         [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
        ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `!w:A. w IN
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S) /\
                      ~(w = ring_0 k)
                           ==> ring_inv (subfield_generated k
                                         (maximal_unramified_outside
                                          (subfield_generated k {},k) I
                                          S)) w = ring_inv k w`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[IN_SUBFIELD_INV] THEN CONJ_TAC THENL
         [SUBGOAL_THEN `(y:A) IN ring_carrier k` MP_TAC THENL
           [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                        (fun th -> concl th =
                         `(maximal_unramified_outside
                           (subfield_generated k {},k) I S) SUBSET
                          ring_carrier(k:A ring)`)) THEN ASM_SIMP_TAC[];
            ASM_SIMP_TAC[FIELD_INV_EQ_0]];
          ASM_SMT_TAC[RING_HOMOMORPHISM_INV]];
        MP_TAC(ISPECL [`I:A->A`; `g:A->A`; `subfield_generated (k:A ring) e`;
                       `subfield_generated (k:A ring)
                        (maximal_unramified_outside
                         (subfield_generated (k:A ring) {},k) I
                         (S:(A->bool)->bool))`; `x:A`] GALOIS_GROUP_FIXES) THEN
        ASM_REWRITE_TAC[I_THM]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_inv (subfield_generated k
                (maximal_unramified_outside (subfield_generated k {},k)
                 I S)) (ring_mul k (ring_mul k b (ring_inv k b'))
                        (ring_inv k x)) =
      ring_inv k (ring_mul k (ring_mul k b (ring_inv k b')) (ring_inv k (x:A)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_mul k b (ring_inv k b')) (ring_inv k x) IN e3 /\
        ~(ring_mul k (ring_mul k b (ring_inv k b'))
          (ring_inv k (x:A)) = ring_0 k)`
      MP_TAC THENL
       [ASM_SIMP_TAC[];
        UNDISCH_TAC `(e3:A->bool) SUBSET
                     (maximal_unramified_outside
                      (subfield_generated k {},k) I S)` THEN SET_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                (fun th -> concl th =
                 `(maximal_unramified_outside
                   (subfield_generated k {},k) I S) SUBSET
                  ring_carrier(k:A ring)`)) THEN ASM_SIMP_TAC[]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_S_UNITS_COHOMOLOGY_1 = prove
 (`!p (k:A ring) S K OS e.
    prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
    galois_extension(subfield_generated k {},k) I /\
    (!s. s IN S
         ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers(subfield_generated k {}))
                    {ring_of_num k p} IN S /\
    K = maximal_unramified_outside (subfield_generated k {},k) I S /\
    OS = {x | ?e'. e' IN finite_galois_subfields
                           (subfield_generated k {},k) I /\
                   e' SUBSET K /\
                   x IN group_carrier(s_unit_group (subfield_generated k e')
                     {P | prime_ideal
                            (ring_of_integers(subfield_generated k e')) P /\
                          ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})} /\
    e subfield_of k /\ number_field(subfield_generated k e) /\ e SUBSET K
    ==> FINITE(group_carrier(FST(group_continuous_cohomology
          (galois_group(subfield_generated k e,subfield_generated k K) I)
          (krull_topology(subfield_generated k e,subfield_generated k K) I)
          (subgroup_generated (unit_group(subfield_generated k K)) OS,
           \n x. group_zpow (unit_group(subfield_generated k K)) x n)
          (\f x. f x) 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN S
        ==> prime_ideal (ring_of_integers(subfield_generated (k:A ring) {})) s`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `K:A->bool`;
                `OS:A->bool`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `profinite_group
      (galois_group(subfield_generated k e,subfield_generated k K) I)
      (krull_topology(subfield_generated (k:A ring) e,subfield_generated k K)
                     I)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "K")) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `S:(A->bool)->bool`; `K:A->bool`; `OS:A->bool`;
                `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_DIVISOR_CLASS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `S:(A->bool)->bool`; `K:A->bool`; `OS:A->bool`;
                `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_DIVISOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:((A->A)->A)->A` (X_CHOOSE_THEN
    `ef:((A->A)->A)->A->bool` (X_CHOOSE_TAC
    `df:((A->A)->A)->(A->bool)frag`))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    mem (fst(dest_var(lhs(concl th)))) ["K"; "OS"]))) THEN
  MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) e):A ring`;
                 `subfield_generated (k:A ring) e:A ring`; `I:A->A`]
    DIVISOR_SYMBOL_IDEAL_CLASS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; group_epimorphism;
               group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:int`,`:A`; `:A`,`:B`; `:A->A`,`:K`;
                          `:(A->bool)->bool`,`:C`]
    FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED_MAP) THEN
  MAP_EVERY EXISTS_TAC
   [`integer_ring`;
    `\c:(A->A)->A.
       divisor_symbol (ring_of_integers(subfield_generated (k:A ring) e))
         (class_group(ring_of_integers(subfield_generated k e)))
         (ideal_class(ring_of_integers(subfield_generated k e)))
         ((df:((A->A)->A)->(A->bool)frag) c)`;
    `group_carrier(class_group(ring_of_integers
                                (subfield_generated (k:A ring) e)))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FINITE_CLASS_GROUP];
    X_GEN_TAC `c:(A->A)->A` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`c:(A->A)->A`; `c':(A->A)->A`] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> t = `df:((A->A)->A)->(A->bool)frag`))
             (concl th)
      then MP_TAC(SPEC `c:(A->A)->A` th) THEN MP_TAC(SPEC `c':(A->A)->A` th)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(bf:((A->A)->A)->A) c`; `(bf:((A->A)->A)->A) c'`;
      `(ef:((A->A)->A)->A->bool) c`; `(ef:((A->A)->A)->A->bool) c'`;
      `(df:((A->A)->A)->(A->bool)frag) c`;
      `(df:((A->A)->A)->(A->bool)frag) c'`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of H^2(G_S(L),mu_p) -> H^2(G_S(L),Q_S^x) is finite (the        *)
(* argument for H^1 of the S-units with valuations modulo p).                *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_VALUATION_DIVIDES = prove
 (`!(k:A ring) (S:(A->bool)->bool) e e' b p Q Q'.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                          s) /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e' IN finite_galois_subfields(subfield_generated k {},k) I /\
     e' SUBSET (maximal_unramified_outside
                (subfield_generated k {},k) I S) /\
     e SUBSET e' /\ b IN e' /\ ~(b = ring_0 k) /\
     (!f Q1. f IN group_carrier(galois_group(subfield_generated k e,
                                          subfield_generated k
                                          (maximal_unramified_outside
                                           (subfield_generated k
                                            {},k) I S)) I) /\
             prime_ideal (ring_of_integers(subfield_generated k e')) Q1 /\
             ~(Q1 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q1)
             ==> &p divides
                 dedekind_valuation (ring_of_integers(subfield_generated k e'),
                                     subfield_generated k e') I Q1
                   (ring_mul k (f b) (ring_inv k b))) /\
     prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
     ~(Q = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q) /\
     prime_ideal (ring_of_integers(subfield_generated k e')) Q' /\
     ~(Q' = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q') /\
     {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
          y IN Q} =
     {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
          y IN Q'}
     ==> &p divides
         (dedekind_valuation (ring_of_integers(subfield_generated k e'),
                              subfield_generated k e') I Q b -
          dedekind_valuation (ring_of_integers(subfield_generated k e'),
                              subfield_generated k e') I Q' b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(e':A->bool) IN
    finite_galois_subfields(subfield_generated k {},k) I` THEN
  REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; IMAGE_I] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e':A->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k {}) SUBSET (e:A->bool) /\
    ring_carrier(subfield_generated k e) = e /\
    ring_carrier(subfield_generated k
                 (maximal_unramified_outside (subfield_generated k {},k)
                  I S)) = (maximal_unramified_outside
                           (subfield_generated k {},k) I S) /\
    ring_0(subfield_generated k e) = ring_0 k /\
    ring_0(subfield_generated k e') = ring_0 k /\
    ring_mul(subfield_generated k e') = ring_mul k /\
    subfield_generated (subfield_generated k e') e = subfield_generated k e /\
    subfield_generated
      (subfield_generated k
       (maximal_unramified_outside (subfield_generated k {},k) I S)) e =
      subfield_generated k e /\
    subfield_generated
      (subfield_generated k
       (maximal_unramified_outside (subfield_generated k {},k) I S))
      e' = subfield_generated k e' /\
    field(subfield_generated k e) /\
    e' subfield_of subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      UNDISCH_TAC `(e:A->bool) subfield_of k` THEN
      SIMP_TAC[subfield_of; subring_of];
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e':A->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated k e,subfield_generated k e') (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated k e,subfield_generated k e') (I:A->A) /\
    galois_extension(subfield_generated k e,subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k) I S)) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `subfield_generated k e':A ring`; `e:A->bool`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED);
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `subfield_generated (k:A ring)
                      (maximal_unramified_outside
                       (subfield_generated (k:A ring) {},k) I
                       (S:(A->bool)->bool))`; `e:A->bool`]
        GALOIS_EXTENSION_SUBFIELD_GENERATED)] THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`; `I:A->A`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` STRIP_ASSUME_TAC o
             CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  SUBGOAL_THEN `IMAGE (I:A->A) P0 SUBSET Q'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e':A ring`; `I:A->A`;
                   `P0:A->bool`; `Q:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e':A ring`; `I:A->A`;
                   `P0:A->bool`; `Q':A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`;
                 `P0:A->bool`; `Q:A->bool`; `Q':A->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e:A ring`;
                 `subfield_generated (k:A ring)
                  (maximal_unramified_outside
                   (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))`; `e':A->bool`]
    GALOIS_GROUP_RESTRICTION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[group_epimorphism] o
             CONJUNCT1) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->A`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y:A. y IN e' ==> (t:A->A) y = (f:A->A) y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "t")) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A) b IN e'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `t:A->A`; `subfield_generated k e:A ring`;
                   `subfield_generated k e':A ring`]
      GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A) b = (f:A->A) b /\ (f:A->A) b IN e'`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:A->A`; `Q':A->bool`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun u -> is_const u && fst(dest_const u) = "ring_inv"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(t:A->A) b = ring_mul k (ring_mul k ((f:A->A) b) (ring_inv k b)) b`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(f:A->A) b IN ring_carrier k /\ b IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; FIELD_UNIT;
                 RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`; `t:A->A`;
                 `Q:A->bool`; `b:A`]
    NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM(fun th -> if concl th = `IMAGE (t:A->A) Q = Q'`
                        then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th =
       `(t:A->A) b = ring_mul k (ring_mul k ((f:A->A) b) (ring_inv k b)) b`
    then REWRITE_TAC[th] else NO_TAC) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated k e') = (e':A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~((f:A->A) b = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated k e:A ring`;
                   `subfield_generated k (maximal_unramified_outside
                      (subfield_generated k {},k) I
                      (S:(A->bool)->bool)):A ring`]
      GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated k e:A ring`;
                   `subfield_generated k (maximal_unramified_outside
                      (subfield_generated k {},k) I
                      (S:(A->bool)->bool)):A ring`]
      GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:A`; `ring_0(k:A ring)`] o
      MATCH_MP PERMUTES_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((f:A->A) b) (ring_inv k b) IN e' /\
    ~(ring_mul k ((f:A->A) b) (ring_inv k b) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(f:A->A) b IN ring_carrier k /\ b IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_INV_EQ_0; RING_INV] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; IN_SUBFIELD_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k e':A ring`; `Q':A->bool`;
                 `ring_mul k ((f:A->A) b) (ring_inv k b)`; `b:A`]
    NUMBER_FIELD_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `(x + y) - y:int = x`]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_DIVISOR_DIVIDES = prove
 (`!(k:A ring) (S:(A->bool)->bool) e e' b p.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                          s) /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e' IN finite_galois_subfields(subfield_generated k {},k) I /\
     e' SUBSET (maximal_unramified_outside
                (subfield_generated k {},k) I S) /\
     e SUBSET e' /\ b IN e' /\ ~(b = ring_0 k) /\
     (!f Q1. f IN group_carrier(galois_group(subfield_generated k e,
                                          subfield_generated k
                                          (maximal_unramified_outside
                                           (subfield_generated k
                                            {},k) I S)) I) /\
             prime_ideal (ring_of_integers(subfield_generated k e')) Q1 /\
             ~(Q1 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q1)
             ==> &p divides
                 dedekind_valuation (ring_of_integers(subfield_generated k e'),
                                     subfield_generated k e') I Q1
                   (ring_mul k (f b) (ring_inv k b)))
     ==> (mk_frag (\P. if prime_ideal (ring_of_integers(subfield_generated k e))
                   P /\ ~(P = {ring_0 k}) /\
                   (?Q. prime_ideal (ring_of_integers(subfield_generated k e'))
                    Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                    ~(?s. s IN S /\ s SUBSET Q)) then dedekind_valuation
                   (ring_of_integers(subfield_generated k e'),subfield_generated
                    k e') I (@Q. prime_ideal
                             (ring_of_integers(subfield_generated k e')) Q /\
                             ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                             ~(?s. s IN S /\ s SUBSET Q)) b else &0)) IN
         group_carrier(divisor_group(ring_of_integers(subfield_generated k
                                                      e))) /\
         !e3 Q3. e3 subfield_of k /\ number_field(subfield_generated k e3) /\
                 e3 SUBSET (maximal_unramified_outside
                            (subfield_generated k {},k) I S) /\
                   e' SUBSET e3 /\
                 prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
                 ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
                 ==> &p divides
                     (dest_frag (mk_frag
                                (\P. if prime_ideal
                                 (ring_of_integers(subfield_generated k e)) P /\
                                 ~(P = {ring_0 k}) /\
                                 (?Q. prime_ideal
                                  (ring_of_integers(subfield_generated k e'))
                                  Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                                  ~(?s. s IN S /\ s SUBSET Q)) then
                                 dedekind_valuation
                                 (ring_of_integers(subfield_generated k e'),
                                  subfield_generated k e') I
                                 (@Q. prime_ideal
                                  (ring_of_integers(subfield_generated k e'))
                                  Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                                  ~(?s. s IN S /\ s SUBSET Q)) b else &0))
                       {y | y IN ring_carrier(ring_of_integers
                                   (subfield_generated k e)) /\ y IN Q3} -
                     dedekind_valuation
                       (ring_of_integers(subfield_generated k e3),
                        subfield_generated k e3) I Q3 b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME
   `(e':A->bool) IN
    finite_galois_subfields(subfield_generated k {},k) I`) THEN
  REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; IMAGE_I] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e':A->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k e) = (e:A->bool) /\
    ring_0(subfield_generated k e) = ring_0 k /\
    ring_0(subfield_generated k e') = ring_0 k /\
    field(subfield_generated k e) /\
    ring_0(ring_of_integers(subfield_generated k e)) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; RING_OF_INTEGERS;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
                 RING_OF_INTEGERS_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated k e,subfield_generated k e') (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  ABBREV_TAC
   `fv = \P:A->bool.
      if prime_ideal (ring_of_integers(subfield_generated k e)) P /\
         ~(P = {ring_0 k}) /\
         (?Q. prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
          ~(Q = {ring_0 k}) /\ P SUBSET Q /\ ~(?s. s IN S /\ s SUBSET Q))
      then dedekind_valuation (ring_of_integers(subfield_generated k e'),
                               subfield_generated k e') I
                                 (@Q. prime_ideal
                                  (ring_of_integers(subfield_generated k e'))
                                  Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                                  ~(?s. s IN S /\ s SUBSET Q)) b
      else &0` THEN
  SUBGOAL_THEN `FINITE {P | ~((fv:(A->bool)->int) P = &0)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\Q. {y | y IN ring_carrier(ring_of_integers
                                (subfield_generated (k:A ring) e)) /\ y IN Q})
        {Q | prime_ideal (ring_of_integers(subfield_generated k e')) Q /\
             ~(Q = {ring_0 k}) /\
             ~(dedekind_valuation (ring_of_integers(subfield_generated k e'),
                                   subfield_generated k e') I Q b = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      MP_TAC(ISPECL [`subfield_generated k e':A ring`; `b:A`]
        NUMBER_FIELD_VALUATION_FINITE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "fv" THEN GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `P:A->bool` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o SELECT_RULE)) o
      check (is_conj o concl)) THEN
    EXISTS_TAC `@Q:A->bool. prime_ideal
                (ring_of_integers(subfield_generated k e')) Q /\
                ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                ~(?s. s IN S /\ s SUBSET Q)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e':A ring`; `I:A->A`;
                   `P:A->bool`; `@Q:A->bool. prime_ideal
                                 (ring_of_integers(subfield_generated k e'))
                                 Q /\ ~(Q = {ring_0 k}) /\ P SUBSET Q /\
                                 ~(?s. s IN S /\ s SUBSET Q)`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[divisor_group; FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[CONJUNCT2 frag_tybij] th]) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "fv" THEN
    GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e3:A->bool`; `Q3:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->bool) SUBSET e3` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e':A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k e3) = (e3:A->bool) /\
    ring_0(subfield_generated k e3) = ring_0 k /\
    field(subfield_generated k e') /\
    ring_homomorphism(subfield_generated k e,subfield_generated k
                      e3) (I:A->A) /\
    ring_homomorphism(subfield_generated k e',subfield_generated k e3) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k e))
    {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
     (y:A) IN Q3} /\
    ~({y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
       (y:A) IN Q3} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`; `Q3:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o
               CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`;
                   `p:A->bool`; `Q3:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?s. s IN S /\ s SUBSET
      {y | y IN ring_carrier(ring_of_integers(subfield_generated k e')) /\
       (y:A) IN Q3}) /\
    prime_ideal (ring_of_integers(subfield_generated k e'))
      {y | y IN ring_carrier(ring_of_integers(subfield_generated k e')) /\
       (y:A) IN Q3} /\
    ~({y | y IN ring_carrier(ring_of_integers(subfield_generated k e')) /\
       (y:A) IN Q3} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~(?s:A->bool. s IN S /\ s SUBSET Q3)` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated k e':A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`; `Q3:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o
               CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    MP_TAC(ISPECL [`subfield_generated k e':A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`;
                   `p:A->bool`; `Q3:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?Q:A->bool. prime_ideal
                (ring_of_integers(subfield_generated k e')) Q /\
                ~(Q = {ring_0 k}) /\
                {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                        e)) /\ (y:A) IN
                 Q3} SUBSET Q /\ ~(?s. s IN S /\ s SUBSET Q)` ASSUME_TAC THENL
   [EXISTS_TAC `{y | y IN
                 ring_carrier(ring_of_integers(subfield_generated k e')) /\
                 (y:A) IN Q3}` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    UNDISCH_TAC `(e:A->bool) SUBSET e'` THEN SET_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "fv" THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SELECT_RULE o
                check (is_exists o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e':A->bool`;
                 `e3:A->bool`; `Q3:A->bool`; `b:A`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `e':A->bool`;
                 `b:A`; `p:num`;
                 `@Q:A->bool. prime_ideal
                  (ring_of_integers(subfield_generated k e')) Q /\
                  ~(Q = {ring_0 k}) /\
                  {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                          e)) /\ (y:A) IN
                   Q3} SUBSET Q /\ ~(?s. s IN S /\ s SUBSET Q)`;
                 `{y | y IN
                          ring_carrier(ring_of_integers(subfield_generated k
                                                        e')) /\ (y:A) IN Q3}`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_VALUATION_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`; `I:A->A`;
                 `{y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                          e)) /\ (y:A) IN Q3}`;
                 `@Q:A->bool. prime_ideal
                  (ring_of_integers(subfield_generated k e')) Q /\
                  ~(Q = {ring_0 k}) /\
                  {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                          e)) /\ (y:A) IN
                   Q3} SUBSET Q /\ ~(?s. s IN S /\ s SUBSET Q)`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  UNDISCH_TAC `(e:A->bool) SUBSET e'` THEN SET_TAC[]);;

let QBAR_KUMMER_ROOT_DIVIDES =
  let prime_case = prove
   (`!p (k:A ring) (S:(A->bool)->bool) e u a.
     prime p /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers
                           (subfield_generated k {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers (subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     e IN finite_galois_subfields(subfield_generated k {},k) I /\
     e SUBSET maximal_unramified_outside
       (subfield_generated k {},k) I S /\
     u IN e /\ ~(u = ring_0 k) /\
     (!P. prime_ideal (ring_of_integers(subfield_generated k e)) P /\
          ~(P = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET P)
          ==> &p divides
              dedekind_valuation (ring_of_integers(subfield_generated k e),
                                  subfield_generated k e) I P u) /\
     a IN ring_carrier k /\ ring_pow k a p = u
     ==> ?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
              e' SUBSET
              maximal_unramified_outside
                (subfield_generated k {},k) I S /\
              a IN e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `C = {f (a:A) | f IN group_carrier(galois_group
                      (subfield_generated k {},k) I)}` THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN (S:(A->bool)->bool)
          ==> s SUBSET ring_carrier(subfield_generated k {})`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))` THEN
      REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
      MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
          ==> (f:A->A) u IN e /\ ~(f u = ring_0 k) /\
              !P. prime_ideal (ring_of_integers(subfield_generated k e)) P /\
                  ~(P = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET P)
                  ==> &p divides
                      dedekind_valuation
                        (ring_of_integers(subfield_generated k e),
                         subfield_generated k e) I P (f u)`
    ASSUME_TAC THENL
     [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
      ASM_REWRITE_TAC[group_epimorphism; group_homomorphism] THEN
      DISCH_THEN(MP_TAC o SPEC `f:A->A` o
                 REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
                 CONJUNCT1 o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                     `\x:A. if x IN e then (f:A->A) x else x`; `u:A`; `p:num`]
        GALOIS_GROUP_DEDEKIND_VALUATION_DIVIDES_IMAGE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `e:A->bool`; `a:A`]
                     FINITE_GALOIS_SUBFIELDS_ORBIT_COMPOSITUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!f x. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
            x IN ring_carrier k ==> (f:A->A) x IN ring_carrier k`
    ASSUME_TAC THENL
     [MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN C /\ C SUBSET ring_carrier k` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `I:A->A` THEN
        REWRITE_TAC[GALOIS_GROUP_I; I_THM];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->bool) UNION C SUBSET ring_carrier(subfield_generated k (e UNION C))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[UNION_SUBSET; SUBFIELD_OF_IMP_SUBSET] THEN SET_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `e' =
                ring_carrier(subfield_generated k ((e:A->bool) UNION C))` THEN
    EXISTS_TAC `e':A->bool` THEN
    MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNION_SUBSET]) THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
      concl th = `(e:A->bool) SUBSET e' /\ (C:A->bool) SUBSET e'`)) THEN
  SUBGOAL_THEN
     `!e1. e1 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I
           ==> !s. s IN (S:(A->bool)->bool)
                   ==> s SUBSET
                       ring_carrier(ring_of_integers(subfield_generated k e1))`
    ASSUME_TAC THENL
     [X_GEN_TAC `e1:A->bool` THEN DISCH_TAC THEN
      X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `e1:A->bool`]
        FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
      REWRITE_TAC[ring_homomorphism; IMAGE_I] THEN STRIP_TAC THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN e'` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(a = ring_0(k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(u = ring_0(k:A ring))` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_pow k a p = (u:A)`)) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated k e,
                                    subfield_generated k e') (I:A->A)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN e'` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
     `!e1. e1 IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I
           ==> (e1 SUBSET maximal_unramified_outside
                           (subfield_generated k {},k) I
                           (S:(A->bool)->bool) <=>
                unramified_outside (subfield_generated k {},k) I S e1)`
    (fun th ->
       MP_TAC(MATCH_MP th (ASSUME
         `e IN finite_galois_subfields(subfield_generated (k:A ring)
                                         {},k) I`)) THEN
       MP_TAC(MATCH_MP th (ASSUME
         `e' IN finite_galois_subfields(subfield_generated (k:A ring)
                                          {},k) I`))) THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS THEN
      ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED;
                 GALOIS_IMP_FIELD_EXTENSION] THEN
    REWRITE_TAC[RING_OF_INTEGERS; CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    REWRITE_TAC[weakly_unramified; IMAGE_I] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. s IN (S:(A->bool)->bool) /\ s SUBSET P ==> F`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `maximal_ideal (ring_of_integers(subfield_generated (k:A ring) {})) s`
      MP_TAC THENL
       [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                     CONJUNCT2 SUBFIELD_GENERATED];
        ALL_TAC] THEN
      REWRITE_TAC[maximal_ideal] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[] THEN EXISTS_TAC `P:A->bool` THEN
      ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL; PSUBSET] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated k (e':A->bool)`;
                   `P:A->bool`; `Q:A->bool`]
                     NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; IMAGE_I; CONJUNCT2 SUBFIELD_GENERATED;
                 I_THM] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `e':A->bool`]
        FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `e':A->bool`]
        FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated k (e':A->bool)`;
                   `P:A->bool`; `Q:A->bool`]
      NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; IMAGE_I; CONJUNCT2
                 SUBFIELD_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC
     `P' = {y | y IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
                (y:A) IN Q}` THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers(subfield_generated k e)) P' /\
      ~(P' = {ring_0(k:A ring)})`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                     `subfield_generated k (e':A->bool)`; `I:A->A`;
                     `Q:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; CONJUNCT2 SUBFIELD_GENERATED;
                   IMAGE_I] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` STRIP_ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                     `subfield_generated k (e':A->bool)`; `I:A->A`;
                     `P0:A->bool`; `Q:A->bool`]
         RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; CONJUNCT2 SUBFIELD_GENERATED;
                   IMAGE_I; I_THM] THEN
      DISCH_TAC THEN EXPAND_TAC "P'" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `group_carrier(inertia_group(subfield_generated k e,
                                  subfield_generated k e')
         I (ring_of_integers(subfield_generated k e')) Q) = {I:A->A}`
    ASSUME_TAC THENL
  [(MATCH_MP_TAC NUMBER_FIELD_KUMMER_INERTIA_GROUP_DIVIDES THEN
    MAP_EVERY EXISTS_TAC [`C:A->bool`; `p:num`; `P':A->bool`] THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; IMAGE_I;
                 RING_OF_NUM_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                 I_THM] THEN
  SUBGOAL_THEN
     `!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
          ==> ring_homomorphism(k,k) (f:A->A) /\
              (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ f x = f y
                     ==> x = y)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
      ASM_SMT_TAC[PERMUTES_INJECTIVE];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
  [(EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN
    X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:A->A` o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_homomorphism")) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(a = ring_0(k:A ring))` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0]);
   (SUBGOAL_THEN
     `!s. s IN (S:(A->bool)->bool)
          ==> s SUBSET ring_carrier(subfield_generated k {})`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))` THEN
      REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
      MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "prime_ideal")) (concl th) &&
        not(can (find_term ((=) `e1:A->bool`)) (concl th)) &&
        not(can (find_term ((=) `P:A->bool`)) (concl th)))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
  EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `b:A` THEN X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
    EXISTS_TAC `(f:A->A) u` THEN
    FIRST_X_ASSUM(fun fth ->
      if concl fth = `(f:A->A) IN group_carrier(galois_group
                        (subfield_generated (k:A ring) {},k) I)`
      then
        FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP fth o check (fun th ->
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_homomorphism")) (concl th) &&
          is_forall(concl th))) THEN
        FIRST_ASSUM(MP_TAC o C MATCH_MP fth o check (fun th ->
          can (find_term ((=) `u:A`)) (concl th) && is_forall(concl th)))
      else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_pow k a p = (u:A)`)) THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(k:A ring,k) f`)) THEN
      ASM_REWRITE_TAC[];
      (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
        snd(strip_forall(concl th)) =
          `(s:A->bool) IN S /\ s SUBSET P ==> F`)) THEN
    ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
        if aconv (concl th)
          `{a | a IN ring_carrier(subfield_generated k {}) /\
                            (a:A) IN Q} = P`
        then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
        snd(strip_forall(concl th)) =
        `(s:A->bool) IN S
         ==> s SUBSET ring_carrier(subfield_generated k {})`)) THEN
      ASM SET_TAC[];
      UNDISCH_TAC `(s:A->bool) SUBSET P'` THEN EXPAND_TAC "P'" THEN
      ASM SET_TAC[]])]);
   (MP_TAC(ISPECL [`k:A ring`; `(e:A->bool) UNION C`; `e':A->bool`]
      SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      if aconv (concl th)
         `ring_carrier(subfield_generated k ((e:A->bool) UNION C)) = e'`
      then GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th] else NO_TAC) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]);
   (DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ideal_generated
      (ring_of_integers(subfield_generated (k:A ring) {}))
                      {ring_of_num k p}` o check (fun th ->
        snd(strip_forall(concl th)) =
          `(s:A->bool) IN S /\ s SUBSET P ==> F`)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET; EMPTY_SUBSET] THEN
    FIRST_ASSUM(fun th ->
        if aconv (concl th)
           `{a | a IN ring_carrier(subfield_generated k {}) /\
                 (a:A) IN Q} = P`
        then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated k {}:A ring`; `p:num`]
        RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
      UNDISCH_TAC `ring_of_num k p IN (P':A->bool)` THEN EXPAND_TAC "P'" THEN
      SET_TAC[]]);
   (EXPAND_TAC "P'" THEN SET_TAC[])]);
   (MATCH_MP_TAC(SET_RULE
     `!s t (x:B). x IN s /\ (!y. y IN s ==> y IN t) /\ t = {x} ==>
      s = {x}`) THEN
    EXISTS_TAC
     `group_carrier(inertia_group(subfield_generated k e,
                                  subfield_generated k e')
         I (ring_of_integers(subfield_generated k e')) (Q:A->bool))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC
       `inertia_group(subfield_generated k {},subfield_generated k e')
         I (ring_of_integers(subfield_generated (k:A ring) e'))
         (Q:A->bool)` GROUP_ID) THEN
      REWRITE_TAC[INERTIA_GROUP];
      ALL_TAC] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x:A. x IN e ==> f x = x` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `e:A->bool`; `e':A->bool`; `P:A->bool`;
                     `Q:A->bool`; `f:A->A`]
                       INERTIA_GROUP_UNRAMIFIED_SUBFIELD) THEN
      ASM_SIMP_TAC[IMAGE_I; CONJUNCT2 SUBFIELD_GENERATED;
                   NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED;
                   FIELD_SUBFIELD_GENERATED; PRIME_IMP_RING_IDEAL;
                   FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   GALOIS_IMP_FIELD_EXTENSION];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(f:A->A) IN
      group_carrier(inertia_group(subfield_generated k {},
                                  subfield_generated k e')
         I (ring_of_integers(subfield_generated k e')) Q)` THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`I:A->A`; t; `subfield_generated k (e':A->bool)`;
                     `ring_of_integers(subfield_generated k (e':A->bool))`;
                     `Q:A->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN CONJ_TAC THENL
         [MESON_TAC[DECOMPOSITION_GROUP_RING_OF_INTEGERS];
          ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
        DISCH_THEN SUBST1_TAC])
     [`subfield_generated k {}:A ring`;
      `subfield_generated k (e:A->bool)`] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    ASM_SIMP_TAC[] THEN
  STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `{I:A->A}` &&
         can (find_term ((=) `subfield_generated k (e:A->bool)`)) (concl th)
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k (e:A->bool)`;
                   `subfield_generated k (e':A->bool)`;
                   `ring_of_integers(subfield_generated k (e':A->bool))`;
                   `Q:A->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN CONJ_TAC THENL
       [MESON_TAC[DECOMPOSITION_GROUP_RING_OF_INTEGERS];
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    ASM_SIMP_TAC[])]) in
  prove
   (`!p m (k:A ring) (S:(A->bool)->bool) e u a.
     prime p /\ ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers
                           (subfield_generated k {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers (subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     e IN finite_galois_subfields(subfield_generated k {},k) I /\
     e SUBSET maximal_unramified_outside
       (subfield_generated k {},k) I S /\
     u IN e /\ ~(u = ring_0 k) /\
     (!P. prime_ideal (ring_of_integers(subfield_generated k e)) P /\
          ~(P = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET P)
          ==> &(p EXP m) divides
              dedekind_valuation (ring_of_integers(subfield_generated k e),
                                  subfield_generated k e) I P u) /\
     a IN ring_carrier k /\ ring_pow k a (p EXP m) = u
     ==> ?e'. e' IN finite_galois_subfields(subfield_generated k {},k) I /\
              e' SUBSET
              maximal_unramified_outside
                (subfield_generated k {},k) I S /\
              a IN e'`,
    GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
       [EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ring_pow k (a:A) (p EXP 0) = u` THEN
        ASM_SIMP_TAC[EXP; RING_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
        SIMP_TAC[field_extension];
        ALL_TAC] THEN
      ABBREV_TAC `b = ring_pow k (a:A) (p EXP m)` THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier k /\ ring_pow k b p = u`
        STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "b" THEN ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `u:A`)) THEN
        REWRITE_TAC[EXP] THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                   `u:A`; `b:A`]
        prime_case) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `&(p EXP SUC m):int` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[EXP; GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `e2:A->bool`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
       `number_field(subfield_generated (k:A ring) {}) /\
        (e:A->bool) subfield_of k /\ e1 subfield_of k /\
        number_field(subfield_generated k e1) /\
          field(subfield_generated k e) /\
        ring_homomorphism(subfield_generated k e,subfield_generated k
                          e1) (I:A->A)`
       STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(e1:A->bool) IN finite_galois_subfields
                       (subfield_generated (k:A ring) {},k) I` THEN
        UNDISCH_TAC `(e:A->bool) IN finite_galois_subfields
                       (subfield_generated (k:A ring) {},k) I` THEN
        REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
         [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
          MAP_EVERY EXISTS_TAC
            [`subfield_generated (k:A ring) {}`; `I:A->A`] THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
          MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
          MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
          ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; IMAGE_I] THEN
          ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
          ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
        ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`;
                                    `b:A`; `a:A`] o check
                                      (fun th -> is_forall(concl th) &&
         can (find_term ((=) `p EXP m`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [SUBGOAL_THEN `(b:A) IN e1 /\ ~(b = ring_0 k)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM SET_TAC[];
          DISCH_TAC THEN UNDISCH_TAC `~(u = ring_0(k:A ring))` THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            concl th = `ring_pow k (b:A) p = u`)) THEN
          ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ]];
        ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) e1`;
                     `I:A->A`; `Q:A->bool`]
                       RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
        REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    SUBGOAL_THEN
       `{y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                e)) /\ y IN Q} =
        (P:A->bool)`
       ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                       `subfield_generated (k:A ring) e1`;
                       `I:A->A`; `P:A->bool`; `Q:A->bool`]
          RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
        ASM_REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
         [ASM_MESON_TAC[SUBFIELD_GENERATED]; SIMP_TAC[]];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `&(p EXP SUC m) divides
        dedekind_valuation (ring_of_integers(subfield_generated k e1),
                            subfield_generated k e1) I Q (u:A)`
       MP_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
                       `e1:A->bool`;
                       `Q:A->bool`; `u:A`]
          MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(P = {ring_0 (subfield_generated (k:A ring) e)})` THEN
        REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(?s. s IN (S:(A->bool)->bool) /\ s SUBSET Q)` THEN
        UNDISCH_TAC `IMAGE (I:A->A) P SUBSET Q` THEN
        REWRITE_TAC[IMAGE_I] THEN SET_TAC[];
        ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_pow k (b:A) p = u`)) THEN
      SUBGOAL_THEN
       `ring_pow k (b:A) p = ring_pow (subfield_generated k e1) b p`
       SUBST1_TAC THENL [REWRITE_TAC[RING_POW_SUBFIELD_GENERATED]; ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e1`; `Q:A->bool`;
                     `b:A`; `p:num`]
        NUMBER_FIELD_VALUATION_POW) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; CONJUNCT2
                   SUBFIELD_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXP; GSYM INT_OF_NUM_MUL] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `~(p:int = &0) ==> p * q divides p * v ==> q divides v`) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ];
        SIMP_TAC[]]]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_DIVISOR_CLASS_KUMMER_ROOT = prove
 (`!(k:A ring) (S:(A->bool)->bool) p m e b b' e1 e2 D D'.
     prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                          s /\ ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers (subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e SUBSET (maximal_unramified_outside
               (subfield_generated k {},k) I S) /\
     (e1 IN finite_galois_subfields
             (subfield_generated k {},k) I /\
      e1 SUBSET (maximal_unramified_outside
                 (subfield_generated k {},k) I S) /\
      e SUBSET e1 /\ b IN e1 /\ ~(b = ring_0 k) /\
      D IN group_carrier(divisor_group
                           (ring_of_integers(subfield_generated k e))) /\
      (!e3 Q3.
         e3 subfield_of k /\ number_field(subfield_generated k e3) /\
         e3 SUBSET (maximal_unramified_outside
                    (subfield_generated k {},k) I S) /\
         e1 SUBSET e3 /\
         prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
         ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
         ==> &(p EXP m) divides
             (dest_frag D
               {y | y IN ring_carrier
                           (ring_of_integers(subfield_generated k e)) /\
                    y IN Q3} -
              dedekind_valuation
                (ring_of_integers(subfield_generated k e3),
                 subfield_generated k e3) I Q3 b))) /\
     (e2 IN finite_galois_subfields
             (subfield_generated k {},k) I /\
      e2 SUBSET (maximal_unramified_outside
                 (subfield_generated k {},k) I S) /\
      e SUBSET e2 /\ b' IN e2 /\ ~(b' = ring_0 k) /\
      D' IN group_carrier(divisor_group
                            (ring_of_integers(subfield_generated k e))) /\
      (!e3 Q3.
         e3 subfield_of k /\ number_field(subfield_generated k e3) /\
         e3 SUBSET (maximal_unramified_outside
                    (subfield_generated k {},k) I S) /\
         e2 SUBSET e3 /\
         prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
         ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
         ==> &(p EXP m) divides
             (dest_frag D'
               {y | y IN ring_carrier
                           (ring_of_integers(subfield_generated k e)) /\
                    y IN Q3} -
              dedekind_valuation
                (ring_of_integers(subfield_generated k e3),
                 subfield_generated k e3) I Q3 b'))) /\
     divisor_symbol (ring_of_integers(subfield_generated k e))
       (class_group(ring_of_integers(subfield_generated k e)))
       (ideal_class(ring_of_integers(subfield_generated k e))) D =
     divisor_symbol (ring_of_integers(subfield_generated k e))
       (class_group(ring_of_integers(subfield_generated k e)))
       (ideal_class(ring_of_integers(subfield_generated k e))) D'
     ==> ?x g. x IN e /\ ~(x = ring_0 k) /\
               g IN maximal_unramified_outside
                      (subfield_generated k {},k) I S /\
               ~(g = ring_0 k) /\
               ring_pow k g (p EXP m) =
               ring_mul k (ring_mul k b (ring_inv k b')) (ring_inv k x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k
                 (maximal_unramified_outside
                  (subfield_generated k {},k) I S)) =
    (maximal_unramified_outside (subfield_generated k {},k) I S) /\
    ring_mul(subfield_generated k
             (maximal_unramified_outside (subfield_generated k {},k) I
              S)) = ring_mul k /\
    field(subfield_generated k
          (maximal_unramified_outside (subfield_generated k {},k) I
           S)) /\ ring_carrier(subfield_generated k e) = (e:A->bool) /\
    ring_0(subfield_generated k e) = ring_0 k /\
    ring_0(ring_of_integers(subfield_generated k e)) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; RING_OF_INTEGERS;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(subfield_generated k e):A ring`;
                 `subfield_generated k e:A ring`; `I:A->A`]
                   DIVISOR_SYMBOL_IDEAL_CLASS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; group_epimorphism] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `divisor_symbol (ring_of_integers(subfield_generated k e))
                (class_group(ring_of_integers(subfield_generated k e)))
                (ideal_class(ring_of_integers(subfield_generated k e)))
                (D':(A->bool)frag) IN
                group_carrier(class_group(ring_of_integers(subfield_generated
                                                           k e)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
      (divisor_group(ring_of_integers(subfield_generated (k:A ring) e)),
       class_group(ring_of_integers(subfield_generated k e)))
         (divisor_symbol (ring_of_integers(subfield_generated k e))
          (class_group(ring_of_integers(subfield_generated k e)))
          (ideal_class(ring_of_integers(subfield_generated k e))))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (divisor_group(ring_of_integers(subfield_generated k e)))
    (D:(A->bool)frag) D' IN
    group_kernel (divisor_group(ring_of_integers(subfield_generated k e)),
                  class_group(ring_of_integers(subfield_generated k e)))
                 (divisor_symbol (ring_of_integers(subfield_generated k e))
                  (class_group(ring_of_integers(subfield_generated k e)))
                  (ideal_class(ring_of_integers(subfield_generated k e))))`
  MP_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_DIV] THEN
    MP_TAC(ISPECL
     [`divisor_group(ring_of_integers(subfield_generated (k:A ring) e))`;
      `class_group(ring_of_integers(subfield_generated (k:A ring) e))`;
      `divisor_symbol (ring_of_integers(subfield_generated (k:A ring) e))
       (class_group(ring_of_integers(subfield_generated k e)))
       (ideal_class(ring_of_integers(subfield_generated k e)))`]
        GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
     [`D:(A->bool)frag`; `D':(A->bool)frag`]) THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`; `e2:A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e3:A->bool` STRIP_ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[finite_galois_subfields; IN_ELIM_THM; IMAGE_I]
   (ASSUME `(e3:A->bool) IN
    finite_galois_subfields(subfield_generated k {},k) I`)) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e3:A->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0(subfield_generated k e3) = ring_0 k /\
    ring_mul(subfield_generated k e3) = ring_mul k /\
    (b:A) IN e3 /\ (b':A) IN e3 /\ (x:A) IN e3 /\ e SUBSET e3 /\
    e3 SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET] THEN
    MAP_EVERY UNDISCH_TAC [`(b:A) IN e1`; `(b':A) IN e2`; `(x:A) IN e`;
      `(e:A->bool) SUBSET e1`; `(e1:A->bool) SUBSET e3`;
      `(e2:A->bool) SUBSET e3`] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN e3 /\ ~(u = ring_0 k)
          ==> ring_inv (subfield_generated k e3) u = ring_inv k u /\
              ring_inv k u IN e3 /\ ~(ring_inv k u = ring_0 k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                    (fun th -> concl th =
                     `(e3:A->bool) SUBSET ring_carrier k`)) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ring_inv k (u:A) = ring_0 k` THEN
      ASM_SIMP_TAC[FIELD_INV_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:A. u IN e3 /\ v IN e3 /\ ~(u = ring_0 k) /\ ~(v = ring_0 k)
            ==> ring_mul k u v IN e3 /\ ~(ring_mul k u v = ring_0 k)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
      SUBGOAL_THEN `(u:A) IN ring_carrier k /\ v IN ring_carrier k`
      MP_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                                  (fun th -> concl th =
                                   `(e3:A->bool) SUBSET ring_carrier k`)) THEN
        ASM_REWRITE_TAC[]; ASM_SIMP_TAC[FIELD_MUL_EQ_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers(subfield_generated k e3)) P /\
        ~(P = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET P)
        ==> &(p EXP m) divides
            dedekind_valuation (ring_of_integers(subfield_generated k e3),
                                subfield_generated k e3) I P
             (ring_mul (k:A ring) (ring_mul k b (ring_inv k b'))
                                  (ring_inv k x))`
  ASSUME_TAC THENL
   [
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC o
               CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`;
                   `subfield_generated k e3:A ring`; `I:A->A`;
                   `p:A->bool`; `P:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[I_THM; FIELD_SUBFIELD_GENERATED] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
      DISCH_TAC] THEN
    SUBGOAL_THEN `~(?s:A->bool. s IN S /\ s SUBSET P)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `P:A->bool`;
                   `ring_mul k b (ring_inv k (b':A))`; `ring_inv k (x:A)`]
      NUMBER_FIELD_VALUATION_MUL) THEN
    MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `P:A->bool`;
                   `b:A`; `ring_inv k (b':A)`]
      NUMBER_FIELD_VALUATION_MUL) THEN
    MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `P:A->bool`; `b':A`]
      NUMBER_FIELD_VALUATION_INV) THEN
    MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `P:A->bool`; `x:A`]
      NUMBER_FIELD_VALUATION_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `e3:A->bool`;
                   `P:A->bool`; `x:A`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e3:A->bool`; `P:A->bool`] o
      check (fun th -> is_forall(concl th) &&
             can (find_term (fun t -> t = `b':A`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e3:A->bool`; `P:A->bool`] o
      check (fun th -> is_forall(concl th) &&
             can (find_term (fun t -> t = `D:(A->bool)frag`))
               (concl th))) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\d:(A->bool)frag. dest_frag d p` o
      check (fun th -> is_eq(concl th) &&
             can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "principal_divisor")) (concl th))) THEN
    REWRITE_TAC[group_div; divisor_group; FREE_ABELIAN_GROUP; DEST_FRAG_ADD;
                DEST_FRAG_NEG; principal_divisor] THEN
    REWRITE_TAC[ASSUME
                `ring_0(ring_of_integers(subfield_generated (k:A ring) e)) =
                        ring_0 k`] THEN
    SUBGOAL_THEN
     `dest_frag(mk_frag
                (\P. if prime_ideal
                 (ring_of_integers(subfield_generated k e)) P /\
                                ~(P = {ring_0 k})
                             then dedekind_valuation
                               (ring_of_integers(subfield_generated k e),
                                                      subfield_generated k e)
                                                        I P x
                             else &0)) p =
      dedekind_valuation (ring_of_integers(subfield_generated k e),
                          subfield_generated k e) I p (x:A)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated k e:A ring`; `x:A`]
        NUMBER_FIELD_VALUATION_FINITE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `FINITE
                    {P:A->bool | ~((\P. if prime_ideal
                                    (ring_of_integers(subfield_generated k e))
                                    P /\
                                ~(P = {ring_0 k})
                             then dedekind_valuation
                               (ring_of_integers(subfield_generated k e),
                                                      subfield_generated k e)
                                                        I P x
                             else &0) P = &0)}`
      (fun th -> REWRITE_TAC[REWRITE_RULE[CONJUNCT2 frag_tybij] th]) THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
                      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && is_var(rhs(concl th)) &&
           fst(dest_var(rhs(concl th))) = "p"
        then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) THEN
      POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        filter (fun th -> (is_eq(concl th) &&
                           type_of(lhs(concl th)) = `:int`) ||
                          (not(is_forall(concl th)) &&
                           not(is_imp(concl th)) &&
                           can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "int_divides"))
                             (concl th)))) THEN
      INTEGER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring) (ring_mul k b (ring_inv k b')) (ring_inv k x) IN e3 /\
    ~(ring_mul (k:A ring) (ring_mul k b (ring_inv k b')) (ring_inv k x) =
      ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(b:A) IN ring_carrier k /\ (b':A) IN ring_carrier k /\
                  (x:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
        (fun th -> concl th = `(e3:A->bool) SUBSET ring_carrier k`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_INV_EQ_0; RING_INV; RING_MUL] THEN
    SUBGOAL_THEN `(e3:A->bool) subring_of k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_INV] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_mul (k:A ring) (ring_mul k b (ring_inv k b'))
                                      (ring_inv k x)`; `p EXP m`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
        (fun th -> concl th = `(e3:A->bool) SUBSET ring_carrier k`)) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[PRIME_IMP_NZ; EXP_EQ_0]];
    DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`p:num`; `m:num`; `k:A ring`; `S:(A->bool)->bool`;
                 `e3:A->bool`;
                 `ring_mul (k:A ring) (ring_mul k b (ring_inv k b'))
                                      (ring_inv k x)`; `g:A`]
    QBAR_KUMMER_ROOT_DIVIDES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `e4:A->bool` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `g:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_pow k (ring_0 k) (p EXP m) =
               ring_mul (k:A ring) (ring_mul k b (ring_inv k b'))
                                   (ring_inv k x)` THEN
  ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ; EXP_EQ_0] THEN ASM_MESON_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_HILBERT_90 = prove
 (`!(k:A ring) (S:(A->bool)->bool) p e c.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e SUBSET (maximal_unramified_outside
               (subfield_generated k {},k) I S) /\
     c IN continuous_crossed_homomorphisms
            (galois_group(subfield_generated k e,subfield_generated k
                          (maximal_unramified_outside
                           (subfield_generated k {},k) I S)) I)
            (krull_topology(subfield_generated k e,subfield_generated k
                            (maximal_unramified_outside
                             (subfield_generated k {},k) I S)) I)
            (kummer_powers
              (unit_group(subfield_generated k
                          (maximal_unramified_outside
                           (subfield_generated k {},k) I S)),
               \n x. group_zpow
                 (unit_group(subfield_generated k
                             (maximal_unramified_outside
                              (subfield_generated k {},k) I S))) x n)
              p)
            (\f x. f x)
     ==> ?b e'. e' IN finite_galois_subfields
                        (subfield_generated k {},k) I /\
                e' SUBSET (maximal_unramified_outside
                           (subfield_generated k {},k) I S) /\ e SUBSET
                  e' /\ b IN e' /\ ~(b = ring_0 k) /\
                !f. f IN group_carrier
                          (galois_group(subfield_generated k e,
                                        subfield_generated k
                                        (maximal_unramified_outside
                                         (subfield_generated k {},k) I S)) I)
                    ==> c f = ring_mul k (f b) (ring_inv k b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[kummer_powers; FST; SND]) THEN
  SUBGOAL_THEN
   `group_image
     (unit_group(subfield_generated (k:A ring)
                 (maximal_unramified_outside
                  (subfield_generated k {},k) I S)),
      unit_group(subfield_generated k
                 (maximal_unramified_outside
                  (subfield_generated k {},k) I S)))
     (\x:A. group_pow (unit_group(subfield_generated k
                       (maximal_unramified_outside
                        (subfield_generated k {},k) I S))) x p)
    subgroup_of unit_group(subfield_generated k
                           (maximal_unramified_outside
                            (subfield_generated k {},k) I S))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
    MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
    REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k {}) SUBSET (e:A->bool) /\
    ring_carrier(subfield_generated k
                 (maximal_unramified_outside (subfield_generated k {},k)
                  I S)) = (maximal_unramified_outside
                           (subfield_generated k {},k) I S) /\
    ring_0(subfield_generated k
           (maximal_unramified_outside (subfield_generated k {},k) I
            S)) = ring_0 k /\
      ring_mul(subfield_generated k
               (maximal_unramified_outside (subfield_generated k {},k) I
                S)) = ring_mul k /\
    field(subfield_generated k
          (maximal_unramified_outside
           (subfield_generated k {},k) I S)) /\
    subfield_generated
      (subfield_generated k
       (maximal_unramified_outside (subfield_generated k {},k) I S)) e =
      subfield_generated k e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      UNDISCH_TAC `(e:A->bool) subfield_of k` THEN
      SIMP_TAC[subfield_of; subring_of];
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated k e,subfield_generated k
                                 (maximal_unramified_outside
                                  (subfield_generated k {},k) I
                                  S)) (I:A->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated (k:A ring)
                    (maximal_unramified_outside
                     (subfield_generated (k:A ring) {},k) I
                     (S:(A->bool)->bool))`; `e:A->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group
    (galois_group(subfield_generated (k:A ring) e,subfield_generated k
                  (maximal_unramified_outside
                   (subfield_generated k {},k) I S)) I)
                      (krull_topology(subfield_generated k e,subfield_generated
                                      k (maximal_unramified_outside
                                         (subfield_generated k {},
                                          k) I S)) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                   `subfield_generated (k:A ring)
                    (maximal_unramified_outside
                     (subfield_generated (k:A ring) {},k) I
                     (S:(A->bool)->bool))`]
      PROFINITE_GALOIS_GROUP) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; profinite_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(A->A)->A) IN continuous_crossed_homomorphisms
      (galois_group(subfield_generated k e,subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
      (krull_topology(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S)) I)
      (unit_group(subfield_generated k
                  (maximal_unramified_outside
                   (subfield_generated k {},k) I S)),\n x. group_zpow
       (unit_group(subfield_generated k
                   (maximal_unramified_outside
                    (subfield_generated k {},k) I S))) x n)
      (\f x. f x)`
  MP_TAC THENL
   [UNDISCH_TAC
     `(c:(A->A)->A) IN continuous_crossed_homomorphisms
        (galois_group(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S)) I)
        (krull_topology(subfield_generated k e,subfield_generated k
                        (maximal_unramified_outside
                         (subfield_generated k {},k) I S)) I)
        (subgroup_generated
         (unit_group(subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k) I S)))
         (group_image
          (unit_group(subfield_generated k
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S)),
           unit_group(subfield_generated k
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S)))
          (\x:A. group_pow (unit_group(subfield_generated k
                            (maximal_unramified_outside
                             (subfield_generated k {},k) I S)))
                 x p)),
         \n x. group_zpow
           (unit_group(subfield_generated k
                       (maximal_unramified_outside
                        (subfield_generated k {},k) I S))) x n)
           (\f x. f x)` THEN
    ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                 `subfield_generated (k:A ring)
                  (maximal_unramified_outside
                   (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))`]
    GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(x:A) IN
               group_carrier(unit_group(subfield_generated k
                                        (maximal_unramified_outside
                                         (subfield_generated k {},k)
                                         I S)))` THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(x:A) IN
                 (maximal_unramified_outside
                  (subfield_generated k {},k) I S)`) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [maximal_unramified_outside] THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e2:A->bool) SUBSET
                (maximal_unramified_outside (subfield_generated k {},k)
                 I S)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`; `e2:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e1:A->bool`; `e2:A->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':A->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `e':A->bool`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e1:A->bool` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `(e2:A->bool) SUBSET e'` THEN
    UNDISCH_TAC `(x:A) IN e2` THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[UNIT_GROUP] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_GALOIS_LEVEL = prove
 (`!(k:A ring) (S:(A->bool)->bool) e e' f x.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e SUBSET (maximal_unramified_outside
               (subfield_generated k {},k) I S) /\
     e' IN finite_galois_subfields(subfield_generated k {},k) I /\
     e' SUBSET (maximal_unramified_outside
                (subfield_generated k {},k) I S) /\
     f IN group_carrier(galois_group(subfield_generated k e,
                          subfield_generated k
                          (maximal_unramified_outside
                           (subfield_generated k {},k) I S)) I) /\
     x IN e'
     ==> f x IN e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated (k:A ring) {})`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `f:A->A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `f:A->A`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "f")) THEN
  SUBGOAL_THEN `(x:A) IN maximal_unramified_outside
                  (subfield_generated k {},k) I S`
  (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR = prove
 (`!(k:A ring) (S:(A->bool)->bool) p e c.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                          s) /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e SUBSET (maximal_unramified_outside
               (subfield_generated k {},k) I S) /\
     c IN continuous_crossed_homomorphisms
            (galois_group(subfield_generated k e,subfield_generated k
                          (maximal_unramified_outside
                           (subfield_generated k {},k) I S)) I)
            (krull_topology(subfield_generated k e,subfield_generated k
                            (maximal_unramified_outside
                             (subfield_generated k {},k) I S)) I)
            (kummer_powers
              (unit_group(subfield_generated k
                          (maximal_unramified_outside
                           (subfield_generated k {},k) I S)),
               \n x. group_zpow
                 (unit_group(subfield_generated k
                             (maximal_unramified_outside
                              (subfield_generated k {},k) I S))) x n)
              p)
            (\f x. f x)
     ==> ?b e' D.
           e' IN finite_galois_subfields
                   (subfield_generated k {},k) I /\
           e' SUBSET (maximal_unramified_outside
                      (subfield_generated k {},k) I S) /\
           e SUBSET e' /\ b IN e' /\ ~(b = ring_0 k) /\
           (!f. f IN group_carrier
                       (galois_group(subfield_generated k e,
                                     subfield_generated k
                                     (maximal_unramified_outside
                                      (subfield_generated k {},k) I S)) I)
                ==> c f = ring_mul k (f b) (ring_inv k b)) /\
           D IN group_carrier
                  (divisor_group(ring_of_integers(subfield_generated k e))) /\
           (!e3 Q3.
              e3 subfield_of k /\ number_field(subfield_generated k e3) /\
              e3 SUBSET (maximal_unramified_outside
                         (subfield_generated k {},k) I S) /\
              e' SUBSET e3 /\
              prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
              ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
              ==> &p divides
                  (dest_frag D
                    {y | y IN ring_carrier
                                (ring_of_integers(subfield_generated k e)) /\
                         y IN Q3} -
                   dedekind_valuation
                     (ring_of_integers(subfield_generated k e3),
                      subfield_generated k e3) I Q3 b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(subfield_generated (k:A ring)
           (maximal_unramified_outside
            (subfield_generated k {},k) I S))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[kummer_powers; FST; SND]) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`; `e:A->bool`;
                 `c:(A->A)->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_HILBERT_90) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[kummer_powers; FST; SND];
    DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `e':A->bool`
      STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
              (galois_group(subfield_generated k e,
                            subfield_generated k
                            (maximal_unramified_outside
                             (subfield_generated (k:A ring) {},k) I
                             (S:(A->bool)->bool))) I)
        ==> ?y. y IN maximal_unramified_outside
                       (subfield_generated k {},k) I S /\
                ~(y = ring_0 k) /\
                ring_mul k (f b) (ring_inv k b) = ring_pow k y p`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> t = `c:(A->A)->A`)) (concl th)
      then MP_TAC(SPEC `f:A->A` th) else NO_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(MP_TAC o SPEC `f:A->A` o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT1 o REWRITE_RULE[continuous_crossed_homomorphisms;
                               crossed_homomorphisms; IN_ELIM_THM] o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "continuous_crossed_homomorphisms")) (concl th)))
    THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_IMAGE;
             ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP] THEN
    REWRITE_TAC[group_image; IN_IMAGE; UNIT_GROUP; IN_ELIM_THM;
                UNIT_GROUP_POW] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
        SIMP_TAC[field_extension];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `maximal_unramified_outside (subfield_generated k {},k) I
          (S:(A->bool)->bool) subfield_of (k:A ring)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                       `k:A ring`; `S:(A->bool)->bool`]
          MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        CONJ_TAC THENL
         [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[];
          ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION]];
        ALL_TAC] THEN
      UNDISCH_TAC `ring_unit (subfield_generated k
         (maximal_unramified_outside (subfield_generated k {},k) I S))
         (y:A)` THEN
      ASM_SIMP_TAC[ring_unit; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   CONJUNCT2 SUBFIELD_GENERATED] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_mul k (y:A) z = ring_1 k` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated k {}) /\
                field_extension(subfield_generated k {},k) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f Q1. f IN group_carrier
                 (galois_group(subfield_generated k e,
                               subfield_generated k
                               (maximal_unramified_outside
                                (subfield_generated (k:A ring) {},k) I
                                (S:(A->bool)->bool))) I) /\
           prime_ideal (ring_of_integers(subfield_generated k e')) Q1 /\
           ~(Q1 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q1)
           ==> &p divides
               dedekind_valuation (ring_of_integers(subfield_generated k e'),
                                   subfield_generated k e') I Q1
                 (ring_mul k (f b) (ring_inv k b))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:A->A`; `Q1:A->bool`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `f:A->A` o check (fun th ->
        is_forall(concl th) && can (find_term is_exists) (concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_pow"))
            (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`; `{y:A}`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_SUBSET) THEN
      ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; EMPTY_SUBSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `ey:A->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(ey:A->bool) SUBSET maximal_unramified_outside
                             (subfield_generated k {},k) I S`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                       `k:A ring`; `S:(A->bool)->bool`; `ey:A->bool`]
          MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e':A->bool`;
                     `ey:A->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e3:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `e3:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_pow k (y:A) p IN e' /\ ~(ring_pow k y p = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rand(concl th) = `ring_pow k (y:A) p`)) THEN
        SUBGOAL_THEN `(f:A->A) b IN e'` ASSUME_TAC THENL
         [MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_GALOIS_LEVEL THEN
          MAP_EVERY EXISTS_TAC
            [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`] THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(f:A->A) b IN ring_carrier k /\ b IN ring_carrier k`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_MUL THEN
          ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; IN_SUBFIELD_INV];
          ALL_TAC] THEN
        ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_INV_EQ_0; RING_INV] THEN
        MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated k e:A ring`;
                       `subfield_generated k (maximal_unramified_outside
                          (subfield_generated k {},k) I
                          (S:(A->bool)->bool)):A ring`]
          GALOIS_GROUP_RING_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
        REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated k e:A ring`;
                       `subfield_generated k (maximal_unramified_outside
                          (subfield_generated k {},k) I
                          (S:(A->bool)->bool)):A ring`]
          GALOIS_GROUP_PERMUTES) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`b:A`; `ring_0(k:A ring)`] o
          MATCH_MP PERMUTES_INJECTIVE) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated k e',
                                      subfield_generated k e3) (I:A->A)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
        MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated k e':A ring`;
                     `subfield_generated k e3:A ring`; `I:A->A`; `Q1:A->bool`]
        NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IMAGE_I] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q3:A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e':A ring`;
                     `subfield_generated k e3:A ring`; `Q1:A->bool`;
                     `Q3:A->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED;
                   IMAGE_I; I_THM] THEN
      STRIP_TAC THEN
    SUBGOAL_THEN `~(?s:A->bool. s IN S /\ s SUBSET Q3)` ASSUME_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `~(?s:A->bool. s IN S /\ s SUBSET Q1)` THEN
        REWRITE_TAC[] THEN EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          aconv (concl th) `{a:A | a IN e' /\ a IN Q3} = Q1`)) THEN
        SUBGOAL_THEN `(s:A->bool) SUBSET ring_carrier(subfield_generated k {})`
        MP_TAC THENL
         [MATCH_MP_TAC SUBSET_TRANS THEN
          EXISTS_TAC `ring_carrier(ring_of_integers(subfield_generated
                                                    (k:A ring) {}))` THEN
          REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
          MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN ASM_SIMP_TAC[];
          ASM SET_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{z | z IN ring_carrier(ring_of_integers(subfield_generated k e')) /\
             (z:A) IN Q3} = Q1`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(Q1:A->bool) SUBSET
          ring_carrier(ring_of_integers(subfield_generated k e'))
          /\ ring_carrier(ring_of_integers(subfield_generated k e')) SUBSET e'`
        MP_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN ASM_REWRITE_TAC[];
            ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]];
          UNDISCH_TAC `{a:A | a IN e' /\ a IN Q3} = Q1` THEN SET_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e':A->bool`;
                     `e3:A->bool`;
                     `Q3:A->bool`; `ring_pow k (y:A) p`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`subfield_generated k e3:A ring`; `Q3:A->bool`; `y:A`;
                     `p:num`] NUMBER_FIELD_VALUATION_POW) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ASM SET_TAC[];
        REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN DISCH_THEN
          SUBST1_TAC] THEN
      REWRITE_TAC[int_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `e':A->bool`;
                 `b:A`; `p:num`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_COBOUNDARY_DIVISOR_DIVIDES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY EXISTS_TAC [`b:A`; `e':A->bool`; lhand(concl(CONJUNCT1 th))] THEN
    STRIP_ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR_CLASS =
  let lemma = prove
   (`!k:A ring fb fb' b b' x.
       field k /\ fb IN ring_carrier k /\ fb' IN ring_carrier k /\
       b IN ring_carrier k /\ b' IN ring_carrier k /\ x IN ring_carrier k /\
       ~(fb = ring_0 k) /\ ~(fb' = ring_0 k) /\ ~(b = ring_0 k) /\
       ~(b' = ring_0 k) /\ ~(x = ring_0 k)
       ==> ring_mul k (ring_mul k fb (ring_inv k b))
                      (ring_inv k (ring_mul k fb' (ring_inv k b'))) =
           ring_mul k (ring_mul k (ring_mul k fb (ring_inv k fb'))
                                  (ring_inv k x))
                      (ring_inv k (ring_mul k (ring_mul k b (ring_inv k b'))
                                              (ring_inv k x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIELD_TAC) in
  prove
   (`!(k:A ring) (S:(A->bool)->bool) p m e c c' b b' e1 e2 D D'.
       prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
       galois_extension(subfield_generated k {},k) I /\
       (!s. s IN S
            ==> prime_ideal (ring_of_integers(subfield_generated k {}))
                            s /\ ~(s = {ring_0 k})) /\
       ideal_generated (ring_of_integers (subfield_generated k {}))
                       {ring_of_num k p} IN S /\
       e subfield_of k /\ number_field(subfield_generated k e) /\
       e SUBSET (maximal_unramified_outside
                 (subfield_generated k {},k) I S) /\
       (e1 IN finite_galois_subfields
               (subfield_generated k {},k) I /\
        e1 SUBSET (maximal_unramified_outside
                   (subfield_generated k {},k) I S) /\
        e SUBSET e1 /\ b IN e1 /\ ~(b = ring_0 k) /\
        (!f. f IN group_carrier(galois_group(subfield_generated k e,
                 subfield_generated k (maximal_unramified_outside
                   (subfield_generated k {},k) I S)) I)
             ==> c f = ring_mul k (f b) (ring_inv k b)) /\
        D IN group_carrier(divisor_group
                             (ring_of_integers(subfield_generated k e))) /\
        (!e3 Q3.
           e3 subfield_of k /\ number_field(subfield_generated k e3) /\
           e3 SUBSET (maximal_unramified_outside
                      (subfield_generated k {},k) I S) /\
           e1 SUBSET e3 /\
           prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
           ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
           ==> &(p EXP m) divides
               (dest_frag D
                 {y | y IN ring_carrier
                             (ring_of_integers(subfield_generated k e)) /\
                      y IN Q3} -
                dedekind_valuation
                  (ring_of_integers(subfield_generated k e3),
                   subfield_generated k e3) I Q3 b))) /\
       (e2 IN finite_galois_subfields
               (subfield_generated k {},k) I /\
        e2 SUBSET (maximal_unramified_outside
                   (subfield_generated k {},k) I S) /\
        e SUBSET e2 /\ b' IN e2 /\ ~(b' = ring_0 k) /\
        (!f. f IN group_carrier(galois_group(subfield_generated k e,
                 subfield_generated k (maximal_unramified_outside
                   (subfield_generated k {},k) I S)) I)
             ==> c' f = ring_mul k (f b') (ring_inv k b')) /\
        D' IN group_carrier(divisor_group
                              (ring_of_integers(subfield_generated k e))) /\
        (!e3 Q3.
           e3 subfield_of k /\ number_field(subfield_generated k e3) /\
           e3 SUBSET (maximal_unramified_outside
                      (subfield_generated k {},k) I S) /\
           e2 SUBSET e3 /\
           prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
           ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
           ==> &(p EXP m) divides
               (dest_frag D'
                 {y | y IN ring_carrier
                             (ring_of_integers(subfield_generated k e)) /\
                      y IN Q3} -
                dedekind_valuation
                  (ring_of_integers(subfield_generated k e3),
                   subfield_generated k e3) I Q3 b'))) /\
       divisor_symbol (ring_of_integers(subfield_generated k e))
         (class_group(ring_of_integers(subfield_generated k e)))
         (ideal_class(ring_of_integers(subfield_generated k e))) D =
       divisor_symbol (ring_of_integers(subfield_generated k e))
         (class_group(ring_of_integers(subfield_generated k e)))
         (ideal_class(ring_of_integers(subfield_generated k e))) D'
       ==> group_div
             (FST(product_module
               (group_carrier(galois_group(subfield_generated k e,
                  subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I))
               (\g. kummer_powers
                      (unit_group(subfield_generated k
                         (maximal_unramified_outside
                           (subfield_generated k {},k) I S)),
                       \n x. group_zpow (unit_group(subfield_generated k
                         (maximal_unramified_outside
                           (subfield_generated k {},k) I S))) x n)
                      (p EXP m))))
             c c' IN
           principal_crossed_homomorphisms
             (galois_group(subfield_generated k e,
                subfield_generated k (maximal_unramified_outside
                  (subfield_generated k {},k) I S)) I)
             (kummer_powers
               (unit_group(subfield_generated k
                  (maximal_unramified_outside
                    (subfield_generated k {},k) I S)),
                \n x. group_zpow (unit_group(subfield_generated k
                  (maximal_unramified_outside
                    (subfield_generated k {},k) I S))) x n)
               (p EXP m))
             (\f x. f x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated k
                   (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) =
      (maximal_unramified_outside (subfield_generated k {},k) I S) /\
      ring_mul(subfield_generated k
               (maximal_unramified_outside (subfield_generated k {},k) I
                S)) = ring_mul k /\
      field(subfield_generated k
            (maximal_unramified_outside (subfield_generated k {},k) I
             S)) /\ ring_carrier(subfield_generated k e) = (e:A->bool) /\
      ring_0(subfield_generated k e) = ring_0 k /\
      ring_0(ring_of_integers(subfield_generated k e)) = ring_0 k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; RING_OF_INTEGERS;
                   CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`; `m:num`;
                   `e:A->bool`;
                   `b:A`; `b':A`; `e1:A->bool`; `e2:A->bool`;
                   `D:(A->bool)frag`; `D':(A->bool)frag`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_DIVISOR_CLASS_KUMMER_ROOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
    EXISTS_TAC `ring_mul k (ring_mul k b (ring_inv k b'))
                (ring_inv k (x:A))` THEN
    MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[kummer_powers; FST] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_IMAGE;
                   ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP] THEN
      REWRITE_TAC[group_image; IN_IMAGE; UNIT_GROUP; IN_ELIM_THM;
                  UNIT_GROUP_POW; RING_POW_SUBFIELD_GENERATED] THEN
      EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[kummer_powers] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; group_div; FST] THEN
    BETA_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; CONJUNCT2 SUBGROUP_GENERATED;
                UNIT_GROUP] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated k
                                    (maximal_unramified_outside
                                     (subfield_generated k {},k) I S),
                                    subfield_generated k
                                    (maximal_unramified_outside
                                     (subfield_generated k {},k) I S))
                  (g:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `(maximal_unramified_outside
                   (subfield_generated k {},k) I S) SUBSET
                  ring_carrier(k:A ring) /\
                  (b:A) IN (maximal_unramified_outside
                            (subfield_generated k {},k) I S) /\
                    (b':A) IN (maximal_unramified_outside
                               (subfield_generated k {},k) I S) /\
                    (x:A) IN (maximal_unramified_outside
                              (subfield_generated k {},k) I S)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET] THEN
      MAP_EVERY UNDISCH_TAC [`(b:A) IN e1`; `(b':A) IN e2`; `(x:A) IN e`;
        `(e1:A->bool) SUBSET
         (maximal_unramified_outside (subfield_generated k {},k) I
          S)`; `(e2:A->bool) SUBSET
         (maximal_unramified_outside (subfield_generated k {},k) I
          S)`; `(e:A->bool) SUBSET
         (maximal_unramified_outside (subfield_generated k {},k) I
          S)`] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y z:A. y IN (maximal_unramified_outside
                     (subfield_generated k {},k) I S) /\ z IN
       (maximal_unramified_outside (subfield_generated k {},k) I S)
              ==> ring_mul k y z IN
                (maximal_unramified_outside
                 (subfield_generated k {},k) I S) /\
                  (g:A->A)(ring_mul k y z) = ring_mul k (g y) (g z)) /\
      (!y z:A. y IN (maximal_unramified_outside
                     (subfield_generated k {},k) I S) /\ z IN
       (maximal_unramified_outside (subfield_generated k {},k) I S) /\
       ~(y = ring_0 k) /\ ~(z = ring_0 k)
               ==> ~(ring_mul k y z = ring_0 k)) /\
      (!y:A. y IN (maximal_unramified_outside
                   (subfield_generated k {},k) I S) /\ ~(y = ring_0 k)
             ==> g y IN (maximal_unramified_outside
                         (subfield_generated k {},k) I S) /\
               ~(g y = ring_0 k) /\ ring_inv k y IN
               (maximal_unramified_outside
                (subfield_generated k {},k) I S) /\
                 ~(ring_inv k y = ring_0 k) /\
                 g(ring_inv k y) = ring_inv k (g y) /\
                 ring_inv (subfield_generated k
                           (maximal_unramified_outside
                            (subfield_generated k {},k) I S)) y =
                   ring_inv k y) /\
      g x = x`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_MUL THEN
          ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
          MP_TAC(ISPECL [`subfield_generated (k:A ring)
                          (maximal_unramified_outside
                           (subfield_generated (k:A ring) {},k) I
                           (S:(A->bool)->bool))`;
                         `subfield_generated (k:A ring)
                          (maximal_unramified_outside
                           (subfield_generated (k:A ring) {},k) I
                           (S:(A->bool)->bool))`; `g:A->A`]
                 RING_HOMOMORPHISM_MUL) THEN
          ASM_SIMP_TAC[]];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `(y:A) IN ring_carrier k /\ z IN ring_carrier k`
          MP_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                                    (fun th -> concl th =
                                     `(maximal_unramified_outside
                                       (subfield_generated k {},k) I
                                       S) SUBSET ring_carrier(k:A ring)`)) THEN
          ASM_SIMP_TAC[]; ASM_SIMP_TAC[FIELD_MUL_EQ_0]];
        GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `ring_unit
                      (subfield_generated k
                       (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) (y:A)`
          ASSUME_TAC THENL
         [ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_unit
                      (subfield_generated k
                       (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) ((g:A->A) y)`
          MP_TAC THENL
         [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
        ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `!w:A. w IN
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S) /\
                      ~(w = ring_0 k)
                           ==> ring_inv (subfield_generated k
                                         (maximal_unramified_outside
                                          (subfield_generated k {},k) I
                                          S)) w = ring_inv k w`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[IN_SUBFIELD_INV] THEN CONJ_TAC THENL
         [SUBGOAL_THEN `(y:A) IN ring_carrier k` MP_TAC THENL
           [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                        (fun th -> concl th =
                         `(maximal_unramified_outside
                           (subfield_generated k {},k) I S) SUBSET
                          ring_carrier(k:A ring)`)) THEN ASM_SIMP_TAC[];
            ASM_SIMP_TAC[FIELD_INV_EQ_0]];
          ASM_SMT_TAC[RING_HOMOMORPHISM_INV]];
        MP_TAC(ISPECL [`I:A->A`; `g:A->A`; `subfield_generated (k:A ring) e`;
                       `subfield_generated (k:A ring)
                        (maximal_unramified_outside
                         (subfield_generated (k:A ring) {},k) I
                         (S:(A->bool)->bool))`; `x:A`] GALOIS_GROUP_FIXES) THEN
        ASM_REWRITE_TAC[I_THM]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_inv (subfield_generated k
                (maximal_unramified_outside (subfield_generated k {},k)
                 I S)) (ring_mul k (ring_mul k b (ring_inv k b'))
                        (ring_inv k x)) =
      ring_inv k (ring_mul k (ring_mul k b (ring_inv k b')) (ring_inv k (x:A)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
                (fun th -> concl th =
                 `(maximal_unramified_outside
                   (subfield_generated k {},k) I S) SUBSET
                  ring_carrier(k:A ring)`)) THEN ASM_SIMP_TAC[]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_POWERS_COHOMOLOGY_1 = prove
 (`!p (k:A ring) S e.
    prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
    galois_extension(subfield_generated k {},k) I /\
    (!s. s IN S
         ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers(subfield_generated k {}))
                    {ring_of_num k p} IN S /\
    e subfield_of k /\ number_field(subfield_generated k e) /\
    e SUBSET (maximal_unramified_outside
              (subfield_generated k {},k) I S)
    ==> FINITE(group_carrier(FST(group_continuous_cohomology
          (galois_group(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
          (krull_topology(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
          (kummer_powers
            (unit_group(subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated k {},k) I S)),
             \n x. group_zpow (unit_group(subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated k {},k) I S))) x n)
            p)
          (\f x. f x) 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN S
        ==> prime_ideal (ring_of_integers(subfield_generated (k:A ring) {})) s`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group
      (galois_group(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      (krull_topology(subfield_generated (k:A ring) e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring
      (galois_group(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      (krull_topology(subfield_generated (k:A ring) e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      (kummer_powers
        (unit_group(subfield_generated k
           (maximal_unramified_outside
             (subfield_generated k {},k) I S)),
         \n x. group_zpow (unit_group(subfield_generated k
           (maximal_unramified_outside
             (subfield_generated k {},k) I S))) x n)
        p)
      (\f x. f x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
                   `galois_group(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool))) I`;
                   `krull_topology(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool))) I`;
                   `(unit_group(subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool))),
                     \n x. group_zpow (unit_group(subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated k {},k) I S))) x n)`;
                   `\f:A->A x:A. f x`; `p:num`]
      KUMMER_DISCRETE_GROUP_MODULE) THEN
    REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[EXP_1]
   (SPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`; `1`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR_CLASS)) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:((A->A)->A)->A` (X_CHOOSE_THEN
    `ef:((A->A)->A)->A->bool` (X_CHOOSE_TAC
    `df:((A->A)->A)->(A->bool)frag`))) THEN
  MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) e):A ring`;
                 `subfield_generated (k:A ring) e:A ring`; `I:A->A`]
    DIVISOR_SYMBOL_IDEAL_CLASS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; group_epimorphism;
               group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:int`,`:A`; `:A`,`:B`; `:A->A`,`:K`;
                          `:(A->bool)->bool`,`:C`]
    FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED_MAP) THEN
  MAP_EVERY EXISTS_TAC
   [`integer_ring`;
    `\c:(A->A)->A.
       divisor_symbol (ring_of_integers(subfield_generated (k:A ring) e))
         (class_group(ring_of_integers(subfield_generated k e)))
         (ideal_class(ring_of_integers(subfield_generated k e)))
         ((df:((A->A)->A)->(A->bool)frag) c)`;
    `group_carrier(class_group(ring_of_integers
                                (subfield_generated (k:A ring) e)))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FINITE_CLASS_GROUP];
    X_GEN_TAC `c:(A->A)->A` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`c:(A->A)->A`; `c':(A->A)->A`] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun t -> t = `df:((A->A)->A)->(A->bool)frag`))
             (concl th)
      then MP_TAC(SPEC `c:(A->A)->A` th) THEN MP_TAC(SPEC `c':(A->A)->A` th)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(bf:((A->A)->A)->A) c`; `(bf:((A->A)->A)->A) c'`;
      `(ef:((A->A)->A)->A->bool) c`; `(ef:((A->A)->A)->A->bool) c'`;
      `(df:((A->A)->A)->(A->bool)frag) c`;
      `(df:((A->A)->A)->(A->bool)frag) c'`] THEN
    ASM_REWRITE_TAC[]]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_2_KERNEL = prove
 (`!p (k:A ring) S e.
    prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
    galois_extension(subfield_generated k {},k) I /\
    (!s. s IN S
         ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers(subfield_generated k {}))
                    {ring_of_num k p} IN S /\
    e subfield_of k /\ number_field(subfield_generated k e) /\
    e SUBSET (maximal_unramified_outside
              (subfield_generated k {},k) I S)
    ==> FINITE
         {x | x IN group_carrier(FST(group_continuous_cohomology
                 (galois_group(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
                 (krull_topology(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
                 (kummer_roots (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n) p)
                 (\f x. f x) 2)) /\
              group_continuous_cohomology_map
                 (galois_group(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
                 (krull_topology(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
                 (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n)
                 (\f x. f x) 2 (\x. x) x =
              group_id(FST(group_continuous_cohomology
                 (galois_group(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
                 (krull_topology(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
                 (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n)
                 (\f x. f x) 2))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
    FINITE_GALOIS_UNRAMIFIED_OUTSIDE_POWERS_COHOMOLOGY_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `profinite_group
      (galois_group(subfield_generated (k:A ring) e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
      (krull_topology(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `(galois_group(subfield_generated (k:A ring) e,
                                subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I (S:(A->bool)->bool))) I)`;
                 `(krull_topology(subfield_generated (k:A ring) e,
                                  subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I (S:(A->bool)->bool))) I)`;
                 `kummer_roots (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                 (S:(A->bool)->bool))),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n) p`;
               `\f:A->A x:A. f x`;
                 `(unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                 (S:(A->bool)->bool))),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n)`;
               `\f:A->A x:A. f x`;
                 `kummer_powers (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                 (S:(A->bool)->bool))),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n) p`;
               `\f:A->A x:A. f x`;
                 `\x:A. x`;
                 `\x:A. group_pow (FST (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                 (S:(A->bool)->bool))),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n)) x p`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`;
                   `(galois_group(subfield_generated (k:A ring) e,
                                  subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I (S:(A->bool)->bool))) I)`;
                   `(krull_topology(subfield_generated (k:A ring) e,
                                    subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I (S:(A->bool)->bool))) I)`;
                   `(unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                 (S:(A->bool)->bool))),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n)`;
               `\f:A->A x:A. f x`; `p:num`]
      KUMMER_DISCRETE_GROUP_MODULE) THEN
    REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`;
                   `(galois_group(subfield_generated (k:A ring) e,
                                  subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I (S:(A->bool)->bool))) I)`;
                   `(unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                 (S:(A->bool)->bool))),
           \n x. group_zpow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n)`;
               `\f:A->A x:A. f x`; `p:num`]
      KUMMER_SHORT_EXACT_SEQUENCE) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                     `subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))`]
                   DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP) THEN
      SIMP_TAC[discrete_group_module];
      REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; ARITH_RULE `SUC 1 = 2`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inflation to G_L in degree 2, injective on the units at intermediate      *)
(* levels, with a finite kernel on mu_p.                                     *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION = prove
 (`!(h:A->B) k l s.
        normal_extension(k,l) h /\
        s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s /\
        normal_extension(k,subfield_generated l s) h
        ==> continuous_map
             (krull_topology(k,l) h,krull_topology(k,subfield_generated l s) h)
             (\f x. if x IN s then f x else x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RESTRICTION) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[krull_topology; CONTINUOUS_MAP_POINTWISE_TOPOLOGY;
              TOPSPACE_POINTWISE_TOPOLOGY] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `z:B`] THEN
  ASM_CASES_TAC `(x:B) IN s` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL
     [`group_carrier(galois_group(k:A ring,l:B ring) h)`;
      `{x:B}`; `\w:B. (z:B)`] OPEN_IN_POINTWISE_TOPOLOGY_AGREE) THEN
    REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2];
    ASM_CASES_TAC `x:B = z` THEN
    ASM_REWRITE_TAC[SET_RULE `{g:B->B | g IN s} = s`; EMPTY_GSPEC;
                    OPEN_IN_EMPTY] THEN
    W(fun (asl,w) -> MP_TAC(ISPEC (rand(rator w)) OPEN_IN_TOPSPACE)) THEN
    REWRITE_TAC[TOPSPACE_POINTWISE_TOPOLOGY]]);;

let GALOIS_GROUP_INTERMEDIATE_INFLATION_2_UNIT_GROUP_INJECTIVE =
  let tGQ = `galois_group(subfield_generated (k:A ring) e,
                          subfield_generated k m) I`
  and tTQ = `krull_topology(subfield_generated (k:A ring) e,
                            subfield_generated k m) I`
  and tGL = `galois_group(subfield_generated (k:A ring) e,k) I`
  and tTL = `krull_topology(subfield_generated (k:A ring) e,k) I`
  and tN = `group_carrier(galois_group(subfield_generated (k:A ring) e1,
                                       subfield_generated k m) I)`
  and tU = `group_carrier(galois_group(subfield_generated (k:A ring) e1,k) I)`
  and tGQN = `quotient_group (galois_group(subfield_generated (k:A ring) e,
                                           subfield_generated k m) I)
                (group_carrier(galois_group(subfield_generated k e1,
                                            subfield_generated k m) I))`
  and tGLU = `quotient_group (galois_group(subfield_generated (k:A ring) e,k) I)
                (group_carrier(galois_group(subfield_generated k e1,k) I))`
  and tUQ = `(unit_group(subfield_generated (k:A ring) m),
              \n x. group_zpow (unit_group(subfield_generated k m)) x n)`
  and tUK = `(unit_group (k:A ring),\n x. group_zpow (unit_group k) x n)`
  and tMN = `(subgroup_generated (unit_group(subfield_generated (k:A ring) m))
                                 (e1 DELETE ring_0 k),
              \n x. group_zpow (unit_group(subfield_generated k m)) x n)`
  and tMU = `(subgroup_generated (unit_group (k:A ring)) (e1 DELETE ring_0 k),
              \n x. group_zpow (unit_group k) x n)`
  and tACT = `\f:A->A x:A. f x`
  and tQACT = `group_quotient_action (\f:A->A x:A. f x)`
  and tRES = `\f:A->A x. if x IN m then f x else x` in
  let has_var s tm = can
    (find_term (fun t -> is_var t && fst(dest_var t) = s)) tm in
  let vGQN = `GQN:((A->A)->bool)group` and vGLU = `GLU:((A->A)->bool)group`
  and vMN = `MN:A group#(int->A->A)` and vMU = `MU:A group#(int->A->A)`
  and vQACT = `qact:((A->A)->bool)->A->A` in
  let p1_inst tm = vsubst
    [tGQN,vGQN; tGLU,vGLU; tMN,vMN; tMU,vMU; tQACT,vQACT] tm in
  let tC1 = p1_inst
    `right_coset (subgroup_generated
                  (FST(group_cochains (GQN:((A->A)->bool)group)
                       (MN:A group#(int->A->A)) 2))
                       (group_cocycles GQN MN (qact:((A->A)->bool)->A->A) 2))
                     (group_coboundaries GQN MN qact 2)
                     (c1:(num->(A->A)->bool)->A)` in
  let tH2Q = p1_inst
    `FST(group_cohomology (GQN:((A->A)->bool)group) (MN:A group#(int->A->A))
         (qact:((A->A)->bool)->A->A) 2)` in
  let tH2U = p1_inst
    `FST(group_cohomology (GLU:((A->A)->bool)group) (MU:A group#(int->A->A))
         (qact:((A->A)->bool)->A->A) 2)` in
  let tIQS = p1_inst
    `group_compatible_cohomology_map (GLU:((A->A)->bool)group)
     (MU:A group#(int->A->A)) (qact:((A->A)->bool)->A->A) 2
                       (iq:((A->A)->bool)->((A->A)->bool)) (\x:A. x)` in
  let is_inv_eq th = let c = concl th in is_eq c &&
    (try fst(dest_const(fst(strip_comb(lhs c)))) = "group_invariants"
     with Failure _ -> false) in
  let is_app s th = is_comb(concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = s with Failure
     _ -> false) in
  let mentions s tm = can
    (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let tgt = mk_eq(tC1, mk_icomb(`group_id:B group->B`, tH2Q)) in
  let zhom = prove
   (`!(M:C group#(int->C->C)) (N:D group#(int->D->D)) f.
        module integer_ring M /\ module integer_ring N /\
        group_homomorphism (FST M,FST N) f
        ==> module_homomorphism integer_ring (M,N) f`,
    (* Library/modules.ml *)
    MATCH_ACCEPT_TAC MODULE_HOMOMORPHISM_INTEGER_RING) in
  prove((
   `!(k:A ring) e m y.
          galois_extension(subfield_generated k e,k) I /\
          e subfield_of k /\ m subfield_of k /\ e SUBSET m /\
          galois_extension(subfield_generated k e,subfield_generated k m) I /\
          y IN group_carrier(FST(group_continuous_cohomology
                 (galois_group(subfield_generated k e,subfield_generated k m) I)
                 (krull_topology(subfield_generated k e,subfield_generated k m)
                                I)
                 (unit_group(subfield_generated k m),
                  \n x. group_zpow (unit_group(subfield_generated k m)) x n)
                 (\f x. f x) 2)) /\
          group_continuous_compatible_cohomology_map
            (galois_group(subfield_generated k e,k) I)
            (krull_topology(subfield_generated k e,k) I)
            (unit_group k,\n x. group_zpow (unit_group k) x n) (\f x. f x) 2
            (\f x. if x IN m then f x else x) (\x. x) y =
          group_id(FST(group_continuous_cohomology
            (galois_group(subfield_generated k e,k) I)
            (krull_topology(subfield_generated k e,k) I)
            (unit_group k,\n x. group_zpow (unit_group k) x n) (\f x. f x) 2))
          ==> y = group_id(FST(group_continuous_cohomology
                 (galois_group(subfield_generated k e,subfield_generated k m) I)
                 (krull_topology(subfield_generated k e,subfield_generated k m)
                                I)
                 (unit_group(subfield_generated k m),
                  \n x. group_zpow (unit_group(subfield_generated k m)) x n)
                 (\f x. f x) 2))`),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring) e) = e /\
                  ring_carrier(subfield_generated k m) = m`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `I:A->A`; `subfield_generated (k:A ring) e`;
                   `subfield_generated (k:A ring) m`;
                   `(unit_group(subfield_generated (k:A ring) m),
                     \n x. group_zpow
                       (unit_group(subfield_generated k m)) x n)`;
                   `\f:A->A x:A. f x`; `2`; `y:((num->A->A)->A)->bool`]
      GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL) THEN
    ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:A->bool`
     (X_CHOOSE_THEN `x1:((num->(A->A)->bool)->A)->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(e1:A->bool) subfield_of k /\ e1 SUBSET m`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`; `m:A->bool`]
        SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->bool) SUBSET e1` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE I (ring_carrier(subfield_generated (k:A ring) e))
                   SUBSET e1` THEN
      ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
    SUBGOAL_THEN `subfield_generated (subfield_generated (k:A ring) m) e1 =
                   subfield_generated k e1` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
       if is_eq(concl th) && is_comb(lhs(concl th)) &&
          rand(lhs(concl th)) = `e1:A->bool`
       then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
       else failwith "not idempot") THEN
    SUBGOAL_THEN `(e1:A->bool) IN finite_galois_subfields
                     (subfield_generated (k:A ring) e,k) I /\
                   e1 IN finite_galois_subfields
                     (subfield_generated (k:A ring) e,subfield_generated k m) I`
     STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`;
                    `e1:A->bool`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                    `subfield_generated (k:A ring) m`;
                    `e1:A->bool`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`;
                    `e1:A->bool`]
                      GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`;
                    `m:A->bool`] GALOIS_GROUP_RESTRICTION) THEN
     ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map(krull_topology(subfield_generated (k:A ring) e,k) I,
                     krull_topology(subfield_generated k e,
                                    subfield_generated k m)
                                   I)
                    (\f x. if x IN m then f x else x)`
     ASSUME_TAC THENL
     [REWRITE_TAC[krull_topology; CONTINUOUS_MAP_POINTWISE_TOPOLOGY;
                  TOPSPACE_POINTWISE_TOPOLOGY] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC
         `group_epimorphism (galois_group(subfield_generated (k:A ring) e,k) I,
            galois_group(subfield_generated k e,subfield_generated k m) I)
            (\f x. if x IN m then f x else x)` THEN
        REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN
      ASM_CASES_TAC `(x:A) IN m` THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(ISPECL
         [`group_carrier(galois_group(subfield_generated (k:A ring) e,k) I)`;
          `{x:A}`; `\w:A. (z:A)`] OPEN_IN_POINTWISE_TOPOLOGY_AGREE) THEN
        REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2];
        ASM_CASES_TAC `x:A = z` THEN
        ASM_REWRITE_TAC[SET_RULE `{g:A->A | g IN s} = s`; EMPTY_GSPEC;
                        OPEN_IN_EMPTY] THEN
        W(fun (asl,w) -> MP_TAC(ISPEC (rand(rator w)) OPEN_IN_TOPSPACE)) THEN
        REWRITE_TAC[TOPSPACE_POINTWISE_TOPOLOGY]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `profinite_group (galois_group(subfield_generated (k:A ring) e,k) I)
                      (krull_topology(subfield_generated k e,k) I) /\
      profinite_group (galois_group(subfield_generated (k:A ring) e,
                                    subfield_generated k m) I)
                      (krull_topology(subfield_generated k e,
                                      subfield_generated k m) I)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism integer_ring
       ((unit_group(subfield_generated (k:A ring) m),
         \n x. group_zpow (unit_group(subfield_generated k m)) x n),
        (unit_group k,\n x. group_zpow (unit_group k) x n)) (\x:A. x)`
     ASSUME_TAC THENL
     [MATCH_MP_TAC zhom THEN
      SIMP_TAC[MODULE_INTEGER_RING_ZPOW; ABELIAN_UNIT_GROUP] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) m`; `k:A ring`; `I:A->A`]
        GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g x. g IN group_carrier(galois_group(subfield_generated
                                            (k:A ring) e,k) I) /\
            x IN group_carrier(unit_group(subfield_generated k m))
            ==> (if x IN m then g x else x) = g x`
     ASSUME_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`;
                    `galois_group(subfield_generated (k:A ring) e,
                                  subfield_generated k m) I`;
                    `krull_topology(subfield_generated (k:A ring) e,
                                    subfield_generated k m) I`;
                    `galois_group(subfield_generated (k:A ring) e,k) I`;
                    `krull_topology(subfield_generated (k:A ring) e,k) I`;
                    `(unit_group(subfield_generated (k:A ring) m),
                      \n x. group_zpow
                        (unit_group(subfield_generated k m)) x n)`;
                    `\f:A->A x:A. f x`;
                    `(unit_group (k:A ring),\n x. group_zpow
                      (unit_group k) x n)`;
                    `\f:A->A x:A. f x`;
                    `\f:A->A x. if x IN m then f x else x`; `\x:A. x`; `2`]
       GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; FST] THEN
      ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[group_epimorphism];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    SUBGOAL_THEN
     `field_extension(subfield_generated (k:A ring) e,k) I /\
      field_extension(subfield_generated (k:A ring) e,subfield_generated k m) I`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) e,k) I`;
      `quotient_group
        (galois_group(subfield_generated (k:A ring) e,subfield_generated k m) I)
        (group_carrier(galois_group(subfield_generated k e1,
                                    subfield_generated k m) I))`;
      `right_coset
        (galois_group(subfield_generated (k:A ring) e,subfield_generated k m) I)
        (group_carrier(galois_group(subfield_generated k e1,
                                    subfield_generated k m) I)) o
       (\f:A->A x. if x IN m then f x else x)`]
     FIRST_GROUP_EPIMORPHISM_THEOREM_EXPLICIT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_EPIMORPHISM_COMPOSE THEN
      EXISTS_TAC `galois_group(subfield_generated (k:A ring) e,
                               subfield_generated k m) I` THEN
      ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_kernel
       (galois_group(subfield_generated (k:A ring) e,k) I,
        quotient_group
         (galois_group(subfield_generated k e,subfield_generated k m) I)
         (group_carrier(galois_group(subfield_generated k e1,
                                     subfield_generated k m) I)))
       (right_coset
         (galois_group(subfield_generated k e,subfield_generated k m) I)
         (group_carrier(galois_group(subfield_generated k e1,
                                     subfield_generated k m) I)) o
        (\f:A->A x. if x IN m then f x else x)) =
      group_carrier(galois_group(subfield_generated k e1,k) I)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[group_kernel; QUOTIENT_GROUP; o_THM] THEN
     GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
     X_GEN_TAC `g:A->A` THEN
     MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`;
                    `e1:A->bool`; `g:A->A`]
       IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
     ASM_REWRITE_TAC[IMAGE_I] THEN
     ANTS_TAC THENL [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; DISCH_THEN
                     SUBST1_TAC] THEN
     ASM_CASES_TAC
      `(g:A->A) IN group_carrier(galois_group(subfield_generated (k:A ring)
                                              e,k) I)` THEN
     ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(\x. if x IN m then (g:A->A) x else x) IN
        group_carrier(galois_group(subfield_generated (k:A ring) e,
                                   subfield_generated k m) I)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `group_epimorphism (galois_group(subfield_generated (k:A ring) e,k) I,
            galois_group(subfield_generated k e,subfield_generated k m) I)
            (\f x. if x IN m then f x else x)` THEN
        REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) m`;
                     `e1:A->bool`; `\x. if x IN m then (g:A->A) x else x`]
        IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN
      DISCH_THEN SUBST1_TAC THEN
     UNDISCH_TAC `(e1:A->bool) SUBSET m` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `iq:((A->A)->bool)->((A->A)->bool)`
       STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(X_CHOOSE_TAC `jq:((A->A)->bool)->((A->A)->bool)` o
       GEN_REWRITE_RULE I [group_isomorphism] o
       check (fun th -> is_comb(concl th) &&
                        fst(dest_const(fst(strip_comb(concl th)))) =
                        "group_isomorphism")) THEN
    SUBGOAL_THEN
     `galois_extension(subfield_generated (k:A ring) e1,k) I /\
      galois_extension(subfield_generated (k:A ring) e1,
                       subfield_generated k m) I`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
        MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) e`] THEN
        ASM_REWRITE_TAC[IMAGE_I];
        MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                       `subfield_generated (k:A ring) m`; `e1:A->bool`]
          GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_REWRITE_TAC[IMAGE_I]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_invariants
        (subgroup_generated (galois_group(subfield_generated (k:A ring) e,k) I)
          (group_carrier(galois_group(subfield_generated k e1,k) I)))
        (unit_group k,\n x. group_zpow (unit_group k) x n) (\f x. f x) =
      e1 DELETE ring_0 k /\
      group_invariants
        (subgroup_generated
          (galois_group(subfield_generated (k:A ring) e,
                        subfield_generated k m) I)
          (group_carrier(galois_group(subfield_generated k e1,
                                      subfield_generated k m) I)))
        (unit_group(subfield_generated k m),
         \n x. group_zpow (unit_group(subfield_generated k m)) x n)
        (\f x. f x) =
      e1 DELETE ring_0 k`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`;
                     `e1:A->bool`] KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) m`;
                     `e1:A->bool`] KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o CONJUNCT1)) THEN
      ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP; IMAGE_I;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      REWRITE_TAC[SUBFIELD_GENERATED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th1 -> if is_inv_eq th1 then
       FIRST_X_ASSUM(fun th2 -> if is_inv_eq th2 then
         RULE_ASSUM_TAC(REWRITE_RULE[th1; th2]) THEN
         ASSUME_TAC th1 THEN ASSUME_TAC th2
       else failwith "inv2")
     else failwith "inv1") THEN
    SUBGOAL_THEN
     `group_module integer_ring
       (quotient_group (galois_group(subfield_generated (k:A ring) e,
                                     subfield_generated k m) I)
         (group_carrier(galois_group(subfield_generated k e1,
                                     subfield_generated k m) I)))
       (subgroup_generated (unit_group(subfield_generated k m))
                           (e1 DELETE ring_0 k),
        \n x. group_zpow (unit_group(subfield_generated k m)) x n)
       (group_quotient_action (\f x. f x)) /\
      group_module integer_ring
       (quotient_group (galois_group(subfield_generated (k:A ring) e,k) I)
         (group_carrier(galois_group(subfield_generated k e1,k) I)))
       (subgroup_generated (unit_group k) (e1 DELETE ring_0 k),
        \n x. group_zpow (unit_group k) x n)
       (group_quotient_action (\f x. f x))`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`integer_ring`;
                       `galois_group(subfield_generated (k:A ring) e,
                                     subfield_generated k m) I`;
                       `(unit_group(subfield_generated (k:A ring) m),
                         \n x. group_zpow (unit_group(subfield_generated k m))
                                          x n)`;
                       `\f:A->A x:A. f x`;
                       `group_carrier(galois_group(subfield_generated
                                                   (k:A ring) e1,
                                                   subfield_generated k m) I)`]
          GROUP_MODULE_QUOTIENT_GROUP);
        MP_TAC(ISPECL [`integer_ring`;
                       `galois_group(subfield_generated (k:A ring) e,k) I`;
                       `(unit_group (k:A ring),
                         \n x. group_zpow (unit_group k) x n)`;
                       `\f:A->A x:A. f x`;
                       `group_carrier(galois_group(subfield_generated
                                                   (k:A ring) e1,
                                                   k) I)`]
          GROUP_MODULE_QUOTIENT_GROUP)] THEN
      ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated
                    (unit_group(subfield_generated (k:A ring) m))
                                       (e1 DELETE ring_0 k)) = e1
                                         DELETE ring_0 k /\
      group_carrier(subgroup_generated (unit_group (k:A ring))
                                       (e1 DELETE ring_0 k)) = e1
                                         DELETE ring_0 k`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`integer_ring`;
                       `galois_group(subfield_generated (k:A ring) e,
                                     subfield_generated k m) I`;
                       `(unit_group(subfield_generated (k:A ring) m),
                         \n x. group_zpow (unit_group(subfield_generated k m))
                                          x n)`;
                       `\f:A->A x:A. f x`;
                       `group_carrier(galois_group(subfield_generated
                                                   (k:A ring) e1,
                                                   subfield_generated k m) I)`]
          GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER);
        MP_TAC(ISPECL [`integer_ring`;
                       `galois_group(subfield_generated (k:A ring) e,k) I`;
                       `(unit_group (k:A ring),
                         \n x. group_zpow (unit_group k) x n)`;
                       `\f:A->A x:A. f x`;
                       `group_carrier(galois_group(subfield_generated
                                                   (k:A ring) e1,
                                                   k) I)`]
          GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER)] THEN
      ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; NORMAL_SUBGROUP_IMP_SUBGROUP;
                   FST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism integer_ring
       ((subgroup_generated (unit_group(subfield_generated (k:A ring) m))
                            (e1 DELETE ring_0 k),
         \n x. group_zpow (unit_group(subfield_generated k m)) x n),
        (subgroup_generated (unit_group k) (e1 DELETE ring_0 k),
         \n x. group_zpow (unit_group k) x n)) (\x:A. x) /\
      module_homomorphism integer_ring
       ((subgroup_generated (unit_group k) (e1 DELETE ring_0 k),
         \n x. group_zpow (unit_group k) x n),
        (subgroup_generated (unit_group(subfield_generated (k:A ring) m))
                            (e1 DELETE ring_0 k),
         \n x. group_zpow (unit_group(subfield_generated k m)) x n)) (\x:A. x)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC zhom THEN
      (CONJ_TAC THENL [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
       CONJ_TAC THENL [ASM_MESON_TAC[group_module]; ALL_TAC]) THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; FST; IMAGE_ID; SUBSET_REFL] THEN
      REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP; SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier(galois_group(subfield_generated (k:A ring) e,k) I)
          ==> (\x. if x IN m then g x else x) IN
              group_carrier(galois_group(subfield_generated k e,
                                         subfield_generated k m) I)`
     ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_epimorphism (galois_group(subfield_generated (k:A ring) e,k) I,
          galois_group(subfield_generated k e,subfield_generated k m) I)
          (\f x. if x IN m then f x else x)` THEN
      REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g x. g IN group_carrier
                 (quotient_group (galois_group(subfield_generated
                                               (k:A ring) e,k) I)
                   (group_carrier(galois_group(subfield_generated k
                                               e1,k) I))) /\
            x IN group_carrier(FST
                 (subgroup_generated (unit_group(subfield_generated k m))
                                     (e1 DELETE ring_0 k),
                  \n x. group_zpow (unit_group(subfield_generated k m)) x n))
            ==> (\x:A. x) (group_quotient_action (\f x. f x) (iq g) x) =
                group_quotient_action (\f x. f x) g ((\x:A. x) x)`
     ASSUME_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      ASM_SIMP_TAC[FST; QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[o_THM] THEN
      MP_TAC(ISPECL [`integer_ring`;
                     `galois_group(subfield_generated (k:A ring) e,
                                   subfield_generated k m) I`;
                     `(unit_group(subfield_generated (k:A ring) m),
                       \n x. group_zpow
                         (unit_group(subfield_generated k m)) x n)`;
                     `\f:A->A x:A. f x`;
                     `group_carrier(galois_group(subfield_generated
                                                 (k:A ring) e1,
                                                 subfield_generated k m) I)`;
                     `\x. if x IN m then (g:A->A) x else x`; `x:A`]
        GROUP_QUOTIENT_ACTION) THEN
      MP_TAC(ISPECL [`integer_ring`;
                     `galois_group(subfield_generated (k:A ring) e,k) I`;
                     `(unit_group (k:A ring),\n x. group_zpow
                       (unit_group k) x n)`;
                     `\f:A->A x:A. f x`;
                     `group_carrier(galois_group(subfield_generated
                                                 (k:A ring) e1,
                                                 k) I)`;
                     `g:A->A`; `x:A`]
        GROUP_QUOTIENT_ACTION) THEN
      ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN
      SUBGOAL_THEN `(x:A) IN m` (fun th -> REWRITE_TAC[th]) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`integer_ring`;
      `quotient_group (galois_group(subfield_generated (k:A ring) e,
                                    subfield_generated k m) I)
         (group_carrier(galois_group(subfield_generated k e1,
                                     subfield_generated k m) I))`;
      `quotient_group (galois_group(subfield_generated (k:A ring) e,k) I)
         (group_carrier(galois_group(subfield_generated k e1,k) I))`;
      `(subgroup_generated (unit_group(subfield_generated (k:A ring) m))
                           (e1 DELETE ring_0 k),
        \n x. group_zpow (unit_group(subfield_generated k m)) x n)`;
      `group_quotient_action (\f:A->A x:A. f x)`;
      `(subgroup_generated (unit_group (k:A ring)) (e1 DELETE ring_0 k),
        \n x. group_zpow (unit_group k) x n)`;
      `group_quotient_action (\f:A->A x:A. f x)`;
      `iq:((A->A)->bool)->((A->A)->bool)`;
      `jq:((A->A)->bool)->((A->A)->bool)`; `\x:A. x`; `\x:A. x`; `2`]
     GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_isomorphisms] o
        check (fun th -> is_comb(concl th) &&
                 fst(dest_const(fst(strip_comb(concl th)))) =
                 "group_isomorphisms")) THEN
      SIMP_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`integer_ring`; tGQN; tMN; tQACT; `2`]
       CARRIER_GROUP_COHOMOLOGY) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
     FIRST_X_ASSUM(X_CHOOSE_THEN `c1:(num->(A->A)->bool)->A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o
       REWRITE_RULE[IN_ELIM_THM] o
       check (fun th -> is_comb(concl th) && has_var "x1" (concl th) &&
                        fst(dest_const(fst(strip_comb(concl th)))) = "IN")) THEN
    MP_TAC(ISPECL [`integer_ring`; tGQ; tTQ; tUQ; tACT; tN; `2`]
       GROUP_CONTINUOUS_INFLATION) THEN
     ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
     DISCH_THEN(MP_TAC o SPEC `c1:(num->(A->A)->bool)->A` o CONJUNCT2) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; tGQ; tTQ; tUQ; tACT; tN; `2`;
                    `c1:(num->(A->A)->bool)->A`]
       GROUP_CONTINUOUS_INFLATION_COCYCLES) THEN
     ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
     DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC
       `RESTRICTION (group_tuples (galois_group(subfield_generated (k:A ring) e,
                                               subfield_generated k m) I) 2)
          (\t. (c1:(num->(A->A)->bool)->A)
                 (right_coset (galois_group(subfield_generated k e,
                                            subfield_generated k m) I)
                   (group_carrier(galois_group(subfield_generated k e1,
                                               subfield_generated k m)
                                                 I)) o t))` o
       check (fun th -> is_forall(concl th) &&
         can (find_term (fun t -> is_const t && fst(dest_const t) =
                "group_continuous_compatible_cohomology_map")) (concl th))) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms] o
       check (is_app "group_isomorphisms")) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
       has_var "iq" (concl th) &&
       can (find_term ((=) `group_quotient_action (\f:A->A x:A. f x)`))
           (concl th))) THEN
     ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; tGLU; tGQN; tMN; tQACT; tMU; tQACT;
                    `iq:((A->A)->bool)->((A->A)->bool)`; `\x:A. x`; `2`]
       GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPEC `c1:(num->(A->A)->bool)->A` o CONJUNCT2) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; tGLU; tGQN; tMN; tQACT; tMU; tQACT;
                    `iq:((A->A)->bool)->((A->A)->bool)`; `\x:A. x`; `2`;
                    `c1:(num->(A->A)->bool)->A`]
       GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; tGL; tTL; tUK; tACT; tU; `2`]
       GROUP_CONTINUOUS_INFLATION) THEN
     ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
     DISCH_THEN(MP_TAC o SPEC
       `group_compatible_cochain_map
          (quotient_group (galois_group(subfield_generated (k:A ring) e,k) I)
            (group_carrier(galois_group(subfield_generated k e1,k) I))) 2
          (iq:((A->A)->bool)->((A->A)->bool)) (\x:A. x)
          (c1:(num->(A->A)->bool)->A)` o CONJUNCT2) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!s t. (!i. i < 2 ==> s i = t i)
            ==> (c1:(num->(A->A)->bool)->A) s = c1 t`
     ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_app "IN" th &&
        has_var "c1" (concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                                 "group_cocycles")) (concl th) &&
        not(can (find_term (fun t -> is_const t && fst(dest_const t) =
                                 "group_compatible_cochain_map"))
                                   (concl th)))) THEN
      REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`integer_ring`; tGQN; tMN; `2`;
                     `c1:(num->(A->A)->bool)->A`] IN_GROUP_COCHAINS) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION (group_tuples
                   (galois_group(subfield_generated (k:A ring) e,k) I) 2)
        (\t. group_compatible_cochain_map
               (quotient_group (galois_group(subfield_generated k e,k) I)
                 (group_carrier(galois_group(subfield_generated k e1,k) I))) 2
               (iq:((A->A)->bool)->((A->A)->bool)) (\x:A. x)
               (c1:(num->(A->A)->bool)->A)
               (right_coset (galois_group(subfield_generated k e,k) I)
                 (group_carrier(galois_group(subfield_generated k e1,
                                             k) I)) o t)) =
      group_compatible_cochain_map (galois_group(subfield_generated k e,k) I) 2
        (\f x. if x IN m then f x else x) (\x:A. x)
        (RESTRICTION (group_tuples (galois_group(subfield_generated k e,
                                                 subfield_generated k m) I) 2)
           (\t. c1 (right_coset (galois_group(subfield_generated k e,
                                              subfield_generated k m) I)
                     (group_carrier(galois_group(subfield_generated k e1,
                                                 subfield_generated k
                                                   m) I)) o t)))`
     ASSUME_TAC THENL
     [REWRITE_TAC[group_compatible_cochain_map; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `t:num->A->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `right_coset (galois_group(subfield_generated (k:A ring) e,k) I)
          (group_carrier(galois_group(subfield_generated k e1,k) I)) o t IN
        group_tuples (quotient_group (galois_group(subfield_generated k e,k) I)
          (group_carrier(galois_group(subfield_generated k e1,k) I))) 2 /\
        (\f x. if x IN m then f x else x) o t IN
        group_tuples (galois_group(subfield_generated k e,
                                   subfield_generated k m) I) 2`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC GROUP_TUPLES_COMPOSE THENL
         [EXISTS_TAC `galois_group(subfield_generated (k:A ring) e,k) I` THEN
          ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET;
                       GROUP_EPIMORPHISM_IMP_HOMOMORPHISM];
          EXISTS_TAC `galois_group(subfield_generated (k:A ring) e,k) I` THEN
          ASM_MESON_TAC[group_epimorphism]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[IN_GROUP_TUPLES] o
        check (fun th -> is_app "IN" th && lhand(concl th) =
               `t:num->A->A`)) THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                  [MODULE_MONOMORPHISM_GEN] o
       check (is_app "module_monomorphism")) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                  [MODULE_ISOMORPHISM_GEN] o
       check (is_app "module_isomorphism")) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
       check (fun th -> is_app "group_isomorphism" th &&
         can (find_term (fun t -> is_const t && fst(dest_const t) =
                                  "group_cohomology")) (concl th))) THEN
    SUBGOAL_THEN (mk_icomb(mk_icomb(`(IN):B->(B->bool)->bool`, tC1),
                    mk_icomb(`group_carrier:B group->B->bool`, tH2Q)))
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; tGQN; tMN; tQACT; `2`]
        CARRIER_GROUP_COHOMOLOGY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `c1:(num->(A->A)->bool)->A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
      (mk_eq(mk_comb(tIQS, tC1), mk_icomb(`group_id:B group->B`, tH2U)))
     ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        mentions "group_continuous_inflation" (concl th) &&
        not(mentions "group_tuples" (concl th)))) THEN
      REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o
                    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
          check (fun th -> is_app "module_homomorphism" th &&
            mentions "group_compatible_cohomology_map" (concl th))) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> is_app "module_homomorphism" th &&
          mentions "group_continuous_inflation" (concl th))) THEN
      REWRITE_TAC[group_homomorphism] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(tC1, mk_icomb(`group_id:B group->B`, tH2Q)))
     ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        mentions "group_compatible_cohomology_map" (concl th) &&
        not(mentions "group_tuples" (concl th)))) THEN
      REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
      [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBST1_TAC(ASSUME(mk_eq(mk_comb(tIQS, tC1),
                              mk_icomb(`group_id:B group->B`, tH2U)))) THEN
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> is_app "module_homomorphism" th &&
          mentions "group_compatible_cohomology_map" (concl th))) THEN
      SIMP_TAC[group_homomorphism];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
       mentions "group_continuous_inflation" (lhs(concl th)) &&
       mentions "krull_topology" (lhs(concl th)) &&
       has_var "c1" (lhs(concl th)) && not(has_var "iq" (concl th)))) THEN
     SUBST1_TAC(ASSUME tgt) THEN
     MP_TAC(ISPECL [`integer_ring`; tGQ; tTQ; tUQ; tACT; tN; `2`]
       GROUP_CONTINUOUS_INFLATION) THEN
     ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
     DISCH_THEN(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
       CONJUNCT1) THEN
     SIMP_TAC[group_homomorphism]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_INFLATION_2_KERNEL =
  let zhom = prove
   (`!(M:C group#(int->C->C)) (N:D group#(int->D->D)) f.
        module integer_ring M /\ module integer_ring N /\
        group_homomorphism (FST M,FST N) f
        ==> module_homomorphism integer_ring (M,N) f`,
    (* Library/modules.ml *)
    MATCH_ACCEPT_TAC MODULE_HOMOMORPHISM_INTEGER_RING) in
  let fQS = `maximal_unramified_outside
             (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool)` in
  let fQ = mk_icomb(`subfield_generated (k:A ring)`, fQS) in
  let fL = `subfield_generated (k:A ring) e` in
  let fGSL =
    mk_icomb(mk_icomb(`galois_group:A ring#A ring->(A->A)->(A->A)group`,
                      mk_pair(fL,fQ)), `I:A->A`) in
  let fTSL =
    mk_icomb(mk_icomb(`krull_topology:A ring#A ring->(A->A)->(A->A)topology`,
                      mk_pair(fL,fQ)), `I:A->A`) in
  let fGL = `galois_group(subfield_generated (k:A ring) e,k) I` in
  let fTL = `krull_topology(subfield_generated (k:A ring) e,k) I` in
  let fUQ = mk_pair(mk_icomb(`unit_group:A ring->A group`, fQ),
                    vsubst [fQ, `Q:A ring`]
                      `\n x. group_zpow (unit_group (Q:A ring)) x n`) in
  let fUK = `(unit_group (k:A ring),\n x. group_zpow (unit_group k) x n)` in
  let fMUQ = list_mk_icomb "kummer_roots" [fUQ; `p:num`] in
  let fMUK = list_mk_icomb "kummer_roots" [fUK; `p:num`] in
  let fACT = `\f:A->A x:A. f x` in
  let fRES = vsubst [fQS, `qs:A->bool`]
    `\f:A->A x. if x IN (qs:A->bool) then f x else x` in
  let has_var s tm = can
    (find_term (fun t -> is_var t && fst(dest_var t) = s)) tm in
  let mentions s tm = can
    (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let is_app s th = is_comb(concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = s with Failure
     _ -> false) in
  let as_compatible = prove
   (`!(G:K group) (top:K topology) (N:C group#(A->C->C)) (act':K->C->C) n
      (f:B->C).
          group_continuous_cohomology_map G top N act' n f =
          group_continuous_compatible_cohomology_map G top N act' n (\x. x) f`,
    REWRITE_TAC[FUN_EQ_THM; group_continuous_compatible_cohomology_map;
                group_continuous_cohomology_map;
                GSYM GROUP_COCHAIN_MAP_AS_COMPATIBLE]) in
  prove
   (`!p (k:A ring) S e.
      prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
      galois_extension(subfield_generated k {},k) I /\
      (!s. s IN S
           ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
               ~(s = {ring_0 k})) /\
      ideal_generated (ring_of_integers(subfield_generated k {}))
                      {ring_of_num k p} IN S /\
      e subfield_of k /\ number_field(subfield_generated k e) /\
      e SUBSET (maximal_unramified_outside
                (subfield_generated k {},k) I S)
      ==> FINITE
           {x | x IN group_carrier(FST(group_continuous_cohomology
                   (galois_group(subfield_generated k e,subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I)
                   (krull_topology(subfield_generated k e,subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I)
                   (kummer_roots (unit_group(subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated k {},k) I S)),
             \n x. group_zpow (unit_group(subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated k {},k) I S))) x n) p)
                   (\f x. f x) 2)) /\
                group_continuous_compatible_cohomology_map
                   (galois_group(subfield_generated k e,k) I)
                   (krull_topology(subfield_generated k e,k) I)
                   (kummer_roots (unit_group k,\n x. group_zpow
                                  (unit_group k) x n) p)
                   (\f x. f x) 2
                   (\f x. if x IN maximal_unramified_outside
                                    (subfield_generated k {},k) I S
                          then f x else x) (\x. x) x =
                group_id(FST(group_continuous_cohomology
                   (galois_group(subfield_generated k e,k) I)
                   (krull_topology(subfield_generated k e,k) I)
                   (kummer_roots (unit_group k,\n x. group_zpow
                                  (unit_group k) x n) p)
                   (\f x. f x) 2))}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `number_field(subfield_generated (k:A ring) {})`
     ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `subfield_generated (k:A ring) {}`; `k:A ring`;
                    `S:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
     MP_TAC(ISPECL [`I:A->A`;
                    `subfield_generated (k:A ring) {}`; `k:A ring`;
                    `S:(A->bool)->bool`] GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
     ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE I
                  (ring_carrier(subfield_generated (k:A ring) {}))
                   SUBSET e` ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_conj(`galois_extension(subfield_generated (k:A ring) e,k) I`,
              mk_icomb(`galois_extension:A ring#A ring->(A->A)->bool`,
                       mk_pair(fL,fQ)) |> fun t -> mk_comb(t, `I:A->A`)))
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
        MAP_EVERY EXISTS_TAC
          [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; fQ;
                       `e:A->bool`] GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN;
                     CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_conj
      [mk_icomb(mk_icomb(`profinite_group:(A->A)group->(A->A)topology->bool`,
                         fGSL), fTSL);
       mk_icomb(mk_icomb(`profinite_group:(A->A)group->(A->A)topology->bool`,
                         fGL), fTL)])
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fUQ; fACT; `p:num`]
       KUMMER_DISCRETE_GROUP_MODULE) THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fTL; fUK; fACT; `p:num`]
       KUMMER_DISCRETE_GROUP_MODULE) THEN
     REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fUQ; fACT; `p:num`]
       KUMMER_SHORT_EXACT_SEQUENCE) THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fUK; fACT; `p:num`]
       KUMMER_SHORT_EXACT_SEQUENCE) THEN
     REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`; fQS]
       GALOIS_GROUP_RESTRICTION) THEN
     MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                    `k:A ring`; fQS]
       CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION) THEN
     ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I;
                  CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
     REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (list_mk_icomb "module_homomorphism"
                  [`integer_ring`; mk_pair(fUQ,fUK); `\x:A. x`])
     ASSUME_TAC THENL
     [MATCH_MP_TAC zhom THEN
      SIMP_TAC[MODULE_INTEGER_RING_ZPOW; ABELIAN_UNIT_GROUP] THEN
      MP_TAC(ISPECL [fQ; `k:A ring`; `I:A->A`]
             GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_icomb "module_homomorphism"
                  [`integer_ring`; mk_pair(fMUQ,fMUK); `\x:A. x`])
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [fQ; `k:A ring`; `I:A->A`; `p:num`]
             MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fQS, `qs:A->bool`; fQ, `Q:A ring`]
       `!g x. g IN group_carrier(galois_group(subfield_generated
                                              (k:A ring) e,k) I) /\
              x IN group_carrier(unit_group (Q:A ring))
              ==> (if x IN (qs:A->bool) then g x else x) = g x`)
     ASSUME_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fQS, `qs:A->bool`; fMUQ, `MU:A group#(int->A->A)`]
       `!g x. g IN group_carrier(galois_group(subfield_generated
                                              (k:A ring) e,k) I) /\
              x IN group_carrier(FST(MU:A group#(int->A->A)))
              ==> (if x IN (qs:A->bool) then g x else x) = g x`)
     ASSUME_TAC THENL
     [REWRITE_TAC[kummer_roots; FST] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(fun th -> if is_app "group_module_homomorphism" th
       then REWRITE_RULE[group_module_homomorphism] th else th) THEN
     RULE_ASSUM_TAC(fun th -> if is_app "group_epimorphism" th
       then REWRITE_RULE[group_epimorphism] th else th) THEN
     REPEAT(FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
       (mentions "group_homomorphism" (concl th) ||
        mentions "module_homomorphism" (concl th))
       then STRIP_ASSUME_TAC th else failwith "")) THEN
    MP_TAC(SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
       FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_2_KERNEL) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(fun th -> MATCH_MP_TAC FINITE_SUBSET THEN
       EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
     X_GEN_TAC `x:((num->A->A)->A)->bool` THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_INFLATION_2_UNIT_GROUP_INJECTIVE THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fMUQ; fACT; fUQ; fACT;
                     `\x:A. x`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
      ASM_REWRITE_TAC[group_module_homomorphism;
                      DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
      DISCH_THEN(MP_TAC o
                 MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
                 CONJUNCT1) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[as_compatible] THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fMUQ; fACT; fGSL;
                   fTSL; fUQ; fACT;
                    fGL; fTL; fUK; fACT;
                    `\x:A->A. x`; `\x:A. x`; fRES; `\x:A. x`; `2`;
                    `x:((num->A->A)->A)->bool`]
       GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                      DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fMUQ; fACT; fGL; fTL; fMUK; fACT;
                    fGL; fTL; fUK; fACT;
                    fRES; `\x:A. x`; `\x:A->A. x`; `\x:A. x`; `2`;
                    `x:((num->A->A)->A)->bool`]
       GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                      DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN (vsubst [fRES,`res:(A->A)->(A->A)`]
      `(\x:A->A. x) o (res:(A->A)->(A->A)) = res /\
       res o (\x:A->A. x) = res /\ (\x:A. x) o (\x:A. x) = (\x:A. x)`)
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM as_compatible] THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fTL; fMUK; fACT; fUK; fACT;
                    `\x:A. x`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
     ASM_REWRITE_TAC[group_module_homomorphism;
                     DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     DISCH_THEN(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
                CONJUNCT1) THEN
     SIMP_TAC[group_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* Local vanishing at the primes outside S and the finite image of           *)
(* inflation (H^2(G_S(L),mu_p) is finite: FLT/gseuler.ml).                   *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA_FINITE = prove
 (`!p (k:B ring) (c:C ring) h j g oe f y.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraically_closed_field c /\ algebraic_extension(k,c) j /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   ((j o h) o padic_integer_inclusion p) x)) /\
        (!e. oe e = subring_generated (subfield_generated c e)
                     {x | integral_element
                           (padic_integer_ring p,subfield_generated c e)
                           ((j o h) o padic_integer_inclusion p) x}) /\
        (!e Q. e IN finite_galois_subfields(k,c) j /\
               maximal_ideal (oe e) Q
               ==> (\x. if x IN e then f x else x) IN
                   group_carrier
                    (inertia_group(k,subfield_generated c e) j (oe e) Q)) /\
        y IN ring_carrier c /\ g y <= &1
        ==> g(ring_sub c (f y) y) < &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "oed" o check (fun th ->
    is_forall(concl th) && is_eq(snd(dest_forall(concl th))))) THEN
  SUBGOAL_THEN `field(c:C ring) /\ field(k:B ring)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
      MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o
      MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,c) (j:B->C) /\ galois_extension(k,c) j`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `y:C`]
    FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (c:C ring) e) = e`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:C->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  (* the level integers *)
  SUBGOAL_THEN
   `subring_generated (subfield_generated c e)
      (ring_carrier((oe:(C->bool)->C ring) e)) = oe e`
  ASSUME_TAC THENL
   [USE_THEN "oed" (fun th ->
      REWRITE_TAC[th; SUBRING_GENERATED_BY_SUBRING_GENERATED]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier((oe:(C->bool)->C ring) e) =
    {x | x IN e /\ (g:C->real) x <= &1}`
  ASSUME_TAC THENL
   [USE_THEN "oed" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`p:num`; `k:B ring`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->B`;
      `j:B->C`; `e:C->bool`]
     PADIC_LEVEL_INTEGERS_CARRIER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; I_O_ID] THEN
    X_GEN_TAC `x:C` THEN ASM_CASES_TAC `(x:C) IN e` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `k:B ring`; `subfield_generated (c:C ring) e`;
    `h:((num->int->bool)#(num->int->bool)->bool)->B`;
    `j:B->C`;
    `(oe:(C->bool)->C ring) e`] PADIC_FINITE_GALOIS_INTEGERS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "oed" (fun th -> REWRITE_TAC[th]);
    STRIP_TAC] THEN
  REMOVE_THEN "oed" (K ALL_TAC) THEN
  (* the ball is a maximal ideal of the level integers *)
  SUBGOAL_THEN
   `maximal_ideal ((oe:(C->bool)->C ring) e)
      {x | x IN e /\ (g:C->real) x < &1}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (c:C ring) e`; `g:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL [`subfield_generated (c:C ring) e`; `c:C ring`;
                     `\x:C. x`; `g:C->real`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`c:C ring`; `ring_carrier(subfield_generated
                         (c:C ring) e)`] RING_MONOMORPHISM_INCLUSION) THEN
        REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
        REWRITE_TAC[o_DEF; ETA_AX]];
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `ring_carrier(subfield_generated (c:C ring) e) = e`] THEN
    REWRITE_TAC[GSYM(ASSUME `ring_carrier((oe:(C->bool)->C ring) e) =
                             {x | x IN e /\ (g:C->real) x <= &1}`)] THEN
    REWRITE_TAC[ASSUME `subring_generated (subfield_generated c e)
      (ring_carrier((oe:(C->bool)->C ring) e)) = oe e`];
    ALL_TAC] THEN
  (* the inertia condition at e *)
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`e:C->bool`; `{x | x IN e /\ (g:C->real) x < &1}`] o check
   (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> is_const t &&
       fst(dest_const t) = "inertia_group")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`j:B->C`;
    `k:B ring`; `subfield_generated (c:C ring) e`;
    `(oe:(C->bool)->C ring) e`; `{x | x IN e /\ (g:C->real) x < &1}`]
   (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONJUNCT1 DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_SUB_SUBFIELD_GENERATED] THEN
  SIMP_TAC[]);;

let LOCAL_GALOIS_TO_GLOBAL_LEVEL = prove
 (`!(qb:A ring) e q (c:C ring) hq j.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        e subfield_of qb /\ number_field(subfield_generated qb e) /\
        prime q /\ algebraic_extension(padic_number_field q,c) hq /\
        algebraically_closed_field c /\ ring_monomorphism(qb,c) j
        ==> profinite_group
             (galois_group(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j e),c) I)
             (krull_topology(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j e),c) I) /\
            group_homomorphism
             (galois_group(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j e),c) I,
              galois_group(subfield_generated qb e,qb) I)
             (local_galois_to_global (qb,c) j) /\
            continuous_map
             (krull_topology(subfield_generated c
                (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                 IMAGE j e),c) I,
              krull_topology(subfield_generated qb e,qb) I)
             (local_galois_to_global (qb,c) j) /\
            (!t x. t IN group_carrier(galois_group(subfield_generated c
                     (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                      IMAGE j e),c) I) /\
                   x IN ring_carrier qb
                   ==> j(local_galois_to_global (qb,c) j t x) = t(j x))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `Q0 = subfield_generated (qb:A ring) {}` THEN
  ABBREV_TAC `KW = subfield_generated (c:C ring)
    (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
       (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e)` THEN
  ABBREV_TAC `G = galois_group(KW,c:C ring) I` THEN
  ABBREV_TAC `TG = krull_topology(KW,c:C ring) I` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(padic_number_field q) /\ field(c:C ring) /\ field(qb:A ring) /\
    galois_extension(padic_number_field q,c:C ring) hq /\
    profinite_group (galois_group(padic_number_field q,c:C ring) hq)
                    (krull_topology(padic_number_field q,c) hq) /\
    number_field(Q0:A ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q0" THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR;
                 PROFINITE_GALOIS_GROUP; NUMBER_FIELD_PRIME_SUBFIELD] THEN
    ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(padic_number_field q,KW)
      (hq:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_carrier KW subfield_of (c:C ring) /\
    subfield_generated c (ring_carrier KW) = KW /\
    IMAGE hq (ring_carrier(padic_number_field q)) SUBSET ring_carrier KW /\
    IMAGE (j:A->C) e SUBSET ring_carrier KW`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "KW" THEN
    MP_TAC(ISPECL [`q:num`; `qb:A ring`; `c:C ring`; `e:A->bool`; `j:A->C`;
                   `hq:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_NUMBER_FIELD_COMPOSITUM_FINITE_EXTENSION) THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
                 SUBFIELD_SUBFIELD_GENERATED] THEN
    DISCH_TAC THEN
    EXPAND_TAC "KW" THEN
    SUBGOAL_THEN
     `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
        (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e
      SUBSET ring_carrier c`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[algebraic_extension; field_extension;
                      RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER; SUBFIELD_OF_IMP_SUBSET;
                      SUBSET]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_UNION] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(KW:C ring) /\ ring_char(KW:C ring) = 0 /\
                field_extension(KW,c:C ring) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
        MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o
        MATCH_MP FINITE_IMP_FIELD_EXTENSION o
        check (fun th -> is_comb(concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) = "finite_extension"
           with Failure _ -> false))) THEN
      ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
      MP_TAC(ISPECL [`c:C ring`; `ring_carrier(KW:C ring)`]
        FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension(KW,c:C ring) I /\ galois_extension(KW,c) I`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `I:C->C`; `padic_number_field q`; `KW:C ring`;
                     `c:C ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; I_O_ID];
      DISCH_TAC THEN REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (G:(C->C)group) (TG:(C->C)topology) /\
    topspace TG = group_carrier G /\
    subgroup_generated (galois_group(padic_number_field q,c:C ring) hq)
      (group_carrier G) = G /\
    subtopology (krull_topology(padic_number_field q,c:C ring) hq)
      (group_carrier G) = TG`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "TG"] THEN
    REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
    REWRITE_TAC[GSYM krull_topology] THEN
    ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION] THEN
    MP_TAC(ISPECL [`hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field q`; `c:C ring`;
                   `ring_carrier(KW:C ring)`]
      KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `qb:A ring`; `j:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = {x | x IN ring_carrier qb /\
             integral_element (padic_integer_ring q,c)
              ((hq:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion q) ((j:A->C) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `m:A->bool`) (MP_TAC o SPEC `m:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `valuation_lies_over (qb:A ring) (v,m) q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (galois_group(padic_number_field q,c:C ring) hq,
                        galois_group(Q0,qb) I)
      (local_galois_to_global (qb,c) (j:A->C)) /\
    continuous_map (krull_topology(padic_number_field q,c:C ring) hq,
                    krull_topology(Q0,qb) I)
      (local_galois_to_global (qb,c) (j:A->C))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `c:C ring`;
                   `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `qb:A ring`; `j:A->C`; `m:A->bool`]
      LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM)
      (MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP)) THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; decomposition_group;
                GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated qb (e:A->bool),qb) I /\
    ring_carrier(subfield_generated qb e) = e /\
    IMAGE I (ring_carrier(Q0:A ring)) SUBSET e`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `IMAGE I (ring_carrier(Q0:A ring)) SUBSET e` ASSUME_TAC THENL
     [EXPAND_TAC "Q0" THEN REWRITE_TAC[IMAGE_I] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `Q0:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> t IN group_carrier(galois_group(padic_number_field q,
                                            c:C ring) hq) /\
            local_galois_to_global (qb,c) (j:A->C) t IN
            group_carrier(galois_group(subfield_generated qb e,qb) I)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(padic_number_field q,c:C ring) hq`;
                     `group_carrier(G:(C->C)group)`]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `qb:A ring`; `e:A->bool`;
                   `local_galois_to_global (qb,c) (j:A->C) t`]
      IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; SUBFIELD_OF_IMP_SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `ring_automorphism (c:C ring) t` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `c:C ring`; `j:A->C`; `t:C->C`]
      LOCAL_GALOIS_TO_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier qb` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [ring_monomorphism] o check (fun th -> concl th =
      `ring_monomorphism(qb:A ring,c:C ring) j`)) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `t:C->C`; `KW:C ring`; `c:C ring`; `(j:A->C) x`]
    GALOIS_GROUP_FIXES) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,galois_group(subfield_generated qb e,qb) I)
      (local_galois_to_global (qb,c) (j:A->C)) /\
    continuous_map (TG,krull_topology(subfield_generated qb e,qb) I)
      (local_galois_to_global (qb,c) (j:A->C))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `qb:A ring`; `e:A->bool`]
      KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `G:(C->C)group`)) THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `TG:(C->C)topology`)) THEN
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY] THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `x:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `c:C ring`; `j:A->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    ASM_SIMP_TAC[]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LEVEL_LOCAL_COHOMOLOGY_2_UNRAMIFIED = prove
 (`!(qb:A ring) S e q (c:C ring) hq j (r:R ring) (M:X group#(R->X->X))
    (act:(A->A)->X->X) (N:Y group#(R->Y->Y)) (actn:(C->C)->Y->Y) f z.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        e subfield_of qb /\ number_field(subfield_generated qb e) /\
        e SUBSET maximal_unramified_outside
                   (subfield_generated qb {},qb) I S /\
        prime q /\
        ~(ideal_generated (ring_of_integers(subfield_generated qb {}))
            {ring_of_num qb q} IN S) /\
        algebraic_extension(padic_number_field q,c) hq /\
        algebraically_closed_field c /\ ring_monomorphism(qb,c) j /\
        discrete_group_module r
          (galois_group(subfield_generated qb e,
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I S)) I)
          (krull_topology(subfield_generated qb e,
             subfield_generated qb (maximal_unramified_outside
               (subfield_generated qb {},qb) I S)) I)
          M act /\
        discrete_group_module r
          (galois_group(subfield_generated c
             (IMAGE hq (ring_carrier(padic_number_field q)) UNION
              IMAGE j e),c) I)
          (krull_topology(subfield_generated c
             (IMAGE hq (ring_carrier(padic_number_field q)) UNION
              IMAGE j e),c) I)
          N actn /\
        FINITE(group_carrier(FST N)) /\
        module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier(galois_group(subfield_generated c
                      (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                       IMAGE j e),c) I) /\
               x IN group_carrier(FST M)
               ==> f(act (\y. if y IN maximal_unramified_outside
                                        (subfield_generated qb {},qb)
                                        I S
                              then local_galois_to_global (qb,c) j g y
                              else y) x) =
                   actn g (f x)) /\
        z IN group_carrier(FST(group_continuous_cohomology
               (galois_group(subfield_generated qb e,
                  subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I S)) I)
               (krull_topology(subfield_generated qb e,
                  subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I S)) I)
               M act 2))
        ==> group_continuous_compatible_cohomology_map
              (galois_group(subfield_generated c
                 (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                  IMAGE j e),c) I)
              (krull_topology(subfield_generated c
                 (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                  IMAGE j e),c) I) N actn 2
              (\g y. if y IN maximal_unramified_outside
                               (subfield_generated qb {},qb) I S
                     then local_galois_to_global (qb,c) j g y else y)
              f z =
            group_id(FST(group_continuous_cohomology
              (galois_group(subfield_generated c
                 (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                  IMAGE j e),c) I)
              (krull_topology(subfield_generated c
                 (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                  IMAGE j e),c) I) N actn 2))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `Q0 = subfield_generated (qb:A ring) {}` THEN
  ABBREV_TAC `MUO = maximal_unramified_outside (Q0,qb) (I:A->A) S` THEN
  ABBREV_TAC `GS = galois_group(subfield_generated qb (e:A->bool),
                               subfield_generated qb MUO) (I:A->A)` THEN
  ABBREV_TAC `TS = krull_topology(subfield_generated qb (e:A->bool),
                                 subfield_generated qb MUO) (I:A->A)` THEN
  ABBREV_TAC `KW = subfield_generated (c:C ring)
    (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
       (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e)` THEN
  ABBREV_TAC `G = galois_group(KW,c:C ring) I` THEN
  ABBREV_TAC `TG = krull_topology(KW,c:C ring) I` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(padic_number_field q) /\ field(c:C ring) /\ field(qb:A ring) /\
    galois_extension(padic_number_field q,c:C ring) hq /\
    profinite_group (galois_group(padic_number_field q,c:C ring) hq)
                    (krull_topology(padic_number_field q,c) hq) /\
    number_field(Q0:A ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q0" THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR;
                 PROFINITE_GALOIS_GROUP; NUMBER_FIELD_PRIME_SUBFIELD] THEN
    ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(padic_number_field q,KW)
      (hq:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_carrier KW subfield_of (c:C ring) /\
    subfield_generated c (ring_carrier KW) = KW /\
    IMAGE hq (ring_carrier(padic_number_field q)) SUBSET ring_carrier KW /\
    IMAGE (j:A->C) e SUBSET ring_carrier KW`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "KW" THEN
    MP_TAC(ISPECL [`q:num`; `qb:A ring`; `c:C ring`; `e:A->bool`; `j:A->C`;
                   `hq:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_NUMBER_FIELD_COMPOSITUM_FINITE_EXTENSION) THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
                 SUBFIELD_SUBFIELD_GENERATED] THEN
    DISCH_TAC THEN
    EXPAND_TAC "KW" THEN
    SUBGOAL_THEN
     `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
        (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e
      SUBSET ring_carrier c`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[algebraic_extension; field_extension;
                      RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER; SUBFIELD_OF_IMP_SUBSET;
                      SUBSET]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_UNION] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(KW:C ring) /\ ring_char(KW:C ring) = 0 /\
                field_extension(KW,c:C ring) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
        MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o
        MATCH_MP FINITE_IMP_FIELD_EXTENSION o
        check (fun th -> is_comb(concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) = "finite_extension"
           with Failure _ -> false))) THEN
      ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
      MP_TAC(ISPECL [`c:C ring`; `ring_carrier(KW:C ring)`]
        FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension(KW,c:C ring) I /\ galois_extension(KW,c) I`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `I:C->C`; `padic_number_field q`; `KW:C ring`;
                     `c:C ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; I_O_ID];
      DISCH_TAC THEN REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (G:(C->C)group) (TG:(C->C)topology) /\
    topspace TG = group_carrier G /\
    subgroup_generated (galois_group(padic_number_field q,c:C ring) hq)
      (group_carrier G) = G /\
    subtopology (krull_topology(padic_number_field q,c:C ring) hq)
      (group_carrier G) = TG`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "TG"] THEN
    REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
    REWRITE_TAC[GSYM krull_topology] THEN
    ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION] THEN
    MP_TAC(ISPECL [`hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field q`; `c:C ring`;
                   `ring_carrier(KW:C ring)`]
      KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `profinite_group (GS:(A->A)group) (TS:(A->A)topology)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `qb:A ring`; `j:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = {x | x IN ring_carrier qb /\
             integral_element (padic_integer_ring q,c)
              ((hq:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion q) ((j:A->C) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `m:A->bool`) (MP_TAC o SPEC `m:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `valuation_lies_over (qb:A ring) (v,m) q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (galois_group(padic_number_field q,c:C ring) hq,
                        galois_group(Q0,qb) I)
      (local_galois_to_global (qb,c) (j:A->C)) /\
    continuous_map (krull_topology(padic_number_field q,c:C ring) hq,
                    krull_topology(Q0,qb) I)
      (local_galois_to_global (qb,c) (j:A->C))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `c:C ring`;
                   `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `qb:A ring`; `j:A->C`; `m:A->bool`]
      LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM)
      (MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP)) THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; decomposition_group;
                GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `MUO subfield_of (qb:A ring) /\
    galois_extension(subfield_generated qb (e:A->bool),qb) I /\
    galois_extension(subfield_generated qb e,subfield_generated qb MUO) I /\
    ring_carrier(subfield_generated qb e) = e /\
    IMAGE I (ring_carrier(Q0:A ring)) SUBSET e`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `IMAGE I (ring_carrier(Q0:A ring)) SUBSET e` ASSUME_TAC THENL
     [EXPAND_TAC "Q0" THEN REWRITE_TAC[IMAGE_I] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `qb:A ring`; `S:(A->bool)->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `qb:A ring`; `S:(A->bool)->bool`]
      GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THENL
    [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
  MAP_EVERY EXISTS_TAC [`I:A->A`; `Q0:A ring`] THEN ASM_REWRITE_TAC[];
     MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `subfield_generated (qb:A ring) MUO`;
                 `e:A->bool`] GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> t IN group_carrier(galois_group(padic_number_field q,
                                            c:C ring) hq) /\
            local_galois_to_global (qb,c) (j:A->C) t IN
            group_carrier(galois_group(subfield_generated qb e,qb) I)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(padic_number_field q,c:C ring) hq`;
                     `group_carrier(G:(C->C)group)`]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `qb:A ring`; `e:A->bool`;
                   `local_galois_to_global (qb,c) (j:A->C) t`]
      IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; SUBFIELD_OF_IMP_SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `ring_automorphism (c:C ring) t` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `c:C ring`; `j:A->C`; `t:C->C`]
      LOCAL_GALOIS_TO_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier qb` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [ring_monomorphism] o check (fun th -> concl th =
      `ring_monomorphism(qb:A ring,c:C ring) j`)) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `t:C->C`; `KW:C ring`; `c:C ring`; `(j:A->C) x`]
    GALOIS_GROUP_FIXES) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,galois_group(subfield_generated qb e,qb) I)
      (local_galois_to_global (qb,c) (j:A->C)) /\
    continuous_map (TG,krull_topology(subfield_generated qb e,qb) I)
      (local_galois_to_global (qb,c) (j:A->C))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `Q0:A ring`; `qb:A ring`; `e:A->bool`]
      KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `G:(C->C)group`)) THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `TG:(C->C)topology`)) THEN
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY] THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,GS)
      (\g y. if y IN MUO then local_galois_to_global (qb,c) (j:A->C) g y
             else y) /\
    continuous_map (TG,TS)
      (\g y. if y IN MUO then local_galois_to_global (qb,c) (j:A->C) g y
             else y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated qb (e:A->bool)`; `qb:A ring`;
                   `MUO:A->bool`] GALOIS_GROUP_RESTRICTION) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated qb (e:A->bool)`; `qb:A ring`;
                   `MUO:A->bool`]
      CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(\g y. if y IN MUO then local_galois_to_global (qb,c) (j:A->C) g y
             else y) =
      (\f x. if x IN MUO then f x else x) o
      local_galois_to_global (qb,c) (j:A->C)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `galois_group(subfield_generated qb e,qb) (I:A->A)` THEN
      ASM_SMT_TAC[group_epimorphism];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `krull_topology(subfield_generated qb e,qb) (I:A->A)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `oe = \e'. subring_generated (subfield_generated (c:C ring) e')
              {x | integral_element
                    (padic_integer_ring q,subfield_generated c e')
                    (((I:C->C) o
                      (hq:((num->int->bool)#(num->int->bool)->bool)->C)) o
                     padic_integer_inclusion q) x}` THEN
  ABBREV_TAC
   `Ig = {f | f IN group_carrier(G:(C->C)group) /\
              !e' Q. e' IN finite_galois_subfields(KW,c) I /\
                     maximal_ideal ((oe:(C->bool)->C ring) e') Q
                     ==> (\x. if x IN e' then f x else x) IN
                         group_carrier
                          (inertia_group(KW,subfield_generated c e') I
                            (oe e') Q)}` THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gv:C->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. t IN Ig
        ==> (\y. if y IN MUO then local_galois_to_global (qb,c) (j:A->C) t y
                 else y) = I`
  (LABEL_TAC "triv") THENL
   [X_GEN_TAC `t:C->C` THEN EXPAND_TAC "Ig" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier c /\ (gv:C->real) y <= &1
          ==> gv(ring_sub c ((t:C->C) y) y) < &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:C` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`q:num`; `KW:C ring`; `c:C ring`;
                     `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `I:C->C`; `gv:C->real`; `oe:(C->bool)->C ring`;
                     `t:C->C`; `y:C`]
                       PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA_FINITE) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
      EXPAND_TAC "oe" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `c:C ring`;
                   `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `qb:A ring`; `j:A->C`; `gv:C->real`; `m:A->bool`;
                   `t:C->C`] LOCAL_GALOIS_TO_GLOBAL_INERTIA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "Q0" THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q0" THEN
      ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`;
                   `galois_group(Q0,subfield_generated qb MUO) (I:A->A)`;
                   `S:(A->bool)->bool`; `\g:A->A. g`; `q:num`]
      GALOIS_REP_INFLATION_UNRAMIFIED_OUTSIDE) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; galois_rep_unramified_at] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`;
                               `local_galois_to_global (qb,c) (j:A->C) t`]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    UNDISCH_TAC
     `local_galois_to_global (qb,c) (j:A->C) t IN
      group_carrier (inertia_group (subfield_generated qb {},qb) I
         (subring_generated qb v) m)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `KW:C ring`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `I:C->C`;
                 `oe:(C->bool)->C ring`;
    `{f | f IN group_carrier(galois_group(KW,c:C ring) I) /\
          !e' Q. e' IN finite_galois_subfields(KW,c) I /\
                 maximal_ideal ((oe:(C->bool)->C ring) e') Q
                 ==> (\x. if x IN e' then f x else x) IN
                     group_carrier
                      (inertia_group(KW,subfield_generated c e') I (oe e')
                        (ideal_pow (oe e') Q 2))}`;
    `Ig:(C->C)->bool`] PADIC_GALOIS_INERTIA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "oe" THEN REWRITE_TAC[];
    STRIP_TAC] THEN
  UNDISCH_TAC `(Ig:(C->C)->bool) normal_subgroup_of
                 galois_group (KW,c:C ring) I` THEN
  UNDISCH_TAC `closed_in (krull_topology (KW,c:C ring) I)
                 (Ig:(C->C)->bool)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `KW:C ring`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `I:C->C`;
                 `oe:(C->bool)->C ring`; `Ig:(C->C)->bool`; `r:R ring`;
                 `N:Y group#(R->Y->Y)`; `actn:(C->C)->Y->Y`]
    PADIC_GALOIS_INERTIA_QUOTIENT_COHOMOLOGY_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "oe" THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  (* phi through G/Ig *)
  MP_TAC(ISPECL [`G:(C->C)group`; `GS:(A->A)group`; `Ig:(C->C)->bool`;
                 `\g y. if y IN MUO
                        then local_galois_to_global (qb,c) (j:A->C) g y
                        else y`] QUOTIENT_GROUP_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[NORMAL_SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    USE_THEN "triv" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(t:C->C) IN Ig`)]) THEN
    EXPAND_TAC "GS" THEN REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
    DISCH_THEN(X_CHOOSE_THEN `sec0:((C->C)->bool)->(A->A)`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `continuous_map (quotient_topology (TG,right_coset G Ig),TS)
      (sec0:((C->C)->bool)->(A->A))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_FROM_QUOTIENT_TOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\g y. if y IN MUO
                      then local_galois_to_global (qb,c) (j:A->C) g y
                      else y` THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  (* f takes values in N^Ig *)
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:X group#(R->X->X)))
        ==> (f:X->Y) x IN
            group_invariants (subgroup_generated G Ig) (N:Y group#(R->Y->Y))
              (actn:(C->C)->Y->Y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[group_invariants] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `(Ig:(C->C)->bool) subgroup_of G` ASSUME_TAC THENL
     [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:C->C) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(f:X->Y)((act:(A->A)->X->X)
        (\y. if y IN MUO then local_galois_to_global (qb,c) (j:A->C) t y
             else y) x)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "triv" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(t:C->C) IN Ig`)]) THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      MATCH_MP GROUP_MODULE_ACTION o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> rand(concl th) = `act:(A->A)->X->X`)) THEN
    EXPAND_TAC "GS" THEN REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* replace phi by sec0 o right_coset G Ig *)
  MP_TAC(ISPECL [`r:R ring`; `GS:(A->A)group`; `TS:(A->A)topology`;
    `G:(C->C)group`; `TG:(C->C)topology`; `M:X group#(R->X->X)`;
    `act:(A->A)->X->X`; `N:Y group#(R->Y->Y)`; `actn:(C->C)->Y->Y`;
    `\g y. if y IN MUO then local_galois_to_global (qb,c) (j:A->C) g y
           else y`;
    `(sec0:((C->C)->bool)->(A->A)) o right_coset G Ig`;
    `f:X->Y`; `(\y:Y. y) o (f:X->Y)`; `2`; `z:((num->A->A)->X)->bool`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `profinite_group (quotient_group G Ig)
      (quotient_topology (TG,right_coset G (Ig:(C->C)->bool))) /\
    discrete_group_module (r:R ring) (quotient_group G Ig)
      (quotient_topology (TG,right_coset G Ig))
      (subgroup_generated (FST(N:Y group#(R->Y->Y)))
        (group_invariants (subgroup_generated G Ig) N actn),
       SND N)
      (group_quotient_action (actn:(C->C)->Y->Y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GROUP_QUOTIENT_GROUP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DISCRETE_GROUP_MODULE_QUOTIENT_TOPOLOGY THEN
      ASM_SMT_TAC[profinite_group]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `G:(C->C)group`; `N:Y group#(R->Y->Y)`;
                 `actn:(C->C)->Y->Y`; `Ig:(C->C)->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; STRIP_TAC] THEN
  (* f is equivariant along sec0 *)
  SUBGOAL_THEN
   `!X x. X IN group_carrier (quotient_group G Ig) /\
          x IN group_carrier (FST(M:X group#(R->X->X)))
          ==> (f:X->Y) ((act:(A->A)->X->X)
                        ((sec0:((C->C)->bool)->(A->A)) X) x) =
              group_quotient_action (actn:(C->C)->Y->Y) X (f x)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:(C->C)->bool`; `x:X`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:(C->C)group`; `Ig:(C->C)->bool`; `X:(C->C)->bool`]
      QUOTIENT_GROUP_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `g0 = @g:C->C. g IN X` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `X:(C->C)->bool`)) THEN
    ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `!s t x:Y. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `group_invariants (subgroup_generated G Ig)
                  (N:Y group#(R->Y->Y)) (actn:(C->C)->Y->Y)` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET THEN
    REWRITE_TAC[group_invariants] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (r:R ring)
     (M:X group#(R->X->X),
      (subgroup_generated (FST(N:Y group#(R->Y->Y)))
        (group_invariants (subgroup_generated G Ig) N (actn:(C->C)->Y->Y)),
       SND N))
     (f:X->Y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  (* the composition and the trivial middle group *)
  MP_TAC(ISPECL [`r:R ring`; `GS:(A->A)group`; `TS:(A->A)topology`;
    `M:X group#(R->X->X)`; `act:(A->A)->X->X`;
    `quotient_group G (Ig:(C->C)->bool)`;
    `quotient_topology (TG,right_coset G (Ig:(C->C)->bool))`;
    `(subgroup_generated (FST(N:Y group#(R->Y->Y)))
        (group_invariants (subgroup_generated G Ig) N (actn:(C->C)->Y->Y)),
       SND N)`;
    `group_quotient_action (actn:(C->C)->Y->Y)`;
    `G:(C->C)group`; `TG:(C->C)topology`; `N:Y group#(R->Y->Y)`;
    `actn:(C->C)->Y->Y`;
    `sec0:((C->C)->bool)->(A->A)`; `f:X->Y`;
    `right_coset G (Ig:(C->C)->bool)`; `\y:Y. y`; `2`;
    `z:((num->A->A)->X)->bool`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONTINUOUS_MAP_QUOTIENT_TOPOLOGY];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `GS:(A->A)group`; `TS:(A->A)topology`;
    `quotient_group G (Ig:(C->C)->bool)`;
    `quotient_topology (TG,right_coset G (Ig:(C->C)->bool))`;
    `M:X group#(R->X->X)`; `act:(A->A)->X->X`;
    `(subgroup_generated (FST(N:Y group#(R->Y->Y)))
        (group_invariants (subgroup_generated G Ig) N (actn:(C->C)->Y->Y)),
       SND N)`;
    `group_quotient_action (actn:(C->C)->Y->Y)`;
    `sec0:((C->C)->bool)->(A->A)`; `f:X->Y`; `2`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `z:((num->A->A)->X)->bool` o MATCH_MP
    MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `trivial_group
      (FST
      (group_continuous_cohomology (quotient_group G (Ig:(C->C)->bool))
       (quotient_topology (TG,right_coset G Ig))
       (subgroup_generated (FST(N:Y group#(R->Y->Y)))
        (group_invariants (subgroup_generated G Ig) N (actn:(C->C)->Y->Y)),
        SND N)
       (group_quotient_action actn)
      2))` THEN
  REWRITE_TAC[trivial_group] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`;
    `quotient_group G (Ig:(C->C)->bool)`;
    `quotient_topology (TG,right_coset G (Ig:(C->C)->bool))`;
    `G:(C->C)group`; `TG:(C->C)topology`;
    `(subgroup_generated (FST(N:Y group#(R->Y->Y)))
        (group_invariants (subgroup_generated G Ig) N (actn:(C->C)->Y->Y)),
       SND N)`;
    `group_quotient_action (actn:(C->C)->Y->Y)`;
    `N:Y group#(R->Y->Y)`; `actn:(C->C)->Y->Y`;
    `right_coset G (Ig:(C->C)->bool)`; `\y:Y. y`; `2`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONTINUOUS_MAP_QUOTIENT_TOPOLOGY];
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID)]);;

let GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_ROOTS_HOMOMORPHISM = prove
 (`!p (k:A ring) e q (c:C ring) hq j.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        e subfield_of k /\ number_field(subfield_generated k e) /\
        prime q /\ algebraic_extension(padic_number_field q,c) hq /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) j
        ==> module_homomorphism integer_ring
             (group_continuous_cohomology
               (galois_group(subfield_generated k e,k) I)
               (krull_topology(subfield_generated k e,k) I)
               (kummer_roots (unit_group k,\n x. group_zpow
                              (unit_group k) x n) p)
               (\f x. f x) 2,
              group_continuous_cohomology
               (galois_group(subfield_generated c
                  (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                   IMAGE j e),c) I)
               (krull_topology(subfield_generated c
                  (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                   IMAGE j e),c) I)
               (kummer_roots (unit_group c,\n x. group_zpow
                              (unit_group c) x n) p)
               (\f x. f x) 2)
             (group_continuous_compatible_cohomology_map
               (galois_group(subfield_generated c
                  (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                   IMAGE j e),c) I)
               (krull_topology(subfield_generated c
                  (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                   IMAGE j e),c) I)
               (kummer_roots (unit_group c,\n x. group_zpow
                              (unit_group c) x n) p)
               (\f x. f x) 2 (local_galois_to_global (k,c) j) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`]
    LOCAL_GALOIS_TO_GLOBAL_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated (k:A ring) e,k) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
    MAP_EVERY EXISTS_TAC
      [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(subfield_generated (k:A ring) e,k) I`;
    `krull_topology(subfield_generated (k:A ring) e,k) I`;
    `galois_group(subfield_generated (c:C ring)
       (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e),c) I`;
    `krull_topology(subfield_generated (c:C ring)
       (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e),c) I`;
    `kummer_roots (unit_group (k:A ring),\n x. group_zpow
                   (unit_group k) x n) p`;
    `\f:A->A x:A. f x`;
    `kummer_roots (unit_group (c:C ring),\n x. group_zpow
                   (unit_group c) x n) p`;
    `\f:C->C x:C. f x`;
    `local_galois_to_global (k:A ring,c:C ring) (j:A->C)`; `j:A->C`; `2`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
                   `galois_group(subfield_generated (k:A ring) e,k) I`;
                   `krull_topology(subfield_generated (k:A ring) e,k) I`;
                   `(unit_group (k:A ring),\n x. group_zpow
                     (unit_group k) x n)`;
                   `\f:A->A x:A. f x`; `p:num`]
                     KUMMER_DISCRETE_GROUP_MODULE) THEN
    REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`integer_ring`;
      `galois_group(subfield_generated (c:C ring)
         (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
            (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e),c) I`;
      `krull_topology(subfield_generated (c:C ring)
         (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
            (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e),c) I`;
      `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
      `\f:C->C x:C. f x`; `p:num`] KUMMER_DISCRETE_GROUP_MODULE) THEN
    REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN SIMP_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[kummer_roots; FST] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) o check (fun th ->
        is_comb(concl th) &&
          fst(dest_const(fst(strip_comb(concl th)))) = "IN" &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "group_kernel")) (concl th))) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_INFLATION_LOCAL_2_UNRAMIFIED =
  let fQS = `maximal_unramified_outside
             (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool)` in
  let fQ = mk_icomb(`subfield_generated (k:A ring)`, fQS) in
  let fL = `subfield_generated (k:A ring) e` in
  let fGSL =
    mk_icomb(mk_icomb(`galois_group:A ring#A ring->(A->A)->(A->A)group`,
                      mk_pair(fL,fQ)), `I:A->A`) in
  let fTSL =
    mk_icomb(mk_icomb(`krull_topology:A ring#A ring->(A->A)->(A->A)topology`,
                      mk_pair(fL,fQ)), `I:A->A`) in
  let fGL = `galois_group(subfield_generated (k:A ring) e,k) I` in
  let fTL = `krull_topology(subfield_generated (k:A ring) e,k) I` in
  let fUQ = mk_pair(mk_icomb(`unit_group:A ring->A group`, fQ),
                    vsubst [fQ, `Q:A ring`]
                      `\n x. group_zpow (unit_group (Q:A ring)) x n`) in
  let fUK = `(unit_group (k:A ring),\n x. group_zpow (unit_group k) x n)` in
  let fMUQ = list_mk_icomb "kummer_roots" [fUQ; `p:num`] in
  let fMUK = list_mk_icomb "kummer_roots" [fUK; `p:num`] in
  let fACT = `\f:A->A x:A. f x` in
  let fRES = vsubst [fQS, `qs:A->bool`]
    `\f:A->A x. if x IN (qs:A->bool) then f x else x` in
  let has_var s tm = can
    (find_term (fun t -> is_var t && fst(dest_var t) = s)) tm in
  let mentions s tm = can
    (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let is_app s th = is_comb(concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = s with Failure
     _ -> false) in
  let fKW = `subfield_generated (c:C ring)
               (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
                  (ring_carrier(padic_number_field q)) UNION IMAGE
                    (j:A->C) e)` in
  let fGW = mk_icomb(mk_icomb(`galois_group:C ring#C ring->(C->C)->(C->C)group`,
                              mk_pair(fKW,`c:C ring`)), `I:C->C`) in
  let fTW =
    mk_icomb(mk_icomb(`krull_topology:C ring#C ring->(C->C)->(C->C)topology`,
                      mk_pair(fKW,`c:C ring`)), `I:C->C`) in
  let fUC = `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)` in
  let fMUW = list_mk_icomb "kummer_roots" [fUC; `p:num`] in
  let fACTC = `\f:C->C x:C. f x` in
  let fL2G = `local_galois_to_global (k:A ring,c:C ring) (j:A->C)` in
  prove
   (`!p (k:A ring) S e q (c:C ring) hq j x.
          ~(p = 0) /\ ring_char k = 0 /\ algebraically_closed_field k /\
          galois_extension(subfield_generated k {},k) I /\
          e subfield_of k /\ number_field(subfield_generated k e) /\
          e SUBSET maximal_unramified_outside
                     (subfield_generated k {},k) I S /\
          prime q /\
          ~(ideal_generated (ring_of_integers(subfield_generated k {}))
              {ring_of_num k q} IN S) /\
          algebraic_extension(padic_number_field q,c) hq /\
          algebraically_closed_field c /\ ring_monomorphism(k,c) j /\
          x IN group_carrier(FST(group_continuous_cohomology
                 (galois_group(subfield_generated k e,subfield_generated k
                    (maximal_unramified_outside
                      (subfield_generated k {},k) I S)) I)
                 (krull_topology(subfield_generated k e,subfield_generated k
                    (maximal_unramified_outside
                      (subfield_generated k {},k) I S)) I)
                 (kummer_roots (unit_group(subfield_generated k
                    (maximal_unramified_outside
                      (subfield_generated k {},k) I S)),
                  \n x. group_zpow (unit_group(subfield_generated k
                    (maximal_unramified_outside
                      (subfield_generated k {},k) I S))) x n) p)
                 (\f x. f x) 2))
          ==> group_continuous_compatible_cohomology_map
               (galois_group(subfield_generated c
                  (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                   IMAGE j e),c) I)
               (krull_topology(subfield_generated c
                  (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                   IMAGE j e),c) I)
               (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n)
                  p)
               (\f x. f x) 2 (local_galois_to_global (k,c) j) j
               (group_continuous_compatible_cohomology_map
                 (galois_group(subfield_generated k e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n)
                    p)
                 (\f x. f x) 2
                 (\f x. if x IN maximal_unramified_outside
                                  (subfield_generated k {},k) I S
                        then f x else x) (\x. x) x) =
              group_id(FST(group_continuous_cohomology
               (galois_group(subfield_generated c
                  (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                   IMAGE j e),c) I)
               (krull_topology(subfield_generated c
                  (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                   IMAGE j e),c) I)
               (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n)
                  p)
               (\f x. f x) 2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `number_field(subfield_generated (k:A ring) {})`
     ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `subfield_generated (k:A ring) {}`; `k:A ring`;
                    `S:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
     MP_TAC(ISPECL [`I:A->A`;
                    `subfield_generated (k:A ring) {}`; `k:A ring`;
                    `S:(A->bool)->bool`] GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
     ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE I
                  (ring_carrier(subfield_generated (k:A ring) {}))
                   SUBSET e` ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_conj(`galois_extension(subfield_generated (k:A ring) e,k) I`,
              mk_icomb(`galois_extension:A ring#A ring->(A->A)->bool`,
                       mk_pair(fL,fQ)) |> fun t -> mk_comb(t, `I:A->A`)))
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
        MAP_EVERY EXISTS_TAC
          [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; fQ;
                       `e:A->bool`] GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN;
                     CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_conj
      [mk_icomb(mk_icomb(`profinite_group:(A->A)group->(A->A)topology->bool`,
                         fGSL), fTSL);
       mk_icomb(mk_icomb(`profinite_group:(A->A)group->(A->A)topology->bool`,
                         fGL), fTL)])
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fUQ; fACT; `p:num`]
       KUMMER_DISCRETE_GROUP_MODULE) THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fTL; fUK; fACT; `p:num`]
       KUMMER_DISCRETE_GROUP_MODULE) THEN
     REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fUQ; fACT; `p:num`]
       KUMMER_SHORT_EXACT_SEQUENCE) THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fUK; fACT; `p:num`]
       KUMMER_SHORT_EXACT_SEQUENCE) THEN
     REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`; fQS]
       GALOIS_GROUP_RESTRICTION) THEN
     MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                    `k:A ring`; fQS]
       CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION) THEN
     ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I;
                  CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
     REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (list_mk_icomb "module_homomorphism"
                  [`integer_ring`; mk_pair(fMUQ,fMUK); `\x:A. x`])
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [fQ; `k:A ring`; `I:A->A`; `p:num`]
             MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fQS, `qs:A->bool`; fQ, `Q:A ring`]
       `!g x. g IN group_carrier(galois_group(subfield_generated
                                              (k:A ring) e,k) I) /\
              x IN group_carrier(unit_group (Q:A ring))
              ==> (if x IN (qs:A->bool) then g x else x) = g x`)
     ASSUME_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fQS, `qs:A->bool`; fMUQ, `MU:A group#(int->A->A)`]
       `!g x. g IN group_carrier(galois_group(subfield_generated
                                              (k:A ring) e,k) I) /\
              x IN group_carrier(FST(MU:A group#(int->A->A)))
              ==> (if x IN (qs:A->bool) then g x else x) = g x`)
     ASSUME_TAC THENL
     [REWRITE_TAC[kummer_roots; FST] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(fun th -> if is_app "group_module_homomorphism" th
       then REWRITE_RULE[group_module_homomorphism] th else th) THEN
     RULE_ASSUM_TAC(fun th -> if is_app "group_epimorphism" th
       then REWRITE_RULE[group_epimorphism] th else th) THEN
     REPEAT(FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
       (mentions "group_homomorphism" (concl th) ||
        mentions "module_homomorphism" (concl th))
       then STRIP_ASSUME_TAC th else failwith "")) THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `q:num`; `c:C ring`;
                   `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`]
      LOCAL_GALOIS_TO_GLOBAL_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (list_mk_icomb "discrete_group_module"
        [`integer_ring`; fGW; fTW; fMUW; fACTC])
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; fGW; fTW; fUC; fACTC; `p:num`]
        KUMMER_DISCRETE_GROUP_MODULE) THEN
      REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_icomb(`FINITE:(C->bool)->bool`,
       mk_icomb(`group_carrier:C group->C->bool`,
         mk_icomb(`FST:C group#(int->C->C)->C group`, fMUW))))
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{d | d IN ring_carrier (c:C ring) /\ ring_pow c d p =
                   ring_1 c}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_POW_EQ_FINITE THEN
        ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ];
        ALL_TAC] THEN
      REWRITE_TAC[kummer_roots; FST; SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
      MP_TAC(ISPECL [`unit_group (c:C ring)`;
                     `group_kernel (unit_group (c:C ring),unit_group c)
                        (\x. group_pow (unit_group c) x p)`]
        CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
        MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
        REWRITE_TAC[ABELIAN_UNIT_GROUP];
        DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
      UNDISCH_TAC `(y:C) IN group_kernel (unit_group (c:C ring),unit_group c)
                     (\x. group_pow (unit_group c) x p)` THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM; UNIT_GROUP; UNIT_GROUP_POW] THEN
      MESON_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (list_mk_conj
       [list_mk_icomb "module_homomorphism"
          [`integer_ring`; mk_pair(fMUK,fMUW); `j:A->C`];
        list_mk_icomb "module_homomorphism"
          [`integer_ring`; mk_pair(fMUQ,fMUW); `j:A->C`]])
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP THEN
        SUBST1_TAC(SYM(CONJUNCT2(ISPEC `j:A->C` I_O_ID))) THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `k:A ring` THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                     RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fGW, `GW:(C->C)group`; fMUK, `MK:A group#(int->A->A)`]
       `!g y. g IN group_carrier(GW:(C->C)group) /\
              y IN group_carrier(FST(MK:A group#(int->A->A)))
              ==> (j:A->C)(local_galois_to_global (k,c) j g y) = g(j y)`)
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC (vsubst [fMUK, `MK:A group#(int->A->A)`]
        `(y:A) IN group_carrier(FST(MK:A group#(int->A->A)))`) THEN
      REWRITE_TAC[kummer_roots; FST] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fMUQ; fACT; fGL; fTL; fMUK; fACT;
                   fGW; fTW; fMUW; fACTC; fRES; `\x:A. x`; fL2G; `j:A->C`; `2`;
                   `x:((num->A->A)->A)->bool`]
      GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     (vsubst [fGW, `GW:(C->C)group`; fMUQ, `MQ:A group#(int->A->A)`; fQS,
              `qs:A->bool`]
       `!g y. g IN group_carrier(GW:(C->C)group) /\
              y IN group_carrier(FST(MQ:A group#(int->A->A)))
              ==> (j:A->C)(if y IN (qs:A->bool) then
                           local_galois_to_global (k,c) j g y
                           else y) = g(j y)`)
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (mk_conj(mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,
                                            `y:A`), fQS),
                            `(y:A) IN ring_carrier k`)) STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC (vsubst [fMUQ, `MQ:A group#(int->A->A)`]
          `(y:A) IN group_carrier(FST(MQ:A group#(int->A->A)))`) THEN
        REWRITE_TAC[kummer_roots; FST] THEN
        DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
          GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
        ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (vsubst
                  [fRES, `res:(A->A)->(A->A)`; fL2G, `l2g:(C->C)->(A->A)`; fQS,
                   `qs:A->bool`]
      `(res:(A->A)->(A->A)) o (l2g:(C->C)->(A->A)) =
       (\g y. if y IN (qs:A->bool) then l2g g y else y) /\
       (j:A->C) o (\x:A. x) = j`)
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LEVEL_LOCAL_COHOMOLOGY_2_UNRAMIFIED THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`integer_ring`; fMUQ; fACT] THEN
    ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_INFLATION_2_IMAGE =
  let fQS = `maximal_unramified_outside
             (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool)` in
  let fQ = mk_icomb(`subfield_generated (k:A ring)`, fQS) in
  let fL = `subfield_generated (k:A ring) e` in
  let fGSL =
    mk_icomb(mk_icomb(`galois_group:A ring#A ring->(A->A)->(A->A)group`,
                      mk_pair(fL,fQ)), `I:A->A`) in
  let fTSL =
    mk_icomb(mk_icomb(`krull_topology:A ring#A ring->(A->A)->(A->A)topology`,
                      mk_pair(fL,fQ)), `I:A->A`) in
  let fGL = `galois_group(subfield_generated (k:A ring) e,k) I` in
  let fTL = `krull_topology(subfield_generated (k:A ring) e,k) I` in
  let fUQ = mk_pair(mk_icomb(`unit_group:A ring->A group`, fQ),
                    vsubst [fQ, `Q:A ring`]
                      `\n x. group_zpow (unit_group (Q:A ring)) x n`) in
  let fUK = `(unit_group (k:A ring),\n x. group_zpow (unit_group k) x n)` in
  let fMUQ = list_mk_icomb "kummer_roots" [fUQ; `p:num`] in
  let fMUK = list_mk_icomb "kummer_roots" [fUK; `p:num`] in
  let fACT = `\f:A->A x:A. f x` in
  let fRES = vsubst [fQS, `qs:A->bool`]
    `\f:A->A x. if x IN (qs:A->bool) then f x else x` in
  let has_var s tm = can
    (find_term (fun t -> is_var t && fst(dest_var t) = s)) tm in
  let mentions s tm = can
    (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let is_app s th = is_comb(concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = s with Failure
     _ -> false) in
  let fKW = `subfield_generated (c:C ring)
               (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
                  (ring_carrier(padic_number_field q)) UNION IMAGE
                    (j:A->C) e)` in
  let fGW = mk_icomb(mk_icomb(`galois_group:C ring#C ring->(C->C)->(C->C)group`,
                              mk_pair(fKW,`c:C ring`)), `I:C->C`) in
  let fTW =
    mk_icomb(mk_icomb(`krull_topology:C ring#C ring->(C->C)->(C->C)topology`,
                      mk_pair(fKW,`c:C ring`)), `I:C->C`) in
  let fUC = `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)` in
  let fMUW = list_mk_icomb "kummer_roots" [fUC; `p:num`] in
  let fACTC = `\f:C->C x:C. f x` in
  let fL2G = `local_galois_to_global (k:A ring,c:C ring) (j:A->C)` in
  let p1_h = `\z:((num->A->A)->A)->bool.
    RESTRICTION (SL:(A->bool)->bool)
     (\W. (f:(A->bool)->(((num->(C->C))->C)->bool)->int) W
      ((group_continuous_compatible_cohomology_map
        (galois_group((subfield_generated ((c:(A->bool)->C ring) W)
           (IMAGE ((hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->C)
                   W)
                  (ring_carrier(padic_number_field
                                ((q:(A->bool)->num) W))) UNION
            IMAGE ((j:(A->bool)->A->C) W) e)),c W) I)
        (krull_topology((subfield_generated (c W)
           (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
            IMAGE (j W) e)),c W) I)
        (kummer_roots (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                      p) (\f x. f x) 2
        (local_galois_to_global (k,c W) (j W)) (j W)) z))` in
  let p1_infl = `group_continuous_compatible_cohomology_map
                 (galois_group(subfield_generated (k:A ring) e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2
                 (\f x. if x IN maximal_unramified_outside
                  (subfield_generated k {},k) I S then f x else
                  x) (\x. x)` in
  let p1_H2Q = `FST(group_continuous_cohomology
                    (galois_group(subfield_generated (k:A ring) e,
                                  subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I
                     (S:(A->bool)->bool))) I)
                        (krull_topology(subfield_generated k e,
                                        subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
                      (kummer_roots (unit_group(subfield_generated k
                                                (maximal_unramified_outside
                                                 (subfield_generated k
                                                  {},k) I S)),
                  \n x. group_zpow
                    (unit_group(subfield_generated k
                                (maximal_unramified_outside
                                 (subfield_generated k {},k) I S))) x n)
                    p) (\f x. f x) 2)` in
  let p1_H2L = `FST(group_continuous_cohomology
                    (galois_group(subfield_generated (k:A ring) e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2)` in
  let p1_H2Qg = p1_H2Q in
  let is_infl_hom th = let c = concl th in is_comb c && is_comb(rator c) &&
    (try fst(dest_const(rator(rator c))) = "group_homomorphism" with Failure
     _ -> false) &&
    rand c = p1_infl in
  let is_divinfl th = let c = concl th in is_eq c &&
     (try rator(lhs c) = p1_infl with Failure _ -> false) &&
     (try fst(dest_const(fst(strip_comb(rand(lhs c))))) = "group_div" with
      Failure _ -> false) in
  let is_res_hom th = is_comb(concl th) &&
    (try fst(dest_const(rator(rator(concl th)))) = "group_homomorphism" with
     Failure _ -> false) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) =
                    "local_galois_to_global")) (concl th) in
  let is_restr_eq th = let c = concl th in is_eq c &&
    (try fst(dest_const(fst(strip_comb(lhs c)))) = "RESTRICTION" with Failure
     _ -> false) in
  prove
   (`!p (k:A ring) S e (q:(A->bool)->num) (c:(A->bool)->C ring) hq j f.
          prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
          galois_extension(subfield_generated k {},k) I /\ FINITE S /\
          (!s. s IN S
               ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
                   ~(s = {ring_0 k})) /\
          e subfield_of k /\ number_field(subfield_generated k e) /\
          e SUBSET maximal_unramified_outside
            (subfield_generated k {},k) I S /\
          (!W. W IN {W | prime_ideal
                     (ring_of_integers (subfield_generated k e)) W /\
                ~(W = {ring_0 (subfield_generated k e)})}
               ==> prime (q W) /\ ring_of_num k (q W) IN W /\
                   algebraic_extension(padic_number_field (q W),c W) (hq W) /\
                   algebraically_closed_field (c W) /\
                   ring_monomorphism(k,c W) (j W) /\
                   group_isomorphism(FST(group_continuous_cohomology
                   (galois_group((subfield_generated (c W)
                                  (IMAGE (hq W) (ring_carrier(padic_number_field
                                                              (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                                    (IMAGE (hq W)
                                     (ring_carrier(padic_number_field
                                                   (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2),
                   integer_mod_group p) (f W)) /\
          (!z. z IN group_carrier(FST(group_continuous_cohomology
                                      (galois_group(subfield_generated k e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2)) /\
               (!W. W IN {W | prime_ideal
                          (ring_of_integers (subfield_generated k e)) W /\
                ~(W = {ring_0 (subfield_generated k e)})}
                    ==> group_continuous_compatible_cohomology_map
                   (galois_group((subfield_generated (c W)
                                  (IMAGE (hq W) (ring_carrier(padic_number_field
                                                              (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                                    (IMAGE (hq W)
                                     (ring_carrier(padic_number_field
                                                   (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2
                   (local_galois_to_global (k,c W) (j W)) (j W) z =
                        group_id(FST(group_continuous_cohomology
                   (galois_group((subfield_generated (c W)
                                  (IMAGE (hq W) (ring_carrier(padic_number_field
                                                              (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                                    (IMAGE (hq W)
                                     (ring_carrier(padic_number_field
                                                   (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2)))
               ==> z = group_id(FST(group_continuous_cohomology
                                    (galois_group(subfield_generated k e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2)))
          ==> FINITE(IMAGE (group_continuous_compatible_cohomology_map
                 (galois_group(subfield_generated k e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2
                 (\f x. if x IN maximal_unramified_outside
                  (subfield_generated k {},k) I S then f x
                  else x) (\x. x))
                     (group_carrier(FST(group_continuous_cohomology
                                        (galois_group(subfield_generated k e,
                                                      subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
                        (krull_topology(subfield_generated k e,
                                        subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
                      (kummer_roots (unit_group(subfield_generated k
                                                (maximal_unramified_outside
                                                 (subfield_generated k
                                                  {},k) I S)),
                  \n x. group_zpow
                    (unit_group(subfield_generated k
                                (maximal_unramified_outside
                                 (subfield_generated k {},k) I S))) x n)
                    p) (\f x. f x) 2))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `number_field(subfield_generated (k:A ring) {})`
     ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `subfield_generated (k:A ring) {}`; `k:A ring`;
                    `S:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
     MP_TAC(ISPECL [`I:A->A`;
                    `subfield_generated (k:A ring) {}`; `k:A ring`;
                    `S:(A->bool)->bool`] GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
     ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE I
                  (ring_carrier(subfield_generated (k:A ring) {}))
                   SUBSET e` ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_conj(`galois_extension(subfield_generated (k:A ring) e,k) I`,
              mk_icomb(`galois_extension:A ring#A ring->(A->A)->bool`,
                       mk_pair(fL,fQ)) |> fun t -> mk_comb(t, `I:A->A`)))
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
        MAP_EVERY EXISTS_TAC
          [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; fQ;
                       `e:A->bool`] GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN;
                     CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_conj
      [mk_icomb(mk_icomb(`profinite_group:(A->A)group->(A->A)topology->bool`,
                         fGSL), fTSL);
       mk_icomb(mk_icomb(`profinite_group:(A->A)group->(A->A)topology->bool`,
                         fGL), fTL)])
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fUQ; fACT; `p:num`]
       KUMMER_DISCRETE_GROUP_MODULE) THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fTL; fUK; fACT; `p:num`]
       KUMMER_DISCRETE_GROUP_MODULE) THEN
     REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fUQ; fACT; `p:num`]
       KUMMER_SHORT_EXACT_SEQUENCE) THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fUK; fACT; `p:num`]
       KUMMER_SHORT_EXACT_SEQUENCE) THEN
     REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`; fQS]
       GALOIS_GROUP_RESTRICTION) THEN
     MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                    `k:A ring`; fQS]
       CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION) THEN
     ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I;
                  CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
     REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (list_mk_icomb "module_homomorphism"
                  [`integer_ring`; mk_pair(fMUQ,fMUK); `\x:A. x`])
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [fQ; `k:A ring`; `I:A->A`; `p:num`]
             MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fQS, `qs:A->bool`; fQ, `Q:A ring`]
       `!g x. g IN group_carrier(galois_group(subfield_generated
                                              (k:A ring) e,k) I) /\
              x IN group_carrier(unit_group (Q:A ring))
              ==> (if x IN (qs:A->bool) then g x else x) = g x`)
     ASSUME_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fQS, `qs:A->bool`; fMUQ, `MU:A group#(int->A->A)`]
       `!g x. g IN group_carrier(galois_group(subfield_generated
                                              (k:A ring) e,k) I) /\
              x IN group_carrier(FST(MU:A group#(int->A->A)))
              ==> (if x IN (qs:A->bool) then g x else x) = g x`)
     ASSUME_TAC THENL
     [REWRITE_TAC[kummer_roots; FST] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(fun th -> if is_app "group_module_homomorphism" th
       then REWRITE_RULE[group_module_homomorphism] th else th) THEN
     RULE_ASSUM_TAC(fun th -> if is_app "group_epimorphism" th
       then REWRITE_RULE[group_epimorphism] th else th) THEN
     REPEAT(FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
       (mentions "group_homomorphism" (concl th) ||
        mentions "module_homomorphism" (concl th))
       then STRIP_ASSUME_TAC th else failwith "")) THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fGL; fTL; fMUQ; fACT; fMUK; fACT;
                   fRES; `\x:A. x`; `2`]
                     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
               CONJUNCT1) THEN DISCH_TAC THEN
    ABBREV_TAC
     `SL = {W | W IN {W | prime_ideal
                      (ring_of_integers (subfield_generated (k:A ring) e)) W /\
                          ~(W = {ring_0 (subfield_generated k e)})} /\
                ideal_generated (ring_of_integers(subfield_generated k {}))
                  {ring_of_num k ((q:(A->bool)->num) W)} IN S}` THEN
    SUBGOAL_THEN `FINITE (SL:(A->bool)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "SL" THEN MATCH_MP_TAC
      NUMBER_FIELD_FINITE_PRIMES_OVER_FINITE_SET THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(x:((num->A->A)->A)->bool) W.
    x IN group_carrier(FST(group_continuous_cohomology
                           (galois_group(subfield_generated (k:A ring) e,
                                         subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I
                     (S:(A->bool)->bool))) I)
                        (krull_topology(subfield_generated k e,
                                        subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
                      (kummer_roots (unit_group(subfield_generated k
                                                (maximal_unramified_outside
                                                 (subfield_generated k
                                                  {},k) I S)),
                  \n x. group_zpow
                    (unit_group(subfield_generated k
                                (maximal_unramified_outside
                                 (subfield_generated k {},k) I S))) x n)
                    p) (\f x. f x) 2)) /\ W IN
                    {W | prime_ideal
                     (ring_of_integers (subfield_generated k e)) W /\
                ~(W = {ring_0 (subfield_generated k e)})} /\
                  ~(W IN (SL:(A->bool)->bool))
    ==> group_continuous_compatible_cohomology_map
                   (galois_group((subfield_generated ((c:(A->bool)->C ring) W)
        (IMAGE
         ((hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->C) W)
         (ring_carrier(padic_number_field ((q:(A->bool)->num) W))) UNION
                      IMAGE ((j:(A->bool)->A->C) W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                                    (IMAGE (hq W)
                                     (ring_carrier(padic_number_field
                                                   (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2
                   (local_galois_to_global (k,c W) (j W)) (j W)
                     ((group_continuous_compatible_cohomology_map
                 (galois_group(subfield_generated k e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2
                 (\f x. if x IN maximal_unramified_outside
                  (subfield_generated k {},k) I S then f x else x)
                   (\x. x)) x) =
        group_id(FST(group_continuous_cohomology
                   (galois_group((subfield_generated (c W)
                                  (IMAGE (hq W) (ring_carrier(padic_number_field
                                                              (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                                    (IMAGE (hq W)
                                     (ring_carrier(padic_number_field
                                                   (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2))`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:((num->A->A)->A)->bool`; `W:A->bool`] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `W:A->bool` o check
                  (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "group_isomorphism")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPEC `p:num` PRIME_IMP_NZ) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      MATCH_MP_TAC
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_INFLATION_LOCAL_2_UNRAMIFIED THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((W:A->bool) IN SL)` THEN EXPAND_TAC "SL" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!W. W IN
                  {W | prime_ideal
                   (ring_of_integers (subfield_generated (k:A ring) e)) W /\
                ~(W = {ring_0 (subfield_generated k e)})}
    ==> group_homomorphism(FST(group_continuous_cohomology
                               (galois_group(subfield_generated k e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2),
          FST(group_continuous_cohomology
                   (galois_group((subfield_generated ((c:(A->bool)->C ring) W)
        (IMAGE
         ((hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->C) W)
         (ring_carrier(padic_number_field ((q:(A->bool)->num) W))) UNION
                      IMAGE ((j:(A->bool)->A->C) W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                                    (IMAGE (hq W)
                                     (ring_carrier(padic_number_field
                                                   (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2))
         (group_continuous_compatible_cohomology_map
                   (galois_group((subfield_generated (c W)
                                  (IMAGE (hq W) (ring_carrier(padic_number_field
                                                              (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                                    (IMAGE (hq W)
                                     (ring_carrier(padic_number_field
                                                   (q W))) UNION
                      IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2
                   (local_galois_to_global (k,c W) (j W)) (j W) )`
    ASSUME_TAC THENL
     [X_GEN_TAC `W:A->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `W:A->bool` o check
                  (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "group_isomorphism")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `integer_ring` THEN MATCH_MP_TAC
        GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_ROOTS_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [p1_h;
                   mk_icomb(mk_icomb(`IMAGE:(B->C)->(B->bool)->C->bool`,
                                     p1_infl),
                            mk_icomb(`group_carrier:B group->B->bool`, p1_H2Q))]
       FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x1:((num->A->A)->A)->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `x2:((num->A->A)->A)->bool` THEN DISCH_TAC THEN
    DISCH_TAC THEN
      SUBGOAL_THEN
     (list_mk_conj
       [mk_icomb(mk_icomb(`(IN):B->(B->bool)->bool`,
                          mk_comb(p1_infl, `x1:((num->A->A)->A)->bool`)),
                 mk_icomb(`group_carrier:B group->B->bool`, p1_H2L));
        mk_icomb(mk_icomb(`(IN):B->(B->bool)->bool`,
                          mk_comb(p1_infl, `x2:((num->A->A)->A)->bool`)),
                 mk_icomb(`group_carrier:B group->B->bool`, p1_H2L));
        mk_icomb(mk_icomb(`(IN):B->(B->bool)->bool`, list_mk_icomb "group_div"
                          [p1_H2Qg; `x1:((num->A->A)->A)->bool`;
                           `x2:((num->A->A)->A)->bool`]),
                 mk_icomb(`group_carrier:B group->B->bool`, p1_H2Qg));
        mk_eq(mk_comb(p1_infl, list_mk_icomb "group_div"
                      [p1_H2Qg; `x1:((num->A->A)->A)->bool`;
                       `x2:((num->A->A)->A)->bool`]),
              list_mk_icomb "group_div"
                [p1_H2L; mk_comb(p1_infl, `x1:((num->A->A)->A)->bool`);
                 mk_comb(p1_infl, `x2:((num->A->A)->A)->bool`)])])
     STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check is_infl_hom) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[GROUP_DIV] THEN
      ASM_SIMP_TAC[group_div; GROUP_INV];
      ALL_TAC] THEN
      MP_TAC(ISPECL [p1_H2L; mk_comb(p1_infl, `x1:((num->A->A)->A)->bool`);
                   mk_comb(p1_infl, `x2:((num->A->A)->A)->bool`)]
                     GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check is_divinfl) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check is_infl_hom) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `W:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(W:A->bool) IN SL` THENL
     [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
      FIRST_ASSUM(SUBST1_TAC o check is_divinfl) THEN
    FIRST_ASSUM(MP_TAC o SPEC `W:A->bool` o check
                (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                      "group_homomorphism")) (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                      "local_galois_to_global")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th] THEN
                           ASSUME_TAC(CONJUNCT1(REWRITE_RULE[group_homomorphism;
                                                             SUBSET;
                             FORALL_IN_IMAGE] th))) o check is_res_hom) THEN
      W(fun (asl,w) -> let u = rand(rator(lhs w)) and v = rand(lhs w) in
      SUBGOAL_THEN (mk_eq(u,v)) SUBST1_TAC) THENL
     [FIRST_ASSUM(MP_TAC o C AP_THM `W:A->bool` o check is_restr_eq) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_ASSUM(MP_TAC o SPEC `W:A->bool` o check
                  (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "group_isomorphism")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
        check (fun th -> is_comb(concl th) &&
          (try fst(dest_const(rator(rator(concl th)))) = "group_isomorphism"
           with Failure _ -> false))) THEN
      DISCH_THEN(fun th -> DISCH_TAC THEN
                 MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
    ASM_SIMP_TAC[];
      MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{g:(A->bool)->int |
                 (!W. W IN SL ==> g W IN group_carrier(integer_mod_group p)) /\
                                    (!W. ~(W IN SL) ==> g W = ARB)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FUNSPACE THEN
      ASM_REWRITE_TAC[FINITE_INTEGER_MOD_GROUP] THEN
      ASM_SMT_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION] THEN
      X_GEN_TAC `x:((num->A->A)->A)->bool` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `W:A->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(W:A->bool) IN
                  {W | prime_ideal
                   (ring_of_integers (subfield_generated (k:A ring) e)) W /\
                                      ~(W = {ring_0 (subfield_generated k e)})}`
    ASSUME_TAC THENL
    [UNDISCH_TAC `(W:A->bool) IN SL` THEN EXPAND_TAC "SL" THEN
     SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `W:A->bool` o check
                (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                      "group_isomorphism")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `W:A->bool` o check
                (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                      "group_homomorphism")) (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                      "local_galois_to_global")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o check is_infl_hom) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      (try mem (fst(dest_const(rator(rator(concl th)))))
       ["group_homomorphism"; "group_isomorphism"]
       with Failure _ -> false)))) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The finiteness of H^2(G_S, M), generic lemmas: devissage for finite       *)
(* modules of exponent p with trivial action, finite coinduced modules, and  *)
(* the coinduction step in degree 2.                                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_DEVISSAGE =
  let zhom = prove
   (`!(M:C group#(int->C->C)) (N:D group#(int->D->D)) f.
        module integer_ring M /\ module integer_ring N /\
        group_homomorphism (FST M,FST N) f
        ==> module_homomorphism integer_ring (M,N) f`,
    (* Library/modules.ml *)
    MATCH_ACCEPT_TAC MODULE_HOMOMORPHISM_INTEGER_RING) in
  let miso = prove
   (`!r (A:X group#(R->X->X)) (B:Y group#(R->Y->Y)) f.
        module_isomorphism r (A,B) f ==> group_isomorphism (FST A,FST B) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism; FST] THEN SIMP_TAC[]) in
  prove
   (`!G (top:K topology) (M:B group#(int->B->B)) (act:K->B->B)
    (P:C group#(int->C->C)) (actp:K->C->C) p n.
     profinite_group G top /\ prime p /\
     discrete_group_module integer_ring G top M act /\
     FINITE(group_carrier(FST M)) /\
     (!x. x IN group_carrier(FST M)
          ==> group_pow (FST M) x p = group_id(FST M)) /\
     (!g x. g IN group_carrier G /\ x IN group_carrier(FST M) ==>
      act g x = x) /\
     discrete_group_module integer_ring G top P actp /\
     group_carrier(FST P) HAS_SIZE p /\
     (!g x. g IN group_carrier G /\ x IN group_carrier(FST P)
            ==> actp g x = x) /\
     FINITE(group_carrier(FST(group_continuous_cohomology G top P actp n)))
     ==> FINITE(group_carrier(FST(group_continuous_cohomology G top M act n)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
       `!k X. X subgroup_of FST(M:B group#(int->B->B)) /\ CARD X = k
              ==> FINITE(group_carrier(FST(group_continuous_cohomology G top
                    (subgroup_generated (FST M) X,SND M) (act:K->B->B) n)))`
       MP_TAC THENL
       [ALL_TAC;
        DISCH_THEN(MP_TAC o SPECL
         [`CARD(group_carrier(FST(M:B group#(int->B->B))))`;
          `group_carrier(FST(M:B group#(int->B->B)))`]) THEN
        REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
        REWRITE_TAC[PAIR]] THEN
    SUBGOAL_THEN `module integer_ring (M:B group#(int->B->B))` ASSUME_TAC THENL
       [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
    SUBGOAL_THEN
       `!Z. Z subgroup_of FST(M:B group#(int->B->B))
            ==> group_submodule integer_ring G M (act:K->B->B) Z`
       ASSUME_TAC THENL
       [X_GEN_TAC `Z:B->bool` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[group_submodule; SUBMODULE_GEN] THEN CONJ_TAC THENL
         [MAP_EVERY X_GEN_TAC [`a:int`; `x:B`] THEN STRIP_TAC THEN
          SUBGOAL_THEN `(x:B) IN group_carrier(FST(M:B group#(int->B->B)))`
          ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
          FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_INTEGER_RING_UNIQUE
            (ONCE_REWRITE_RULE[GSYM PAIR] th)]) THEN
          ASM_SIMP_TAC[IN_SUBGROUP_ZPOW];
          MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
          SUBGOAL_THEN `(x:B) IN group_carrier(FST(M:B group#(int->B->B)))`
          ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `!Z. Z subgroup_of FST(M:B group#(int->B->B))
            ==> discrete_group_module integer_ring G top
                  (subgroup_generated (FST M) Z,SND M) (act:K->B->B)`
       ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC
        DISCRETE_GROUP_MODULE_GROUP_SUBMODULE THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      X_GEN_TAC `X:B->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `X = {group_id(FST(M:B group#(int->B->B)))}` THENL
     [UNDISCH_TAC `X = {group_id(FST(M:B group#(int->B->B)))}` THEN
      DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN
       `discrete_group_module integer_ring G top
         (subgroup_generated (FST(M:B group#(int->B->B)))
          {group_id(FST M)},SND M)
         (act:K->B->B)`
       ASSUME_TAC THENL
       [FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
          REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN NO_TAC) ORELSE
        ASM_MESON_TAC[TRIVIAL_SUBGROUP_OF];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:K group`; `top:K topology`;
         `(subgroup_generated (FST(M:B group#(int->B->B)))
           {group_id(FST M)},SND M)`;
         `act:K->B->B`; `n:num`]
         CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{RESTRICTION (group_tuples (G:K group) n)
                     (\t. group_id(FST(M:B group#(int->B->B))))}` THEN
      REWRITE_TAC[FINITE_SING] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `group_carrier(FST(group_cochains (G:K group)
         (subgroup_generated (FST(M:B group#(int->B->B)))
          {group_id(FST M)},SND M)
         n))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
        MATCH_MP_TAC SUBGROUP_GROUP_CONTINUOUS_COCYCLES THEN
        EXISTS_TAC `integer_ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:K group`;
         `(subgroup_generated (FST(M:B group#(int->B->B)))
           {group_id(FST M)},SND M)`;
         `n:num`] GROUP_COCHAINS) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module; group_module];
                      ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; FST] THEN
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; TRIVIAL_SUBGROUP_OF;
               IN_SING] THEN
      X_GEN_TAC `f:(num->K)->B` THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:num->K` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(f:(num->K)->B) IN EXTENSIONAL (group_tuples G n)` THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      SUBGOAL_THEN `FINITE(X:B->bool)` ASSUME_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
       `?Y. Y subgroup_of FST(M:B group#(int->B->B)) /\ Y PSUBSET X /\
            !Z. Z subgroup_of FST M /\ Y PSUBSET Z /\ Z SUBSET X ==> Z = X`
       STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `\m. ?Y. Y subgroup_of FST(M:B group#(int->B->B)) /\
                              Y PSUBSET X /\ CARD Y = m` num_MAX) THEN
        REWRITE_TAC[] THEN
        MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
        CONJ_TAC THENL
         [CONJ_TAC THENL
           [EXISTS_TAC `CARD{group_id(FST(M:B group#(int->B->B)))}` THEN
            EXISTS_TAC `{group_id(FST(M:B group#(int->B->B)))}` THEN
            REWRITE_TAC[TRIVIAL_SUBGROUP_OF; PSUBSET; SING_SUBSET] THEN
            ASM_SMT_TAC[subgroup_of];
            EXISTS_TAC `CARD(X:B->bool)` THEN X_GEN_TAC `m:num` THEN
            DISCH_THEN(X_CHOOSE_THEN `Y:B->bool` STRIP_ASSUME_TAC) THEN
            FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC CARD_SUBSET THEN
            ASM_SMT_TAC[PSUBSET]];
          DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
            (X_CHOOSE_THEN `Y:B->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
          EXISTS_TAC `Y:B->bool` THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `Z:B->bool` THEN STRIP_TAC THEN
          ASM_CASES_TAC `Z:B->bool = X` THEN ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `CARD(Z:B->bool)`) THEN
          ANTS_TAC THENL [EXISTS_TAC `Z:B->bool` THEN ASM_REWRITE_TAC[PSUBSET];
                          ALL_TAC] THEN
          MATCH_MP_TAC(ARITH_RULE `(a:num) < b ==> b <= a ==> F`) THEN
          UNDISCH_THEN `CARD(Y:B->bool) = m` (SUBST1_TAC o SYM) THEN
          MATCH_MP_TAC CARD_PSUBSET THEN ASM_SMT_TAC[FINITE_SUBSET]];
        ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group(FST(M:B group#(int->B->B)))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`FST(M:B group#(int->B->B))`;
                       `SND(M:B group#(int->B->B))`]
          MODULE_INTEGER_RING) THEN ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `group_carrier(subgroup_generated (FST(M:B group#(int->B->B))) X) = X /\
        (Y:B->bool) normal_subgroup_of subgroup_generated (FST M) X`
       STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
                     ABELIAN_SUBGROUP_GENERATED] THEN
        ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        ASM_SMT_TAC[PSUBSET];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `FINITE(group_carrier(quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)) /\
        prime(CARD(group_carrier(quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)))`
       STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subgroup_generated (FST(M:B group#(int->B->B))) X`;
                       `Y:B->bool`] MAXIMAL_PROPER_SUBGROUP_PRIME_INDEX) THEN
        ASM_SIMP_TAC[QUOTIENT_GROUP] THEN ANTS_TAC THENL
         [ASM_SMT_TAC[PSUBSET]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        X_GEN_TAC `h:B->bool` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `h subgroup_of subgroup_generated
                     (FST(M:B group#(int->B->B))) X` THEN
        ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `CARD(group_carrier(quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)) = p`
       ASSUME_TAC THENL
       [SUBGOAL_THEN
         `~(group_carrier(quotient_group
              (subgroup_generated (FST(M:B group#(int->B->B))) X) Y) SUBSET
            {group_id(quotient_group
              (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)})`
         MP_TAC THENL
         [DISCH_THEN(MP_TAC o MATCH_MP
                     (REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
          REWRITE_TAC[FINITE_SING; CARD_SING] THEN
          UNDISCH_TAC `prime(CARD(group_carrier(quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)))` THEN
          DISCH_THEN(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
          REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
          DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC)] THEN
    UNDISCH_TAC `c IN group_carrier(quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)` THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:B) IN group_carrier(FST(M:B group#(int->B->B)))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC `c = right_coset
                 (subgroup_generated (FST(M:B group#(int->B->B))) X) Y x` THEN
      DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN
       `group_carrier(quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y) =
        {right_coset (subgroup_generated (FST M) X) Y x | x | x IN X}`
       (fun th -> REWRITE_TAC[GSYM th] THEN ASSUME_TAC th) THENL
       [ASM_SIMP_TAC[QUOTIENT_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
       `right_coset (subgroup_generated (FST(M:B group#(int->B->B))) X) Y x IN
        group_carrier(quotient_group (subgroup_generated (FST M) X) Y)`
       ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
       `group_element_order (quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)
         (right_coset (subgroup_generated (FST M) X) Y x) divides p`
       MP_TAC THENL
       [FIRST_ASSUM(fun th ->
                    REWRITE_TAC[GSYM(MATCH_MP GROUP_POW_EQ_ID th)]) THEN
        ASM_SIMP_TAC[QUOTIENT_GROUP_POW] THEN
        ASM_SIMP_TAC[GROUP_POW_SUBGROUP_GENERATED; QUOTIENT_GROUP] THEN
        SUBGOAL_THEN `group_id(FST(M:B group#(int->B->B))) =
                      group_id(subgroup_generated (FST M) X)` SUBST1_TAC THENL
         [REWRITE_TAC[SUBGROUP_GENERATED]; ALL_TAC] THEN
        MATCH_MP_TAC RIGHT_COSET_ID THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[PSUBSET];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `~(group_element_order (quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)
         (right_coset (subgroup_generated (FST M) X) Y x) = 1)`
       ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
                    REWRITE_TAC[MATCH_MP GROUP_ELEMENT_ORDER_EQ_1 th]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
       `group_element_order (quotient_group
           (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)
         (right_coset (subgroup_generated (FST M) X) Y x) = p`
       ASSUME_TAC THENL [ASM_SMT_TAC[prime]; ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_group
                    (subgroup_generated (FST(M:B group#(int->B->B))) X) Y`;
                     `right_coset (subgroup_generated
                                   (FST(M:B group#(int->B->B))) X) Y x`]
        GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_PRIME_PRIME];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `group_image (subgroup_generated (FST(M:B group#(int->B->B))) Y,
                     subgroup_generated (FST M) X) (\x:B. x) = Y`
       ASSUME_TAC THENL
       [ASM_SIMP_TAC[group_image; IMAGE_ID;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:K group`;
       `(subgroup_generated (FST(M:B group#(int->B->B))) Y,SND M)`;
       `(subgroup_generated (FST(M:B group#(int->B->B))) X,SND M)`;
       `act:K->B->B`; `act:K->B->B`; `\x:B. x`]
         GROUP_MODULE_SHORT_EXACT_QUOTIENT) THEN
      ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
       [SUBGOAL_THEN
         `group_monomorphism (subgroup_generated (FST(M:B group#(int->B->B))) Y,
                              subgroup_generated (FST M) X) (\x:B. x)`
         ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_MONOMORPHISM_BETWEEN_SUBGROUPS THEN
          REWRITE_TAC[GROUP_MONOMORPHISM_ID; IMAGE_ID] THEN
          ASM_SMT_TAC[PSUBSET];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[module_monomorphism; group_module_homomorphism;
                        module_homomorphism] THEN
        ASM_SIMP_TAC[GROUP_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
        CONJ_TAC THEN MATCH_MP_TAC(MESON[discrete_group_module]
         `!r G (top:K topology) (N:B group#(int->B->B)) (act:K->B->B).
            discrete_group_module r G top N act ==> group_module r G
              N act`) THEN
        EXISTS_TAC `top:K topology` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC] THEN
    SUBGOAL_THEN
       `discrete_group_module integer_ring G top
         (quotient_module
          (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M) Y)
         (group_quotient_module_action (subgroup_generated (FST M) X,SND M) Y
            (act:K->B->B))`
       ASSUME_TAC THENL
       [MATCH_MP_TAC DISCRETE_GROUP_MODULE_QUOTIENT_MODULE THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[profinite_group];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `?f g. group_isomorphisms (FST(P:C group#(int->C->C)),
                FST(quotient_module
                    (subgroup_generated (FST(M:B group#(int->B->B))) X,
                                     SND M) Y)) (f,g)`
       STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM group_isomorphism; GSYM isomorphic_group] THEN
        MATCH_MP_TAC ISOMORPHIC_FINITE_CYCLIC_GROUPS THEN
        REWRITE_TAC[quotient_module] THEN
        UNDISCH_TAC `group_carrier(FST(P:C group#(int->C->C))) HAS_SIZE p` THEN
        REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `FINITE(group_carrier(FST(group_continuous_cohomology G top
         (quotient_module
          (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M) Y)
         (group_quotient_module_action (subgroup_generated (FST M) X,SND M) Y
            (act:K->B->B)) n)))`
       ASSUME_TAC THENL 
     [MP_TAC(ISPECL [`integer_ring`; `G:K group`; `top:K topology`;
          `G:K group`; `top:K topology`; `P:C group#(int->C->C)`;
          `actp:K->C->C`;
          `quotient_module
           (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M) Y`;
          `group_quotient_module_action
           (subgroup_generated (FST(M:B group#(int->B->B))) X,
             SND M) Y (act:K->B->B)`;
          `\x:K. x`; `\x:K. x`; `f:C->B->bool`; `g:(B->bool)->C`; `n:num`]
          GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM) THEN
      ANTS_TAC THENL 
       [UNDISCH_TAC `group_isomorphisms (FST(P:C group#(int->C->C)),
                FST(quotient_module
                    (subgroup_generated (FST(M:B group#(int->B->B))) X,
                                     SND M) Y)) (f,g)` THEN
      REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
      SUBGOAL_THEN
       `module integer_ring (P:C group#(int->C->C)) /\
        module integer_ring
         (quotient_module
          (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M) Y)`
       STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
      ASM_SIMP_TAC[zhom] THEN
      MAP_EVERY X_GEN_TAC [`h:K`; `z:C`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
       `(f:C->B->bool) z IN group_carrier(quotient_group
          (subgroup_generated (FST(M:B group#(int->B->B))) X) Y)`
       MP_TAC THENL
       [UNDISCH_TAC `group_homomorphism (FST(P:C group#(int->C->C)),
            FST(quotient_module
                (subgroup_generated (FST(M:B group#(int->B->B))) X,
                                 SND M) Y)) f` THEN
        REWRITE_TAC[quotient_module; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:K group`;
        `(subgroup_generated (FST(M:B group#(int->B->B))) X,SND M)`;
        `act:K->B->B`; `Y:B->bool`; `h:K`; `y:B`]
          GROUP_QUOTIENT_MODULE_ACTION) THEN
      ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        DISCH_THEN(MP_TAC o MATCH_MP miso) THEN
      REWRITE_TAC[GROUP_ISOMORPHISM] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
       `FINITE(group_carrier(FST(group_continuous_cohomology G top
         (subgroup_generated (FST(M:B group#(int->B->B))) Y,SND M)
           (act:K->B->B) n)))`
       ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `CARD(Y:B->bool)`) THEN ANTS_TAC THENL
         [UNDISCH_THEN `CARD(X:B->bool) = k` (SUBST1_TAC o SYM) THEN
          MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[];
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `group_module_homomorphism integer_ring G
         ((subgroup_generated (FST(M:B group#(int->B->B))) Y,SND M),
          (subgroup_generated (FST M) X,SND M)) (act:K->B->B,act) (\x:B. x)`
       ASSUME_TAC THENL
       [SUBGOAL_THEN
         `group_monomorphism (subgroup_generated (FST(M:B group#(int->B->B))) Y,
                              subgroup_generated (FST M) X) (\x:B. x)`
         ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_MONOMORPHISM_BETWEEN_SUBGROUPS THEN
          REWRITE_TAC[GROUP_MONOMORPHISM_ID; IMAGE_ID] THEN
          ASM_SMT_TAC[PSUBSET];
          ALL_TAC] THEN
        ASM_SIMP_TAC[group_module_homomorphism; module_homomorphism;
                     GROUP_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:K group`; `top:K topology`;
        `(subgroup_generated (FST(M:B group#(int->B->B))) Y,SND M)`;
        `act:K->B->B`;
        `(subgroup_generated (FST(M:B group#(int->B->B))) X,SND M)`;
        `act:K->B->B`;
        `quotient_module
         (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M) Y`;
        `group_quotient_module_action
         (subgroup_generated (FST(M:B group#(int->B->B))) X,
           SND M) Y (act:K->B->B)`;
        `\x:B. x`; `right_coset
                    (subgroup_generated (FST(M:B group#(int->B->B))) X) Y`]
        GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[PSUBSET]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
      REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
       [`FST(group_continuous_cohomology G top
           (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M)
             (act:K->B->B) n)`;
        `FST(group_continuous_cohomology G top
           (quotient_module
            (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M) Y)
           (group_quotient_module_action (subgroup_generated (FST M) X,SND M) Y
              (act:K->B->B)) n)`;
        `group_continuous_cohomology_map G top
           (quotient_module
            (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M) Y)
           (group_quotient_module_action (subgroup_generated (FST M) X,SND M) Y
              (act:K->B->B)) n (right_coset (subgroup_generated (FST M) X) Y)`]
       FINITE_GROUP_KERNEL_IMAGE) THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
        EXISTS_TAC `integer_ring` THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
          is_eq(concl th) &&
            (try fst(dest_const(fst(strip_comb(rand(concl th))))) =
                                  "group_kernel" with Failure _ -> false))) THEN
        REWRITE_TAC[group_image] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier(FST(group_continuous_cohomology G top
           (quotient_module
            (subgroup_generated (FST(M:B group#(int->B->B))) X,SND M) Y)
           (group_quotient_module_action (subgroup_generated (FST M) X,SND M) Y
              (act:K->B->B)) n))` THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o
                      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
          check (fun th -> can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "right_coset")) (concl th) &&
            (try fst(dest_const(fst(strip_comb(concl th)))) =
             "module_homomorphism"
             with Failure _ -> false))) THEN
        SIMP_TAC[group_homomorphism]]]);;

let FINITE_GROUP_CONTINUOUS_COHOMOLOGY_2_COINDUCED = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) h p.
     profinite_group G top /\ prime p /\ p_finiteness_condition p G top /\
     h subgroup_of G /\ open_in top h /\
     discrete_group_module r G top M act /\ FINITE(group_carrier(FST M)) /\
     (!x. x IN group_carrier(FST M) ==> group_pow (FST M) x p =
      group_id(FST M)) /\
     FINITE(group_carrier(FST(group_continuous_cohomology G top
              (group_coinduced G h M act) (group_coinduced_action G) 2)))
     ==> FINITE(group_carrier(FST(group_continuous_cohomology G top M act 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `h:K->bool`] GROUP_COINDUCED_EMBEDDING_SUBGROUP) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; STRIP_TAC] THEN
  SUBGOAL_THEN
     `discrete_group_module (r:A ring) G (top:K topology)
        (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
        (group_coinduced_action G)`
     ASSUME_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DISCRETE_GROUP_MODULE_SUBGROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `module_monomorphism (r:A ring)
        (M:B group#(A->B->B),group_coinduced G h M (act:K->B->B))
        (group_coinduced_embedding G act)`
     ASSUME_TAC THENL
     [REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[group_module_homomorphism];
        MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP th
          (ASSUME `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))`))]) THEN
        FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP th
          (ASSUME `(y:B) IN group_carrier(FST(M:B group#(A->B->B)))`))]) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B)`;
                   `act:K->B->B`; `group_coinduced_action
                                   (G:K group):K->(K->B)->K->B`;
                   `group_coinduced_embedding G (act:K->B->B)`]
      GROUP_MODULE_SHORT_EXACT_QUOTIENT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; STRIP_TAC] THEN
  SUBGOAL_THEN
     `discrete_group_module (r:A ring) G (top:K topology)
       (quotient_module
        (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act)))
       (group_quotient_module_action (group_coinduced G h M act)
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act))
         (group_coinduced_action G))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_QUOTIENT_MODULE THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[profinite_group];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `FINITE(group_carrier(FST(group_coinduced G h (M:B group#(A->B->B))
                                                (act:K->B->B))))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_GROUP_COINDUCED THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:K group`; `h:K->bool`] CARD_EQ_LEFT_RIGHT_COSETS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP CARD_FINITE_CONG) THEN
      MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
      EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `(group_image (FST M,FST(group_coinduced G h (M:B group#(A->B->B))
                                             (act:K->B->B)))
                   (group_coinduced_embedding G act)) normal_subgroup_of
      FST(group_coinduced G h M act)`
     ASSUME_TAC THENL
     [MATCH_MP_TAC(MESON[ABELIAN_GROUP_NORMAL_SUBGROUP]
       `!G (s:(K->B)->bool). abelian_group G /\ s subgroup_of G
                             ==> s normal_subgroup_of G`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MODULE_IMP_ABELIAN_GROUP THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `G:K group`;
                              `group_coinduced_action
                               (G:K group):K->(K->B)->K->B`] THEN
        ASM_SMT_TAC[discrete_group_module];
        ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP]];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `FINITE(group_carrier(FST(quotient_module
         (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act)))))`
     ASSUME_TAC THENL
     [REWRITE_TAC[QUOTIENT_MODULE_ALT] THEN MATCH_MP_TAC
      FINITE_QUOTIENT_GROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!c. c IN group_carrier(FST(quotient_module
         (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act))))
          ==> group_pow (FST(quotient_module (group_coinduced G h M act)
                (group_image (FST M,FST(group_coinduced G h M act))
                             (group_coinduced_embedding G act)))) c p =
              group_id(FST(quotient_module (group_coinduced G h M act)
                (group_image (FST M,FST(group_coinduced G h M act))
                             (group_coinduced_embedding G act))))`
     ASSUME_TAC THENL
     [REWRITE_TAC[QUOTIENT_MODULE_ALT] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_POW] THEN
  SUBGOAL_THEN
     `group_pow (FST(group_coinduced G h (M:B group#(A->B->B))
                     (act:K->B->B))) f p =
      group_id(FST(group_coinduced G h M act))`
     SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`;
                     `h:K->bool`] GROUP_COINDUCED) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `(f:K->B) IN group_carrier(FST(group_coinduced G h
                     (M:B group#(A->B->B)) (act:K->B->B)))` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
      REWRITE_TAC[group_coinduced; GROUP_POW_SUBGROUP_GENERATED;
                  GROUP_POW_PRODUCT_GROUP] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RIGHT_COSET_ID THEN
      ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET]];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `FINITE(group_carrier(FST(group_continuous_cohomology G top
       (quotient_module
        (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act)))
       (group_quotient_module_action (group_coinduced G h M act)
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act))
         (group_coinduced_action G)) 1)))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `p:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
      `M:B group#(A->B->B)`; `act:K->B->B`;
      `group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B)`;
      `group_coinduced_action (G:K group):K->(K->B)->K->B`;
      `quotient_module (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act))`;
      `group_quotient_module_action (group_coinduced G h (M:B group#(A->B->B))
                                                     (act:K->B->B))
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act))
         (group_coinduced_action G)`;
      `group_coinduced_embedding G (act:K->B->B)`;
      `right_coset (FST(group_coinduced G h (M:B group#(A->B->B))
                        (act:K->B->B)))
         (group_image (FST M,FST(group_coinduced G h M act))
                      (group_coinduced_embedding G act))`]
      GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONV_RULE NUM_REDUCE_CONV o SPEC `1` o
               CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
     [`FST(group_continuous_cohomology G top (M:B group#(A->B->B))
           (act:K->B->B) 2)`;
      `FST(group_continuous_cohomology G top
         (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
         (group_coinduced_action G) 2)`;
      `group_continuous_cohomology_map G top
         (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
         (group_coinduced_action G) 2 (group_coinduced_embedding G act)`]
     FINITE_GROUP_KERNEL_IMAGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_eq(concl th) &&
          (try fst(dest_const(fst(strip_comb(rand(concl th))))) =
                                "group_kernel" with Failure _ -> false))) THEN
      GEN_REWRITE_TAC RAND_CONV [group_image] THEN MATCH_MP_TAC
        FINITE_IMAGE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(group_continuous_cohomology G top
         (group_coinduced G h (M:B group#(A->B->B)) (act:K->B->B))
         (group_coinduced_action G) 2))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o
                    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_coinduced_embedding")) (concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) =
           "module_homomorphism"
           with Failure _ -> false) &&
          can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_continuous_cohomology_map"))
            (concl th))) THEN
      SIMP_TAC[group_homomorphism]]);;

(* ------------------------------------------------------------------------- *)
(* The finiteness of H^2(G_S, M): mu_p in Q_S, a trivializing level, the     *)
(* local data of CFT_BRAUER_RECIPROCITY at every prime (H^2(G_S,M) is        *)
(* finite: FLT/gseuler.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_UNIT_GROUP = prove
 (`!(k:A ring) S p.
     ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\ prime p /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
                     {ring_of_num k p} IN S
     ==> group_carrier(FST(kummer_roots
           (unit_group(subfield_generated k
              (maximal_unramified_outside
               (subfield_generated k {},k) I S)),
            \n x. group_zpow (unit_group(subfield_generated k
              (maximal_unramified_outside
               (subfield_generated k {},k) I S))) x n)
           p)) =
         {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k}`,
  REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
                     MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated k
         (maximal_unramified_outside (subfield_generated k {},k) I S)) =
        maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I S /\
      field(subfield_generated k
         (maximal_unramified_outside (subfield_generated k {},k) I S))`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   FIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
  REWRITE_TAC[kummer_roots; FST] THEN
    MP_TAC(ISPECL
     [`unit_group(subfield_generated k
         (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I
            (S:(A->bool)->bool)))`;
      `p:num`] ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
    SIMP_TAC[ABELIAN_UNIT_GROUP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_GROUP_KERNEL) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    REWRITE_TAC[group_kernel] THEN
    ASM_SIMP_TAC[UNIT_GROUP_POW; RING_POW_SUBFIELD_GENERATED; UNIT_GROUP;
                 CONJUNCT2 SUBFIELD_GENERATED; FIELD_UNIT; IN_ELIM_THM] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[subfield_of; subring_of; SUBSET];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
        MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN
        ASM_REWRITE_TAC[EXP_1; ARITH_EQ];
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ring_pow k (ring_0 k:A) p = ring_1 k` THEN
        ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ] THEN
        ASM_MESON_TAC[FIELD_NONTRIVIAL]]]);;

let MAXIMAL_UNRAMIFIED_OUTSIDE_TRIVIALIZING_LEVEL = prove
 (`!(qb:A ring) S (r:R ring) (M:X group#(R->X->X)) act p.
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\ prime p /\
     ideal_generated (ring_of_integers(subfield_generated qb {}))
                     {ring_of_num qb p} IN S /\
     discrete_group_module r
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I S)) I)
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I S)) I) M act /\
     FINITE(group_carrier(FST M))
     ==> ?e. e IN finite_galois_subfields(subfield_generated qb {},qb) I /\
             e SUBSET maximal_unramified_outside
                        (subfield_generated qb {},qb) I S /\
             {z | z IN ring_carrier qb /\ ring_pow qb z p = ring_1
              qb} SUBSET e /\
             !g x. g IN group_carrier(galois_group(subfield_generated qb e,
                          subfield_generated qb (maximal_unramified_outside
                            (subfield_generated qb {},qb) I S)) I) /\
                   x IN group_carrier(FST M)
                   ==> act g x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  SUBGOAL_THEN
     `INTERS {group_stabilizer
               (galois_group(subfield_generated qb {},
                  subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I S)) I)
               (act:(A->A)->X->X) x | x | x IN
                 group_carrier(FST(M:X group#(R->X->X)))}
      subgroup_of
      galois_group(subfield_generated qb {},
        subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I S)) I /\
      open_in
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I S)) I)
       (INTERS {group_stabilizer
               (galois_group(subfield_generated qb {},
                  subfield_generated qb (maximal_unramified_outside
                    (subfield_generated qb {},qb) I S)) I)
               (act:(A->A)->X->X) x | x | x IN
                 group_carrier(FST(M:X group#(R->X->X)))})`
     STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `~(group_carrier(FST(M:X group#(R->X->X))) = {})`
      ASSUME_TAC THENL
       [MESON_TAC[GROUP_ID; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [discrete_group_module] o
                  check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "discrete_group_module"
        with Failure _ -> false)) THEN
      REWRITE_TAC[group_module] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_INTERS THEN
        REWRITE_TAC[FORALL_IN_GSPEC; SET_RULE
                    `{(f:X->(A->A)->bool) x | x IN s} = {} <=> s = {}`] THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
        EXISTS_TAC `group_carrier(FST(M:X group#(R->X->X)))` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC OPEN_IN_INTERS THEN
        REWRITE_TAC[FORALL_IN_GSPEC; SET_RULE
                    `{(f:X->(A->A)->bool) x | x IN s} = {} <=> s = {}`] THEN
        ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]];
      ALL_TAC] THEN
  SUBGOAL_THEN `field(qb:A ring) /\
                number_field(subfield_generated (qb:A ring) {})`
     STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`;
                   `S:(A->bool)->bool`;
     `INTERS {group_stabilizer
               (galois_group(subfield_generated qb {},
                  subfield_generated qb (maximal_unramified_outside
                    (subfield_generated (qb:A ring) {},qb) I S)) I)
               (act:(A->A)->X->X) x | x | x IN
                 group_carrier(FST(M:X group#(R->X->X)))}`]
     OPEN_IN_KRULL_TOPOLOGY_UNRAMIFIED_OUTSIDE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field_extension(subfield_generated (qb:A ring) {},qb) I`
     ASSUME_TAC THENL [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `e1:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_SUPERSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
      EXISTS_TAC `subfield_generated (qb:A ring) {}` THEN
      EXISTS_TAC `I:A->A` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `e3:A->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`;
                   `S:(A->bool)->bool`;
                   `{z | z IN ring_carrier qb /\ ring_pow (qb:A ring) z p =
                     ring_1 qb}`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_POW_EQ_FINITE THEN ASM_SMT_TAC[PRIME_0];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
        STRIP_TAC THEN
        MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
        MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN
        ASM_REWRITE_TAC[EXP_1; ARITH_EQ]];
      DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(e2:A->bool) SUBSET maximal_unramified_outside
                    (subfield_generated (qb:A ring) {},qb) I S`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                     `qb:A ring`;
                     `S:(A->bool)->bool`; `e2:A->bool`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `e3:A->bool`; `e2:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `x:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(g:A->A) IN INTERS {group_stabilizer
               (galois_group(subfield_generated qb {},
                  subfield_generated qb (maximal_unramified_outside
                    (subfield_generated (qb:A ring) {},qb) I S)) I)
               (act:(A->A)->X->X) x | x | x IN
                 group_carrier(FST(M:X group#(R->X->X)))}`
     MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "INTERS"
         with Failure _ -> false))) THEN
      MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `subfield_generated (qb:A ring) e1`;
                     `subfield_generated (qb:A ring) e`;
                     `subfield_generated qb (maximal_unramified_outside
                        (subfield_generated (qb:A ring) {},qb) I S)`]
        GALOIS_GROUP_ANTIMONO) THEN
      REWRITE_TAC[IMAGE_I] THEN ANTS_TAC THENL
       [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[]; ALL_TAC] THEN
      ASM SET_TAC[];
      REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; group_stabilizer] THEN
      DISCH_THEN(MP_TAC o SPEC `x:X`) THEN ASM_SIMP_TAC[]]);;

let QBAR_PADIC_EMBEDDING_LOCAL_BRAUER_INVARIANTS =
  let lbw = ISPECL
   [`p:num`; `(q:(A->bool)->num) W`;
    `(c:(A->bool)->(((num->int->bool)#(num->int->bool)->bool)#num) ring) W`;
    `(hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->
          ((num->int->bool)#(num->int->bool)->bool)#num) W`;
    `IMAGE ((hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->
          ((num->int->bool)#(num->int->bool)->bool)#num) W)
       (ring_carrier(padic_number_field ((q:(A->bool)->num) W))) UNION
     IMAGE ((j:(A->bool)->A->((num->int->bool)#(num->int->bool)->bool)#num) W)
       (e:A->bool)`]
   LOCAL_BRAUER_INVARIANTS_KUMMER_ROOTS in
  prove
   (`!p (k:A ring) e.
     prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     e subfield_of k /\ number_field(subfield_generated k e)
     ==> ?q (c:(A->bool)->(((num->int->bool)#(num->int->bool)->bool)#num) ring)
       hq j f.
    (!W. W IN {W | prime_ideal (ring_of_integers (subfield_generated k e)) W /\
               ~(W = {ring_0 (subfield_generated k e)})}
         ==> prime (q W) /\ ring_of_num k (q W) IN W /\
             algebraic_extension(padic_number_field (q W),c W) (hq W) /\
             algebraically_closed_field (c W) /\
             ring_monomorphism(k,c W) (j W) /\
             W = {x | x IN ring_carrier(ring_of_integers
                                        (subfield_generated k e)) /\
                      (x = ring_0 k \/
                       ~integral_element (padic_integer_ring (q W),c W)
                         (hq W o padic_integer_inclusion (q W))
                         (ring_inv (c W) (j W x)))} /\
             group_isomorphism((FST(group_continuous_cohomology
                                    (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I) (krull_topology((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (kummer_roots (unit_group (c W),\n x. group_zpow
                                (unit_group (c W)) x n) p) (\f x. f x) 2)),
               integer_mod_group p) (f W) /\
             (!N t s z.
                 0 < N /\ extension_degree((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),(subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)}))) I = p /\
                 t IN ring_carrier (subring_generated (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e))
              {x | integral_element
               (padic_integer_ring (q W),(subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)))
                    (hq W o padic_integer_inclusion (q W)) x}) /\
                 maximal_ideal (subring_generated (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e))
              {x | integral_element
               (padic_integer_ring (q W),(subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)))
                    (hq W o padic_integer_inclusion (q W)) x})
                      (ideal_generated
                       (subring_generated (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e))
              {x | integral_element
               (padic_integer_ring (q W),(subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)))
                    (hq W o padic_integer_inclusion (q W)) x}) {t}) /\
                 s IN group_carrier
                   (quotient_group (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),
                    c W) I))) /\
                 (!g x. g IN s /\ x IN ring_carrier (c W) /\
                        ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)
                        ==> g x = ring_pow (c W) x
                                   (CARD(ring_carrier(quotient_ring
                                                      (subring_generated
                                                       (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e))
              {x | integral_element
               (padic_integer_ring (q W),(subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)))
                    (hq W o padic_integer_inclusion (q W)) x})
                                          (ideal_generated
                                           (subring_generated
                                            (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e))
              {x | integral_element
               (padic_integer_ring (q W),(subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)))
                    (hq W o padic_integer_inclusion (q W)) x}) {t}))))) /\
                 z IN group_carrier
                   (FST(group_continuous_cohomology
                        (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I) (krull_topology((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (kummer_roots (unit_group (c W),\n x. group_zpow
                                (unit_group (c W)) x n) p) (\f x. f x) 2)) /\
                 group_continuous_cohomology_map
                   (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I) (krull_topology((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                 (\f x. f x) 2
                   (\x:((num->int->bool)#(num->int->bool)->bool)#num. x) z =
                 group_continuous_inflation
                   (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I) (krull_topology((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I))
                      (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                      (\f x. f x) 2
                   (right_coset
                     (subgroup_generated
                      (FST(group_cochains
                           (quotient_group (galois_group((subfield_generated
                                                          (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I)))
                      (subgroup_generated (unit_group (c W))
                (group_invariants
                  (subgroup_generated (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I)))
                  (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c W)) x n) 2))
                       (group_cocycles (quotient_group
                                        (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I)))
                      (subgroup_generated (unit_group (c W))
                (group_invariants
                  (subgroup_generated (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I)))
                  (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c W)) x n)
                         (group_quotient_action (\f x. f x)) 2))
                     (group_coboundaries
                      (quotient_group (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I)))
                      (subgroup_generated (unit_group (c W))
                (group_invariants
                  (subgroup_generated (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I)))
                  (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c W)) x n)
                       (group_quotient_action (\f x. f x)) 2)
                     (group_carry_cocycle
                      (quotient_group (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I)))
                      (subgroup_generated (unit_group (c W))
                (group_invariants
                  (subgroup_generated (galois_group((subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)),c W) I)
                 (group_carrier(galois_group((subfield_generated (c W)
              (ring_carrier (subfield_generated (c W)
              (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
               IMAGE (j W) e)) UNION
               {x | x IN ring_carrier (c W) /\
                    ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W) I)))
                  (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c W)) x n) s t))
                 ==> f W z = &1))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`]
           QBAR_PADIC_EMBEDDING_PRIME_IDEALS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:(A->bool)->num` (X_CHOOSE_THEN
        `c:(A->bool)->(((num->int->bool)#(num->int->bool)->bool)#num) ring`
        (X_CHOOSE_THEN
          `hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->
              ((num->int->bool)#(num->int->bool)->bool)#num`
          (X_CHOOSE_THEN
           `j:(A->bool)->A->((num->int->bool)#(num->int->bool)->bool)#num`
            (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
      MAP_EVERY EXISTS_TAC
       [`q:(A->bool)->num`;
        `c:(A->bool)->(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
        `hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->
              ((num->int->bool)#(num->int->bool)->bool)#num`;
        `j:(A->bool)->A->((num->int->bool)#(num->int->bool)->bool)#num`] THEN
    SUBGOAL_THEN
       (mk_forall(`W:A->bool`,
          mk_imp(`(W:A->bool) IN
                  {W | prime_ideal
                   (ring_of_integers (subfield_generated k e)) W /\
                                      ~(W = {ring_0 (subfield_generated
                                                     (k:A ring) e)})}`,
                 rand(concl lbw))))
       MP_TAC THENL
       [X_GEN_TAC `W:A->bool` THEN DISCH_TAC THEN MP_TAC lbw THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `W:A->bool`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [MATCH_MP_TAC PADIC_NUMBER_FIELD_COMPOSITUM_FINITE_EXTENSION THEN
          EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
          SIMP_TAC[]];
        ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `W:A->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `W:A->bool`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `W:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* inj_m at p^m: Kummer capitulation in Q_S, crossed homomorphisms into      *)
(* the p^m-th powers of Q_S^x are cohomologous to S-unit valued ones, and    *)
(* H^2(G_S(L),E)[p^m] -> H^2(G_S(L),Q_S^x) is injective.                     *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_UNRAMIFIED_OUTSIDE_KUMMER_CAPITULATION = prove
 (`!p a (k:A ring) (S:(A->bool)->bool) e D alpha.
   prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
   galois_extension(subfield_generated k {},k) I /\
   (!s. s IN S
        ==> prime_ideal (ring_of_integers
                         (subfield_generated k {})) s /\
            ~(s = {ring_0 k})) /\
   ideal_generated (ring_of_integers (subfield_generated k {}))
                   {ring_of_num k p} IN S /\
   e subfield_of k /\ number_field(subfield_generated k e) /\
   e SUBSET maximal_unramified_outside
     (subfield_generated k {},k) I S /\
   alpha IN e /\ ~(alpha = ring_0 k) /\
   (!P. prime_ideal (ring_of_integers(subfield_generated k e)) P /\
        ~(P = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET P)
        ==> dedekind_valuation (ring_of_integers(subfield_generated k e),
                                subfield_generated k e) I P alpha =
            &(p EXP a) * dest_frag D P)
   ==> ?lm e'.
         e' IN finite_galois_subfields(subfield_generated k {},k) I /\
         e' SUBSET maximal_unramified_outside
                     (subfield_generated k {},k) I S /\
         e SUBSET e' /\ lm IN e' /\ ~(lm = ring_0 k) /\
         ring_pow k lm (p EXP a) = alpha /\
         !e3 Q3. e3 subfield_of k /\ number_field(subfield_generated k e3) /\
                 e3 SUBSET maximal_unramified_outside
                             (subfield_generated k {},k) I S /\
                 e' SUBSET e3 /\
                 prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
                 ~(Q3 = {ring_0 k}) /\ ~(?s. s IN S /\ s SUBSET Q3)
                 ==> dedekind_valuation
                       (ring_of_integers(subfield_generated k e3),
                        subfield_generated k e3) I Q3 lm =
                     dest_frag D
                       {y | y IN ring_carrier
                                   (ring_of_integers(subfield_generated k e)) /\
                            y IN Q3}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `~(p EXP a = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:A`; `p EXP a`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[subfield_of; subring_of; SUBSET]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `lm:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e0:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
     `!e3 Q3. e3 subfield_of k /\ number_field(subfield_generated k e3) /\
              (e:A->bool) SUBSET e3 /\
              prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
              ~(Q3 = {ring_0 k}) /\
                ~(?s. s IN (S:(A->bool)->bool) /\ s SUBSET Q3)
              ==> prime_ideal (ring_of_integers(subfield_generated k e))
                    {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                            e)) /\
                         y IN Q3} /\
                  ~({y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                            e)) /\
                         y IN Q3} = {ring_0 k}) /\
                  ~(?s. s IN S /\
                        s SUBSET {y | y IN ring_carrier(ring_of_integers
                                         (subfield_generated k e)) /\ y IN Q3})`
     ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`e3:A->bool`; `Q3:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `field(subfield_generated (k:A ring) e) /\
                    ring_homomorphism(subfield_generated k e,
                                      subfield_generated k e3)
                      (I:A->A)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
        MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
        MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
        ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; IMAGE_I] THEN
        ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) e3`;
                     `I:A->A`; `Q3:A->bool`]
                       RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
        REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) e3`;
                     `I:A->A`; `P:A->bool`; `Q3:A->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[I_THM; CONJUNCT2 SUBFIELD_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(?s. s IN (S:(A->bool)->bool) /\ s SUBSET Q3)` THEN
      UNDISCH_TAC `IMAGE (I:A->A) P SUBSET Q3` THEN
      REWRITE_TAC[IMAGE_I] THEN SET_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!e3 Q3. e3 subfield_of k /\ number_field(subfield_generated k e3) /\
              e3 SUBSET maximal_unramified_outside
                          (subfield_generated (k:A ring) {},k) I S /\
              (e:A->bool) SUBSET e3 /\
              prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
              ~(Q3 = {ring_0 k}) /\
                ~(?s. s IN (S:(A->bool)->bool) /\ s SUBSET Q3)
              ==> dedekind_valuation (ring_of_integers(subfield_generated k e3),
                                      subfield_generated k e3) I Q3 alpha =
                  &(p EXP a) *
                  dest_frag D
                    {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                            e)) /\
                         y IN Q3}`
     ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`e3:A->bool`; `Q3:A->bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `e3:A->bool`;
                     `Q3:A->bool`; `alpha:A`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_DEDEKIND_VALUATION_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `alpha:A`)) (concl th) &&
        can (find_term ((=) `D:(A->bool)frag`)) (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`e3:A->bool`; `Q3:A->bool`]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `(e0:A->bool) subfield_of k /\ number_field(subfield_generated k e0)`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(e0:A->bool) IN finite_galois_subfields
                     (subfield_generated (k:A ring) {},k) I` THEN
      REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
      MAP_EVERY EXISTS_TAC
        [`subfield_generated (k:A ring) {}`; `I:A->A`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `a:num`; `k:A ring`; `S:(A->bool)->bool`;
                 `e0:A->bool`;
                   `alpha:A`; `lm:A`] QBAR_KUMMER_ROOT_DIVIDES) THEN
    ANTS_TAC THENL 
     [ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `Q0:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e0:A->bool`; `Q0:A->bool`] o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `alpha:A`)) (concl th) &&
      can (find_term ((=) `p EXP a`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_var t) = "e3" with Failure _ ->
                      false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e0:A->bool`; `e2:A->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_UPPER_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`lm:A`; `e1:A->bool`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM SET_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~(alpha = ring_0(k:A ring))` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_pow k (lm:A) (p EXP a) = alpha`)) THEN
      ASM_SIMP_TAC[RING_POW_ZERO];
      ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e3:A->bool`; `Q3:A->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[INT_EQ_MUL_LCANCEL]
     `!c x y:int. ~(c = &0) /\ c * x = c * y ==> x = y`) THEN
    EXISTS_TAC `&(p EXP a):int` THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    SUBGOAL_THEN `(lm:A) IN e3` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) e3`; `Q3:A->bool`;
                 `lm:A`; `p EXP a`]
      NUMBER_FIELD_VALUATION_POW) THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; CONJUNCT2
                 SUBFIELD_GENERATED;
                 RING_POW_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(alpha = ring_0(k:A ring))` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_pow k (lm:A) (p EXP a) = alpha`)) THEN
      ASM_SIMP_TAC[RING_POW_ZERO];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e3:A->bool`; `Q3:A->bool`] o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `alpha:A`)) (concl th) &&
      can (find_term ((=) `p EXP a`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_var t) = "e3" with Failure _ ->
                      false)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SIMP_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_COHOMOLOGOUS_S_UNITS = prove
 (`!p m (k:A ring) S K OS e c.
    prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
    galois_extension(subfield_generated k {},k) I /\
    (!s. s IN S
         ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers(subfield_generated k {}))
                    {ring_of_num k p} IN S /\
    K = maximal_unramified_outside (subfield_generated k {},k) I S /\
    OS = {x | ?e'. e' IN finite_galois_subfields
                           (subfield_generated k {},k) I /\
                   e' SUBSET K /\
                   x IN group_carrier(s_unit_group (subfield_generated k e')
                     {P | prime_ideal
                            (ring_of_integers(subfield_generated k e')) P /\
                          ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})} /\
    e subfield_of k /\ number_field(subfield_generated k e) /\ e SUBSET K /\
    c IN continuous_crossed_homomorphisms
          (galois_group(subfield_generated k e,subfield_generated k K) I)
          (krull_topology(subfield_generated k e,subfield_generated k K) I)
          (kummer_powers
            (unit_group(subfield_generated k K),
             \n x. group_zpow (unit_group(subfield_generated k K)) x n)
            (p EXP m))
          (\f x. f x)
    ==> ?c'. c' IN continuous_crossed_homomorphisms
                 (galois_group(subfield_generated k e,subfield_generated k K) I)
                 (krull_topology(subfield_generated k e,
                                 subfield_generated k K) I)
                 (subgroup_generated (unit_group(subfield_generated k K)) OS,
                  \n x. group_zpow (unit_group(subfield_generated k K)) x n)
                 (\f x. f x) /\
             group_div
               (FST(product_module
                  (group_carrier(galois_group(subfield_generated k e,
                                              subfield_generated k K) I))
                  (\g. kummer_powers
                         (unit_group(subfield_generated k K),
                          \n x. group_zpow (unit_group(subfield_generated k K))
                                 x n)
                         (p EXP m))))
               c (RESTRICTION
                    (group_carrier(galois_group(subfield_generated k e,
                                                subfield_generated k K) I))
                    ((\x. x) o c')) IN
             principal_crossed_homomorphisms
               (galois_group(subfield_generated k e,subfield_generated k K) I)
               (kummer_powers
                  (unit_group(subfield_generated k K),
                   \n x. group_zpow (unit_group(subfield_generated k K)) x n)
                  (p EXP m))
               (\f x. f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "K")) THEN
  SUBGOAL_THEN
   `!s. s IN S
        ==> prime_ideal (ring_of_integers(subfield_generated (k:A ring) {})) s`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `S:(A->bool)->bool`; `p EXP m`; `e:A->bool`;
                `c:(A->A)->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `e1:A->bool`
    (X_CHOOSE_THEN `D:(A->bool)frag` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) e`; `p:num`; `m:num`;
                 `D:(A->bool)frag`] DIVISOR_CLASS_PPART_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated k e) = (e:A->bool) /\
                ring_0(subfield_generated k e) = ring_0 k`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`D1:(A->bool)frag`; `Dy:(A->bool)frag`; `alpha:A`;
                       `a:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `a:num`; `k:A ring`; `S:(A->bool)->bool`;
                 `e:A->bool`; `Dy:(A->bool)frag`; `alpha:A`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE_KUMMER_CAPITULATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lm:A` (X_CHOOSE_THEN `e2:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
     `!e3 Q3. e3 subfield_of k /\ number_field(subfield_generated k e3) /\
              (e:A->bool) SUBSET e3 /\
              prime_ideal (ring_of_integers(subfield_generated k e3)) Q3 /\
              ~(Q3 = {ring_0 k}) /\
                ~(?s. s IN (S:(A->bool)->bool) /\ s SUBSET Q3)
              ==> prime_ideal (ring_of_integers(subfield_generated k e))
                    {y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                            e)) /\
                         y IN Q3} /\
                  ~({y | y IN ring_carrier(ring_of_integers(subfield_generated k
                                                            e)) /\
                         y IN Q3} = {ring_0 k})`
     ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`e3:A->bool`; `Q3:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `field(subfield_generated (k:A ring) e) /\
                    ring_homomorphism(subfield_generated k e,
                                      subfield_generated k e3)
                      (I:A->A)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
        MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
        MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
        ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; IMAGE_I] THEN
        ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) e3`;
                     `I:A->A`; `Q3:A->bool`]
                       RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
        REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) e3`;
                     `I:A->A`; `P:A->bool`; `Q3:A->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[I_THM; CONJUNCT2 SUBFIELD_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`; `m:num`; `e:A->bool`;
                 `c:(A->A)->A`;
                 `RESTRICTION (group_carrier(galois_group(subfield_generated
                    (k:A ring) e, subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k)
                      I (S:(A->bool)->bool))) I))
                    (\f:A->A. ring_mul k (f lm) (ring_inv k (lm:A)))`;
                 `b:A`; `lm:A`; `e1:A->bool`; `e2:A->bool`; `D1:(A->bool)frag`;
                 `Dy:(A->bool)frag`]
                   GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_DIVISOR_CLASS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; INT_SUB_REFL; INT_DIVIDES_0] THEN
    MAP_EVERY X_GEN_TAC [`e3:A->bool`; `Q3:A->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e3:A->bool`; `Q3:A->bool`] o check (fun th ->
      is_forall(concl th) &&
      not(can (find_term
               (fun t -> is_const t && fst(dest_const t) = "dest_frag"))
            (concl th)) &&
      can (find_term (fun t -> try fst(dest_var t) = "e3" with Failure
                      _ -> false))
          (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET_TRANS]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e3:A->bool`; `Q3:A->bool`] o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `b:A`)) (concl th) &&
      can (find_term ((=) `D:(A->bool)frag`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `{y | y IN ring_carrier(ring_of_integers(subfield_generated
                                               (k:A ring) e)) /\
            y IN (Q3:A->bool)}` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `D1:(A->bool)frag`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IMP_IMP] THEN MATCH_ACCEPT_TAC(INTEGER_RULE
     `!n a b c:int. n divides (a - b) /\ n divides (a - c) ==> n
      divides (b - c)`);
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `profinite_group
      (galois_group(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      (krull_topology(subfield_generated (k:A ring) e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I (S:(A->bool)->bool))) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier(galois_group(subfield_generated
      (k:A ring) e, subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k)
        I (S:(A->bool)->bool))) I))
      (\f:A->A. ring_mul k (f lm) (ring_inv k (lm:A)))` THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier(galois_group(subfield_generated
      (k:A ring) e, subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k)
        I (S:(A->bool)->bool))) I))
      ((\x:A. x) o
       RESTRICTION (group_carrier(galois_group(subfield_generated
         (k:A ring) e, subfield_generated k
         (maximal_unramified_outside (subfield_generated k {},k)
           I (S:(A->bool)->bool))) I))
         (\f:A->A. ring_mul k (f lm) (ring_inv k (lm:A)))) =
    RESTRICTION (group_carrier(galois_group(subfield_generated
      (k:A ring) e, subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k)
        I (S:(A->bool)->bool))) I))
      (\f:A->A. ring_mul k (f lm) (ring_inv k (lm:A)))`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN SIMP_TAC[RESTRICTION] THEN
  W(fun (asl,w) ->
    let f = lhand w and cc = rand w in
    let cc1,act = dest_comb cc in
    let cc2,mm = dest_comb cc1 in
    let cc3,top = dest_comb cc2 in
    let gg = rand cc3 in
    let sg,zp = dest_pair mm in
    let s = rand sg and u0 = rand(rator sg) in
    MP_TAC(ISPECL [gg; top; mk_pair(u0,zp); act; s; f]
      CONTINUOUS_CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED)) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[profinite_group];
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBGROUP) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term (fun t -> t = `c:(A->A)->A` || t = `D:(A->bool)frag` ||
                             t = `D1:(A->bool)frag`)) (concl th)))) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k (maximal_unramified_outside
       (subfield_generated k {},k) I S)) =
    maximal_unramified_outside (subfield_generated k {},k) I S /\
    field(subfield_generated k (maximal_unramified_outside
       (subfield_generated k {},k) I S)) /\
    maximal_unramified_outside (subfield_generated k {},k) I S SUBSET
    ring_carrier k /\
    (lm:A) IN maximal_unramified_outside (subfield_generated k {},k) I
                (S:(A->bool)->bool) /\
    ring_carrier(subfield_generated k e) = (e:A->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET] THEN
    UNDISCH_TAC `(lm:A) IN e2` THEN
    UNDISCH_TAC `(e2:A->bool) SUBSET maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (subfield_generated k (maximal_unramified_outside
       (subfield_generated k {},k) I (S:(A->bool)->bool))) lm =
    ring_inv k (lm:A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
                   `galois_group(subfield_generated (k:A ring) e,
                      subfield_generated k (maximal_unramified_outside
                       (subfield_generated k {},k) I
                       (S:(A->bool)->bool))) I`;
                   `krull_topology(subfield_generated (k:A ring) e,
                      subfield_generated k (maximal_unramified_outside
                       (subfield_generated k {},k) I
                       (S:(A->bool)->bool))) I`;
                   `(unit_group(subfield_generated (k:A ring)
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I
                       (S:(A->bool)->bool))),
                     \n x. group_zpow (unit_group(subfield_generated k
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S))) x n)`;
                   `\f:A->A x:A. f x`]
      PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[profinite_group];
        REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; FST;
                UNIT_GROUP; IN_ELIM_THM] THEN
    EXISTS_TAC `lm:A` THEN
    ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`I:A->A`; `g:A->A`; `subfield_generated (k:A ring) e`;
                 `subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I (S:(A->bool)->bool))`]
    GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `g:A->A`; `subfield_generated (k:A ring) e`;
                 `subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I (S:(A->bool)->bool))`;
                 `lm:A`]
    GALOIS_GROUP_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `g:A->A`; `subfield_generated (k:A ring) e`;
                 `subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I (S:(A->bool)->bool))`;
                 `alpha:A`]
    GALOIS_GROUP_FIXES) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:A->A) lm IN ring_carrier k /\ (lm:A) IN ring_carrier k /\
                (alpha:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_comb(concl th) && is_comb(rator(concl th)) &&
        rand(concl th) = `ring_carrier(k:A ring)`)) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_comb(concl th) && is_comb(rator(concl th)) &&
        rand(concl th) = `ring_carrier(k:A ring)`)) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] SUBFIELD_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I (S:(A->bool)->bool))`;
                 `subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I (S:(A->bool)->bool))`;
                 `g:A->A`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`lm:A`; `p EXP a`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_pow k (ring_mul k ((g:A->A) lm) (ring_inv k lm)) (p EXP a) = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `a:num`; `k:A ring`; `S:(A->bool)->bool`;
                 `ring_mul k ((g:A->A) lm) (ring_inv k lm)`]
                   MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV] THEN EXISTS_TAC `e2:A->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `number_field(subfield_generated (k:A ring) e2)`
      ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `(e2:A->bool) IN finite_galois_subfields
                     (subfield_generated (k:A ring) {},k) I` THEN
      REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
      MAP_EVERY EXISTS_TAC
        [`subfield_generated (k:A ring) {}`; `I:A->A`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(ISPEC (rand(rand w)) GROUP_ID)) THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; CONJUNCT2 SUBFIELD_GENERATED];
    REWRITE_TAC[]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_COHOMOLOGY_2_TORSION_INJECTIVE =
  let as_compatible = prove
   (`!(G:K group) (top:K topology) (N:C group#(A->C->C)) (act':K->C->C) n
      (f:B->C).
          group_continuous_cohomology_map G top N act' n f =
          group_continuous_compatible_cohomology_map G top N act' n (\x. x) f`,
    REWRITE_TAC[FUN_EQ_THM; group_continuous_compatible_cohomology_map;
                group_continuous_cohomology_map;
                GSYM GROUP_COCHAIN_MAP_AS_COMPATIBLE]) in
  let tm_u0 = `unit_group(subfield_generated (k:A ring)
     (maximal_unramified_outside (subfield_generated k {},k) I
        (S:(A->bool)->bool)))` in
  let tm_zp = list_mk_abs([`n:int`; `x:A`],
                           list_mk_icomb "group_zpow"
                             [tm_u0; `x:A`; `n:int`]) in
  let tm_g = `galois_group(subfield_generated (k:A ring) e,subfield_generated k
     (maximal_unramified_outside (subfield_generated k {},k) I
        (S:(A->bool)->bool))) I` in
  let tm_top = `krull_topology(subfield_generated (k:A ring) e,
                               subfield_generated k
     (maximal_unramified_outside (subfield_generated k {},k) I
        (S:(A->bool)->bool))) I` in
  let tm_u = mk_pair(tm_u0,tm_zp) in
  let tm_e = mk_pair(list_mk_icomb "subgroup_generated" [tm_u0; `OS:A->bool`],
                      tm_zp) in
  let tm_un = list_mk_icomb "kummer_powers" [tm_u; `p EXP m`] in
  let tm_kr = list_mk_icomb "kummer_roots" [tm_u; `p EXP m`] in
  let tm_act = `\f:A->A x:A. f x` in
  prove
 (`!p m (k:A ring) S K OS e x.
    prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
    galois_extension(subfield_generated k {},k) I /\
    (!s. s IN S
         ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers(subfield_generated k {}))
                    {ring_of_num k p} IN S /\
    K = maximal_unramified_outside (subfield_generated k {},k) I S /\
    OS = {x | ?e'. e' IN finite_galois_subfields
                           (subfield_generated k {},k) I /\
                   e' SUBSET K /\
                   x IN group_carrier(s_unit_group (subfield_generated k e')
                     {P | prime_ideal
                            (ring_of_integers(subfield_generated k e')) P /\
                          ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})} /\
    e subfield_of k /\ number_field(subfield_generated k e) /\ e SUBSET K /\
    x IN group_carrier(FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 2)) /\
    group_pow (FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 2)) x (p EXP m) =
    group_id(FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 2)) /\
    group_continuous_cohomology_map
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (unit_group(subfield_generated k K),
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 2 (\x. x) x =
    group_id(FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (unit_group(subfield_generated k K),
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 2))
    ==> x = group_id(FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN S
        ==> prime_ideal (ring_of_integers(subfield_generated (k:A ring) {})) s`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "K")) THEN
  SUBGOAL_THEN
   `profinite_group
      (galois_group(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      (krull_topology(subfield_generated (k:A ring) e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I (S:(A->bool)->bool))) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k (maximal_unramified_outside
       (subfield_generated k {},k) I S)) =
    maximal_unramified_outside (subfield_generated k {},k) I S /\
    field(subfield_generated k (maximal_unramified_outside
       (subfield_generated k {},k) I S)) /\
    maximal_unramified_outside (subfield_generated (k:A ring) {},k) I
      (S:(A->bool)->bool) SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `OS subgroup_of unit_group(subfield_generated k
      (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I
         (S:(A->bool)->bool)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN OS ==> z IN ring_carrier (k:A ring) /\ ~(z = ring_0 k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:A` o GEN_REWRITE_RULE I [SUBSET] o
      MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
        is_comb(concl th) && lhand(concl th) = `OS:A->bool`)) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      concl th = `(z:A) IN OS`)) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP FIELD_UNIT th]) o
                check (fun th ->
      is_comb(concl th) &&
      (try fst(dest_const(rator(concl th))) = "field" with Failure
       _ -> false) &&
      not(concl th = `field(k:A ring)`))) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(rator(lhs(concl th)))) = "ring_carrier"
       with Failure _ -> false))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
      is_comb(concl th) && rand(concl th) = `ring_carrier(k:A ring)`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k /\ ring_pow k a (p EXP m) IN OS ==> (a:A) IN OS`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `m:num`; `k:A ring`; `S:(A->bool)->bool`; `a:A`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT_POW) THEN
    UNDISCH_TAC `ring_pow k (a:A) (p EXP m) IN OS` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring
      (galois_group(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      (krull_topology(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      (subgroup_generated (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
              (S:(A->bool)->bool)))) OS,
       \n x. group_zpow (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated k {},k) I S))) x n)
      (\f:A->A x:A. f x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
                   `maximal_unramified_outside
                      (subfield_generated (k:A ring) {},k) I
                      (S:(A->bool)->bool)`;
                   `OS:A->bool`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule integer_ring
      (galois_group(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
              (S:(A->bool)->bool))),
       \n x. group_zpow (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated k {},k) I S))) x n)
      (\f:A->A x:A. f x) OS`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_SUBMODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN continuous_crossed_homomorphisms
          (galois_group(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
          (krull_topology(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
          (kummer_powers
            (unit_group(subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))),
             \n x. group_zpow (unit_group(subfield_generated k
               (maximal_unramified_outside
                 (subfield_generated k {},k) I S))) x n)
            (p EXP m))
          (\f x. f x)
        ==> ?c'. c' IN continuous_crossed_homomorphisms
                   (galois_group(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) I)
                   (krull_topology(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) I)
                   (subgroup_generated (unit_group(subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated k {},k) I S))) OS,
                    \n x. group_zpow (unit_group(subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated k {},k) I S))) x n)
                   (\f x. f x) /\
                 group_div
                   (FST(product_module
                      (group_carrier(galois_group(subfield_generated k e,
                         subfield_generated k
                         (maximal_unramified_outside
                           (subfield_generated k {},k) I S)) I))
                      (\g. kummer_powers
                             (unit_group(subfield_generated k
                                (maximal_unramified_outside
                                  (subfield_generated k {},k) I S)),
                              \n x. group_zpow (unit_group(subfield_generated k
                                (maximal_unramified_outside
                                  (subfield_generated k {},k) I S)))
                                x n)
                             (p EXP m))))
                   c (RESTRICTION
                        (group_carrier(galois_group(subfield_generated k e,
                           subfield_generated k
                           (maximal_unramified_outside
                             (subfield_generated k {},k) I S)) I))
                        ((\x. x) o c')) IN
                 principal_crossed_homomorphisms
                   (galois_group(subfield_generated k e,subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) I)
                   (kummer_powers
                      (unit_group(subfield_generated k
                         (maximal_unramified_outside
                           (subfield_generated k {},k) I S)),
                       \n x. group_zpow (unit_group(subfield_generated k
                         (maximal_unramified_outside
                           (subfield_generated k {},k) I S))) x n)
                      (p EXP m))
                   (\f x. f x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POWERS_COHOMOLOGOUS_S_UNITS THEN
    EXISTS_TAC `S:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `OS:A->bool`)) THEN
  SUBGOAL_THEN `!y. y IN OS ==> ?x. x IN OS /\ ring_pow k x (p EXP m) = (y:A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:A`; `p EXP m`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `p EXP m`)) (concl th) &&
      not(can (find_term ((=) `ring_1(k:A ring)`)) (concl th)) &&
      not(is_exists(snd(dest_imp(snd(dest_forall(concl th)))))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 (k:A ring) IN OS` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
                [subgroup_of] o
      check (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
        lhand(concl th) = `OS:A->bool`)) THEN
    REWRITE_TAC[UNIT_GROUP; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier k /\ ring_pow k z (p EXP m) = ring_1 k ==>
    (z:A) IN OS`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `p EXP m`)) (concl th) &&
      not(can (find_term ((=) `ring_1(k:A ring)`)) (concl th)) &&
      not(is_exists(snd(dest_imp(snd(dest_forall(concl th)))))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring
      (galois_group(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      ((subgroup_generated (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated k {},k) I S))) OS,
        \n x. group_zpow (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated k {},k) I S))) x n),
       (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
              (S:(A->bool)->bool))),
        \n x. group_zpow (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated k {},k) I S))) x n))
      ((\f:A->A x:A. f x),(\f:A->A x:A. f x)) (\x:A. x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
                   `galois_group(subfield_generated (k:A ring) e,
                      subfield_generated k (maximal_unramified_outside
                       (subfield_generated k {},k) I
                       (S:(A->bool)->bool))) I`;
                   `(unit_group(subfield_generated (k:A ring)
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I
                       (S:(A->bool)->bool))),
                     \n x. group_zpow (unit_group(subfield_generated k
                      (maximal_unramified_outside
                       (subfield_generated k {},k) I S))) x n)`;
                   `\f:A->A x:A. f x`; `OS:A->bool`]
      GROUP_MODULE_QUOTIENT_MODULE) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring)
                       (maximal_unramified_outside
                        (subfield_generated k {},k) I
                        (S:(A->bool)->bool))`]
        DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP) THEN
      SIMP_TAC[discrete_group_module];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring
      (galois_group(subfield_generated k e,subfield_generated k
         (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
      ((subgroup_generated (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated k {},k) I S))) OS,
        \n x. group_zpow (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated k {},k) I S))) x n),
       kummer_powers
        (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
              (S:(A->bool)->bool))),
         \n x. group_zpow (unit_group(subfield_generated k
          (maximal_unramified_outside
            (subfield_generated k {},k) I S))) x n) (p EXP m))
      ((\f:A->A x:A. f x),(\f:A->A x:A. f x)) (\x:A. x)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) =
           "group_module_homomorphism" with Failure _ -> false))) THEN
    REWRITE_TAC[group_module_homomorphism; kummer_powers; FST; SND] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) ->
      let mn = rand(rator w) in
      let mm,np = dest_pair mn in
      let sg,zp = dest_pair np in
      let t = rand sg and u0 = rand(rator sg) in
      MP_TAC(ISPECL [`integer_ring`; mm; mk_pair(u0,zp); t; `\x:A. x`]
        MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`unit_group(subfield_generated k
        (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))`;
                   `OS:A->bool`] CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_image; IN_IMAGE] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:A` o check (fun th ->
      is_forall(concl th) &&
      is_exists(snd(dest_imp(snd(dest_forall(concl th))))) &&
      can (find_term ((=) `p EXP m`)) (concl th) &&
      not(can (find_term (fun t -> try fst(dest_const t) = "group_div"
                                   with Failure _ -> false)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW; RING_POW_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
      MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
        is_comb(concl th) && lhand(concl th) = `OS:A->bool`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `kummer_roots
     (subgroup_generated (unit_group(subfield_generated k
        (maximal_unramified_outside
          (subfield_generated k {},k) I S))) OS,
      \n x. group_zpow (unit_group(subfield_generated k
        (maximal_unramified_outside
          (subfield_generated k {},k) I S))) x n) (p EXP m) =
    kummer_roots
     (unit_group(subfield_generated k
        (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),
      \n x. group_zpow (unit_group(subfield_generated k
        (maximal_unramified_outside
          (subfield_generated k {},k) I S))) x n) (p EXP m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[kummer_roots; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[group_kernel; GROUP_POW_SUBGROUP_GENERATED;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`unit_group(subfield_generated k
        (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))`;
                   `OS:A->bool`] CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier(unit_group(subfield_generated k
            (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
              (S:(A->bool)->bool)))) /\
          group_pow (unit_group(subfield_generated k
            (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I S))) z (p EXP m) =
          group_id (unit_group(subfield_generated k
            (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I S)))
          ==> z IN OS`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN
      REWRITE_TAC[UNIT_GROUP; UNIT_GROUP_POW; IN_ELIM_THM;
                  RING_POW_SUBFIELD_GENERATED; CONJUNCT2
                    SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
        is_comb(concl th) && rand(concl th) = `ring_carrier(k:A ring)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN OS /\
           group_pow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool)))) x (p EXP m) =
           group_id (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I S)))} =
      {x | x IN group_carrier(unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I S))) /\
           group_pow (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I S))) x (p EXP m) =
           group_id (unit_group(subfield_generated k
             (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I S)))}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
      EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
          MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
          is_comb(concl th) && lhand(concl th) = `OS:A->bool`)) THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT_GEN THEN
    MP_TAC(ISPECL [`unit_group(subfield_generated k
        (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))`;
                   `OS:A->bool`] CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; tm_g; tm_top; tm_e; tm_act; `p EXP m`; `1`]
    GROUP_CONTINUOUS_COHOMOLOGY_KUMMER_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST] THEN
    MP_TAC(ISPECL [tm_u0; `OS:A->bool`]
           CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; UNIT_GROUP_POW;
                RING_POW_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC 1 = 2`; FST] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) && lhs(concl th) =
      list_mk_icomb "kummer_roots" [tm_e; `p EXP m`])) THEN
  STRIP_TAC THEN
  W(fun (asl,w) -> let xv = lhs w in
     FIRST_ASSUM(MP_TAC o SPEC xv o GEN_REWRITE_RULE I [EXTENSION] o
       check (fun th ->
         is_eq(concl th) && is_comb(lhs(concl th)) &&
         is_comb(rator(lhs(concl th))) &&
         (try fst(dest_const(rator(rator(lhs(concl th))))) = "IMAGE"
          with Failure _ -> false)))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:((num->A->A)->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                 `subfield_generated (k:A ring)
                   (maximal_unramified_outside
                    (subfield_generated k {},k) I
                    (S:(A->bool)->bool))`]
    DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; tm_g; tm_top; tm_u; tm_act; `p EXP m`]
    KUMMER_DISCRETE_GROUP_MODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; tm_g; tm_e; tm_act; `p EXP m`]
    KUMMER_SHORT_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) = "discrete_group_module"
       with Failure _ -> false) &&
      can (find_term ((=) `OS:A->bool`)) (concl th) &&
      not(can (find_term (fun t -> try fst(dest_const t) = "kummer_roots"
                                   with Failure _ -> false)) (concl th)))) THEN
    SIMP_TAC[discrete_group_module];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) && lhs(concl th) =
      list_mk_icomb "kummer_roots" [tm_e; `p EXP m`])) THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_icomb "kummer_powers" [tm_e; `p EXP m`], tm_e))
     (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC KUMMER_POWERS_DIVISIBLE THEN REWRITE_TAC[FST] THEN
      MP_TAC(ISPECL [tm_u0; `OS:A->bool`]
             CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; UNIT_GROUP_POW;
                  RING_POW_SUBFIELD_GENERATED] THEN
      FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_icomb "group_continuous_cohomology_map"
            [tm_g; tm_top; tm_u; tm_act; `2`; `\x:A. x`;
             `y0:((num->A->A)->A)->bool`],
          mk_icomb(`group_id:((((num->A->A)->A)->bool)group)->
                     (((num->A->A)->A)->bool)`,
            list_mk_icomb "FST" [list_mk_icomb "group_continuous_cohomology"
              [tm_g; tm_top; tm_u; tm_act; `2`]])))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; tm_g; tm_top; tm_kr; tm_act; tm_e;
                   tm_act; tm_u; tm_act; `\x:A. x`; `\x:A. x`; `2`;
                   `y0:((num->A->A)->A)->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_COMPOSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:((num->A->A)->A)->bool`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; tm_g; tm_u; tm_act; `p EXP m`]
    KUMMER_SHORT_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) = "discrete_group_module"
       with Failure _ -> false) &&
      aconv (rand(rator(concl th))) tm_u)) THEN
    SIMP_TAC[discrete_group_module];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; tm_g; tm_top; tm_kr; tm_act; tm_u; tm_act;
                 tm_un; tm_act; `\x:A. x`;
                 mk_abs(`x:A`, list_mk_icomb "group_pow"
                   [list_mk_icomb "FST" [tm_u]; `x:A`; `p EXP m`])]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; ARITH_RULE `SUC 1 = 2`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[group_image; group_kernel] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y0:((num->A->A)->A)->bool` o
    GEN_REWRITE_RULE I [EXTENSION] o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      is_comb(rator(lhs(concl th))) &&
      (try fst(dest_const(rator(rator(lhs(concl th))))) = "IMAGE"
       with Failure _ -> false) &&
      (try fst(dest_const(fst(strip_comb(rand(rator(lhs(concl th))))))) =
           "group_continuous_connecting_map" with Failure _ -> false))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((num->A->A)->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; tm_g; tm_top; tm_e; tm_act; tm_un;
                 tm_act; `\x:A. x`; `w:((num->A->A)->A)->bool`]
                   GROUP_CONTINUOUS_COHOMOLOGY_1_MAP_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':((num->A->A)->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; tm_g; tm_top; tm_g; tm_top;
                 tm_kr; tm_act; tm_e; tm_act; tm_e; tm_act;
                 tm_kr; tm_act; tm_u; tm_act; tm_un; tm_act;
                 `\x:A. x`;
                 mk_abs(`x:A`, list_mk_icomb "group_pow"
                   [list_mk_icomb "subgroup_generated" [tm_u0; `OS:A->bool`];
                    `x:A`; `p EXP m`]);
                 `\x:A. x`;
                 mk_abs(`x:A`, list_mk_icomb "group_pow"
                   [tm_u0; `x:A`; `p EXP m`]);
                 `\x:A->A. x`; `\x:A. x`; `\x:A. x`; `\x:A. x`; `1`;
                 `w':((num->A->A)->A)->bool`]
    GROUP_CONTINUOUS_CONNECTING_MAP_COMPATIBLE) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FST; group_module_homomorphism]) THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                    GROUP_POW_SUBGROUP_GENERATED; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  DISCH_THEN(fun nat0 ->
    let nat = REWRITE_RULE[ARITH_RULE `SUC 1 = 2`] nat0 in
    let dEw = rand(rhs(concl nat)) in
    FIRST_ASSUM(MP_TAC o SPEC dEw o GEN_REWRITE_RULE I [EXTENSION] o
      check (fun th ->
        is_eq(concl th) && is_comb(rhs(concl th)) &&
        is_comb(rator(rhs(concl th))) &&
        (try fst(dest_const(rator(rator(rhs(concl th))))) = "IMAGE"
         with Failure _ -> false))) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `w':((num->A->A)->A)->bool` THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; tm_g; tm_top; tm_kr; tm_act; `2`; dEw]
      GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_ID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC nat THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = dEw)) THEN
    REWRITE_TAC[GSYM as_compatible] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* H^3(G_S(L),mu_p) is trivial when H^2(G_S(L),E) is p-divisible and         *)
(* H^3(G_S(L),E) has no p-torsion.                                           *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_3_TRIVIAL = prove
 (`!p (k:A ring) S K OS e.
    prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
    galois_extension(subfield_generated k {},k) I /\
    (!s. s IN S
         ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers(subfield_generated k {}))
                    {ring_of_num k p} IN S /\
    K = maximal_unramified_outside (subfield_generated k {},k) I S /\
    OS = {x | ?e'. e' IN finite_galois_subfields
                           (subfield_generated k {},k) I /\
                   e' SUBSET K /\
                   x IN group_carrier(s_unit_group (subfield_generated k e')
                     {P | prime_ideal
                            (ring_of_integers(subfield_generated k e')) P /\
                          ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})} /\
    e subfield_of k /\ number_field(subfield_generated k e) /\ e SUBSET K /\
    (!x. x IN group_carrier(FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 2))
         ==> ?z. z IN group_carrier(FST(group_continuous_cohomology
                   (galois_group(subfield_generated k e,
                                 subfield_generated k K) I)
                   (krull_topology(subfield_generated k e,
                                   subfield_generated k K) I)
                   (subgroup_generated (unit_group(subfield_generated k K)) OS,
                    \n x. group_zpow (unit_group(subfield_generated k K)) x n)
                   (\f x. f x) 2)) /\
                 group_pow (FST(group_continuous_cohomology
                   (galois_group(subfield_generated k e,
                                 subfield_generated k K) I)
                   (krull_topology(subfield_generated k e,
                                   subfield_generated k K) I)
                   (subgroup_generated (unit_group(subfield_generated k K)) OS,
                    \n x. group_zpow (unit_group(subfield_generated k K)) x n)
                   (\f x. f x) 2)) z p = x) /\
    (!y. y IN group_carrier(FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 3)) /\
         group_pow (FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 3)) y p =
         group_id(FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 3))
         ==> y = group_id(FST(group_continuous_cohomology
           (galois_group(subfield_generated k e,subfield_generated k K) I)
           (krull_topology(subfield_generated k e,subfield_generated k K) I)
           (subgroup_generated (unit_group(subfield_generated k K)) OS,
            \n x. group_zpow (unit_group(subfield_generated k K)) x n)
           (\f x. f x) 3)))
    ==> trivial_group(FST(group_continuous_cohomology
          (galois_group(subfield_generated k e,subfield_generated k K) I)
          (krull_topology(subfield_generated k e,subfield_generated k K) I)
          (kummer_roots
            (subgroup_generated (unit_group(subfield_generated k K)) OS,
             \n x. group_zpow (unit_group(subfield_generated k K)) x n) p)
          (\f x. f x) 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `K:A->bool`;
                 `OS:A->bool`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `profinite_group
      (galois_group(subfield_generated k e,subfield_generated k K) I)
      (krull_topology(subfield_generated (k:A ring) e,
                      subfield_generated k K) I)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "K")) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED_FINITE_EXTENSION];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let hh = rand(rand w) in
    let _,args = strip_comb hh in
    let gg = el 0 args and tt = el 1 args and kr = el 2 args
    and ac = el 3 args in
    let ee = rand(rator kr) in
    MP_TAC(ISPECL [`integer_ring`; gg; tt; ee; ac; `p:num`; `2`]
      GROUP_CONTINUOUS_COHOMOLOGY_KUMMER_SEQUENCE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC 2 = 3`] THEN STRIP_TAC THEN
  (let is_image t = try fst(dest_const(rator(rator t))) = "IMAGE"
                   with Failure _ -> false in
  let has_conn t = can (find_term (fun u ->
        try fst(dest_const u) = "group_continuous_connecting_map"
        with Failure _ -> false)) t in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    (fst(dest_var(lhs(concl th))) = "K" ||
     fst(dest_var(lhs(concl th))) = "OS")))) THEN
  REWRITE_TAC[trivial_group] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `y:((num->A->A)->A)->bool` THEN REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun k11 ->
    if is_eq(concl k11) && is_image(lhs(concl k11)) then
      let f = rand(rator(lhs(concl k11))) in
      let iy = mk_comb(f,`y:((num->A->A)->A)->bool`) in
      MP_TAC(SPEC iy (GEN_REWRITE_RULE I [EXTENSION] k11)) THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC iy o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `3`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]
    else NO_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:((num->A->A)->A)->bool` o
    GEN_REWRITE_RULE I [EXTENSION] o check (fun th ->
      is_eq(concl th) && is_image(rhs(concl th)))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((num->A->A)->A)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:((num->A->A)->A)->bool` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `2`)) (concl th) &&
    not(has_conn(concl th)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((num->A->A)->A)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:((num->A->A)->A)->bool` o
    GEN_REWRITE_RULE I [EXTENSION] o check (fun th ->
      is_eq(concl th) && not(is_image(lhs(concl th))) &&
      not(is_image(rhs(concl th))) && has_conn(concl th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `z:((num->A->A)->A)->bool` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The vanishing of H^3 reduced to the levels: open subgroups of G_S are the *)
(* groups G_S(e) of number fields e inside Q_S, and H^3(G_S, M) = 0 for      *)
(* finite modules M of exponent p if H^3(G_S(e), mu_p) = 0 at every level e  *)
(* containing mu_p.                                                          *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_OPEN_SUBGROUP = prove
 (`!(k:A ring) (S:(A->bool)->bool) S0.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     S0 subgroup_of galois_group(subfield_generated k {},
       subfield_generated k (maximal_unramified_outside
         (subfield_generated k {},k) I S)) I /\
     open_in (krull_topology(subfield_generated k {},
       subfield_generated k (maximal_unramified_outside
         (subfield_generated k {},k) I S)) I) S0
     ==> ?e. e subfield_of k /\ number_field(subfield_generated k e) /\
             e SUBSET maximal_unramified_outside
                        (subfield_generated k {},k) I S /\
             group_carrier(galois_group(subfield_generated k e,
               subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I) = S0 /\
             subgroup_generated (galois_group(subfield_generated k {},
               subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I) S0 =
             galois_group(subfield_generated k e,
               subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I /\
             subtopology (krull_topology(subfield_generated k {},
               subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I) S0 =
             krull_topology(subfield_generated k e,
               subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `S:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `closed_in (krull_topology(subfield_generated k {},
       subfield_generated k (maximal_unramified_outside
         (subfield_generated (k:A ring) {},k) I S)) I) S0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(subfield_generated k {},
       subfield_generated k (maximal_unramified_outside
         (subfield_generated (k:A ring) {},k) I S)) I` THEN
    ASM_SMT_TAC[profinite_group];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated (k:A ring) (maximal_unramified_outside
                    (subfield_generated k {},k) I (S:(A->bool)->bool))`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `S0:(A->A)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  (let ff = `fixed_field
             (subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool)))
              (S0:(A->A)->bool)`
  and kk = `maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
              (S:(A->bool)->bool)` in
  SUBGOAL_THEN (mk_conj(list_mk_icomb "subfield_of" [ff; `k:A ring`],
                        list_mk_icomb "SUBSET" [ff; kk]))
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; ff; kk]
           SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_icomb "subfield_generated"
          [`subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))`; ff],
          list_mk_icomb "subfield_generated" [`k:A ring`; ff]))
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
                              (mk_eq(list_mk_icomb "subfield_generated"
                                     [`subfield_generated (k:A ring)
                                       (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))`; ff],
          list_mk_icomb "subfield_generated" [`k:A ring`; ff]))]) THEN
  EXISTS_TAC ff THEN ASM_REWRITE_TAC[]) THEN
  (let ff = `fixed_field
             (subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool)))
              (S0:(A->A)->bool)` in
  let ls = `subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))` in
  let eq = mk_eq(list_mk_icomb "subfield_generated" [ls; ff],
                 list_mk_icomb "subfield_generated" [`k:A ring`; ff]) in
  SUBGOAL_THEN eq ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_icomb "finite_extension"
     [mk_pair(`subfield_generated (k:A ring) {}`,
              list_mk_icomb "subfield_generated" [`k:A ring`; ff]); `I:A->A`])
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; ls; ff]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
    MAP_EVERY EXISTS_TAC
      [`subfield_generated (k:A ring) {}`; `I:A->A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; ff]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]));;

let TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_LEVELWISE =
  let tm_ls = `subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))` in
  let tm_kk = `maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool)` in
  let tm_gq = list_mk_icomb "galois_group"
    [mk_pair(`subfield_generated (k:A ring) {}`, tm_ls); `I:A->A`] in
  let tm_tq = list_mk_icomb "krull_topology"
    [mk_pair(`subfield_generated (k:A ring) {}`, tm_ls); `I:A->A`] in
  let tm_ge = list_mk_icomb "galois_group"
    [mk_pair(`subfield_generated (k:A ring) e`, tm_ls); `I:A->A`] in
  let tm_te = list_mk_icomb "krull_topology"
    [mk_pair(`subfield_generated (k:A ring) e`, tm_ls); `I:A->A`] in
  let tm_inst = vsubst
    [tm_ls, `ls:A ring`; tm_ge, `ge:(A->A)group`; tm_te, `te:(A->A)topology`] in
  let tm_z = `(ring_additive_group(integer_mod_ring p),
               \j x. group_zpow
                 (ring_additive_group(integer_mod_ring p)) x j)` in
  let tm_kr = tm_inst
    `kummer_roots (unit_group (ls:A ring),\j x. group_zpow
                   (unit_group ls) x j) p` in
  let tm_actp = `\g:A->A. ring_mul (integer_mod_ring p)
                  (ring_of_int (integer_mod_ring p)
                   (cyclotomic_character (k:A ring) p g))` in
  prove
 (`!p (k:A ring) (S:(A->bool)->bool) (M:B group#(int->B->B)) act.
     prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     (!e. e subfield_of k /\ number_field(subfield_generated k e) /\
          e SUBSET maximal_unramified_outside
                     (subfield_generated k {},k) I S /\
          (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> z IN e)
          ==> trivial_group(FST(group_continuous_cohomology
                (galois_group(subfield_generated k e,subfield_generated k
                  (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I)
                (krull_topology(subfield_generated k e,subfield_generated k
                  (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I)
                (kummer_roots
                  (unit_group(subfield_generated k
                     (maximal_unramified_outside
                       (subfield_generated k {},k) I S)),
                   \n x. group_zpow (unit_group(subfield_generated k
                     (maximal_unramified_outside
                       (subfield_generated k {},k) I S))) x n) p)
                (\f x. f x) 3))) /\
     discrete_group_module integer_ring
       (galois_group(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
       M act /\
     FINITE(group_carrier(FST M)) /\
     (!x. x IN group_carrier(FST M) ==> group_pow (FST M) x p = group_id(FST M))
     ==> trivial_group(FST(group_continuous_cohomology
           (galois_group(subfield_generated k {},subfield_generated k
              (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},subfield_generated k
              (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
           M act 3))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
      PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`;
                   `integer_mod_ring p`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR] THEN
    STRIP_TAC) THEN
  (MATCH_MP_TAC TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_SYLOW_DEVISSAGE THEN
    MAP_EVERY EXISTS_TAC
     [`integer_mod_ring p`;
      `\g:A->A. ring_mul (integer_mod_ring p)
                  (ring_of_int (integer_mod_ring p)
                   (cyclotomic_character (k:A ring) p g))`;
      `p:num`] THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR;
                 FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ]) THEN
  REPEAT CONJ_TAC THENL
  [(FIRST_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) =
          "discrete_group_module" &&
            rand(rator(concl th)) = `M:B group#(int->B->B)`
        with Failure _ -> false)) THEN
      REWRITE_TAC[discrete_group_module] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_MODULE_INTEGER_MOD_RING_KILLED THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `module integer_ring (FST(M:B group#(int->B->B)),SND M)`
        MP_TAC THENL
       [REWRITE_TAC[PAIR] THEN ASM_SMT_TAC[group_module]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
                 ASM_SIMP_TAC[MATCH_MP MODULE_INTEGER_RING_UNIQUE th]) THEN
      ASM_SIMP_TAC[GROUP_NPOW]);
  (REWRITE_TAC[discrete_group_module] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_module] THEN
      MP_TAC(ISPECL [`integer_mod_ring p`;
                     `galois_group(subfield_generated (k:A ring) {},
                                   subfield_generated k
                        (maximal_unramified_outside
                         (subfield_generated k {},k) I
                          (S:(A->bool)->bool))) I`;
                     `\g:A->A. ring_of_int (integer_mod_ring p)
                                  (cyclotomic_character (k:A ring) p g)`]
        GROUP_MODULE_RING_CHARACTER) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    X_GEN_TAC `a:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group(subfield_generated (k:A ring) {},
                    subfield_generated k
         (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool))) I`;
      `{g | g IN group_carrier(galois_group(subfield_generated
                                            (k:A ring) {},
              subfield_generated k (maximal_unramified_outside
                (subfield_generated k {},k) I
                  (S:(A->bool)->bool))) I) /\
            ring_of_int (integer_mod_ring p) (cyclotomic_character k p g) =
            ring_1 (integer_mod_ring p)}`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[profinite_group];
      MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
      EXISTS_TAC `ring_carrier(integer_mod_ring p)` THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
                  [group_module] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "group_module" with Failure _ -> false)) THEN
      UNDISCH_TAC `(a:int) IN group_carrier
                   (FST (ring_module (integer_mod_ring p)))` THEN
      REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM; GROUP_ID] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
                  [group_homomorphism] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "group_homomorphism" with Failure _ -> false)) THEN
      REWRITE_TAC[UNIT_GROUP] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; group_stabilizer] THEN
      X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(a:int) IN group_carrier
                   (FST (ring_module (integer_mod_ring p)))` THEN
      REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
      SIMP_TAC[RING_MUL_LID]]);
  (X_GEN_TAC `S0:(A->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `S0:(A->A)->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_OPEN_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!g:A->A. g IN S0
            ==> ring_of_int (integer_mod_ring p)
              (cyclotomic_character (k:A ring) p g) =
                ring_1 (integer_mod_ring p)`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:A->A`; `ring_1(integer_mod_ring p)`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) =
                          "cyclotomic_character"
                                   with Failure _ -> false)) (concl th) &&
          can (find_term ((=) `S0:(A->A)->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[RING_1] THEN
      MATCH_MP_TAC(MESON[] `(a:int) = b ==> a = c ==> b = c`) THEN
      MATCH_MP_TAC RING_MUL_RID THEN
      REWRITE_TAC[RING_OF_INT];
      ALL_TAC]) THEN
  (SUBGOAL_THEN
     `!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
          ==> (z:A) IN maximal_unramified_outside
                         (subfield_generated k {},k) I S`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_REWRITE_TAC[EXP_1; ARITH];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`]
           ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (X_CHOOSE_THEN `zr:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_pow k (zr:A) p = ring_1 k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:A->A. g IN S0
            ==> !z. z IN ring_carrier k /\ ring_pow k z p = ring_1
              k ==> g z = z`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  (let ls = `subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))` in
    SUBGOAL_THEN (list_mk_icomb "ring_automorphism" [ls; `g:A->A`])
      ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A->A) IN S0` THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
        check (fun th -> is_eq(concl th) && rhs(concl th) = `S0:(A->A)->bool` &&
          can (find_term (fun t -> try fst(dest_const t) = "group_carrier"
                                   with Failure _ -> false))
                                     (lhs(concl th)))) THEN
      SIMP_TAC[IN_GALOIS_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [ls; `p:num`; `zr:A`; `g:A->A`] CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_SUBFIELD_GENERATED;
                   PRIME_IMP_NZ] THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`]
                       MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
      ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      SUBGOAL_THEN (list_mk_icomb "IN"
                    [`zr:A`; list_mk_icomb "ring_carrier" [ls]])
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED];
      ALL_TAC]) THEN
  (let ls = `subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))`
    and kk = `maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool)` in
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
                     MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
    SUBGOAL_THEN (mk_eq(list_mk_icomb "cyclotomic_character" [ls; `p:num`],
                        list_mk_icomb "cyclotomic_character"
                          [`k:A ring`; `p:num`]))
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; cyclotomic_character; RING_POW_SUBFIELD_GENERATED;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      X_GEN_TAC `f:A->A` THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o check (fun th ->
        concl th = list_mk_icomb "subfield_of" [kk; `k:A ring`])) THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) kk)) (concl th) &&
        not(can (find_term
                 (fun t -> try fst(dest_const t) = "cyclotomic_character"
                                     with Failure _ -> false)) (concl th)) &&
        can (find_term ((=) `ring_1(k:A ring)`)) (concl th))) THEN
      MESON_TAC[SUBSET];
      ALL_TAC]) THEN
  (DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `cyclotomic_character (k:A ring) p g = &1` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:A->A) IN S0`) o
                  check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_of_int"
                                 with Failure _ -> false)) (concl th))) THEN
      REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_CLAUSES] THEN
      SUBGOAL_THEN `cyclotomic_character (k:A ring) p g rem &p =
                    cyclotomic_character k p g /\
                    &1 rem &p = &1`
        (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[INT_REM_EQ_SELF; INT_ABS_NUM; INT_POS; INT_OF_NUM_LT;
                      INT_OF_NUM_EQ] THEN
      DISJ2_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2 o check
                  (fun th -> concl th = `prime p`)) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN maximal_unramified_outside
                  (subfield_generated k {},k) I S`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:A` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "num_of_int"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 RING_POW_SUBFIELD_GENERATED;
                 CONJUNCT2 SUBFIELD_GENERATED; NUM_OF_INT_OF_NUM; RING_POW_1]);
  (let ls = `subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))`
    and kk = `maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool)` in
    SUBGOAL_THEN `!z. z IN ring_carrier k /\ ring_pow k z p = ring_1
                  k ==> (z:A) IN e`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`]
                       MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`]
                       GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
      ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN REPEAT
        STRIP_TAC THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`; ls;
                     `e:A->bool`]
        FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ; IMAGE_I] THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; kk]
             SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
                      ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `S0:(A->A)->bool` &&
        can (find_term (fun t -> try fst(dest_const t) = "group_carrier"
                                 with Failure _ -> false))
                                   (lhs(concl th)))) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
                      ALL_TAC] THEN
      X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(f:A->A) IN S0`) o
                  check (fun th ->
        is_forall(concl th) &&
        (let b = snd(dest_forall(concl th)) in
         is_imp b && is_forall(rand b) &&
         can (find_term ((=) `S0:(A->A)->bool`)) (lhand b)))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool` o check
                 (fun th -> is_forall(concl th) &&
       can (find_term (fun t -> try fst(dest_const t) = "kummer_roots"
                                with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [tm_gq; tm_tq; `S0:(A->A)->bool`]
           PROFINITE_GROUP_OPEN_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `S:(A->bool)->bool`]
                     MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN (tm_inst `group_carrier(FST(kummer_roots
        (unit_group (ls:A ring),\j x. group_zpow (unit_group ls) x j) p)) =
        {x | x IN ring_carrier (k:A ring) /\ ring_pow k x p = ring_1 k}`)
          ASSUME_TAC THENL
     [REWRITE_TAC[kummer_roots] THEN
      SUBGOAL_THEN (tm_inst `group_kernel (unit_group (ls:A ring),unit_group ls)
          (\x. group_pow (unit_group ls) x p) subgroup_of unit_group ls`)
            ASSUME_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
        MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
        REWRITE_TAC[ABELIAN_UNIT_GROUP];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[UNIT_GROUP; group_kernel; UNIT_GROUP_POW; EXTENSION;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN
      REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; CONJUNCT2
                  SUBFIELD_GENERATED] THEN
      ASM_CASES_TAC `ring_pow (k:A ring) x p = ring_1 k` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o check (fun th ->
        concl th = list_mk_icomb "subfield_of" [tm_kk; `k:A ring`])) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN EQ_TAC THENL
       [ASM_SMT_TAC[]; DISCH_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
      UNDISCH_TAC `ring_pow (k:A ring) (ring_0 k) p = ring_1 k` THEN
      ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC]) THEN
  (SUBGOAL_THEN (tm_inst `?f. group_isomorphism
        (ring_additive_group(integer_mod_ring p),
         FST(kummer_roots
             (unit_group (ls:A ring),\j x. group_zpow (unit_group ls) x j) p))
        (f:int->A)`) (X_CHOOSE_TAC `f:int->A`) THENL
     [REWRITE_TAC[GSYM isomorphic_group] THEN
      MATCH_MP_TAC ISOMORPHIC_FINITE_CYCLIC_GROUPS THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE] o
                  check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "HAS_SIZE"
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING;
                   PRIME_IMP_NZ] THEN
      CONJ_TAC THEN MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; FINITE_INTEGER_MOD_RING;
                   CARD_INTEGER_MOD_RING;
                   PRIME_IMP_NZ];
      ALL_TAC]) THEN
  (SUBGOAL_THEN (tm_inst `module_isomorphism integer_ring
       ((ring_additive_group(integer_mod_ring p),
         \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j),
        kummer_roots (unit_group (ls:A ring),\j x. group_zpow
                      (unit_group ls) x j) p)
       (f:int->A)`) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
                  check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism"
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:int`; `y:int`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_additive_group(integer_mod_ring p)`;
        tm_inst `FST(kummer_roots
                     (unit_group (ls:A ring),\j x. group_zpow
                      (unit_group ls) x j) p)`;
        `f:int->A`] GROUP_HOMOMORPHISM_ZPOW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:int`; `a:int`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[kummer_roots; GROUP_ZPOW_SUBGROUP_GENERATED];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `!g y. g IN S0 /\ y IN ring_carrier(integer_mod_ring p)
         ==> ring_mul (integer_mod_ring p) (ring_of_int (integer_mod_ring p)
               (cyclotomic_character (k:A ring) p g)) y = y /\
             g((f:int->A) y) = f y` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 2 &&
          can (find_term (fun t -> try fst(dest_const t) = "ring_mul"
                                   with Failure _ -> false)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:A->A) IN S0`) o
                  check (fun th ->
        is_forall(concl th) &&
        (let b = snd(dest_forall(concl th)) in
         is_imp b && is_forall(rand b) &&
         can (find_term ((=) `S0:(A->A)->bool`)) (lhand b)))) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN (tm_inst `(f:int->A) y IN group_carrier(FST(kummer_roots
          (unit_group (ls:A ring),\j x. group_zpow (unit_group ls) x j) p))`)
            MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
                    check (fun th ->
          try fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism"
          with Failure _ -> false)) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                    RING_ADDITIVE_GROUP] THEN
        DISCH_THEN(MP_TAC o SPEC `y:int` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC]) THEN
  (SUBGOAL_THEN (list_mk_icomb "discrete_group_module"
        [`integer_ring`; tm_ge; tm_te; tm_kr; `\f:A->A x:A. f x`])
          ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; tm_ge; tm_te;
        tm_inst `(unit_group (ls:A ring),\j x. group_zpow (unit_group ls) x j)`;
        `\f:A->A x:A. f x`; `p:num`] KUMMER_DISCRETE_GROUP_MODULE) THEN
      REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_icomb "discrete_group_module"
        [`integer_ring`; tm_ge; tm_te; tm_z; tm_actp]) ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL
                   [`integer_ring`; tm_ge; tm_te; tm_kr; `\f:A->A x:A. f x`;
                           tm_z; tm_actp; `f:int->A`]
                             DISCRETE_GROUP_MODULE_TRANSPORT) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
        REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP];
        ALL_TAC] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_icomb "group_module_homomorphism"
        [`integer_ring`; tm_ge; mk_pair(tm_z, tm_kr);
         mk_pair(tm_actp, `\f:A->A x:A. f x`);
         `f:int->A`]) ASSUME_TAC THENL
     [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
          check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                               "module_isomorphism" with Failure _ -> false));
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC]) THEN
  (MP_TAC(ISPECL [`integer_ring`; tm_ge; tm_te; tm_z; tm_actp; tm_kr;
                  `\f:A->A x:A. f x`;
                   `f:int->A`; `3`]
                     GROUP_CONTINUOUS_COHOMOLOGY_MAP_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY o
               MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [tm_ge; tm_te; tm_z; `ring_module(integer_mod_ring p)`;
                   tm_actp; `3`]
      GROUP_CONTINUOUS_COHOMOLOGY_SCALARS) THEN
    ANTS_TAC THENL [REWRITE_TAC[ring_module]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[])])]);;

let TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_LEVELWISE_CHAR = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (r:R ring) (M:X group#(R->X->X)) act.
     prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     (!e. e subfield_of k /\ number_field(subfield_generated k e) /\
          e SUBSET maximal_unramified_outside
                     (subfield_generated k {},k) I S /\
          (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> z IN e)
          ==> trivial_group(FST(group_continuous_cohomology
                (galois_group(subfield_generated k e,subfield_generated k
                  (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I)
                (krull_topology(subfield_generated k e,subfield_generated k
                  (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I)
                (kummer_roots
                  (unit_group(subfield_generated k
                     (maximal_unramified_outside
                       (subfield_generated k {},k) I S)),
                   \n x. group_zpow (unit_group(subfield_generated k
                     (maximal_unramified_outside
                       (subfield_generated k {},k) I S))) x n) p)
                (\f x. f x) 3))) /\
     ring_char r = p /\ discrete_group_module r
       (galois_group(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
       M act /\
     FINITE(group_carrier(FST M))
     ==> trivial_group(FST(group_continuous_cohomology
           (galois_group(subfield_generated k {},subfield_generated k
              (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},subfield_generated k
              (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
           M act 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (let gs = `galois_group(subfield_generated (k:A ring) {},
                          subfield_generated k
              (maximal_unramified_outside (subfield_generated k {},k) I
                (S:(A->bool)->bool))) I`
   and ts = `krull_topology(subfield_generated (k:A ring) {},
                            subfield_generated k
              (maximal_unramified_outside (subfield_generated k {},k) I
                (S:(A->bool)->bool))) I` in
   MP_TAC(ISPECL [gs; ts;
                  `(FST(M:X group#(R->X->X)),\n x. group_zpow (FST M) x n)`;
                  `M:X group#(R->X->X)`; `act:(A->A)->X->X`; `3`]
     GROUP_CONTINUOUS_COHOMOLOGY_SCALARS)) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_LEVELWISE THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[FST] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_INTEGER_RING_ZPOW THEN EXISTS_TAC
    `r:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`
    ASSUME_TAC THENL
   [REWRITE_TAC[PAIR] THEN ASM_SMT_TAC[discrete_group_module; group_module];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:X`] (MATCH_MP MODULE_OF_NUM_SMUL
    (ASSUME `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_of_num (r:R ring) p = ring_0 r` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
    (ASSUME `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local-global compatibilities for Brauer reciprocity: conjugation is       *)
(* trivial on H^2, the localization of H^2(G_L, mu_n) along conjugate        *)
(* embeddings and across a level, the restriction of mu_n-classes between    *)
(* local fields, the localization and the maps induced by mu_n -> units,     *)
(* conjugate places of an intermediate field, and the local invariants of    *)
(* mu_(p^m)-classes (the normalization of CFT_BRAUER_RECIPROCITY_PPOW from   *)
(* the Br-form invariants, and the restriction formula in that form).        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_GALOIS_TO_GLOBAL_CONJUGATE = prove
 (`!(k:A ring) (c:C ring) j sg t.
     ring_monomorphism(k,c) j /\ sg permutes ring_carrier k /\
     (!x. x IN ring_carrier k
          ==> local_galois_to_global (k,c) j t x IN ring_carrier k /\
              j(local_galois_to_global (k,c) j t x) = t(j x))
     ==> local_galois_to_global (k,c) (j o sg) t =
         inverse sg o local_galois_to_global (k,c) j t o sg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERMUTES_INVERSE) THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:A` THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [local_galois_to_global] THEN
  BETA_TAC THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:A` THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(sg:A->A) x IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    ABBREV_TAC `w = local_galois_to_global (k:A ring,c:C ring) j t
                ((sg:A->A) x)` THEN
    SUBGOAL_THEN `(w:A) IN ring_carrier k /\ (j:A->C) w = t(j((sg:A->A) x))`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "w" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(sg:A->A) y = w` (fun th -> ASM_MESON_TAC[th]) THEN
      SUBGOAL_THEN `(sg:A->A) y IN ring_carrier k` ASSUME_TAC THENL
       [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "ring_monomorphism" with Failure _ -> false)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[PERMUTES_IN_IMAGE]];
    SUBGOAL_THEN `(sg:A->A) x = x` SUBST1_TAC THENL
     [ASM_SMT_TAC[permutes]; ALL_TAC] THEN
    REWRITE_TAC[local_galois_to_global] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[permutes]]);;

let GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_ROOTS_CONJUGATE = prove
 (`!n (k:A ring) e q (c:C ring)
   (hq:((num->int->bool)#(num->int->bool)->bool)->C) j sg
     (z:((num->A->A)->A)->bool).
     ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     prime q /\ algebraic_extension(padic_number_field q,c) hq /\
     algebraically_closed_field c /\ ring_monomorphism(k,c) j /\
     sg IN group_carrier(galois_group(subfield_generated k e,k) I) /\
     z IN group_carrier(FST(group_continuous_cohomology
            (galois_group(subfield_generated k e,k) I)
            (krull_topology(subfield_generated k e,k) I)
            (kummer_roots (unit_group k,\m x. group_zpow (unit_group k) x m) n)
            (\f x. f x) 2))
     ==> group_continuous_compatible_cohomology_map
           (galois_group(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION
               IMAGE j e),c) I)
           (krull_topology(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION
               IMAGE j e),c) I)
           (kummer_roots (unit_group c,\m x. group_zpow (unit_group c) x m) n)
           (\f x. f x) 2 (local_galois_to_global (k,c) (j o sg)) (j o sg) z =
         group_continuous_compatible_cohomology_map
           (galois_group(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION
               IMAGE j e),c) I)
           (krull_topology(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION
               IMAGE j e),c) I)
           (kummer_roots (unit_group c,\m x. group_zpow (unit_group c) x m) n)
           (\f x. f x) 2 (local_galois_to_global (k,c) j) j z`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE I
                (ring_carrier(subfield_generated (k:A ring) {})) SUBSET e`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated (k:A ring) e,k) I`
    ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
    MAP_EVERY EXISTS_TAC
      [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`]
    LOCAL_GALOIS_TO_GLOBAL_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
    check (fun th -> try rand(rator(concl th)) = `sg:A->A` with Failure _ ->
           false)) THEN
  SUBGOAL_THEN `profinite_group
                (galois_group(subfield_generated (k:A ring) e,k) I)
                  (krull_topology(subfield_generated k e,k) I)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC]) THEN
  (let gl = `galois_group(subfield_generated (k:A ring) e,k) I`
  and tl = `krull_topology(subfield_generated (k:A ring) e,k) I` in
  let fw = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e` in
  let kw = list_mk_icomb "subfield_generated" [`c:C ring`; fw] in
  let gkw = list_mk_icomb "galois_group" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and tkw = list_mk_icomb "krull_topology" [mk_pair(kw,`c:C ring`); `I:C->C`] in
  let muk = `kummer_roots
             (unit_group (k:A ring),\m x. group_zpow (unit_group k) x m) n`
  and muc = `kummer_roots
             (unit_group (c:C ring),\m x. group_zpow (unit_group c) x m) n`
  and actk = `\f:A->A x:A. f x` and actc = `\f:C->C x:C. f x` in
  let cj = vsubst [gl, `GL:(A->A)group`]
     `\x:A->A. group_mul (GL:(A->A)group) (group_inv GL sg)
      (group_mul GL x sg)` in
  let l2g = `local_galois_to_global (k:A ring,c:C ring) j` in
  SUBGOAL_THEN `!y. y IN group_carrier(FST(kummer_roots
       (unit_group (k:A ring),\m x. group_zpow (unit_group k) x m) n)) ==> y IN
         ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[kummer_roots] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP
               (REWRITE_RULE[SUBSET]
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj
    [list_mk_icomb "discrete_group_module" [`integer_ring`; gl; tl; muk; actk];
     list_mk_icomb "discrete_group_module"
       [`integer_ring`; gkw; tkw; muc; actc];
     list_mk_icomb "module_homomorphism"
       [`integer_ring`; mk_pair(muk,muc); `j:A->C`];
     list_mk_icomb "module_homomorphism"
       [`integer_ring`; mk_pair(muk,muk); `sg:A->A`];
     list_mk_icomb "group_homomorphism" [mk_pair(gl,gl); cj];
     list_mk_icomb "continuous_map" [mk_pair(tl,tl); cj]])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(CONJUNCT1(SPEC `n:num` (MATCH_MP KUMMER_DISCRETE_GROUP_MODULE
        (ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`]
          DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP))));
      ACCEPT_TAC(CONJUNCT1(SPEC `n:num` (MATCH_MP KUMMER_DISCRETE_GROUP_MODULE
        (ISPECL [`I:C->C`; kw; `c:C ring`]
         DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP))));
      MATCH_MP_TAC MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP THEN
      ASM_SMT_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms];
      SUBGOAL_THEN (mk_eq(cj, list_mk_icomb "group_conjugation"
                          [gl; list_mk_icomb "group_inv" [gl; `sg:A->A`]]))
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; group_conjugation] THEN
        ASM_SIMP_TAC[GROUP_INV_INV];
        MATCH_MP_TAC GROUP_HOMOMORPHISM_CONJUGATION THEN
        ASM_SIMP_TAC[GROUP_INV]];
      MP_TAC(ISPECL [gl; tl; list_mk_icomb "group_inv" [gl; `sg:A->A`]]
        TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      MP_TAC(ISPECL [gl; tl; `sg:A->A`]
             TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      SUBGOAL_THEN (list_mk_icomb "topological_group" [gl; tl]) ASSUME_TAC THENL
       [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      DISCH_THEN(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP o CONJUNCT1 o
                 CONJUNCT2) THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        MP_TAC(MATCH_MP CONTINUOUS_MAP_COMPOSE
          (CONJ th1 (MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP
                     (CONJUNCT1 th2)))))) THEN
      REWRITE_TAC[o_DEF]];
    ALL_TAC]) THEN
  (let gl = `galois_group(subfield_generated (k:A ring) e,k) I`
  and tl = `krull_topology(subfield_generated (k:A ring) e,k) I` in
  let fw = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e` in
  let kw = list_mk_icomb "subfield_generated" [`c:C ring`; fw] in
  let gkw = list_mk_icomb "galois_group" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and tkw = list_mk_icomb "krull_topology" [mk_pair(kw,`c:C ring`); `I:C->C`] in
  let muk = `kummer_roots
             (unit_group (k:A ring),\m x. group_zpow (unit_group k) x m) n`
  and muc = `kummer_roots
             (unit_group (c:C ring),\m x. group_zpow (unit_group c) x m) n`
  and actk = `\f:A->A x:A. f x` and actc = `\f:C->C x:C. f x` in
  let cj = vsubst [gl, `GL:(A->A)group`]
     `\x:A->A. group_mul (GL:(A->A)group) (group_inv GL sg)
      (group_mul GL x sg)` in
  let l2g = `local_galois_to_global (k:A ring,c:C ring) j` in
  SUBGOAL_THEN
   (mk_forall(`t:C->C`,
              mk_imp(list_mk_icomb "IN"
                     [`t:C->C`; list_mk_icomb "group_carrier" [gkw]],
      mk_eq(mk_comb(`local_galois_to_global (k:A ring,c:C ring)
                     ((j:A->C) o (sg:A->A))`, `t:C->C`),
            mk_comb(cj, mk_comb(l2g, `t:C->C`))))))
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `j:A->C`; `sg:A->A`; `t:C->C`]
           LOCAL_GALOIS_TO_GLOBAL_CONJUGATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN (list_mk_icomb "IN"
                    [mk_comb(l2g, `t:C->C`); list_mk_icomb
                     "group_carrier" [gl]])
      MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
                    check (fun th ->
          try rand(concl th) = l2g with Failure _ -> false)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[IN_GALOIS_GROUP] THEN ASM_SMT_TAC[PERMUTES_IN_IMAGE]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GALOIS_GROUP]];
    ALL_TAC]) THEN
  (let gl = `galois_group(subfield_generated (k:A ring) e,k) I`
  and tl = `krull_topology(subfield_generated (k:A ring) e,k) I` in
  let fw = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e` in
  let kw = list_mk_icomb "subfield_generated" [`c:C ring`; fw] in
  let gkw = list_mk_icomb "galois_group" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and tkw = list_mk_icomb "krull_topology" [mk_pair(kw,`c:C ring`); `I:C->C`] in
  let muk = `kummer_roots
             (unit_group (k:A ring),\m x. group_zpow (unit_group k) x m) n`
  and muc = `kummer_roots
             (unit_group (c:C ring),\m x. group_zpow (unit_group c) x m) n`
  and actk = `\f:A->A x:A. f x` and actc = `\f:C->C x:C. f x` in
  let cj = vsubst [gl, `GL:(A->A)group`]
     `\x:A->A. group_mul (GL:(A->A)group) (group_inv GL sg)
      (group_mul GL x sg)` in
  let l2g = `local_galois_to_global (k:A ring,c:C ring) j` in
  MP_TAC(ISPECL [`integer_ring`; gl; tl; muk; actk; `sg:A->A`;
                 `z:((num->A->A)->A)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_CONJUGATION_2_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN (list_mk_icomb "module_homomorphism"
                [`integer_ring`; mk_pair(muk,muk); `\x:A. (sg:A->A) x`])
  ASSUME_TAC THENL [REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; gl; tl; muk; actk; gl; tl; muk; actk; gkw;
                 tkw; muc; actc;
                 cj; `\x:A. (sg:A->A) x`; l2g; `j:A->C`; `2`;
                 `z:((num->A->A)->A)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GALOIS_GROUP; o_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]) o
        check (fun th -> try rand(rator(concl th)) = `sg:A->A` &&
          fst(dest_const(fst(strip_comb(concl th)))) = "permutes" with Failure
            _ -> false));
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) l2g)) (concl th) &&
          length(fst(strip_forall(concl th))) = 2)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `z:((num->A->A)->A)->bool`)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(ISPECL [`integer_ring`; gl; tl; gkw; tkw; muk; actk; muc; actc]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC gl THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC tl THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC muk THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[o_THM; CONJUNCT2(CONJUNCT2 GALOIS_GROUP)] THEN REPEAT
      STRIP_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]) o
        check (fun th -> try rand(rator(concl th)) = `sg:A->A` &&
          fst(dest_const(fst(strip_comb(concl th)))) = "permutes" with Failure
            _ -> false)) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) l2g)) (concl th) &&
          length(fst(strip_forall(concl th))) = 2)) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) o
        check (fun th -> try rand(rator(concl th)) = `sg:A->A` &&
          fst(dest_const(fst(strip_comb(concl th)))) = "permutes" with Failure
            _ -> false)) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[o_THM]]));;

let GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_ROOTS_INTERMEDIATE = prove
 (`!n (k:A ring) e e' q (c:C ring)
   (hq:((num->int->bool)#(num->int->bool)->bool)->C) j
     (z:((num->A->A)->A)->bool).
     ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e' subfield_of k /\ number_field(subfield_generated k e') /\ e SUBSET e' /\
     prime q /\ algebraic_extension(padic_number_field q,c) hq /\
     algebraically_closed_field c /\ ring_monomorphism(k,c) j /\
     z IN group_carrier(FST(group_continuous_cohomology
            (galois_group(subfield_generated k e,k) I)
            (krull_topology(subfield_generated k e,k) I)
            (kummer_roots (unit_group k,\m x. group_zpow (unit_group k) x m) n)
            (\f x. f x) 2))
     ==> group_continuous_compatible_cohomology_map
           (galois_group(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION
               IMAGE j e'),c) I)
           (krull_topology(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION
               IMAGE j e'),c) I)
           (kummer_roots (unit_group c,\m x. group_zpow (unit_group c) x m) n)
           (\f x. f x) 2 (local_galois_to_global (k,c) j) j
           (group_continuous_restriction
              (galois_group(subfield_generated k e,k) I)
              (krull_topology(subfield_generated k e,k) I)
              (group_carrier(galois_group(subfield_generated k e',k) I))
              (kummer_roots (unit_group k,\m x. group_zpow
                             (unit_group k) x m) n)
              (\f x. f x) 2 z) =
         group_continuous_restriction
           (galois_group(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION
               IMAGE j e),c) I)
           (krull_topology(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION
               IMAGE j e),c) I)
           (group_carrier(galois_group(subfield_generated c
              (IMAGE hq (ring_carrier(padic_number_field q)) UNION IMAGE
               j e'),c) I))
           (kummer_roots (unit_group c,\m x. group_zpow (unit_group c) x m) n)
           (\f x. f x) 2
           (group_continuous_compatible_cohomology_map
              (galois_group(subfield_generated c
                 (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                  IMAGE j e),c) I)
              (krull_topology(subfield_generated c
                 (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                  IMAGE j e),c) I)
              (kummer_roots (unit_group c,\m x. group_zpow
                             (unit_group c) x m) n)
              (\f x. f x) 2 (local_galois_to_global (k,c) j) j z)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE I
                (ring_carrier(subfield_generated (k:A ring) {})) SUBSET e /\
                IMAGE I (ring_carrier(subfield_generated (k:A ring)
                                      {})) SUBSET e'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_I] THEN CONJ_TAC THEN MATCH_MP_TAC
    SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated (k:A ring) e,k) I /\
                galois_extension(subfield_generated (k:A ring) e',k) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
    MAP_EVERY EXISTS_TAC
      [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`]
    LOCAL_GALOIS_TO_GLOBAL_LEVEL) THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`]
    LOCAL_GALOIS_TO_GLOBAL_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC) THEN
  (let fw = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e`
  and fw' = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e'` in
  let kw = list_mk_icomb "subfield_generated" [`c:C ring`; fw]
  and kw' = list_mk_icomb "subfield_generated" [`c:C ring`; fw'] in
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`;
                 `e':A->bool`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:C->C`; kw; `c:C ring`; list_mk_icomb "ring_carrier" [kw']]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN MATCH_MP_TAC
    SUBFIELD_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
                 `(t:C->bool) SUBSET t' ==> s UNION t SUBSET s UNION t'`) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[group_continuous_restriction] THEN ASM_REWRITE_TAC[]) THEN
  (let fw = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e`
  and fw' = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e'` in
  let kw = list_mk_icomb "subfield_generated" [`c:C ring`; fw]
  and kw' = list_mk_icomb "subfield_generated" [`c:C ring`; fw'] in
  let gkw = list_mk_icomb "galois_group" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and tkw = list_mk_icomb "krull_topology" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and gkw' = list_mk_icomb "galois_group" [mk_pair(kw',`c:C ring`); `I:C->C`]
  and tkw' = list_mk_icomb "krull_topology"
    [mk_pair(kw',`c:C ring`); `I:C->C`] in
  let gl = `galois_group(subfield_generated (k:A ring) e,k) I`
  and tl = `krull_topology(subfield_generated (k:A ring) e,k) I`
  and gl' = `galois_group(subfield_generated (k:A ring) e',k) I`
  and tl' = `krull_topology(subfield_generated (k:A ring) e',k) I` in
  let muk = `kummer_roots
             (unit_group (k:A ring),\m x. group_zpow (unit_group k) x m) n`
  and muc = `kummer_roots
             (unit_group (c:C ring),\m x. group_zpow (unit_group c) x m) n`
  and actk = `\f:A->A x:A. f x` and actc = `\f:C->C x:C. f x` in
  let l2g = `local_galois_to_global (k:A ring,c:C ring) j` in
  SUBGOAL_THEN `!y. y IN group_carrier(FST(kummer_roots
       (unit_group (k:A ring),\m x. group_zpow (unit_group k) x m) n)) ==> y IN
         ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[kummer_roots] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP
               (REWRITE_RULE[SUBSET]
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj
    [list_mk_icomb "discrete_group_module" [`integer_ring`; gl; tl; muk; actk];
     list_mk_icomb "discrete_group_module"
       [`integer_ring`; gl'; tl'; muk; actk];
     list_mk_icomb "discrete_group_module"
       [`integer_ring`; gkw; tkw; muc; actc];
     list_mk_icomb "discrete_group_module"
       [`integer_ring`; gkw'; tkw'; muc; actc]])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    W(fun (_,w) -> let g = rand(rator(rator(rator w))) in
      let k0,l0 = dest_pair(rand(rator g)) in
      let iv = if type_of k0 = `:A ring` then `I:A->A` else `I:C->C` in
      ACCEPT_TAC(CONJUNCT1(SPEC `n:num` (MATCH_MP KUMMER_DISCRETE_GROUP_MODULE
        (ISPECL [iv; k0; l0] DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP)))));
    ALL_TAC] THEN
  ALL_TAC) THEN
  (let fw = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e`
  and fw' = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e'` in
  let kw = list_mk_icomb "subfield_generated" [`c:C ring`; fw]
  and kw' = list_mk_icomb "subfield_generated" [`c:C ring`; fw'] in
  let gkw = list_mk_icomb "galois_group" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and tkw = list_mk_icomb "krull_topology" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and gkw' = list_mk_icomb "galois_group" [mk_pair(kw',`c:C ring`); `I:C->C`] in
  let gl = `galois_group(subfield_generated (k:A ring) e,k) I`
  and tl = `krull_topology(subfield_generated (k:A ring) e,k) I`
  and gl' = `galois_group(subfield_generated (k:A ring) e',k) I` in
  MP_TAC(ISPECL [gl; list_mk_icomb "group_carrier" [gl']]
         GROUP_HOMOMORPHISM_INCLUSION) THEN
  MP_TAC(ISPECL [gkw; list_mk_icomb "group_carrier" [gkw']]
         GROUP_HOMOMORPHISM_INCLUSION) THEN
  MP_TAC(ISPECL [tl; tl; `\x:A->A. x`; list_mk_icomb "group_carrier" [gl']]
    CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
  MP_TAC(ISPECL [tkw; tkw; `\x:C->C. x`; list_mk_icomb "group_carrier" [gkw']]
    CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
  REWRITE_TAC[CONTINUOUS_MAP_ID] THEN ASM_REWRITE_TAC[] THEN REPEAT
    DISCH_TAC) THEN
  (let fw = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e`
  and fw' = `IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field q)) UNION IMAGE (j:A->C) e'` in
  let kw = list_mk_icomb "subfield_generated" [`c:C ring`; fw]
  and kw' = list_mk_icomb "subfield_generated" [`c:C ring`; fw'] in
  let gkw = list_mk_icomb "galois_group" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and tkw = list_mk_icomb "krull_topology" [mk_pair(kw,`c:C ring`); `I:C->C`]
  and gkw' = list_mk_icomb "galois_group" [mk_pair(kw',`c:C ring`); `I:C->C`]
  and tkw' = list_mk_icomb "krull_topology"
    [mk_pair(kw',`c:C ring`); `I:C->C`] in
  let gl = `galois_group(subfield_generated (k:A ring) e,k) I`
  and tl = `krull_topology(subfield_generated (k:A ring) e,k) I`
  and gl' = `galois_group(subfield_generated (k:A ring) e',k) I`
  and tl' = `krull_topology(subfield_generated (k:A ring) e',k) I` in
  let muk = `kummer_roots
             (unit_group (k:A ring),\m x. group_zpow (unit_group k) x m) n`
  and muc = `kummer_roots
             (unit_group (c:C ring),\m x. group_zpow (unit_group c) x m) n`
  and actk = `\f:A->A x:A. f x` and actc = `\f:C->C x:C. f x` in
  let l2g = `local_galois_to_global (k:A ring,c:C ring) j` in
  SUBGOAL_THEN (list_mk_conj
    [list_mk_icomb "module_homomorphism"
     [`integer_ring`; mk_pair(muk,muc); `j:A->C`];
     list_mk_icomb "module_homomorphism"
       [`integer_ring`; mk_pair(muk,muk); `\x:A. x`];
     list_mk_icomb "module_homomorphism"
       [`integer_ring`; mk_pair(muc,muc); `\x:C. x`];
     list_mk_icomb "profinite_group" [gl; tl]])
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; gl; tl; muk; actk; gl'; tl'; muk; actk; gkw';
                 tkw'; muc; actc;
                 `\x:A->A. x`; `\x:A. x`; l2g; `j:A->C`; `2`;
                 `z:((num->A->A)->A)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`integer_ring`; gl; tl; muk; actk; gkw; tkw; muc; actc; gkw';
                 tkw'; muc; actc;
                 l2g; `j:A->C`; `\x:C->C. x`; `\x:C. x`; `2`;
                 `z:((num->A->A)->A)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN BINOP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM]));;

let GALOIS_GROUP_CONTINUOUS_RESTRICTION_KUMMER_ROOTS_HOMOMORPHISM = prove
 (`!N (c:C ring) (E:C->bool) (E':C->bool).
     field c /\ galois_extension((subfield_generated (c:C ring)
                                  (E:C->bool)),c) I /\
     ring_carrier (subfield_generated (c:C ring) (E:C->bool)) SUBSET
       ring_carrier (subfield_generated (c:C ring) (E':C->bool)) /\
     finite_extension((subfield_generated (c:C ring) (E:C->bool)),
                      (subfield_generated (c:C ring) (E':C->bool))) I
     ==> module_homomorphism integer_ring
          (group_continuous_cohomology
           (galois_group((subfield_generated (c:C ring) (E:C->bool)),c) I)
           (krull_topology((subfield_generated (c:C ring) (E:C->bool)),c) I)
           (kummer_roots (unit_group (c:C ring),\n x. group_zpow (unit_group c)
                          x n) N) (\f x. f x) 2,
           group_continuous_cohomology
             (galois_group((subfield_generated (c:C ring) (E':C->bool)),c) I)
             (krull_topology((subfield_generated (c:C ring) (E':C->bool)),c) I)
             (kummer_roots (unit_group (c:C ring),\n x. group_zpow
                            (unit_group c) x n) N) (\f x. f x) 2)
          (group_continuous_restriction
           (galois_group((subfield_generated (c:C ring) (E:C->bool)),c) I)
           (krull_topology((subfield_generated (c:C ring) (E:C->bool)),c) I)
            (group_carrier(galois_group((subfield_generated (c:C ring)
                                         (E':C->bool)),c) I))
              (kummer_roots (unit_group (c:C ring),\n x. group_zpow
                             (unit_group c) x n) N) (\f x. f x) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
                 `c:C ring`; `ring_carrier
                              (subfield_generated (c:C ring) (E':C->bool))`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
                 `c:C ring`; `ring_carrier
                              (subfield_generated (c:C ring) (E':C->bool))`]
    GALOIS_GROUP_INTERMEDIATE_SUBGROUP) THEN
  MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
                 `c:C ring`; `ring_carrier
                              (subfield_generated (c:C ring) (E':C->bool))`]
    OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `galois_group((subfield_generated (c:C ring) (E:C->bool)),c)
                  (I:C->C)`; `krull_topology((subfield_generated (c:C ring)
                                              (E:C->bool)),c) (I:C->C)`;
                 `(kummer_roots (unit_group (c:C ring),\n x. group_zpow
                                 (unit_group c) x n) N)`; `\f:C->C x:C. f x`;
                 `group_carrier(galois_group((subfield_generated (c:C ring)
                                              (E':C->bool)),c) (I:C->C))`; `2`]
    GROUP_CONTINUOUS_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
      ACCEPT_TAC(CONJUNCT1(SPEC `N:num` (MATCH_MP KUMMER_DISCRETE_GROUP_MODULE
        (ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
                 `c:C ring`] DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP))))];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

let GALOIS_GROUP_CONTINUOUS_RESTRICTION_KUMMER_ROOTS_IN = prove
 (`!N (c:C ring) (E:C->bool) (E':C->bool) (y:((num->C->C)->C)->bool).
     field c /\ galois_extension((subfield_generated (c:C ring)
                                  (E:C->bool)),c) I /\
     ring_carrier (subfield_generated (c:C ring) (E:C->bool)) SUBSET
       ring_carrier (subfield_generated (c:C ring) (E':C->bool)) /\
     finite_extension((subfield_generated (c:C ring) (E:C->bool)),
                      (subfield_generated (c:C ring) (E':C->bool))) I /\
     y IN group_carrier
       (FST(group_continuous_cohomology
            (galois_group((subfield_generated (c:C ring) (E:C->bool)),c)
             (I:C->C)) (krull_topology((subfield_generated (c:C ring)
                                        (E:C->bool)),c) (I:C->C))
            (kummer_roots (unit_group (c:C ring),\n x. group_zpow (unit_group c)
                           x n) N) (\f:C->C x:C. f x) 2))
     ==> group_continuous_restriction
       (galois_group((subfield_generated (c:C ring) (E:C->bool)),c) I)
       (krull_topology((subfield_generated (c:C ring) (E:C->bool)),c) I)
           (group_carrier(galois_group((subfield_generated (c:C ring)
                                        (E':C->bool)),c) I))
             (kummer_roots (unit_group (c:C ring),\n x. group_zpow
                            (unit_group c) x n) N) (\f x. f x) 2 y IN
         group_carrier (FST(group_continuous_cohomology
                            (galois_group((subfield_generated (c:C ring)
                                           (E':C->bool)),c) (I:C->C))
                            (krull_topology((subfield_generated (c:C ring)
                                             (E':C->bool)),c) (I:C->C))
                            (kummer_roots (unit_group (c:C ring),\n
                                           x. group_zpow (unit_group c) x n) N)
                            (\f:C->C x:C. f x) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
                 `c:C ring`; `ring_carrier
                              (subfield_generated (c:C ring) (E':C->bool))`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
                 `c:C ring`; `ring_carrier
                              (subfield_generated (c:C ring) (E':C->bool))`]
    GALOIS_GROUP_INTERMEDIATE_SUBGROUP) THEN
  MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
                 `c:C ring`; `ring_carrier
                              (subfield_generated (c:C ring) (E':C->bool))`]
    OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `galois_group((subfield_generated (c:C ring) (E:C->bool)),c)
                  (I:C->C)`; `krull_topology((subfield_generated (c:C ring)
                                              (E:C->bool)),c) (I:C->C)`;
                 `(kummer_roots (unit_group (c:C ring),\n x. group_zpow
                                 (unit_group c) x n) N)`; `\f:C->C x:C. f x`;
                 `group_carrier(galois_group((subfield_generated (c:C ring)
                                              (E':C->bool)),c) (I:C->C))`; `2`]
    GROUP_CONTINUOUS_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
      ACCEPT_TAC(CONJUNCT1(SPEC `N:num` (MATCH_MP KUMMER_DISCRETE_GROUP_MODULE
        (ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
                 `c:C ring`] DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP))))];
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
               CONJUNCT1) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let GALOIS_GROUP_LOCAL_RESTRICTION_KUMMER_INCLUSION = prove
 (`!p (k:A ring) e q (c:C ring)
   (hq:((num->int->bool)#(num->int->bool)->bool)->C) (j:A->C) z.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        e subfield_of k /\ number_field(subfield_generated k e) /\
        prime q /\ algebraic_extension(padic_number_field q,c) hq /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) j /\
        z IN group_carrier(FST(group_continuous_cohomology
                               (galois_group(subfield_generated k e,k) I)
                               (krull_topology(subfield_generated k e,k) I)
                                 (kummer_roots (unit_group k,\n x. group_zpow
                                                (unit_group k) x n) p)
                                   (\f x. f x) 2))
        ==> group_continuous_cohomology_map
          (galois_group((subfield_generated c
                         (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                          IMAGE j e)),c) I)
          (krull_topology((subfield_generated c
                           (IMAGE hq (ring_carrier(padic_number_field q)) UNION
                            IMAGE j e)),c) I)
              (unit_group c,\n x. group_zpow (unit_group c) x n)
                (\f x. f x) 2 (\x. x)
              (group_continuous_compatible_cohomology_map
                 (galois_group((subfield_generated c
                                (IMAGE hq (ring_carrier(padic_number_field
                                                        q)) UNION IMAGE j e)),c)
                  I) (krull_topology((subfield_generated c
                                      (IMAGE hq (ring_carrier(padic_number_field
                                                              q)) UNION IMAGE j
                                       e)),c) I)
                 (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x
                                n) p) (\f x. f x) 2
                   (local_galois_to_global (k,c) j) j z) =
            group_continuous_compatible_cohomology_map
              (galois_group((subfield_generated c
                             (IMAGE hq (ring_carrier(padic_number_field
                                                     q)) UNION IMAGE j e)),c) I)
                (krull_topology((subfield_generated c
                                 (IMAGE hq (ring_carrier(padic_number_field
                                                         q)) UNION IMAGE j e)),
                                c) I)
              (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) 2
                (local_galois_to_global (k,c) j) j
              (group_continuous_cohomology_map
               (galois_group(subfield_generated k e,k) I)
               (krull_topology(subfield_generated k e,k) I)
                 (unit_group k,\n x. group_zpow (unit_group k) x n) (\f x. f x)
                   2 (\x. x) z)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `GL = galois_group(subfield_generated (k:A ring) e,k) I` THEN
  ABBREV_TAC `TGL = krull_topology(subfield_generated (k:A ring) e,k) I` THEN
  ABBREV_TAC `KW = subfield_generated (c:C ring)
                    (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
                       (ring_carrier(padic_number_field q)) UNION IMAGE
                         (j:A->C) e)` THEN
  ABBREV_TAC `GW = galois_group(KW:C ring,c) I` THEN
  ABBREV_TAC `TW = krull_topology(KW:C ring,c) I` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`]
    LOCAL_GALOIS_TO_GLOBAL_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(subfield_generated (k:A ring) e,k) I`
    ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
    MAP_EVERY EXISTS_TAC
      [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `profinite_group GL (TGL:(A->A)topology)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["GL"; "TGL"] THEN MATCH_MP_TAC
    PROFINITE_GALOIS_GROUP THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring GL (TGL:(A->A)topology)
      (unit_group k,\n x. group_zpow (unit_group (k:A ring)) x n) (\f x. f x) /\
    discrete_group_module integer_ring GL TGL
      (kummer_roots (unit_group k,\n x. group_zpow (unit_group (k:A ring)) x n)
       p) (\f x. f x) /\
    discrete_group_module integer_ring GW (TW:(C->C)topology)
      (unit_group c,\n x. group_zpow (unit_group (c:C ring)) x n) (\f x. f x) /\
    discrete_group_module integer_ring GW TW
      (kummer_roots (unit_group c,\n x. group_zpow (unit_group (c:C ring)) x n)
       p) (\f x. f x)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["GL"; "TGL"; "GW"; "TW"] THEN
    REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`;
                     `galois_group(subfield_generated (k:A ring) e,k) I`;
                     `krull_topology(subfield_generated (k:A ring) e,k) I`;
                     `(unit_group (k:A ring),\n x. group_zpow
                       (unit_group k) x n)`;
                     `\f:A->A x:A. f x`; `p:num`] KUMMER_DISCRETE_GROUP_MODULE);
      MP_TAC(ISPECL [`integer_ring`; `galois_group(KW:C ring,c) I`;
                     `krull_topology(KW:C ring,c) I`;
                     `(unit_group (c:C ring),\n x. group_zpow
                       (unit_group c) x n)`;
                     `\f:C->C x:C. f x`; `p:num`]
                       KUMMER_DISCRETE_GROUP_MODULE)] THEN
    REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
      (kummer_roots (unit_group k,\n x. group_zpow
                     (unit_group (k:A ring)) x n) p,
       (unit_group k,\n x. group_zpow (unit_group (k:A ring)) x n)) (\x. x) /\
    module_homomorphism integer_ring
      (kummer_roots (unit_group c,\n x. group_zpow
                     (unit_group (c:C ring)) x n) p,
       (unit_group c,\n x. group_zpow (unit_group (c:C ring)) x n)) (\x. x) /\
    module_homomorphism integer_ring
      ((unit_group k,\n x. group_zpow (unit_group (k:A ring)) x n),
       (unit_group c,\n x. group_zpow (unit_group (c:C ring)) x n)) (j:A->C) /\
    module_homomorphism integer_ring
      (kummer_roots (unit_group k,\n x. group_zpow
                     (unit_group (k:A ring)) x n) p,
       kummer_roots (unit_group c,\n x. group_zpow (unit_group (c:C ring)) x n)
         p) (j:A->C)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `GL:(A->A)group`;
                     `(unit_group (k:A ring),\n x. group_zpow
                       (unit_group k) x n)`;
                     `\f:A->A x:A. f x`; `p:num`]
                       KUMMER_SHORT_EXACT_SEQUENCE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module];
                      SIMP_TAC[group_module_homomorphism]];
      MP_TAC(ISPECL [`integer_ring`; `GW:(C->C)group`;
                     `(unit_group (c:C ring),\n x. group_zpow
                       (unit_group c) x n)`;
                     `\f:C->C x:C. f x`; `p:num`]
                       KUMMER_SHORT_EXACT_SEQUENCE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module];
                      SIMP_TAC[group_module_homomorphism]];
      SUBGOAL_THEN `group_homomorphism(unit_group (k:A ring),unit_group
                                       (c:C ring)) j` ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[module_homomorphism] THEN
      SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW
        (ASSUME `group_homomorphism(unit_group (k:A ring),unit_group
                                    (c:C ring)) j`)];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN group_carrier GW /\ y IN group_carrier(unit_group (k:A ring))
          ==> (j:A->C)(local_galois_to_global (k,c) j t y) = t(j y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `y IN group_carrier(unit_group (k:A ring))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `GL:(A->A)group`; `TGL:(A->A)topology`;
    `kummer_roots (unit_group k,\n x. group_zpow (unit_group (k:A ring)) x n)
     p`; `\f:A->A x:A. f x`;
    `GL:(A->A)group`; `TGL:(A->A)topology`;
    `(unit_group k,\n x. group_zpow (unit_group (k:A ring)) x n)`;
    `\f:A->A x:A. f x`;
    `GW:(C->C)group`; `TW:(C->C)topology`;
    `(unit_group c,\n x. group_zpow (unit_group (c:C ring)) x n)`;
    `\f:C->C x:C. f x`;
    `\x:A->A. x`; `\x:A. x`; `local_galois_to_global (k,c) (j:A->C)`;
    `j:A->C`; `2`;
    `z:((num->A->A)->A)->bool`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `GL:(A->A)group`; `TGL:(A->A)topology`;
    `kummer_roots (unit_group k,\n x. group_zpow (unit_group (k:A ring)) x n)
     p`; `\f:A->A x:A. f x`;
    `GW:(C->C)group`; `TW:(C->C)topology`;
    `kummer_roots (unit_group c,\n x. group_zpow (unit_group (c:C ring)) x n)
     p`; `\f:C->C x:C. f x`;
    `GW:(C->C)group`; `TW:(C->C)topology`;
    `(unit_group c,\n x. group_zpow (unit_group (c:C ring)) x n)`;
    `\f:C->C x:C. f x`;
    `local_galois_to_global (k,c) (j:A->C)`; `j:A->C`; `\x:C->C. x`;
    `\x:C. x`; `2`;
    `z:((num->A->A)->A)->bool`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[kummer_roots; FST] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
       can (find_term ((=) `group_carrier(unit_group (k:A ring))`))
         (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `(\x:A->A. x) o local_galois_to_global (k,c) (j:A->C) =
                local_galois_to_global (k,c) j /\
                local_galois_to_global (k,c) (j:A->C) o (\x:C->C. x) =
                  local_galois_to_global (k,c) j /\
                (j:A->C) o (\x:A. x) = j /\ (\x:C. x) o (j:A->C) = j`
  (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[FUN_EQ_THM; o_THM]);;

let NUMBER_FIELD_INTERMEDIATE_PLACE_CONJUGATE =
  let place_conj = prove
 (`!(k:A ring) e e' q (c:C ring)
   (hq:((num->int->bool)#(num->int->bool)->bool)->C) j W'.
     ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     e subfield_of k /\ number_field(subfield_generated k e) /\
     e' IN finite_galois_subfields(subfield_generated k e,k) I /\
     prime q /\ algebraic_extension(padic_number_field q,c) hq /\
     algebraically_closed_field c /\ ring_monomorphism(k,c) j /\
     prime_ideal (ring_of_integers(subfield_generated k e')) W' /\
     ring_of_num k q IN W' /\
     ring_carrier(ring_of_integers(subfield_generated k e)) INTER W' =
     {x | x IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
          (x = ring_0 k \/
           ~integral_element (padic_integer_ring q,c)
              (hq o padic_integer_inclusion q) (ring_inv c (j x)))}
     ==> ?sg. sg IN group_carrier(galois_group(subfield_generated k e,k) I) /\
              W' = {x | x IN ring_carrier(ring_of_integers(subfield_generated k
                                                           e')) /\
                        (x = ring_0 k \/
                         ~integral_element (padic_integer_ring q,c)
                            (hq o padic_integer_inclusion q)
                              (ring_inv c ((j o sg) x)))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IMAGE_I]) THEN
  SUBGOAL_THEN `(e:A->bool) SUBSET e'` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_carrier(subfield_generated (k:A ring) e) SUBSET e'` THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated (k:A ring) e')` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`subfield_generated (k:A ring) e`; `I:A->A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `v = {x | x IN ring_carrier k /\
       integral_element (padic_integer_ring q,c)
         ((hq:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion q)
         ((j:A->C) x)}` THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `j:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `mv:A->bool`) (K ALL_TAC))) THEN
  SUBGOAL_THEN `ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                              e)) SUBSET v /\
                ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                              e')) SUBSET v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
           VALUATION_SUBRING_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`;
                 `v:A->bool`; `mv:A->bool`]
                   PADIC_EMBEDDING_PLACE_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`;
                 `v:A->bool`; `mv:A->bool`]
                   PADIC_EMBEDDING_PLACE_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `W0 =
              {x | x IN ring_carrier(ring_of_integers(subfield_generated k
                                                      e')) /\
          (x = ring_0 k \/
           ~integral_element (padic_integer_ring q,c)
              ((hq:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion q)
              (ring_inv c ((j:A->C) x)))}` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers(subfield_generated (k:A ring) e'))
                W0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) e')`;
                   `ring_of_integers(k:A ring)`;
                   `I:A->A`; `mv INTER
                              ring_carrier(ring_of_integers(k:A ring))`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
        MP_TAC(ISPECL [`k:A ring`; `e':A->bool`]
               FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_REWRITE_TAC[field_extension] THEN
        SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
        EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      UNDISCH_TAC `ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                                 e')) INTER mv = W0` THEN
      ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; I_THM] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(ring_of_integers(subfield_generated
                                              (k:A ring) e)) SUBSET
                ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                              e'))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated (k:A ring) e,
                                  subfield_generated k e') I`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `finite_extension
                   (subfield_generated (k:A ring) e,subfield_generated k
                    e') I`) THEN
    SIMP_TAC[finite_extension; field_extension;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                              e)) INTER W' =
                ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                              e)) INTER mv`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `W = ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                                e)) INTER W'` THEN
  SUBGOAL_THEN `prime_ideal
                (ring_of_integers(subfield_generated (k:A ring) e)) W /\
                ~(W = {ring_0 (subfield_generated k e)}) /\
                IMAGE I W SUBSET W0 /\ IMAGE I W SUBSET W'`
                  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(subfield_generated (k:A ring) e)`;
                     `ring_of_integers(subfield_generated (k:A ring) e')`;
                     `I:A->A`; `W':A->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
          ACCEPT_TAC(ASSUME
                     `ring_homomorphism(subfield_generated (k:A ring) e,
                                        subfield_generated k e') I`);
          ACCEPT_TAC(ASSUME
                     `prime_ideal (ring_of_integers(subfield_generated
                                                    (k:A ring) e')) W'`)];
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "W" THEN
        REWRITE_TAC[I_THM] THEN SET_TAC[]];
      SUBGOAL_THEN `ring_of_num (k:A ring) q IN
                      ring_carrier(ring_of_integers(subfield_generated k e)) /\
                    ~(ring_of_num k q = ring_0 k)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`subfield_generated (k:A ring) e`; `&q:int`]
                 RING_OF_INT_IN_RING_OF_INTEGERS) THEN
          REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED; RING_OF_INT_OF_NUM;
                      RING_OF_NUM_SUBFIELD_GENERATED];
          REWRITE_TAC[RING_OF_NUM_EQ_0; ASSUME `ring_char (k:A ring) = 0`;
                      DIVIDES_ZERO] THEN
          MATCH_MP_TAC PRIME_IMP_NZ THEN ACCEPT_TAC(ASSUME `prime q`)];
        ALL_TAC] THEN
      EXPAND_TAC "W" THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; NOT_IN_EMPTY;
                  NOT_FORALL_THM] THEN
      EXISTS_TAC `ring_of_num (k:A ring) q` THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      MAP_EVERY (fun t -> MP_TAC(ASSUME t))
       [`ring_of_num (k:A ring) q IN W'`;
        `ring_of_num (k:A ring) q IN
         ring_carrier(ring_of_integers(subfield_generated k e))`;
        `~(ring_of_num (k:A ring) q = ring_0 k)`] THEN
      CONV_TAC TAUT;
      REWRITE_TAC[IMAGE_I] THEN
      MAP_EVERY (fun t -> MP_TAC(ASSUME t))
       [`W = ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                           e)) INTER mv`;
        `ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                       e')) INTER mv = W0`;
        `ring_carrier(ring_of_integers(subfield_generated (k:A ring) e)) SUBSET
         ring_carrier(ring_of_integers(subfield_generated (k:A ring) e'))`] THEN
      SET_TAC[];
      REWRITE_TAC[IMAGE_I] THEN EXPAND_TAC "W" THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                 `subfield_generated (k:A ring) e'`;
                 `W:A->bool`; `W0:A->bool`; `W':A->bool`]
                   NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated (k:A ring) e,k) I`
    ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
    MAP_EVERY EXISTS_TAC
      [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`;
                 `e':A->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `f:A->A` o REWRITE_RULE[EXTENSION; IN_IMAGE] o
             CONJUNCT2) THEN
  REWRITE_TAC[ASSUME
              `(f:A->A) IN group_carrier(galois_group(subfield_generated k e,
                                                      subfield_generated k
                                                      e') I)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` (CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC(GEN `x:A` (DISCH `(x:A) IN e'`
       (REWRITE_RULE[ASSUME `(x:A) IN e'`] (BETA_RULE(AP_THM th `x:A`))))))
    ASSUME_TAC)) THEN
  EXISTS_TAC `inverse (s:A->A)` THEN
  SUBGOAL_THEN `(s:A->A) permutes ring_carrier k /\ ring_automorphism k s`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s:A->A) IN
                 group_carrier(galois_group(subfield_generated k e,k) I)` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) e,k) I`;
                   `s:A->A`] GROUP_INV) THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 GALOIS_GROUP)] THEN DISCH_THEN
      MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->A)(ring_0 k) = ring_0 k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    UNDISCH_TAC `ring_automorphism (k:A ring) s` THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->A`; `ring_carrier(k:A ring)`] PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->A) permutes e'` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:A->A) IN group_carrier
       (galois_group(subfield_generated (k:A ring) e,subfield_generated k
                     e') I)` THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP; CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN
                ring_carrier(ring_of_integers(subfield_generated (k:A ring) e'))
                    ==> y IN e' /\ (s:A->A) y = f y /\
                        f y IN ring_carrier(ring_of_integers(subfield_generated
                                                             k e')) /\
                        inverse f y IN
                          ring_carrier(ring_of_integers(subfield_generated k
                                                        e')) /\
                        inverse s y = inverse f y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN e'` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A) IN
                   ring_carrier(ring_of_integers(subfield_generated
                                                 (k:A ring) e'))` THEN
      ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A->A`; `e':A->bool`] PERMUTES_INVERSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `inverse (f:A->A) IN group_carrier
       (galois_group(subfield_generated (k:A ring) e,subfield_generated k e')
        I)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) e,
                                   subfield_generated k e') I`;
                     `f:A->A`] GROUP_INV) THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2 GALOIS_GROUP)] THEN DISCH_THEN
        MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(ASSUME `!x:A. x IN e' ==> (f:A->A) x = s x`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) e'`;
                     `f:A->A`] GALOIS_GROUP_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                     `subfield_generated (k:A ring) e'`;
                     `inverse f:A->A`] GALOIS_GROUP_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `inverse (f:A->A) y IN e'` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`inverse(f:A->A)`; `e':A->bool`; `y:A`]
               PERMUTES_IN_IMAGE) THEN
        ASM_SIMP_TAC[PERMUTES_INVERSE];
        ALL_TAC] THEN
      SUBGOAL_THEN `(s:A->A)(inverse f y) = y`
        (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THENL
       [TRANS_TAC EQ_TRANS `(f:A->A)(inverse f y)` THEN CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC(ASSUME `!x:A. x IN e' ==> (f:A->A) x = s x`) THEN
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[ASSUME `!x. (f:A->A) (inverse f x) = x`]];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->A`; `e':A->bool`] PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `inverse (s:A->A) (ring_0 k) = ring_0 k` ASSUME_TAC THENL
   [MP_TAC(SPEC `ring_0 (k:A ring)`
           (ASSUME `!x. inverse (s:A->A) (s x) = x`)) THEN
    REWRITE_TAC[ASSUME `(s:A->A)(ring_0 k) = ring_0 k`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
                (fun th -> concl th = `IMAGE (f:A->A) W0 = W'`)) THEN
  EXPAND_TAC "W0" THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `x:A` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:A` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `inverse (s:A->A)`)) (concl th) &&
      can (find_term ((=) `inverse (f:A->A)`)) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
                  (fun th -> concl th = `(s:A->A) y = f y`)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o check
                  (fun th -> is_disj(concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:A` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `inverse (s:A->A)`)) (concl th) &&
      can (find_term ((=) `inverse (f:A->A)`)) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    EXISTS_TAC `inverse (f:A->A) x` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
                  (fun th -> concl th =
                   `inverse (s:A->A) x = inverse f x`)) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o check
                  (fun th -> is_disj(concl th))) THEN
    ASM_REWRITE_TAC[]]) in
  prove
 (`!(k:A ring) e e' eF q (c:C ring)
   (hq:((num->int->bool)#(num->int->bool)->bool)->C) (j:A->C) w.
        ring_char k = 0 /\ algebraically_closed_field k /\
          algebraically_closed_field c /\
        galois_extension(subfield_generated k {},k) I /\
        galois_extension((subfield_generated (k:A ring) e),k) I /\ e' IN
          finite_galois_subfields((subfield_generated (k:A ring) e),k) I /\
        e subfield_of k /\ eF subfield_of k /\ e SUBSET eF /\ eF SUBSET e' /\
        number_field (subfield_generated (k:A ring) e) /\ number_field
          (subfield_generated (k:A ring) e') /\ number_field
          (subfield_generated (k:A ring) eF) /\
        prime q /\ algebraic_extension(padic_number_field q,c) hq /\
          ring_monomorphism(k,c) j /\
        prime_ideal (ring_of_integers (subfield_generated (k:A ring) eF)) w /\
          ~(w = {ring_0 k}) /\
        {x | x IN ring_carrier(ring_of_integers
                               (subfield_generated (k:A ring) e)) /\ x IN w} =
          {x | x IN ring_carrier(ring_of_integers
                                 (subfield_generated (k:A ring) e)) /\
           (x = ring_0 k \/ ~integral_element (padic_integer_ring q,c)
            ((hq:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion q) (ring_inv c ((j:A->C) x)))}
        ==> ?sg. sg IN group_carrier(galois_group((subfield_generated (k:A ring)
                                                   e),k) I) /\ w = {x | x IN
                            ring_carrier(ring_of_integers (subfield_generated
                              (k:A ring) eF)) /\ (x = ring_0 k \/
                              ~integral_element (padic_integer_ring q,c)
                              ((hq:((num->int->bool)#(num->int->bool)->bool)->C)
                              o padic_integer_inclusion q) (ring_inv c
                              (((j:A->C) o sg) x)))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s subfield_of (k:A ring) /\ t subfield_of k /\ s SUBSET t
          ==> ring_homomorphism(subfield_generated k s,
                                subfield_generated k t) I`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field_extension(subfield_generated (k:A ring) s,
                                  subfield_generated k t) I` MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `t:A->bool`]
             SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                   FIELD_SUBFIELD_GENERATED];
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> concl th =
           `e' IN finite_galois_subfields(subfield_generated (k:A ring) e,
                                          k) I`)) THEN
  SUBGOAL_THEN `(e:A->bool) SUBSET e'` ASSUME_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(ASSUME t))
    [`(e:A->bool) SUBSET eF`; `(eF:A->bool) SUBSET e'`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  (* the contraction of w to L is a nonzero prime p0 = the text prime of j *)
  MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                 `subfield_generated (k:A ring) eF`; `I:A->A`;
                 `w:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
             REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                 `subfield_generated (k:A ring) eF`; `I:A->A`;
                 `p0:A->bool`; `w:A->bool`]
                   RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2
                               SUBFIELD_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[I_THM] THEN
                  DISCH_TAC] THEN
  SUBGOAL_THEN `{x | x IN
                 ring_carrier(ring_of_integers
                              (subfield_generated (k:A ring) e)) /\
                 (x = ring_0 k \/ ~integral_element (padic_integer_ring q,c)
                    ((hq:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion q) (ring_inv c ((j:A->C) x)))} =
                      (p0:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
                  (fun th -> is_eq(concl th) && rhs(concl th) =
                   `p0:A->bool`)) THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* lying over: a prime W' of O_e' above w *)
  MP_TAC(ISPECL [`subfield_generated (k:A ring) eF`;
                 `subfield_generated (k:A ring) e'`; `I:A->A`;
                 `w:A->bool`] NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `W':A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) eF`;
                 `subfield_generated (k:A ring) e'`; `I:A->A`;
                 `w:A->bool`; `W':A->bool`]
                   RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2
                               SUBFIELD_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[I_THM] THEN
                  DISCH_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) e`;
                 `subfield_generated (k:A ring) e'`; `I:A->A`;
                 `p0:A->bool`; `W':A->bool`]
                   RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2
                               SUBFIELD_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(ASSUME t))
     [`IMAGE I (p0:A->bool) SUBSET w`; `IMAGE I (w:A->bool) SUBSET W'`] THEN
    REWRITE_TAC[IMAGE_I] THEN SET_TAC[];
    REWRITE_TAC[I_THM] THEN DISCH_TAC] THEN
  (* q lies in the text prime of L, hence in W' *)
  ABBREV_TAC `v = {x | x IN ring_carrier k /\
       integral_element (padic_integer_ring q,c)
         ((hq:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion q) ((j:A->C) x)}` THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `k:A ring`;
                 `j:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `mv:A->bool`) (MP_TAC o SPEC `mv:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `&q:int`) THEN
  REWRITE_TAC[INT_DIVIDES_REFL; RING_OF_INT_OF_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_carrier(ring_of_integers(subfield_generated (k:A ring)
                                              e)) SUBSET v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
           VALUATION_SUBRING_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`;
                 `v:A->bool`; `mv:A->bool`]
                   PADIC_EMBEDDING_PLACE_PRIME_IDEAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:A ring) q IN W'` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_num (k:A ring) q IN p0` MP_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check
                  (fun th -> is_eq(concl th) && rhs(concl th) = `p0:A->bool` &&
        can (find_term ((=) `padic_integer_inclusion q`)) (lhs(concl th)))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `mv:A->bool`)) (lhs(concl th)))) THEN
      REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`; `&q:int`]
             RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED; RING_OF_INT_OF_NUM;
                  RING_OF_NUM_SUBFIELD_GENERATED];
      MAP_EVERY (fun t -> MP_TAC(ASSUME t))
       [`IMAGE I (p0:A->bool) SUBSET w`; `IMAGE I (w:A->bool) SUBSET W'`] THEN
      REWRITE_TAC[IMAGE_I] THEN SET_TAC[]];
    ALL_TAC] THEN
  (* B3S at the top level e' *)
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `e':A->bool`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `j:A->C`;
                 `W':A->bool`] place_conj) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[INTER] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `sg:A->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `sg:A->A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
                (fun th -> is_eq(concl th) && rhs(concl th) = `w:A->bool`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check
                (fun th -> is_eq(concl th) && lhs(concl th) =
                 `W':A->bool`)) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN
                 ring_carrier(ring_of_integers(subfield_generated
                                               (k:A ring) eF))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:A) IN
                ring_carrier(ring_of_integers(subfield_generated
                                              (k:A ring) e'))`
    (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(x:A) IN
               ring_carrier(ring_of_integers(subfield_generated
                                             (k:A ring) eF))` THEN
  ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
  MP_TAC(ASSUME `(eF:A->bool) SUBSET e'`) THEN SET_TAC[]);;

let LOCAL_BRAUER_INVARIANTS_KUMMER_ROOTS_POW_COMPOSE = prove
 (`!p m q (c:C ring) hq E (g:(((num->C->C)->C)->bool)->int).
    prime p /\ prime q /\ 1 <= m /\
    algebraically_closed_field c /\
    algebraic_extension(padic_number_field q,c) hq /\
    finite_extension(padic_number_field q,(subfield_generated c E)) hq /\
    (group_isomorphism
                      (subgroup_generated (FST(group_continuous_cohomology
                                   (galois_group(
                                          (subfield_generated c E),c) I)
                                   (krull_topology(
                                          (subfield_generated c E),c) I)
                                   (unit_group c,\n x. group_zpow
                                    (unit_group c) x n) (\f x. f x) 2))
                       {y | y IN group_carrier (FST(
                                    group_continuous_cohomology
                                    (galois_group(
                                          (subfield_generated c E),c) I)
                                    (krull_topology(
                                          (subfield_generated c E),c) I)
                                    (unit_group c,\n x. group_zpow
                                     (unit_group c) x n) (\f x. f x) 2))
                        /\ group_pow (FST(group_continuous_cohomology
                                    (galois_group(
                                          (subfield_generated c E),c) I)
                                    (krull_topology(
                                          (subfield_generated c E),c) I)
                                    (unit_group c,\n x. group_zpow
                                     (unit_group c) x n) (\f x. f x) 2)) y
                        (p EXP m) = group_id (FST(
                                    group_continuous_cohomology
                                    (galois_group(
                                          (subfield_generated c E),c) I)
                                    (krull_topology(
                                          (subfield_generated c E),c) I)
                                    (unit_group c,\n x. group_zpow
                                     (unit_group c) x n) (\f x. f x) 2))},
                       integer_mod_group (p EXP m)) g /\
                     !N t s.
                       0 < N /\ extension_degree((subfield_generated c E),(
                                     subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c}))) I = p EXP m /\
                       t IN ring_carrier
                         (subring_generated (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x}) /\
                       maximal_ideal (subring_generated (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x}) (ideal_generated
                            (subring_generated (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x}) {t}) /\
                       s IN group_carrier (quotient_group (galois_group(
                                          (subfield_generated c E),c) I)
                               (group_carrier(
                                      galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I))) /\
                       (!h x. h IN s /\ x IN ring_carrier c /\
                              ring_pow c x (q EXP N - 1) = ring_1 c
                              ==> h x = ring_pow c x
                                        (CARD(ring_carrier(quotient_ring
                                          (subring_generated
                                          (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x})
                                               (ideal_generated
                                          (subring_generated
                                          (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x}) {t})))))
                       ==> g
                            (group_continuous_inflation
                             (galois_group((subfield_generated c E),c) I)
                             (krull_topology((subfield_generated c E),c) I)
                              (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I))
                      (unit_group c,\n x. group_zpow (unit_group c) x n)
                              (\f x. f x) 2
                              (right_coset
                                (subgroup_generated (FST(group_cochains
                                          (quotient_group (galois_group(
                                          (subfield_generated c E),c) I)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                      (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n) 2))
                                  (group_cocycles (quotient_group
                                         (galois_group(
                                          (subfield_generated c E),c) I)
                                         (group_carrier(galois_group(
                                          (subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                      (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n)
                                    (group_quotient_action (\f x. f x)) 2))
                                (group_coboundaries (quotient_group
                                       (galois_group(
                                          (subfield_generated c E),c) I)
                                       (group_carrier(galois_group(
                                          (subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                      (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n)
                                  (group_quotient_action (\f x. f x)) 2)
                                (group_carry_cocycle (quotient_group
                                       (galois_group(
                                          (subfield_generated c E),c) I)
                                       (group_carrier(galois_group(
                                          (subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                      (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n) s t))) = &1)
    ==> group_isomorphism((FST(group_continuous_cohomology
                        (galois_group((subfield_generated c E),c) I)
                        (krull_topology((subfield_generated c E),c) I)
                        (kummer_roots (unit_group c,\n x. group_zpow
                               (unit_group c) x n) (p EXP m)) (\f x. f x)
                        2)),integer_mod_group (p EXP m))
                          ((g:(((num->C->C)->C)->bool)->int) o
           group_continuous_cohomology_map
             (galois_group((subfield_generated c E),c) I)
             (krull_topology((subfield_generated c E),c) I)
             (unit_group c,\n x. group_zpow (unit_group c) x n)
             (\f x. f x) 2 (\x:C. x)) /\
            (!N t s z.
                 0 < N /\ extension_degree(
                         (subfield_generated c E),(subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c}))) I = p EXP m /\
                 t IN ring_carrier (subring_generated (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x}) /\
                 maximal_ideal (subring_generated (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x}) (ideal_generated
                            (subring_generated (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x}) {t}) /\
                 s IN group_carrier (quotient_group
                         (galois_group((subfield_generated c E),c) I)
                         (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I))) /\
                 (!g x. g IN s /\ x IN ring_carrier c /\
                        ring_pow c x (q EXP N - 1) = ring_1 c
                        ==> g x = ring_pow c x
                                   (CARD(ring_carrier(quotient_ring
                                          (subring_generated
                                          (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x})
                                          (ideal_generated (
                                          subring_generated
                                          (subfield_generated c E)
              {x | integral_element
               (padic_integer_ring q,(subfield_generated c E))
                    (hq o padic_integer_inclusion q) x}) {t}))))) /\
                 z IN group_carrier (FST(group_continuous_cohomology
                               (galois_group((subfield_generated c E),c) I)
                               (krull_topology((subfield_generated c E),c)
                                I) (kummer_roots (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                    (p EXP m)) (\f x. f x) 2)) /\
                 group_continuous_cohomology_map
                   (galois_group((subfield_generated c E),c) I)
                   (krull_topology((subfield_generated c E),c) I)
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x) 2
                   (\x:C. x) z =
                 group_continuous_inflation
                   (galois_group((subfield_generated c E),c) I)
                   (krull_topology((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I))
                      (unit_group c,\n x. group_zpow (unit_group c) x n)
                      (\f x. f x) 2
                   (right_coset
                     (subgroup_generated (FST(group_cochains (
                                        quotient_group (galois_group(
                                          (subfield_generated c E),c) I)
                                        (group_carrier(galois_group(
                                          (subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                      (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n) 2))
                       (group_cocycles (quotient_group
                              (galois_group((subfield_generated c E),c) I)
                              (group_carrier(
                                     galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                      (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n)
                         (group_quotient_action (\f x. f x)) 2))
                     (group_coboundaries (quotient_group
                            (galois_group((subfield_generated c E),c) I)
                            (group_carrier(
                                   galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                      (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. f x)) 2)
                     (group_carry_cocycle (quotient_group
                            (galois_group((subfield_generated c E),c) I)
                            (group_carrier(
                                   galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                      (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated
                   (galois_group((subfield_generated c E),c) I)
                   (group_carrier(galois_group((subfield_generated c
              (ring_carrier (subfield_generated c E) UNION
               {x | x IN ring_carrier c /\
                    ring_pow c x (q EXP N - 1) = ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group c) x n) s t))
                 ==> ((g:(((num->C->C)->C)->bool)->int) o
           group_continuous_cohomology_map
             (galois_group((subfield_generated c E),c) I)
             (krull_topology((subfield_generated c E),c) I)
             (unit_group c,\n x. group_zpow (unit_group c) x n)
             (\f x. f x) 2 (\x:C. x)) z = &1)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `field(c:C ring) /\ field_extension(padic_number_field
         q,(subfield_generated (c:C ring) (E:C->bool)))
   (hq:((num->int->bool)#(num->int->bool)->bool)->C) /\
   algebraic_extension((subfield_generated (c:C ring) (E:C->bool)),c) I`
   STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check
                  (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "finite_extension" with Failure _ -> false)) THEN
        SIMP_TAC[finite_extension];
      MP_TAC(ISPECL [`hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `I:C->C`; `padic_number_field q`;
                   `(subfield_generated (c:C ring) (E:C->bool))`; `c:C
                   ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED;
              ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
      ANTS_TAC THENL [FIRST_ASSUM(MP_TAC o check
                                  (fun th -> try
                                   fst(dest_const(fst(strip_comb(concl th)))) =
        "finite_extension" with Failure _ -> false)) THEN
        SIMP_TAC[finite_extension]; SIMP_TAC[]]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_char (subfield_generated (c:C ring) (E:C->bool)) =
   0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN EXISTS_TAC
      `hq:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    FIRST_ASSUM(MP_TAC o check
                (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "field_extension" && rand(concl th) =
          `hq:((num->int->bool)#(num->int->bool)->bool)->C`
        with Failure _ -> false)) THEN SIMP_TAC[field_extension];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `galois_extension((subfield_generated (c:C ring) (E:C->bool)),c) I`
   ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension;
          ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
          SEPARABLE_EXTENSION_CHAR0]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (E:C->bool))`;
               `c:C ring`; `p EXP m`]
         GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED)
   THEN
  ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ; MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP
                      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
                ASSUME_TAC) ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST])) THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (FST(group_continuous_cohomology
                  (galois_group(
                         (subfield_generated (c:C ring) (E:C->bool)),c) I)
                  (krull_topology(
                         (subfield_generated (c:C ring) (E:C->bool)),c) I)
                  (unit_group (c:C ring),\n x. group_zpow (unit_group c) x
                   n) (\f x. (f:C->C) x) 2)) {y | y IN group_carrier
            (FST(group_continuous_cohomology (galois_group(
                             (subfield_generated (c:C ring) (E:C->bool)),c)
                       I) (krull_topology(
                             (subfield_generated (c:C ring) (E:C->bool)),c)
                       I) (unit_group (c:C ring),\n x. group_zpow
                       (unit_group c) x n) (\f x. (f:C->C) x) 2)) /\
            group_pow (FST(group_continuous_cohomology (galois_group(
                                    (subfield_generated (c:C ring)
                                     (E:C->bool)),c) I) (krull_topology(
                                    (subfield_generated (c:C ring)
                                     (E:C->bool)),c) I) (unit_group
                              (c:C ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:C->C) x) 2)) y (p EXP m) =
            group_id (FST(group_continuous_cohomology (galois_group(
                                    (subfield_generated (c:C ring)
                                     (E:C->bool)),c) I) (krull_topology(
                                    (subfield_generated (c:C ring)
                                     (E:C->bool)),c) I) (unit_group
                              (c:C ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:C->C) x) 2))}` THEN
      ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{y | y IN group_carrier (FST(group_continuous_cohomology
                        (galois_group((subfield_generated (c:C ring)
                                     (E:C->bool)),c) I) (krull_topology(
                                    (subfield_generated (c:C ring)
                                     (E:C->bool)),c) I) (unit_group
                              (c:C ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:C->C) x) 2)) /\ group_pow
            (FST(group_continuous_cohomology (galois_group(
                             (subfield_generated (c:C ring) (E:C->bool)),c)
                       I) (krull_topology(
                             (subfield_generated (c:C ring) (E:C->bool)),c)
                       I) (unit_group (c:C ring),\n x. group_zpow
                       (unit_group c) x n) (\f x. (f:C->C) x) 2)) y
            (p EXP m) = group_id (FST(group_continuous_cohomology
                        (galois_group((subfield_generated (c:C ring)
                                     (E:C->bool)),c) I) (krull_topology(
                                    (subfield_generated (c:C ring)
                                     (E:C->bool)),c) I) (unit_group
                              (c:C ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:C->C) x) 2))} = group_image
      ((FST(group_continuous_cohomology (galois_group(
                        (subfield_generated (c:C ring) (E:C->bool)),c) I)
            (krull_topology((subfield_generated (c:C ring) (E:C->bool)),c)
             I) (kummer_roots (unit_group (c:C ring),\n x. group_zpow
                       (unit_group c) x n) (p EXP m)) (\f x. (f:C->C) x) 2))
         ,(FST(group_continuous_cohomology (galois_group(
                           (subfield_generated (c:C ring) (E:C->bool)),c)
                     I) (krull_topology(
                           (subfield_generated (c:C ring) (E:C->bool)),c)
                     I)
               (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
               (\f x. (f:C->C) x) 2))) (group_continuous_cohomology_map
            (galois_group((subfield_generated (c:C ring) (E:C->bool)),c) I)
            (krull_topology((subfield_generated (c:C ring) (E:C->bool)),c)
             I)
            (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
            (\f x. (f:C->C) x) 2 (\x:C. x))` SUBST1_TAC THENL
     [REWRITE_TAC[group_image] THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM
      ACCEPT_TAC;
      REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE; group_monomorphism] THEN
        ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (MAP_EVERY X_GEN_TAC
   [`N:num`; `t:C`; `s:(C->C)->bool`; `z:((num->C->C)->C)->bool`] THEN
   STRIP_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]));;

let LOCAL_BRAUER_INVARIANTS_RESTRICTION_KUMMER_ROOTS_POW = prove
 (`!p q (c:C ring) hq E E' m g g' (y:((num->C->C)->C)->bool).
        prime p /\ prime q /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field q,c) hq /\
        finite_extension(padic_number_field
                q,(subfield_generated c (E:C->bool))) hq /\
        finite_extension(padic_number_field
                q,(subfield_generated c (E':C->bool))) hq /\
        ring_carrier (subfield_generated c (E:C->bool)) SUBSET
          ring_carrier (subfield_generated c (E':C->bool)) /\ 1 <= m /\
        group_isomorphism (subgroup_generated (FST (
                            group_continuous_cohomology (galois_group(
                                        (subfield_generated c (E:C->bool))
                                          ,c) I) (krull_topology(
                                        (subfield_generated c (E:C->bool))
                                          ,c) I) (unit_group c,\n x.
                                  group_zpow (unit_group c) x n)
                            (\f x. f x) 2)) {y | y IN group_carrier
                      (FST (group_continuous_cohomology (galois_group(
                                        (subfield_generated c (E:C->bool))
                                          ,c) I) (krull_topology(
                                        (subfield_generated c (E:C->bool))
                                          ,c) I) (unit_group c,\n x.
                                  group_zpow (unit_group c) x n)
                            (\f x. f x) 2)) /\ group_pow (FST (
                                  group_continuous_cohomology (
                                        galois_group((subfield_generated c
                                          (E:C->bool)),c) I) (
                                          krull_topology((
                                          subfield_generated c (E:C->bool))
                                            ,c) I) (unit_group c,\n x.
                                        group_zpow (unit_group c) x n)
                                  (\f x. f x) 2)) y (p EXP m) = group_id
                      (FST (group_continuous_cohomology (galois_group(
                                        (subfield_generated c (E:C->bool))
                                          ,c) I) (krull_topology(
                                        (subfield_generated c (E:C->bool))
                                          ,c) I) (unit_group c,\n x.
                                  group_zpow (unit_group c) x n)
                            (\f x. f x) 2))}, integer_mod_group (p EXP m))
          g /\
        (!N t s. 0 < N /\ extension_degree((subfield_generated c
                     (E:C->bool)),(subfield_generated c (ring_carrier
                           (subfield_generated c (E:C->bool)) UNION
                           {x | x IN ring_carrier c /\ ring_pow c x
                            (q EXP N - 1) = ring_1 c}))) I = p EXP m /\
                t IN ring_carrier (subring_generated
                        (subfield_generated c (E:C->bool)) {x |
                              integral_element (padic_integer_ring
                                    q,(subfield_generated c (E:C->bool)))
                              (hq o padic_integer_inclusion q) x}) /\
                  maximal_ideal (subring_generated
                        (subfield_generated c (E:C->bool)) {x |
                              integral_element (padic_integer_ring
                                    q,(subfield_generated c (E:C->bool)))
                              (hq o padic_integer_inclusion q) x})
                  (ideal_generated (subring_generated
                         (subfield_generated c (E:C->bool)) {x |
                               integral_element (padic_integer_ring
                                     q,(subfield_generated c (E:C->bool)))
                               (hq o padic_integer_inclusion q) x}) {t})
                  /\
                s IN group_carrier (quotient_group (galois_group(
                                    (subfield_generated c (E:C->bool)),c)
                              I) (group_carrier(galois_group((
                                          subfield_generated c (
                                          ring_carrier (subfield_generated
                                          c (E:C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                  /\
                (!h x. h IN s /\ x IN ring_carrier c /\ ring_pow c x
                 (q EXP N - 1) = ring_1 c
                       ==> h x = ring_pow c x (CARD(ring_carrier(
                                          quotient_ring (subring_generated
                                          (subfield_generated c
                                          (E:C->bool)) {x |
                                          integral_element (
                                          padic_integer_ring q,(
                                          subfield_generated c (E:C->bool)))
                                          (hq o padic_integer_inclusion q)
                                          x}) (ideal_generated (
                                          subring_generated (
                                          subfield_generated c (E:C->bool))
                                          {x | integral_element
                                          (padic_integer_ring q,(
                                          subfield_generated c (E:C->bool)))
                                          (hq o padic_integer_inclusion q)
                                          x}) {t})))))
                 ==> g (group_continuous_inflation (galois_group(
                                    (subfield_generated c (E:C->bool)),c)
                              I) (krull_topology(
                                    (subfield_generated c (E:C->bool)),c)
                              I) (group_carrier(galois_group((
                                          subfield_generated c (
                                          ring_carrier (subfield_generated
                                          c (E:C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I))
                        (unit_group c,\n x. group_zpow (unit_group c) x n)
                        (\f x. f x) 2 (right_coset (subgroup_generated
                                    (FST(group_cochains (quotient_group
                                          (galois_group((
                                          subfield_generated c (E:C->bool))
                                            ,c) I) (group_carrier(
                                          galois_group((subfield_generated
                                          c (ring_carrier (
                                          subfield_generated c (E:C->bool))
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated (
                                          galois_group((subfield_generated
                                          c (E:C->bool)),c) I) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c (E:C->bool))
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) 2))
                                    (group_cocycles (quotient_group
                                          (galois_group((
                                          subfield_generated c (E:C->bool))
                                            ,c) I) (group_carrier(
                                          galois_group((subfield_generated
                                          c (ring_carrier (
                                          subfield_generated c (E:C->bool))
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated (
                                          galois_group((subfield_generated
                                          c (E:C->bool)),c) I) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c (E:C->bool))
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n)
                                     (group_quotient_action (\f x. f x)) 2))
                              (group_coboundaries (quotient_group
                                     (galois_group((subfield_generated c
                                          (E:C->bool)),c) I) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c (E:C->bool))
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                     subgroup_generated (unit_group c)
                                     (group_invariants (subgroup_generated
                                          (galois_group((
                                          subfield_generated c (E:C->bool))
                                            ,c) I) (group_carrier(
                                          galois_group((subfield_generated
                                          c (ring_carrier (
                                          subfield_generated c (E:C->bool))
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                       , \n x. group_zpow (unit_group c) x
                                     n)
                               (group_quotient_action (\f x. f x)) 2)
                              (group_carry_cocycle (quotient_group
                                     (galois_group((subfield_generated c
                                          (E:C->bool)),c) I) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c (E:C->bool))
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                     subgroup_generated (unit_group c)
                                     (group_invariants (subgroup_generated
                                          (galois_group((
                                          subfield_generated c (E:C->bool))
                                            ,c) I) (group_carrier(
                                          galois_group((subfield_generated
                                          c (ring_carrier (
                                          subfield_generated c (E:C->bool))
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                       , \n x. group_zpow (unit_group c) x
                                     n) s t))) = &1) /\
        group_isomorphism (subgroup_generated (FST (
                            group_continuous_cohomology (galois_group(
                                        (subfield_generated c (E':C->bool))
                                          ,c) I) (krull_topology(
                                        (subfield_generated c (E':C->bool))
                                          ,c) I) (unit_group c,\n x.
                                  group_zpow (unit_group c) x n)
                            (\f x. f x) 2)) {y | y IN group_carrier
                      (FST (group_continuous_cohomology (galois_group(
                                        (subfield_generated c (E':C->bool))
                                          ,c) I) (krull_topology(
                                        (subfield_generated c (E':C->bool))
                                          ,c) I) (unit_group c,\n x.
                                  group_zpow (unit_group c) x n)
                            (\f x. f x) 2)) /\ group_pow (FST (
                                  group_continuous_cohomology (
                                        galois_group((subfield_generated c
                                          (E':C->bool)),c) I) (
                                        krull_topology((subfield_generated
                                          c (E':C->bool)),c) I)
                                  (unit_group c,\n x. group_zpow
                                   (unit_group c) x n) (\f x. f x) 2)) y
                      (p EXP m) = group_id (FST (
                                  group_continuous_cohomology (
                                        galois_group((subfield_generated c
                                          (E':C->bool)),c) I) (
                                        krull_topology((subfield_generated
                                          c (E':C->bool)),c) I)
                                  (unit_group c,\n x. group_zpow
                                   (unit_group c) x n) (\f x. f x) 2))},
                integer_mod_group (p EXP m)) g' /\
        (!N t s. 0 < N /\ extension_degree((subfield_generated c
                     (E':C->bool)),(subfield_generated c (ring_carrier
                           (subfield_generated c (E':C->bool)) UNION
                           {x | x IN ring_carrier c /\ ring_pow c x
                            (q EXP N - 1) = ring_1 c}))) I = p EXP m /\
                t IN ring_carrier (subring_generated
                        (subfield_generated c (E':C->bool)) {x |
                              integral_element (padic_integer_ring
                                    q,(subfield_generated c (E':C->bool)))
                              (hq o padic_integer_inclusion q) x}) /\
                  maximal_ideal (subring_generated
                        (subfield_generated c (E':C->bool)) {x |
                              integral_element (padic_integer_ring
                                    q,(subfield_generated c (E':C->bool)))
                              (hq o padic_integer_inclusion q) x})
                  (ideal_generated (subring_generated
                         (subfield_generated c (E':C->bool)) {x |
                               integral_element (padic_integer_ring
                                     q,(subfield_generated c (E':C->bool)))
                               (hq o padic_integer_inclusion q) x}) {t})
                  /\
                s IN group_carrier (quotient_group (galois_group(
                                    (subfield_generated c (E':C->bool)),c)
                              I) (group_carrier(galois_group((
                                          subfield_generated c (
                                          ring_carrier (subfield_generated
                                          c (E':C->bool)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) /\
                (!h x. h IN s /\ x IN ring_carrier c /\ ring_pow c x
                 (q EXP N - 1) = ring_1 c
                       ==> h x = ring_pow c x (CARD(ring_carrier(
                                          quotient_ring (subring_generated
                                          (subfield_generated c
                                          (E':C->bool)) {x |
                                          integral_element (
                                          padic_integer_ring q,(
                                          subfield_generated c
                                          (E':C->bool)))
                                          (hq o padic_integer_inclusion q)
                                          x}) (ideal_generated (
                                          subring_generated (
                                          subfield_generated c
                                          (E':C->bool)) {x |
                                          integral_element (
                                          padic_integer_ring q,(
                                          subfield_generated c
                                          (E':C->bool)))
                                          (hq o padic_integer_inclusion q)
                                          x}) {t})))))
                 ==> g' (group_continuous_inflation (galois_group(
                                     (subfield_generated c (E':C->bool)),c)
                               I) (krull_topology(
                                     (subfield_generated c (E':C->bool)),c)
                               I) (group_carrier(galois_group((
                                          subfield_generated c (
                                          ring_carrier (subfield_generated
                                          c (E':C->bool)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                               c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2 (right_coset (subgroup_generated
                                     (FST(group_cochains (quotient_group
                                          (galois_group((
                                          subfield_generated c
                                          (E':C->bool)),c) I) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c
                                          (E':C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                                          (subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated (
                                          galois_group((subfield_generated
                                          c (E':C->bool)),c) I)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c
                                          (E':C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                                          (unit_group c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) 2))
                                     (group_cocycles (quotient_group
                                          (galois_group((
                                          subfield_generated c
                                          (E':C->bool)),c) I) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c
                                          (E':C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                                      (subgroup_generated (unit_group c)
                                       (group_invariants (
                                          subgroup_generated (galois_group(
                                          (subfield_generated c
                                          (E':C->bool)),c) I) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c
                                          (E':C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                                        (unit_group c,\n x. group_zpow
                                         (unit_group c) x n) (\f x. f x)),
                                       \n x. group_zpow (unit_group c) x n)
                                      (group_quotient_action (\f x. f x))
                                      2)) (group_coboundaries (
                                          quotient_group (galois_group(
                                          (subfield_generated c
                                          (E':C->bool)),c) I) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c
                                          (E':C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                                     (subgroup_generated (unit_group c)
                                      (group_invariants (
                                          subgroup_generated (galois_group(
                                          (subfield_generated c
                                          (E':C->bool)),c) I) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c
                                          (E':C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                                       (unit_group c,\n x. group_zpow
                                        (unit_group c) x n) (\f x. f x)),
                                      \n x. group_zpow (unit_group c) x n)
                                     (group_quotient_action (\f x. f x)) 2)
                               (group_carry_cocycle (quotient_group
                                      (galois_group((subfield_generated c
                                          (E':C->bool)),c) I) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c
                                          (E':C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                                (subgroup_generated (unit_group c)
                                 (group_invariants (subgroup_generated
                                        (galois_group((subfield_generated
                                          c (E':C->bool)),c) I)
                                        (group_carrier(galois_group(
                                          (subfield_generated c
                                          (ring_carrier (
                                          subfield_generated c
                                          (E':C->bool)) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
                                  (unit_group c,\n x. group_zpow
                                   (unit_group c) x n) (\f x. f x)), \n x.
                                 group_zpow (unit_group c) x n) s t))) =
                   &1) /\
        y IN group_carrier(FST(group_continuous_cohomology
                               (galois_group((subfield_generated c (E:C->bool)),
                                             c) I)
                               (krull_topology((subfield_generated c
                                                (E:C->bool)),c) I)
               (kummer_roots (unit_group c,\n x. group_zpow (unit_group c) x n)
                (p EXP m)) (\f x. f x) 2))
        ==> g' (group_continuous_cohomology_map
                (galois_group((subfield_generated c (E':C->bool)),c) I)
                (krull_topology((subfield_generated c (E':C->bool)),c) I)
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x) 2 (\x:C. x)
                 (group_continuous_restriction
                  (galois_group((subfield_generated c (E:C->bool)),c) I)
                  (krull_topology((subfield_generated c (E:C->bool)),c) I)
                    (group_carrier (galois_group((subfield_generated c
                                                  (E':C->bool)),c) I))
                      (kummer_roots (unit_group c,\n x. group_zpow
                                     (unit_group c) x n) (p EXP m))
                      (\f x. f x) 2 y)) =
            (&(extension_degree((subfield_generated c (E:C->bool)),
                                (subfield_generated c (E':C->bool))) I) *
             g (group_continuous_cohomology_map
                (galois_group((subfield_generated c (E:C->bool)),c) I)
                (krull_topology((subfield_generated c (E:C->bool)),c) I)
                 (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
                   2 (\x:C. x) y)) rem &(p EXP m)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring) /\ field_extension(padic_number_field
         q,(subfield_generated (c:C ring) (E:C->bool)))
   (hq:((num->int->bool)#(num->int->bool)->bool)->C) /\
   field_extension(padic_number_field q,
                   (subfield_generated (c:C ring) (E':C->bool))) hq /\
   algebraic_extension((subfield_generated (c:C ring) (E:C->bool)),c) I`
   STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN REPEAT
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check
                  (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "finite_extension" && rand(rand(rator(concl th))) =
          `subfield_generated (c:C ring) (E:C->bool)`
        with Failure _ -> false)) THEN SIMP_TAC[finite_extension];
      FIRST_ASSUM(MP_TAC o check
                  (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "finite_extension" && rand(rand(rator(concl th))) =
          `subfield_generated (c:C ring) (E':C->bool)`
        with Failure _ -> false)) THEN SIMP_TAC[finite_extension];
      MP_TAC(ISPECL [`hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `I:C->C`; `padic_number_field q`;
                   `(subfield_generated (c:C ring) (E:C->bool))`; `c:C ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SIMP_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED;
              ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
      ANTS_TAC THENL
       [FIRST_ASSUM(MP_TAC o check
                    (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
          "finite_extension" && rand(rand(rator(concl th))) =
            `subfield_generated (c:C ring) (E:C->bool)`
          with Failure _ -> false)) THEN SIMP_TAC[finite_extension];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (subfield_generated (c:C ring) (E:C->bool)) = 0`
    ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN EXISTS_TAC
      `hq:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    FIRST_ASSUM(MP_TAC o check
                (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "field_extension" && rand(rand(rator(concl th))) =
          `subfield_generated (c:C ring) (E:C->bool)`
        with Failure _ -> false)) THEN SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension((subfield_generated (c:C ring) (E:C->bool)),c)
                I` ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0]; ALL_TAC]) THEN
  (let ge = `galois_group((subfield_generated (c:C ring) (E:C->bool)),c) I`
  and te = `krull_topology((subfield_generated (c:C ring) (E:C->bool)),c) I`
  and ge' = `galois_group((subfield_generated (c:C ring) (E':C->bool)),c) I`
  and te' = `krull_topology((subfield_generated (c:C ring)
                             (E':C->bool)),c) I` in
  let muc = `kummer_roots
             (unit_group (c:C ring),\n x. group_zpow (unit_group c) x
              n) (p EXP m)`
  and uc = `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`
  and actc = `\f:C->C x:C. f x` in
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated (c:C ring) (E:C->bool)`;
                 `c:C ring`; `p EXP m`]
    GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED) THEN
  ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:C->C`;
                 `subfield_generated (c:C ring) (E:C->bool)`; `c:C ring`;
                 list_mk_icomb "ring_carrier"
                   [`subfield_generated (c:C ring) (E':C->bool)`]]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]; STRIP_TAC] THEN
  SUBGOAL_THEN (mk_conj(list_mk_icomb "subgroup_of"
                        [list_mk_icomb "group_carrier" [ge']; ge],
                        list_mk_icomb "open_in"
                          [te; list_mk_icomb "group_carrier" [ge']]))
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`;
                   `subfield_generated (c:C ring) (E:C->bool)`; `c:C ring`;
                   list_mk_icomb "ring_carrier"
                     [`subfield_generated (c:C ring) (E':C->bool)`]]
      GALOIS_GROUP_INTERMEDIATE_SUBGROUP) THEN
    MP_TAC(ISPECL [`I:C->C`;
                   `subfield_generated (c:C ring) (E:C->bool)`; `c:C ring`;
                   list_mk_icomb "ring_carrier"
                     [`subfield_generated (c:C ring) (E':C->bool)`]]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN DISCH_THEN(K ALL_TAC) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`hq:((num->int->bool)#(num->int->bool)->bool)->C`; `I:C->C`;
                   `padic_number_field q`;
                   `subfield_generated (c:C ring) (E:C->bool)`;
                   `subfield_generated (c:C ring) (E':C->bool)`]
                     FINITE_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`;
                     `ring_carrier(subfield_generated (c:C ring) (E:C->bool))`;
                     `E':C->bool`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                   FIELD_SUBFIELD_GENERATED];
      SIMP_TAC[]];
    ALL_TAC]) THEN
  (let ge = `galois_group((subfield_generated (c:C ring) (E:C->bool)),c) I`
  and te = `krull_topology((subfield_generated (c:C ring) (E:C->bool)),c) I`
  and ge' = `galois_group((subfield_generated (c:C ring) (E':C->bool)),c) I` in
  let muc = `kummer_roots
             (unit_group (c:C ring),\n x. group_zpow (unit_group c) x
              n) (p EXP m)`
  and uc = `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`
  and actc = `\f:C->C x:C. f x` in
  SUBGOAL_THEN (list_mk_conj
    [list_mk_icomb "profinite_group" [ge; te];
     list_mk_icomb "discrete_group_module" [`integer_ring`; ge; te; muc; actc];
     list_mk_icomb "discrete_group_module" [`integer_ring`; ge; te; uc; actc];
     list_mk_icomb "group_module_homomorphism"
       [`integer_ring`; ge; mk_pair(muc,uc);
                                                  mk_pair(actc,actc);
                                                  `\x:C. x`]])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
      ACCEPT_TAC(CONJUNCT1(SPEC `p EXP m` (MATCH_MP KUMMER_DISCRETE_GROUP_MODULE
        (ISPECL [`I:C->C`;
                 `subfield_generated (c:C ring) (E:C->bool)`; `c:C ring`]
          DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP))));
      REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP];
      MP_TAC(ISPECL [`integer_ring`; ge; uc; actc; `p EXP m`]
             KUMMER_SHORT_EXACT_SEQUENCE) THEN
      REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; ge; te; muc; actc; uc; actc; `\x:C. x`;
                 list_mk_icomb "group_carrier" [ge']; `2`;
                 `y:((num->C->C)->C)->bool`]
    GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`p:num`; `q:num`; `c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `E:C->bool`; `E':C->bool`; `m:num`;
                 `g:(((num->C->C)->C)->bool)->int`;
                 `g':(((num->C->C)->C)->bool)->int`]
    LOCAL_BRAUER_INVARIANTS_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE" with Failure
       _ -> false)) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  EXISTS_TAC `y:((num->C->C)->C)->bool` THEN ASM_REWRITE_TAC[]));;
