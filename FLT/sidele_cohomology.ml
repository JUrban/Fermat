(* ========================================================================= *)
(* S-ideles, S-units and their Tate cohomology for a Galois extension of     *)
(* number fields. The generic Tate cohomology of products and coinduced      *)
(* modules, the decomposition of a module by supports and the Z[G]-lattices  *)
(* are in Library/group_cohomology.ml and FLT/tate_lattices.ml. Sections 1   *)
(* and 2 have the places of l above a place of k and their decomposition     *)
(* groups. Section 3 has the infinite ideles supported on a set of places    *)
(* and the Tate cohomology of the local units at an infinite place. Section  *)
(* 4 decomposes the infinite ideles of l into coinduced modules and counts   *)
(* their Tate cohomology. Section 5 computes the Herbrand quotient of the    *)
(* S-units for a cyclic Galois group.                                        *)
(* Section 6 puts the completions at a prime Q of O_l above a prime p of O_k *)
(* into the abstract local setting, and section 7 decomposes the finite      *)
(* S-ideles into coinduced modules, counts their Tate cohomology, and proves *)
(* that the units are norms in an unramified completion. Section 8 assembles *)
(* the idele class group C_L = I_L/L^x and proves that its Herbrand quotient *)
(* is [L:K] for a cyclic extension, so that H^2(G, C_L) has [L:K] elements   *)
(* when H^1(G, C_L) is trivial.                                              *)
(*                                                                           *)
(* For a ring homomorphism h : k -> l the Galois group G = galois_group(k,l) *)
(* h acts on the infinite places w = |g| of l, g a complex embedding         *)
(* (ANT/infinite_places.ml), by f.w = w o f^-1, the place of the embedding g *)
(* o f^-1 (GALOIS_GROUP_ACTION_INFINITE_PLACES). In this action the          *)
(* transport of infinite adeles of FLT/adele_galois.ml carries the place of  *)
(* g o f to that of g, and it is the action used with place_log; it          *)
(* preserves the place of k below w. The decomposition group                 *)
(* infinite_decomposition_group (k,l) h w is the stabilizer of w             *)
(* (INFINITE_DECOMPOSITION_GROUP; by IN_INFINITE_DECOMPOSITION_GROUP f is in *)
(* it iff w o f = w). For a normal extension G is transitive on the places   *)
(* above a place of k (GALOIS_GROUP_TRANSITIVE_INFINITE_PLACES): two         *)
(* embeddings of l inducing the same place of k agree on k up to complex     *)
(* conjugation (ANT's COMPLEX_EMBEDDINGS_NORM_EQ), and two embeddings that   *)
(* agree on k differ by an element of G (the Library's                       *)
(* GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL). So the orbit of w  *)
(* is the set of places above the place below w                              *)
(* (GALOIS_GROUP_ORBIT_INFINITE_PLACE). A place of k is determined by its    *)
(* values on k (INFINITE_PLACES_EQ), every place of l lies over a place of k *)
(* (INFINITE_PLACE_BELOW), and for an algebraic extension every place of k   *)
(* lies under a place of l, since embeddings extend to the algebraically     *)
(* closed field C (INFINITE_PLACE_ABOVE).                                    *)
(*                                                                           *)
(* The counts, for a field k, a number field l and l Galois over k: the      *)
(* number of places above v times the order of D_w is the order of G at an   *)
(* infinite place, by the orbit-stabilizer theorem                           *)
(* (INFINITE_DECOMPOSITION_GROUP_INDEX), and at a nonzero prime p of O_k,    *)
(* from ANT's |D_Q| = e f and r e f = [l:k] = |G|                            *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP_INDEX).                                 *)
(* For any choice of a place a v above each infinite place v of k, w |-> (v, *)
(* the set of f with (a v) o f^-1 = w) is a G-equivariant bijection from the *)
(* places of l onto the pairs of a place v of k and a left coset of D_(a v)  *)
(* (INFINITE_PLACES_DECOMPOSITION_COSETS).                                   *)
(* For a subgroup H of G the infinite places of the fixed field of H         *)
(* correspond to the H-orbits on the places of l                             *)
(* (CARD_INFINITE_PLACES_FIXED_FIELD); through the bijection these are the   *)
(* H-orbits on the pairs.                                                    *)
(* There l need not be Galois over k: by Artin's theorem l is Galois over    *)
(* the fixed field with group H (the Library's ARTIN_FIXED_FIELD and         *)
(* GALOIS_GROUP_FIXED_FIELD), and the H-orbits are the fibres of restriction *)
(* to the fixed field.                                                       *)
(*                                                                           *)
(* The infinite ideles of l supported on a set W of infinite places,         *)
(* infinite_ideles_at l W, are the units of the infinite adele ring that are *)
(* 1 at every complex embedding whose place is not in W (in the Neukirch     *)
(* coordinates of FLT/adele_ring.ml). They form a subgroup of the units,     *)
(* monotone in W (INFINITE_IDELES_AT_SUBGROUP, INFINITE_IDELES_AT_MONO), and *)
(* the transport by f in G maps them to infinite_ideles_at l W' when f maps  *)
(* W into W' (INFINITE_IDELES_AT_TRANSPORT). G acts on the infinite adele    *)
(* ring of l by ring automorphisms (INFINITE_ADELE_GALOIS_ACTION), so        *)
(* infinite_ideles_at l W, written as the inline pair of the subgroup it     *)
(* generates, is a module over every subgroup that maps W into itself        *)
(* (GROUP_MODULE_INFINITE_IDELES_AT). At a single place w = |g0| an idele is *)
(* determined by its value at g0, which can be any nonzero complex number,   *)
(* real when g0 is real (INFINITE_IDELES_AT_PLACE_EQ,                        *)
(* INFINITE_IDELES_AT_PLACE_EXISTS), and D_w is trivial or consists of the   *)
(* identity and one f with g0 o f the conjugate of g0, for g0 not real       *)
(* (INFINITE_DECOMPOSITION_GROUP_CASES). Hence H^0_T(D_w, L_w^x) has the     *)
(* order of D_w and H^-1_T(D_w, L_w^x) is trivial                            *)
(* (INFINITE_DECOMPOSITION_TATE_COHOMOLOGY).                                 *)
(* The counts are stated with HAS_SIZE: it includes finiteness, which a HOL  *)
(* equation for CARD does not.                                               *)
(*                                                                           *)
(* For l Galois over k and a choice of a place a v above each infinite place *)
(* v of k (there is one, INFINITE_PLACE_ABOVE), the places a v are           *)
(* representatives of the G-orbits on the places of l                        *)
(* (INFINITE_PLACES_ORBIT_REPRESENTATIVES), and the projections of an        *)
(* infinite idele to the places w, equal to it at the embeddings with place  *)
(* w and to 1 elsewhere, satisfy the hypotheses of the support decomposition *)
(* (INFINITE_IDELES_PROJECTION, INFINITE_IDELES_PROJECTION_TRANSPORT,        *)
(* INFINITE_IDELES_PROJECTION_GLUE). So the units of the infinite adele ring *)
(* of l are isomorphic as a G-module to the product over the places a v of   *)
(* the modules coinduced from D_(a v) to the ideles supported at a v         *)
(* (INFINITE_IDELES_COINDUCED).                                              *)
(* With the products and Shapiro's lemma of Library/group_cohomology.ml and  *)
(* FLT/tate_lattices.ml and the local count, H^0_T(G, J_inf(l)) has size     *)
(* the product over the infinite places v of k of |G| / #{w | v} =           *)
(* |D_(a v)|, and H^-1_T(G, J_inf(l)) is trivial when G is cyclic            *)
(* (INFINITE_IDELES_TATE_COHOMOLOGY, there for a generator of G).            *)
(*                                                                           *)
(* The S-units (section 5). Let S be a finite set of nonzero primes of O_k   *)
(* and T the set of primes of O_l above S; U is the S-unit group             *)
(* s_unit_group l T written as the inline Z-module, with G acting by f x     *)
(* (GROUP_MODULE_S_UNIT_GROUP_GALOIS: v_P(f x) = v_{f^-1 P}(x), and f^-1 P   *)
(* is outside T when P is). G acts on the places W of l in T and at          *)
(* infinity, the sum type of primes and infinite places of                   *)
(* FLT/sunit_rank.ml, by f.INL Q = INL(IMAGE f Q) and f.INR v = INR(v o      *)
(* inverse f) (GALOIS_GROUP_ACTION_PLACES), and place_log l (f x) (f.w) =    *)
(* place_log l x w on W (PLACE_LOG_GALOIS_PLACE_ACTION,                      *)
(* NUMBER_FIELD_PLACE_LOG_CONJUGATE in one form), so place_log of a sum over *)
(* G of g(y g) is the sum of place_log (y g) (g^-1.w)                        *)
(* (PLACE_LOG_GALOIS_SUM). Averaging over G a choice of the dominant unit at *)
(* each infinite place and of a generator of a power of each prime           *)
(* (NUMBER_FIELD_PLACE_LOG_DOMINANT_UNIT,                                    *)
(* NUMBER_FIELD_S_UNIT_PRIME_GENERATOR) gives an equivariant family E on W   *)
(* whose logarithm at a prime Q is negative for E(INL Q) and zero for the    *)
(* other E(w), and whose logarithm at an infinite place v' is negative for   *)
(* E(INR v), v other than v' (NUMBER_FIELD_S_UNIT_DOMINANT_FAMILY). The map  *)
(* chi from the permutation lattice Z^W to U, z |-> the product of the       *)
(* E(w)^z(w), is an equivariant module homomorphism. A kernel vector of chi  *)
(* vanishes at the primes (NUMBER_FIELD_S_UNIT_LOG_ROWS), and at the         *)
(* infinite places it is a kernel vector of a matrix with negative           *)
(* off-diagonal entries and zero column sums                                 *)
(* (NUMBER_FIELD_S_UNIT_LOG_COLUMNS, the product formula), so by the sign    *)
(* lemma of FLT/tate_lattices.ml two kernel vectors that agree at one        *)
(* infinite place, or have the same sum over the infinite places, are equal  *)
(* (NUMBER_FIELD_S_UNIT_KERNEL_LINE). With the dependence lemma              *)
(* (NUMBER_FIELD_S_UNITS_DEPENDENT, for families                             *)
(* NUMBER_FIELD_S_UNIT_FAMILY_DEPENDENT) the kernel of chi is infinite       *)
(* cyclic with the trivial action (NUMBER_FIELD_S_UNIT_HERBRAND_KERNEL) and  *)
(* its cokernel is finite (NUMBER_FIELD_S_UNIT_HERBRAND_COKERNEL). A prime   *)
(* above each p in S and a place above each infinite place of k represent    *)
(* the G-orbits on W, and the product of the orders of their stabilizers is  *)
(* the product over S of |G| / #{Q | p} times the product over the infinite  *)
(* places v of k of |G| / #{w | v} (NUMBER_FIELD_PLACES_ORBIT_PRODUCT). By   *)
(* the Herbrand quotient along chi (GROUP_HERBRAND_QUOTIENT_HOMOMORPHISM),   *)
(* h(U) = h(Z^W) / h(Z), and for G cyclic with generator s both Tate groups  *)
(* of U are finite, H^0_T(U) is nonempty, and |H^0_T(U)| |G| = (prod over S  *)
(* of |G| / #{Q | p}) (prod over the infinite places of |G| / #{w | v})      *)
(* |H^-1_T(U)| (NUMBER_FIELD_S_UNIT_TATE_COHOMOLOGY).                        *)
(* The local lemma of NUMBER_FIELD_S_UNIT_HERBRAND_KERNEL that the kernel of *)
(* an equivariant module homomorphism is a G-submodule is the Library's      *)
(* GROUP_SUBMODULE_KERNEL of Library/representations.ml, outside this file's *)
(* closure.                                                                  *)
(*                                                                           *)
(* The completions at a finite place (section 6). For a nonzero prime p of   *)
(* O_k the completion O_p is a complete DVR with finite residue field and    *)
(* characteristic 0 (NUMBER_FIELD_ADIC_COMPLETION_LOCAL), the setting of the *)
(* local unit cohomology in FLT/localfield_unitcoh.ml. For Q above p, the    *)
(* free basis of O_Q over O_p makes O_Q integral over O_p                    *)
(* (FREE_BASIS_IMP_INTEGRAL_EXTENSION,                                       *)
(* DEDEKIND_ADIC_COMPLETION_INTEGRAL_EXTENSION), and since O_Q is integrally *)
(* closed the integral closure of O_p in L_Q is the image of O_Q             *)
(* (DEDEKIND_ADIC_COMPLETION_INTEGRAL_CLOSURE), where the image of the       *)
(* maximal ideal is maximal (DEDEKIND_ADIC_COMPLETION_IMAGE_MAXIMAL). For l  *)
(* Galois over k, L_Q is finite Galois over K_p, and the local automorphisms *)
(* d f of NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP give an isomorphism  *)
(* from D_Q onto Gal(L_Q/K_p) (NUMBER_FIELD_COMPLETION_GALOIS, by |D_Q| = e  *)
(* f = [L_Q:K_p]). If d f is in the local inertia group then f(x) - x is in  *)
(* Q for x in O_l, through the contraction of the completed maximal ideal,   *)
(* so a trivial inertia group I_Q gives a trivial local inertia group        *)
(* (NUMBER_FIELD_COMPLETION_INERTIA). D_Q is cyclic when I_Q is trivial,     *)
(* since it is then the Galois group of the residue extension of finite      *)
(* fields (NUMBER_FIELD_UNRAMIFIED_DECOMPOSITION_CYCLIC), and D_Q and        *)
(* Gal(L_Q/K_p) are cyclic when G is (NUMBER_FIELD_COMPLETION_CYCLIC).       *)
(*                                                                           *)
(* The finite S-ideles (section 7). For a finite Galois-stable set Sl of     *)
(* nonzero primes of O_l, the finite unit ideles outside Sl of               *)
(* FLT/unit_ideles.ml form a G-module under finite_adele_transport           *)
(* (GROUP_MODULE_FINITE_UNIT_IDELES_OUTSIDE). For each prime Q the           *)
(* projection to Q, the component at Q and 1 elsewhere, is an endomorphism   *)
(* whose image is the ideles supported at Q (FINITE_S_IDELES_PROJECTION); it *)
(* is compatible with transport (FINITE_S_IDELES_PROJECTION_TRANSPORT), and  *)
(* the projections separate and glue (FINITE_S_IDELES_PROJECTION_GLUE). G    *)
(* permutes the nonzero primes (GALOIS_GROUP_ACTION_NONZERO_PRIMES), and a   *)
(* prime a p above each nonzero prime p of O_k gives representatives of the  *)
(* orbits (NUMBER_FIELD_PRIMES_ORBIT_REPRESENTATIVES), so the finite         *)
(* S-ideles are isomorphic to the product over the a p of the modules        *)
(* coinduced from D_(a p) to the ideles supported at a p                     *)
(* (FINITE_S_IDELES_COINDUCED). Through the component at Q the ideles        *)
(* supported at Q are L_Q^x when Q is in Sl and the units of O_Q otherwise   *)
(* (FINITE_S_IDELES_LOCAL_COMPONENT); they form a D_Q-module                 *)
(* (GROUP_MODULE_FINITE_S_IDELES_AT) whose Tate groups are those of          *)
(* Gal(L_Q/K_p) on these units (FINITE_S_IDELES_AT_LOCAL_TATE, by the        *)
(* Library's GROUP_TATE_COHOMOLOGY_REINDEX). With the local results: at an   *)
(* unramified Q outside Sl both are trivial (FINITE_S_IDELES_AT_UNRAMIFIED,  *)
(* from GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED); in Sl, H^-1_T is   *)
(* trivial by Hilbert 90 (FINITE_S_IDELES_AT_HILBERT90, from                 *)
(* GROUP_TATE_COHOMOLOGY_MINUS1_GALOIS_UNIT_GROUP) and H^0_T has the order   *)
(* of D_Q when G is cyclic (FINITE_S_IDELES_AT_LOCAL_COUNT, from             *)
(* GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP). Products and Shapiro's lemma  *)
(* give the Tate groups of the finite S-ideles as products of the local ones *)
(* (FINITE_S_IDELES_TATE_PRODUCT). For the primes above a finite set S of    *)
(* nonzero primes of O_k (a finite Galois-stable set,                        *)
(* NUMBER_FIELD_PRIMES_ABOVE_SET) such that the inertia groups above the     *)
(* primes outside S are trivial, and G cyclic, H^0_T has order the product   *)
(* over S of |G| / #{Q | p} and H^-1_T is trivial                            *)
(* (FINITE_S_IDELES_TATE_COHOMOLOGY).                                        *)
(* From GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED and the norm as the  *)
(* product of the conjugates (the Library's ALGEBRA_TRACE_NORM_GALOIS),      *)
(* every unit of O_p is the norm of a unit of O_Q when I_Q is trivial        *)
(* (NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM, for the second inequality).     *)
(*                                                                           *)
(* Section 8 has the idele class group. A subgroup of the units of a ring    *)
(* that is stable under a group of ring automorphisms is a submodule of the  *)
(* integer module of units (GROUP_SUBMODULE_UNIT_SUBGROUP_ACTION), and in a  *)
(* short exact sequence 0 -> M1 -> M2 -> M3 -> 0 of modules over a finite    *)
(* cyclic group, finite Tate groups of M1 and M2 give finite Tate groups of  *)
(* M3 with h(M2) = h(M1) h(M3) (GROUP_HERBRAND_QUOTIENT_QUOTIENT, the        *)
(* companion of the Library's GROUP_HERBRAND_QUOTIENT_MULTIPLICATIVE, by the *)
(* exact hexagon of GROUP_MODULE_PERIODIC_SHORT_EXACT). The ideles I_L are a *)
(* G-module under adele_transport, with the principal ideles L^x a submodule *)
(* (GROUP_MODULE_IDELES), so C_L is the quotient module; the S-ideles I_S =  *)
(* unit_ideles_outside l Sl are a submodule for Galois-stable Sl             *)
(* (GROUP_SUBMODULE_UNIT_IDELES_OUTSIDE). The sequences 0 -> J_inf -> I_S -> *)
(* S0 -> 0, by z |-> (z,1) and SND (UNIT_IDELES_OUTSIDE_SHORT_EXACT), and 0  *)
(* -> O_S^x -> I_S -> C_L -> 0, by adele_map and the coset map               *)
(* (UNIT_IDELES_OUTSIDE_CLASS_SHORT_EXACT, exact by                          *)
(* PRINCIPAL_IDELES_INTER_UNIT_IDELES_OUTSIDE and, when the primes in Sl     *)
(* generate the class group of O_l, IDELES_PRINCIPAL_UNIT_IDELES_OUTSIDE of  *)
(* FLT/unit_ideles.ml), are short exact. A finite set S of nonzero primes    *)
(* of O_k containing the ramified ones, with the primes above S generating   *)
(* the class group, exists (NUMBER_FIELD_TATE_PRIMES_EXIST: ANT's            *)
(* FINITE_RAMIFIED and the prime divisors of chosen ideals in the finitely   *)
(* many classes). For L/K cyclic, multiplicativity on the first sequence     *)
(* with the counts of sections 4 and 7 gives h(I_S) = prod_v |G| / g_v over  *)
(* the infinite places and the primes in S, g_v the number of places of l    *)
(* above v; section 5 gives h(O_S^x) as that product divided by |G|, and the *)
(* second sequence gives both Tate groups of C_L finite and |H^0_T(G, C_L)|  *)
(* = [L:K] |H^-1_T(G, C_L)| (IDELE_CLASS_GROUP_TATE_COHOMOLOGY, the Herbrand *)
(* quotient of the idele class group). If H^1(G, C_L) is trivial as well,    *)
(* then so is H^-1_T(G, C_L), which is isomorphic to it by the Library's     *)
(* GROUP_COHOMOLOGY_1_TATE_CYCLIC; so H^0_T(G, C_L) has [L:K] elements, and  *)
(* so has H^2(G, C_L) by the Library's GROUP_COHOMOLOGY_2_CYCLIC             *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE).                               *)
(*                                                                           *)
(* The file loads FLT/adele_galois.ml, FLT/tate_lattices.ml,                 *)
(* FLT/sunit_rank.ml, FLT/unit_ideles.ml, FLT/localfield_unitcoh.ml and      *)
(* ANT/splitting_types.ml.                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 76 of the 80 theorems of this file are kept.  *)

needs "FLT/adele_galois.ml";;
needs "FLT/tate_lattices.ml";;
needs "FLT/sunit_rank.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/localfield_unitcoh.ml";;
needs "ANT/splitting_types.ml";;

(* ------------------------------------------------------------------------- *)
(* The Galois action on the infinite places. f.w = w o f^-1 maps the place   *)
(* of g to the place of the embedding RESTRICTION (ring_carrier l) (g o      *)
(* f^-1) (COMPLEX_EMBEDDINGS_COMPOSE), and it is an action since (f1 o       *)
(* f2)^-1 = f2^-1 o f1^-1 (GROUP_INV_MUL). The stabilizers are subgroups for *)
(* every function w (SUBGROUP_OF_GROUP_STABILIZER for the action on all      *)
(* functions). For transitivity, if w and w' induce the same place of k, the *)
(* embeddings of k given by g and g' agree or are conjugate; replacing g' by *)
(* its conjugate when needed, g' extends g o h, so g' = g o f for some f in  *)
(* G and w' = w o f.                                                         *)
(* ------------------------------------------------------------------------- *)

let INFINITE_PLACES_EQ = prove
 (`!k (v:A->real) v'.
        v IN infinite_places k /\ v' IN infinite_places k
        ==> (v = v' <=> !x. x IN ring_carrier k ==> v x = v' x)`,
  REWRITE_TAC[infinite_places; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `k:A ring` THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  X_GEN_TAC `g':A->complex` THEN DISCH_TAC THEN
  EQ_TAC THENL [SIMP_TAC[FUN_EQ_THM]; DISCH_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM;
                              IN_EXTENSIONAL]) THEN
  ASM_SIMP_TAC[]);;

let INFINITE_PLACE_BELOW = prove
 (`!k l (h:A->B) w.
        ring_homomorphism(k,l) h /\ w IN infinite_places l
        ==> ?v. v IN infinite_places k /\
                !x. x IN ring_carrier k ==> w(h x) = v x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:B->complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\x. norm(RESTRICTION (ring_carrier k)
                         ((g:B->complex) o (h:A->B)) x)` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RESTRICTION; o_THM]]);;

let INFINITE_PLACE_ABOVE = prove
 (`!k l (h:A->B) v.
        algebraic_extension(k,l) h /\ v IN infinite_places k
        ==> ?w. w IN infinite_places l /\
                !x. x IN ring_carrier k ==> w(h x) = v x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:A->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`h:A->B`; `g:A->complex`; `k:A ring`; `l:B ring`;
                 `complex_ring`] RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ring_homomorphism_extensions;
                IN_ELIM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':B->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x. norm((g':B->complex) x)` THEN ASM_SIMP_TAC[] THEN
  EXISTS_TAC `g':B->complex` THEN
  ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM]);;

let GALOIS_GROUP_ACTION_INFINITE_PLACES = prove
 (`!k l (h:A->B).
        group_action (galois_group(k,l) h) (infinite_places l)
                     (\f w. w o inverse f) /\
        (!f g. f IN group_carrier(galois_group(k,l) h) /\
               g IN complex_embeddings l
               ==> RESTRICTION (ring_carrier l) (g o inverse f) IN
                   complex_embeddings l /\
                   (\x. norm(g x)) o inverse f =
                   (\x. norm(RESTRICTION (ring_carrier l)
                                         (g o inverse f) x))) /\
        (!f (w:B->real) x.
                 f IN group_carrier(galois_group(k,l) h) /\
                 x IN ring_carrier k
                 ==> (w o inverse f) (h x) = w (h x))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!f g. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
          g IN complex_embeddings l
          ==> RESTRICTION (ring_carrier l) (g o inverse f) IN
              complex_embeddings l /\
              (\x. norm(g x)) o inverse f =
              (\x. norm(RESTRICTION (ring_carrier l) (g o inverse f) x))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->complex`] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_INVERSE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION] THEN
    X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `inverse (f:B->B) x = x` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [permutes] o
        MATCH_MP GALOIS_GROUP_PERMUTES) THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `inverse(f:B->B)`; `k:A ring`; `l:B ring`;
                   `x:A`] GALOIS_GROUP_FIXES) THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]] THEN
  REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP] THEN
  REWRITE_TAC[INVERSE_I; I_O_ID] THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_places; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:B->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (ring_carrier(l:B ring))
                            ((g:B->complex) o inverse(f:B->B))` THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `f':B->B`; `w:B->real`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `f:B->B`; `f':B->B`]
      GROUP_INV_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_ASSOC]]);;

let infinite_decomposition_group = new_definition
 `infinite_decomposition_group (k:A ring,l:B ring) (h:A->B) (w:B->real) =
        subgroup_generated (galois_group(k,l) h)
         {f | f IN group_carrier(galois_group(k,l) h) /\ w o inverse f = w}`;;

let INFINITE_DECOMPOSITION_GROUP = prove
 (`(!(h:A->B) k l w.
        group_carrier(infinite_decomposition_group(k,l) h w) =
        {f | f IN group_carrier(galois_group(k,l) h) /\ w o inverse f = w}) /\
   (!(h:A->B) k l w. group_id(infinite_decomposition_group(k,l) h w) = I) /\
   (!(h:A->B) k l w.
        group_inv(infinite_decomposition_group(k,l) h w) = inverse) /\
   (!(h:A->B) k l w. group_mul(infinite_decomposition_group(k,l) h w) = (o))`,
  REWRITE_TAC[infinite_decomposition_group; CONJUNCT2 SUBGROUP_GENERATED;
              CONJUNCT2 GALOIS_GROUP] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `(:B->real)`;
                 `\(f:B->B) (w:B->real). w o inverse f`; `w:B->real`]
    SUBGROUP_OF_GROUP_STABILIZER) THEN
  REWRITE_TAC[group_stabilizer; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[group_action; IN_UNIV; CONJUNCT2 GALOIS_GROUP;
              INVERSE_I; I_O_ID] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `g:B->B`; `h':B->B`]
    GROUP_INV_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_ASSOC]);;

let IN_INFINITE_DECOMPOSITION_GROUP = prove
 (`!(h:A->B) k l w f.
        f IN group_carrier(infinite_decomposition_group(k,l) h w) <=>
        f IN group_carrier(galois_group(k,l) h) /\ w o f = w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INFINITE_DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  ASM_CASES_TAC `f IN group_carrier(galois_group(k,l) (h:A->B))` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES_o o
    MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  EQ_TAC THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
  ASM_REWRITE_TAC[GSYM o_ASSOC; I_O_ID]);;

let GALOIS_GROUP_TRANSITIVE_INFINITE_PLACES = prove
 (`!k l (h:A->B) w w'.
        normal_extension(k,l) h /\
        w IN infinite_places l /\ w' IN infinite_places l /\
        (!x. x IN ring_carrier k ==> w'(h x) = w(h x))
        ==> ?f. f IN group_carrier(galois_group(k,l) h) /\ w' = w o inverse f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g:B->complex` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g':B->complex` STRIP_ASSUME_TAC)
     MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP NORMAL_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!g'':B->complex.
        g'' IN complex_embeddings l /\
        (!x. x IN ring_carrier k ==> g''((h:A->B) x) = g(h x))
        ==> ?f. f IN group_carrier(galois_group(k,l) h) /\
                (\x. norm(g'' x)) = (\x. norm(g x)) o inverse f`
  ASSUME_TAC THENL
   [X_GEN_TAC `g'':B->complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `g:B->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`]
      GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING] THEN
      UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[BIJ; SURJ] THEN
    DISCH_THEN(MP_TAC o SPEC `g'':B->complex` o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(g'':B->complex) IN complex_embeddings l` THEN
      ASM_SIMP_TAC[complex_embeddings; ring_homomorphism_extensions;
                   IN_ELIM_THM; o_THM];
      DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `inverse(f:B->B)` THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      GALOIS_GROUP_ACTION_INFINITE_PLACES))) THEN
    DISCH_THEN(MP_TAC o SPECL [`inverse(f:B->B)`; `g:B->complex`]) THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP PERMUTES_INVERSE_INVERSE o
      MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B)) IN
    complex_embeddings k /\
    RESTRICTION (ring_carrier k) ((g':B->complex) o h) IN
    complex_embeddings k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `RESTRICTION (ring_carrier k) ((g:B->complex) o (h:A->B))`;
    `RESTRICTION (ring_carrier k) ((g':B->complex) o (h:A->B))`]
    COMPLEX_EMBEDDINGS_NORM_EQ) THEN
  ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION (ring_carrier l) (cnj o (g':B->complex))`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM; CNJ_CNJ];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CNJ] THEN
    UNDISCH_TAC `(g':B->complex) IN complex_embeddings l` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[]]);;

let GALOIS_GROUP_ORBIT_INFINITE_PLACE = prove
 (`!k l (h:A->B) w.
        normal_extension(k,l) h /\ w IN infinite_places l
        ==> group_orbit (galois_group(k,l) h) (infinite_places l)
                        (\f w. w o inverse f) w =
            {w' | w' IN infinite_places l /\
                  !x. x IN ring_carrier k ==> w'(h x) = w(h x)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_GROUP_ORBIT; IN_ELIM_THM] THEN
  X_GEN_TAC `w':B->real` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(w':B->real) IN infinite_places l` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(CONJUNCT2(CONJUNCT2(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      GALOIS_GROUP_ACTION_INFINITE_PLACES))) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->real`;
                   `w':B->real`] GALOIS_GROUP_TRANSITIVE_INFINITE_PLACES) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Places above a place of k and decomposition groups. The places above v    *)
(* form the orbit of w (GALOIS_GROUP_ORBIT_INFINITE_PLACE) and D_w is the    *)
(* stabilizer, so the infinite count is ORBIT_STABILIZER_MUL. The set of f   *)
(* with (a v) o f^-1 = w is the left coset of D_(a v) through any one such f *)
(* (GROUP_ACTION_FIBRES), and a translate by g of the coset through f is the *)
(* coset through g o f (LEFT_COSET_LEFT_COSET). A place w of l lies over one *)
(* place v of k, and a v is in the orbit of w by transitivity; two places a  *)
(* v and a v' in one orbit agree on k, so v = v'                             *)
(* (INFINITE_PLACES_ORBIT_REPRESENTATIVES). For the fixed field m of H, the  *)
(* H-orbit of w is the set of places of l that agree with w on m, the        *)
(* restriction of w to m is a place of m (INFINITE_PLACE_BELOW), and         *)
(* distinct places of m have disjoint nonempty fibres (INFINITE_PLACE_ABOVE, *)
(* INFINITE_PLACES_EQ).                                                      *)
(* ------------------------------------------------------------------------- *)

let INFINITE_DECOMPOSITION_GROUP_INDEX = prove
 (`!k l (h:A->B) v w.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        w IN infinite_places l /\ (!x. x IN ring_carrier k ==> w(h x) = v x)
        ==> FINITE {w' | w' IN infinite_places l /\
                         !x. x IN ring_carrier k ==> w'(h x) = v x} /\
            CARD {w' | w' IN infinite_places l /\
                       !x. x IN ring_carrier k ==> w'(h x) = v x} *
            CARD(group_carrier(infinite_decomposition_group(k,l) h w)) =
            CARD(group_carrier(galois_group(k,l) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{w' | w' IN infinite_places l /\
          !x. x IN ring_carrier k ==> w'((h:A->B) x) = v x} =
    group_orbit (galois_group(k,l) h) (infinite_places l)
                (\f (w:B->real). w o inverse f) w`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP_ORBIT_INFINITE_PLACE;
                 GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_GROUP_ORBIT; FINITE_INFINITE_PLACES] THEN
  SUBGOAL_THEN
   `group_carrier(infinite_decomposition_group(k,l) (h:A->B) w) =
    group_stabilizer (galois_group(k,l) h) (\f (w:B->real). w o inverse f) w`
  SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_DECOMPOSITION_GROUP; group_stabilizer];
    ALL_TAC] THEN
  MATCH_MP_TAC ORBIT_STABILIZER_MUL THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_ACTION_INFINITE_PLACES] THEN
  MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[]);;

let NUMBER_FIELD_DECOMPOSITION_GROUP_INDEX = prove
 (`!k l (h:A->B) p Q.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> FINITE {P | prime_ideal (ring_of_integers l) P /\
                        IMAGE h p SUBSET P} /\
            CARD {P | prime_ideal (ring_of_integers l) P /\
                      IMAGE h p SUBSET P} *
            CARD(group_carrier(decomposition_group(k,l) h Q)) =
            CARD(group_carrier(galois_group(k,l) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[MULT_ASSOC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_PRIME_IDEALS_ABOVE];
    ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD]]);;

let INFINITE_PLACES_ORBIT_REPRESENTATIVES = prove
 (`!k l (h:A->B) a.
        ring_homomorphism(k,l) h /\ normal_extension(k,l) h /\
        (!v. v IN infinite_places k
             ==> a v IN infinite_places l /\
                 !x. x IN ring_carrier k ==> a v (h x) = v x)
        ==> IMAGE a (infinite_places k) SUBSET infinite_places l /\
            !w. w IN infinite_places l
                ==> ?!w0. w0 IN IMAGE a (infinite_places k) /\
                          group_orbit (galois_group(k,l) h) (infinite_places l)
                                      (\f w. w o inverse f) w w0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a"))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->real`]
    INFINITE_PLACE_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->real` STRIP_ASSUME_TAC) THEN
  USE_THEN "a" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
    `(v:A->real) IN infinite_places k`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE] THEN EXISTS_TAC `(a:(A->real)->(B->real)) v` THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_orbit] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->real`;
                   `(a:(A->real)->(B->real)) v`]
      GALOIS_GROUP_TRANSITIVE_INFINITE_PLACES) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:B->real` THEN
  REWRITE_TAC[IN_IMAGE; group_orbit] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `v':A->real` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "a" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
    `(v':A->real) IN infinite_places k`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->real`; `v:A->real`]
    INFINITE_PLACES_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
     rand(concl th) = `(a:(A->real)->(B->real)) v'` then
     MP_TAC(AP_THM th `(h:A->B) x`) else failwith "") THEN
  MP_TAC(CONJUNCT2(CONJUNCT2(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GALOIS_GROUP_ACTION_INFINITE_PLACES))) THEN
  DISCH_THEN(MP_TAC o SPECL [`f:B->B`; `w:B->real`; `x:A`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The infinite ideles supported on a set of places and the local Tate       *)
(* cohomology at an infinite place. The transport by f in G acts on infinite *)
(* adeles by z |-> (g |-> z(g o f)), so an idele that is 1 off the           *)
(* embeddings with places in W is mapped to one that is 1 off the embeddings *)
(* with places in the image of W under f.w = w o f^-1. An embedding g has    *)
(* the same place as g0 iff g is g0 or its conjugate                         *)
(* (INFINITE_PLACE_EMBEDDINGS_EQ), and an infinite adele takes conjugate     *)
(* values at conjugate embeddings, so an idele supported at |g0| is          *)
(* determined by its value at g0 (IN_INFINITE_IDELES_AT_PLACE,               *)
(* INFINITE_IDELES_AT_PLACE_EQ); if g0 is real that value is real. The       *)
(* projection of an idele z to the place w is a unit, being 1 or a value of  *)
(* z at each embedding and taking conjugate values at conjugate embeddings,  *)
(* and a homomorphism with image the ideles supported at w; transport by f   *)
(* carries the projection to w to the projection to w o f^-1, since the      *)
(* place of g o f is (the place of g) o f; and the projections determine z,  *)
(* while compatible projections u w glue to the idele with value u (place of *)
(* g) g at g. For f in G, the place |g0| is fixed by f iff g0 o f is g0 or   *)
(* the conjugate of g0, and g0 o f = g0 only for f = I                       *)
(* (INFINITE_DECOMPOSITION_GROUP_EMBEDDING), so D_w has at most two elements *)
(* (INFINITE_DECOMPOSITION_GROUP_CASES). If D_w is trivial both Tate groups  *)
(* of the trivial group are trivial and H^0_T has one element. If D_w = {I,  *)
(* f} the module is C^x with f acting by complex conjugation: the invariants *)
(* are the nonzero reals and the norms u cnj(u) the positive reals, so H^0_T *)
(* has two elements (CARD_QUOTIENT_GROUP_TWO_COSETS); an element of the      *)
(* kernel of the norm, u cnj(u) = 1, is v / cnj(v) for v the complex square  *)
(* root of u, which is in the augmentation span, so H^-1_T is trivial.       *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_GALOIS_ACTION = prove
 (`!k l (h:A->B).
        group_action (galois_group(k,l) h)
                     (ring_carrier(infinite_adele_ring l))
                     (infinite_adele_transport (l,l)) /\
        !f. f IN group_carrier(galois_group(k,l) h)
            ==> ring_homomorphism(infinite_adele_ring l,infinite_adele_ring l)
                                 (infinite_adele_transport (l,l) f)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_homomorphism(infinite_adele_ring l,infinite_adele_ring l)
                             (infinite_adele_transport (l,l) f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:B->B`; `z:(B->complex)->complex`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[INFINITE_ADELE_TRANSPORT_I];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `f':B->B`; `z:(B->complex)->complex`] THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFINITE_ADELE_TRANSPORT_COMPOSE THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]]);;

let infinite_ideles_at = new_definition
 `infinite_ideles_at (l:B ring) (W:(B->real)->bool) =
        {z | ring_unit (infinite_adele_ring l) z /\
             !g. g IN complex_embeddings l /\ ~((\x. norm(g x)) IN W)
                 ==> z g = Cx(&1)}`;;

let INFINITE_IDELES_AT_SUBGROUP = prove
 (`!(l:B ring) W.
        infinite_ideles_at l W subgroup_of unit_group(infinite_adele_ring l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; infinite_ideles_at; SUBSET; IN_ELIM_THM;
              UNIT_GROUP] THEN
  SIMP_TAC[RING_UNIT_1; RING_UNIT_MUL; RING_UNIT_INV] THEN
  SIMP_TAC[RING_INV_INFINITE_ADELE_RING; INFINITE_ADELE_RING; RESTRICTION;
           COMPLEX_INV_1; COMPLEX_MUL_LID]);;

let INFINITE_IDELES_AT_TRANSPORT = prove
 (`!k l (h:A->B) f W W' z.
        f IN group_carrier(galois_group(k,l) h) /\
        (!w. w IN W ==> w o inverse f IN W') /\
        z IN infinite_ideles_at l W
        ==> infinite_adele_transport (l,l) f z IN infinite_ideles_at l W'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[infinite_ideles_at; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN
    ASM_SMT_TAC[INFINITE_ADELE_GALOIS_ACTION];
    ALL_TAC] THEN
  X_GEN_TAC `g:B->complex` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier l) ((g:B->complex) o (f:B->B)) IN
    complex_embeddings l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  SUBGOAL_THEN
   `(\x. norm(RESTRICTION (ring_carrier l) ((g:B->complex) o (f:B->B)) x)) o
    inverse f = (\x. norm(g x))`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION] THEN
  X_GEN_TAC `x:B` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES o
    MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERMUTES_INVERSE o
    MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(inverse(f:B->B) x IN ring_carrier l) /\ inverse f x = x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[permutes]; ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[]);;

let INFINITE_PLACE_EMBEDDINGS_EQ = prove
 (`!l (g0:B->complex) g.
        g0 IN complex_embeddings l /\ g IN complex_embeddings l
        ==> ((\x. norm(g x)) = (\x. norm(g0 x)) <=>
             g = g0 \/ g = RESTRICTION (ring_carrier l) (cnj o g0))`,
  (* ANT/infinite_places.ml *)
  MATCH_ACCEPT_TAC COMPLEX_EMBEDDINGS_NORM_FUN_EQ);;

let IN_INFINITE_IDELES_AT_PLACE = prove
 (`!l (g0:B->complex) z.
        g0 IN complex_embeddings l
        ==> (z IN infinite_ideles_at l {\x. norm(g0 x)} <=>
             z IN ring_carrier(infinite_adele_ring l) /\ ~(z g0 = Cx(&0)) /\
             !g. g IN complex_embeddings l /\ ~(g = g0) /\
                 ~(g = RESTRICTION (ring_carrier l) (cnj o g0))
                 ==> z g = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[infinite_ideles_at; IN_ELIM_THM; IN_SING;
              RING_UNIT_INFINITE_ADELE_RING; IMP_CONJ] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings l
        ==> ((\x. norm((g:B->complex) x)) = (\x. norm(g0 x)) <=>
             g = g0 \/ g = RESTRICTION (ring_carrier l) (cnj o g0))`
  (fun th -> SIMP_TAC[th; DE_MORGAN_THM; IMP_CONJ]) THENL
   [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDINGS_EQ]; ALL_TAC] THEN
  ASM_CASES_TAC `(z:(B->complex)->complex) IN
    ring_carrier(infinite_adele_ring l)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `g:B->complex = g0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `g = RESTRICTION (ring_carrier l) (cnj o (g0:B->complex))` THENL
   [UNDISCH_TAC
     `(z:(B->complex)->complex) IN ring_carrier(infinite_adele_ring l)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g0:B->complex` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[CNJ_EQ_0];
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING]);;

let INFINITE_IDELES_AT_PLACE_EQ = prove
 (`!l (g0:B->complex) z z'.
        g0 IN complex_embeddings l /\
        z IN infinite_ideles_at l {\x. norm(g0 x)} /\
        z' IN infinite_ideles_at l {\x. norm(g0 x)}
        ==> (z = z' <=> z g0 = z' g0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[IN_INFINITE_IDELES_AT_PLACE] THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
  ASM_CASES_TAC `(g:B->complex) IN complex_embeddings l` THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[MESON[IN]
     `!s (f:A->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN ASM_SIMP_TAC[]] THEN
  ASM_CASES_TAC `g:B->complex = g0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `g = RESTRICTION (ring_carrier l) (cnj o (g0:B->complex))` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->complex` o check
   (fun th -> is_forall(concl th) &&
              free_in `z':(B->complex)->complex` (concl th) &&
              can (find_term ((=) `Cx(&1)`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->complex` o check
   (fun th -> is_forall(concl th) &&
              free_in `z:(B->complex)->complex` (concl th) &&
              can (find_term ((=) `Cx(&1)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let INFINITE_IDELES_AT_PLACE_EXISTS = prove
 (`!l (g0:B->complex) a.
        g0 IN complex_embeddings l /\ ~(a = Cx(&0)) /\
        (RESTRICTION (ring_carrier l) (cnj o g0) = g0 ==> cnj a = a)
        ==> ?z. z IN infinite_ideles_at l {\x. norm(g0 x)} /\ z g0 = a`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = \g:B->complex. RESTRICTION (ring_carrier l) (cnj o g)` THEN
  SUBGOAL_THEN
   `!g:B->complex. RESTRICTION (ring_carrier l) (cnj o g) = c g`
  (LABEL_TAC "cdef") THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:B->complex. g IN complex_embeddings l
                   ==> c g IN complex_embeddings l /\ c(c g) = g`
  (LABEL_TAC "cemb") THENL
   [EXPAND_TAC "c" THEN
    SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings l)
     (\g:B->complex. if g = g0 then a
                     else if g = (c:(B->complex)->(B->complex)) g0
                     then cnj a else Cx(&1))` THEN
  ASM_SIMP_TAC[IN_INFINITE_IDELES_AT_PLACE; RESTRICTION] THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  USE_THEN "cdef" (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC
   `RESTRICTION (ring_carrier l) (cnj o (g0:B->complex)) = g0
    ==> cnj a = a` THEN
  USE_THEN "cdef" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
  USE_THEN "cemb" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(g:B->complex) IN complex_embeddings l`)) THEN
  USE_THEN "cemb" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(g0:B->complex) IN complex_embeddings l`)) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_CASES_TAC `g:B->complex = g0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `g = (c:(B->complex)->(B->complex)) g0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[CNJ_CNJ] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CNJ];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~((c:(B->complex)->(B->complex)) g = g0) /\ ~(c g = c g0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o
     AP_TERM `c:(B->complex)->(B->complex)`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[CNJ_CX]]);;

let INFINITE_IDELES_PROJECTION = prove
 (`!(l:B ring) w.
        group_homomorphism
         (unit_group(infinite_adele_ring l),unit_group(infinite_adele_ring l))
         (\z. RESTRICTION (complex_embeddings l)
                (\g. if (\x. norm(g x)) = w then z g else Cx(&1))) /\
        IMAGE (\z. RESTRICTION (complex_embeddings l)
                     (\g. if (\x. norm(g x)) = w then z g else Cx(&1)))
              (group_carrier(unit_group(infinite_adele_ring l))) =
        infinite_ideles_at l {w} /\
        !z. z IN infinite_ideles_at l {w}
            ==> RESTRICTION (complex_embeddings l)
                 (\g. if (\x. norm(g x)) = w then z g else Cx(&1)) = z`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings l
        ==> RESTRICTION (ring_carrier l) (cnj o g) IN complex_embeddings l /\
            (\x. norm(RESTRICTION (ring_carrier l) (cnj o g) x)) =
            (\x. norm((g:B->complex) x))`
  (LABEL_TAC "cg") THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN
    MP_TAC(ISPECL [`l:B ring`; `g:B->complex`;
                   `RESTRICTION (ring_carrier l) (cnj o (g:B->complex))`]
      INFINITE_PLACE_EMBEDDINGS_EQ) THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. ring_unit (infinite_adele_ring l) z
        ==> ring_unit (infinite_adele_ring (l:B ring))
             (RESTRICTION (complex_embeddings l)
               (\g. if (\x. norm(g x)) = w then z g else Cx(&1)))`
  (LABEL_TAC "un") THENL
   [X_GEN_TAC `z:(B->complex)->complex` THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `g:B->complex` THEN DISCH_TAC THENL
     [USE_THEN "cg" (MP_TAC o C MATCH_MP (ASSUME
       `(g:B->complex) IN complex_embeddings l`)) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
      ASM_SIMP_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN infinite_ideles_at (l:B ring) {w}
        ==> RESTRICTION (complex_embeddings l)
             (\g. if (\x. norm(g x)) = w then z g else Cx(&1)) = z`
  (LABEL_TAC "fix") THENL
   [X_GEN_TAC `z:(B->complex)->complex` THEN
    REWRITE_TAC[infinite_ideles_at; IN_ELIM_THM; IN_SING] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit (infinite_adele_ring (l:B ring)) z` THEN
      REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                  IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
      MESON_TAC[IN];
      X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    CONJ_TAC THENL [USE_THEN "un" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`z:(B->complex)->complex`; `y:(B->complex)->complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID];
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:(B->complex)->complex` THEN
    REWRITE_TAC[IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:(B->complex)->complex` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[infinite_ideles_at; IN_ELIM_THM; IN_SING] THEN
      CONJ_TAC THENL
       [USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[RESTRICTION]];
      DISCH_TAC THEN EXISTS_TAC `z:(B->complex)->complex` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "fix" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `z IN infinite_ideles_at (l:B ring) {w}` THEN
        SIMP_TAC[infinite_ideles_at; IN_ELIM_THM]]]]);;

let INFINITE_IDELES_PROJECTION_TRANSPORT = prove
 (`!k l (h:A->B) f w z.
        f IN group_carrier(galois_group(k,l) h)
        ==> infinite_adele_transport (l,l) f
             (RESTRICTION (complex_embeddings l)
               (\g. if (\x. norm(g x)) = w then z g else Cx(&1))) =
            RESTRICTION (complex_embeddings l)
             (\g. if (\x. norm(g x)) = w o inverse f
                  then infinite_adele_transport (l,l) f z g else Cx(&1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  REWRITE_TAC[infinite_adele_transport; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier l) ((g:B->complex) o (f:B->B)) IN
    complex_embeddings l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. norm(RESTRICTION (ring_carrier l) ((g:B->complex) o (f:B->B)) x)) =
     (w:B->real) <=>
     (\x. norm(g x)) = w o inverse f)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x. norm(RESTRICTION (ring_carrier l) ((g:B->complex) o (f:B->B)) x) =
          norm(g(f x))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN REWRITE_TAC[RESTRICTION; o_THM] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
      ASM_SMT_TAC[permutes];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let INFINITE_IDELES_PROJECTION_GLUE = prove
 (`!l:B ring.
        (!z z'. z IN group_carrier(unit_group(infinite_adele_ring l)) /\
                z' IN group_carrier(unit_group(infinite_adele_ring l)) /\
                (!w. w IN infinite_places l
                     ==> RESTRICTION (complex_embeddings l)
                          (\g. if (\x. norm(g x)) = w then z g else Cx(&1)) =
                         RESTRICTION (complex_embeddings l)
                          (\g. if (\x. norm(g x)) = w then z' g else Cx(&1)))
                ==> z = z') /\
        (!u. (!w. w IN infinite_places l ==> u w IN infinite_ideles_at l {w})
             ==> ?z. z IN group_carrier(unit_group(infinite_adele_ring l)) /\
                     !w. w IN infinite_places l
                         ==> RESTRICTION (complex_embeddings l)
                              (\g. if (\x. norm(g x)) = w then z g
                                   else Cx(&1)) = u w)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings l
        ==> (\x. norm(g x)) IN infinite_places l /\
            RESTRICTION (ring_carrier l) (cnj o g) IN complex_embeddings l /\
            (\x. norm(RESTRICTION (ring_carrier l) (cnj o g) x)) =
            (\x. norm((g:B->complex) x))`
  (LABEL_TAC "cg") THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN CONJ_TAC THENL
     [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `g:B->complex` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `g:B->complex`;
                     `RESTRICTION (ring_carrier l) (cnj o (g:B->complex))`]
        INFINITE_PLACE_EMBEDDINGS_EQ) THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`z:(B->complex)->complex`; `y:(B->complex)->complex`] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_INFINITE_ADELE_RING;
                INFINITE_ADELE_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
      STRIP_ASSUME_TAC (LABEL_TAC "eq"))) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
    ASM_CASES_TAC `(g:B->complex) IN complex_embeddings l` THENL
     [ALL_TAC; ASM_SIMP_TAC[]] THEN
    USE_THEN "eq" (MP_TAC o SPEC `\x. norm((g:B->complex) x)`) THEN
    USE_THEN "cg" (MP_TAC o C MATCH_MP (ASSUME
      `(g:B->complex) IN complex_embeddings l`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    DISCH_THEN(MP_TAC o C AP_THM `g:B->complex`) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  X_GEN_TAC `u:(B->real)->(B->complex)->complex` THEN
  REWRITE_TAC[infinite_ideles_at; IN_ELIM_THM; IN_SING] THEN
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
              IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
  DISCH_THEN(LABEL_TAC "u") THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings l)
     (\g. (u:(B->real)->(B->complex)->complex) (\x. norm(g x)) g)` THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_INFINITE_ADELE_RING;
              INFINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    USE_THEN "cg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
      `(g:B->complex) IN complex_embeddings l`)) THEN
    USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
      `(\x. norm((g:B->complex) x)) IN infinite_places l`)) THEN
    ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
    USE_THEN "cg" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
      `(g:B->complex) IN complex_embeddings l`)) THEN
    USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
      `(\x. norm((g:B->complex) x)) IN infinite_places l`)) THEN
    ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    USE_THEN "u" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
      `(w:B->real) IN infinite_places l`)) THEN
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[]]]);;

let INFINITE_DECOMPOSITION_GROUP_EMBEDDING = prove
 (`!k l (h:A->B) (g0:B->complex) f.
        field l /\ g0 IN complex_embeddings l /\
        f IN group_carrier(galois_group(k,l) h)
        ==> (f IN group_carrier
                   (infinite_decomposition_group(k,l) h (\x. norm(g0 x))) <=>
             RESTRICTION (ring_carrier l) (g0 o f) = g0 \/
             RESTRICTION (ring_carrier l) (g0 o f) =
             RESTRICTION (ring_carrier l) (cnj o g0)) /\
            (RESTRICTION (ring_carrier l) (g0 o f) = g0 <=> f = I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [permutes] o
    MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  SUBGOAL_THEN `!x. ~(x IN ring_carrier l) ==> (g0:B->complex) x = ARB`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g0:B->complex) IN complex_embeddings l` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier l) ((g0:B->complex) o (f:B->B)) IN
    complex_embeddings l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_INFINITE_DECOMPOSITION_GROUP] THEN
    SUBGOAL_THEN
     `(\x. norm((g0:B->complex) x)) o (f:B->B) =
      (\x. norm(RESTRICTION (ring_carrier l) (g0 o f) x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION] THEN
      X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`;
                     `RESTRICTION (ring_carrier l)
                       ((g0:B->complex) o (f:B->B))`]
        INFINITE_PLACE_EMBEDDINGS_EQ) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[I_O_ID] THEN
    REWRITE_TAC[RESTRICTION_FIXPOINT] THEN
    UNDISCH_TAC `(g0:B->complex) IN complex_embeddings l` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM]] THEN
  REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`]
    COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B`) THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM]);;

let INFINITE_DECOMPOSITION_GROUP_CASES = prove
 (`!k l (h:A->B) (g0:B->complex).
        field l /\ g0 IN complex_embeddings l
        ==> group_carrier
             (infinite_decomposition_group(k,l) h (\x. norm(g0 x))) = {I} \/
            ?f. ~(f = I) /\ f IN group_carrier(galois_group(k,l) h) /\
                group_carrier
                 (infinite_decomposition_group(k,l) h (\x. norm(g0 x))) =
                {I,f} /\
                RESTRICTION (ring_carrier l) (g0 o f) =
                RESTRICTION (ring_carrier l) (cnj o g0) /\
                ~(RESTRICTION (ring_carrier l) (cnj o g0) = g0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
              (infinite_decomposition_group(k,l) (h:A->B)
                 (\x. norm((g0:B->complex) x)))
        ==> f IN group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL [SIMP_TAC[IN_INFINITE_DECOMPOSITION_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(I:B->B) IN group_carrier
              (infinite_decomposition_group(k,l) (h:A->B)
                 (\x. norm((g0:B->complex) x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INFINITE_DECOMPOSITION_GROUP; I_O_ID] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GALOIS_GROUP)); GROUP_ID];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?f. f IN group_carrier
              (infinite_decomposition_group(k,l) (h:A->B)
                 (\x. norm((g0:B->complex) x))) /\ ~(f = I)`
  THENL
   [DISJ2_TAC; DISJ1_TAC THEN ASM SET_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `f IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g0:B->complex`; `f:B->B`]
    INFINITE_DECOMPOSITION_GROUP_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `f:B->B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> q /\ p`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(f:B->B = I)` THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `f':B->B` THEN EQ_TAC THENL
   [DISCH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `f':B->B = I` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `f' IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g0:B->complex`; `f':B->B`]
    INFINITE_DECOMPOSITION_GROUP_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC PERMUTES_EQ THEN EXISTS_TAC `ring_carrier l:B->bool` THEN
  REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES]; ALL_TAC]) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`]
    COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC]) THEN
  UNDISCH_TAC
   `RESTRICTION (ring_carrier l) ((g0:B->complex) o (f':B->B)) =
    RESTRICTION (ring_carrier l) (cnj o g0)` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              rand(concl th) = `RESTRICTION (ring_carrier l)
                                  (cnj o (g0:B->complex))` &&
              free_in `f:B->B` (concl th))) THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM]);;

let INFINITE_IDELES_AT_SUBGROUP_GENERATED = prove
 (`(!(l:B ring) W.
        group_carrier(subgroup_generated (unit_group(infinite_adele_ring l))
                                         (infinite_ideles_at l W)) =
        infinite_ideles_at l W) /\
   (!(l:B ring) W.
        group_id(subgroup_generated (unit_group(infinite_adele_ring l))
                                    (infinite_ideles_at l W)) =
        ring_1(infinite_adele_ring l)) /\
   (!(l:B ring) W.
        group_mul(subgroup_generated (unit_group(infinite_adele_ring l))
                                     (infinite_ideles_at l W)) =
        ring_mul(infinite_adele_ring l)) /\
   (!(l:B ring) W.
        group_inv(subgroup_generated (unit_group(infinite_adele_ring l))
                                     (infinite_ideles_at l W)) =
        ring_inv(infinite_adele_ring l))`,
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; INFINITE_IDELES_AT_SUBGROUP;
           CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP]);;

let GROUP_MODULE_INFINITE_IDELES_AT = prove
 (`!k l (h:A->B) H W.
        H subgroup_of galois_group(k,l) h /\
        (!f w. f IN H /\ w IN W ==> w o inverse f IN W)
        ==> group_module integer_ring
             (subgroup_generated (galois_group(k,l) h) H)
             (subgroup_generated (unit_group(infinite_adele_ring l))
                                 (infinite_ideles_at l W),
              \n x. group_zpow
                     (subgroup_generated (unit_group(infinite_adele_ring l))
                                         (infinite_ideles_at l W)) x n)
             (infinite_adele_transport (l,l))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_UNIT_SUBGROUP_ACTION THEN
  REWRITE_TAC[INFINITE_IDELES_AT_SUBGROUP] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    INFINITE_ADELE_GALOIS_ACTION) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ACTION_FROM_SUBGROUP] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_IDELES_AT_TRANSPORT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `W:(B->real)->bool`] THEN
  ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

let INFINITE_DECOMPOSITION_TATE_COHOMOLOGY = prove
 (`!k l (h:A->B) w.
        number_field l /\ w IN infinite_places l
        ==> group_module integer_ring (infinite_decomposition_group(k,l) h w)
             (subgroup_generated (unit_group(infinite_adele_ring l))
                                 (infinite_ideles_at l {w}),
              \n x. group_zpow
                     (subgroup_generated (unit_group(infinite_adele_ring l))
                                         (infinite_ideles_at l {w})) x n)
             (infinite_adele_transport (l,l)) /\
            group_carrier(FST(group_tate_cohomology_0
              (infinite_decomposition_group(k,l) h w)
              (subgroup_generated (unit_group(infinite_adele_ring l))
                                  (infinite_ideles_at l {w}),
               \n x. group_zpow
                      (subgroup_generated (unit_group(infinite_adele_ring l))
                                          (infinite_ideles_at l {w})) x n)
              (infinite_adele_transport (l,l))))
            HAS_SIZE
            CARD(group_carrier(infinite_decomposition_group(k,l) h w)) /\
            trivial_group(FST(group_tate_cohomology_minus1 integer_ring
              (infinite_decomposition_group(k,l) h w)
              (subgroup_generated (unit_group(infinite_adele_ring l))
                                  (infinite_ideles_at l {w}),
               \n x. group_zpow
                      (subgroup_generated (unit_group(infinite_adele_ring l))
                                          (infinite_ideles_at l {w})) x n)
              (infinite_adele_transport (l,l))))`,
  let lemma = prove
   (`!u. u * cnj u = Cx(&1) ==> csqrt u * inv(cnj(csqrt u)) = u`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `csqrt u * cnj(csqrt u) = Cx(&1)` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] THEN
      REWRITE_TAC[GSYM COMPLEX_NORM_POW; CSQRT] THEN
      UNDISCH_TAC `u * cnj u = Cx(&1)` THEN
      REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] THEN
      DISCH_TAC THEN
      MP_TAC(SPEC `norm(u:complex)` POW_2_SQRT) THEN
      ASM_REWRITE_TAC[NORM_POS_LE; SQRT_1] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `u:complex` CSQRT) THEN CONV_TAC COMPLEX_FIELD])
  and dw = `infinite_decomposition_group(k,l) (h:A->B)
             (\x. norm((g0:B->complex) x))`
  and mw = `(subgroup_generated (unit_group(infinite_adele_ring (l:B ring)))
       (infinite_ideles_at l {\x. norm((g0:B->complex) x)}),
       \n x. group_zpow (subgroup_generated (unit_group(infinite_adele_ring l))
       (infinite_ideles_at l {\x. norm((g0:B->complex) x)})) x n)`
  and act = `infinite_adele_transport (l:B ring,l)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `group_module integer_ring (infinite_decomposition_group(k,l) (h:A->B) w)
      (subgroup_generated (unit_group(infinite_adele_ring l))
               (infinite_ideles_at l {w}),
              \n x. group_zpow
                (subgroup_generated (unit_group(infinite_adele_ring l))
               (infinite_ideles_at l {w})) x n)
                 (infinite_adele_transport (l,l))`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_decomposition_group] THEN
    MATCH_MP_TAC GROUP_MODULE_INFINITE_IDELES_AT THEN
    REWRITE_TAC[IN_SING; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`galois_group(k:A ring,l:B ring) h`;
      `{f | f IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
            (w:B->real) o inverse f = w}`]
      SUBGROUP_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[GSYM infinite_decomposition_group;
                INFINITE_DECOMPOSITION_GROUP];
    ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `(w:B->real) IN infinite_places l` THEN
  REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:B->complex`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!f z. f IN group_carrier(galois_group(k,l) (h:A->B))
          ==> infinite_adele_transport (l,l) f z g0 =
              z (RESTRICTION (ring_carrier l) ((g0:B->complex) o f))`
  (LABEL_TAC "tr") THENL
   [ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g0:B->complex`]
    INFINITE_DECOMPOSITION_GROUP_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}
        ==> z IN ring_carrier(infinite_adele_ring l) /\
            ring_unit (infinite_adele_ring l) z /\
            ~(z g0 = Cx(&0)) /\
            z (RESTRICTION (ring_carrier l) (cnj o g0)) = cnj(z g0)`
  (LABEL_TAC "U") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[infinite_ideles_at; IN_ELIM_THM]) THEN
    UNDISCH_TAC
     `z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}` THEN
    ASM_SIMP_TAC[IN_INFINITE_IDELES_AT_PLACE] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
   [SUBGOAL_THEN
     `!z. z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}
          ==> group_module_norm
               (infinite_decomposition_group(k,l) (h:A->B) (\x. norm(g0 x)))
               (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)}),
               \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)})) x n)
               (infinite_adele_transport (l,l)) z = z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[group_module_norm; GROUP_SUM_SING;
                      INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND] THEN
      USE_THEN "U" (MP_TAC o SPEC `z:(B->complex)->complex`) THEN
      ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_I];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `trivial_group(FST(group_tate_cohomology_0
          (infinite_decomposition_group(k,l) (h:A->B)
            (\x. norm((g0:B->complex) x)))
          (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)}),
               \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)})) x n)
          (infinite_adele_transport (l,l))))`
      MP_TAC THENL
       [MP_TAC(ISPECL [`integer_ring`; dw; mw; act]
          TRIVIAL_GROUP_TATE_COHOMOLOGY_0) THEN
        ASM_REWRITE_TAC[FINITE_SING] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[SUBSET; group_invariants; group_image; IN_ELIM_THM;
                    IN_IMAGE;
                      INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND] THEN
        X_GEN_TAC `z:(B->complex)->complex` THEN STRIP_TAC THEN
        EXISTS_TAC `z:(B->complex)->complex` THEN ASM_SIMP_TAC[];
        REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[CARD_SING]];
      MP_TAC(ISPECL [`integer_ring`; dw; mw; act]
        TRIVIAL_GROUP_TATE_COHOMOLOGY_MINUS1) THEN
      ASM_REWRITE_TAC[FINITE_SING] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM;
        INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND] THEN
      X_GEN_TAC `z:(B->complex)->complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `z = ring_1(infinite_adele_ring(l:B ring))` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`integer_ring`; dw; mw; act]
        MODULE_GROUP_TATE_COHOMOLOGY_MINUS1) THEN
      ASM_REWRITE_TAC[FINITE_SING; SUBMODULE_GEN] THEN
      DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID o CONJUNCT1 o CONJUNCT1) THEN
      REWRITE_TAC[INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z. z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}
        ==> infinite_adele_transport (l,l) (f1:B->B) z IN
            infinite_ideles_at l {\x. norm(g0 x)} /\
            infinite_adele_transport (l,l) f1 z g0 = cnj(z g0)`
  (LABEL_TAC "A1") THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC INFINITE_IDELES_AT_TRANSPORT THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`;
                            `{\x. norm((g0:B->complex) x)}`] THEN
      ASM_REWRITE_TAC[IN_SING] THEN
      SUBGOAL_THEN
       `(f1:B->B) IN group_carrier
         (infinite_decomposition_group(k,l) (h:A->B)
           (\x. norm((g0:B->complex) x)))`
      MP_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
      REWRITE_TAC[INFINITE_DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "U" (MP_TAC o SPEC `z:(B->complex)->complex`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(subgroup_generated
      (unit_group(infinite_adele_ring (l:B ring)))
      (infinite_ideles_at l {\x. norm((g0:B->complex) x)}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}
        ==> group_module_norm
             (infinite_decomposition_group(k,l) (h:A->B) (\x. norm(g0 x)))
             (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)}),
               \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)})) x n)
             (infinite_adele_transport (l,l)) z =
            ring_mul (infinite_adele_ring l) z
                     (infinite_adele_transport (l,l) f1 z)`
  (LABEL_TAC "N") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[group_module_norm] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (unit_group(infinite_adele_ring (l:B ring)))
       (infinite_ideles_at l {\x. norm((g0:B->complex) x)})`;
      `I:B->B`; `{f1:B->B}`;
      `\f. infinite_adele_transport (l:B ring,l) f z`]
     ABELIAN_GROUP_SUM_CLAUSES) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_SING; IN_SING; GROUP_SUM_SING] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "A1" (MP_TAC o SPEC `z:(B->complex)->complex`) THEN
    USE_THEN "U" (MP_TAC o SPEC `z:(B->complex)->complex`) THEN
    ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_I;
      INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z z'. z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)} /\
           z' IN infinite_ideles_at l {\x. norm(g0 x)}
           ==> ring_mul (infinite_adele_ring l) z z' IN
               infinite_ideles_at l {\x. norm(g0 x)} /\
               ring_mul (infinite_adele_ring l) z z' g0 = z g0 * z' g0) /\
    (!z. z IN infinite_ideles_at l {\x. norm(g0 x)}
         ==> ring_inv (infinite_adele_ring l) z IN
             infinite_ideles_at l {\x. norm(g0 x)} /\
             ring_inv (infinite_adele_ring l) z g0 = inv(z g0)) /\
    ring_1(infinite_adele_ring l) IN infinite_ideles_at l {\x. norm(g0 x)} /\
    ring_1(infinite_adele_ring l) g0 = Cx(&1)`
  (LABEL_TAC "ops") THENL
   [MP_TAC(ISPECL [`l:B ring`; `{\x. norm((g0:B->complex) x)}`]
      INFINITE_IDELES_AT_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
    REPEAT STRIP_TAC THEN
    USE_THEN "U" (MP_TAC o SPEC `z:(B->complex)->complex`) THEN
    ASM_SIMP_TAC[RING_INV_INFINITE_ADELE_RING; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}
        ==> group_module_norm
             (infinite_decomposition_group(k,l) (h:A->B) (\x. norm(g0 x)))
             (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)}),
               \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)})) x n)
             (infinite_adele_transport (l,l)) z IN
            infinite_ideles_at l {\x. norm(g0 x)} /\
            group_module_norm
             (infinite_decomposition_group(k,l) h (\x. norm(g0 x)))
             (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)}),
               \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)})) x n)
             (infinite_adele_transport (l,l)) z g0 =
            z g0 * cnj(z g0)`
  (LABEL_TAC "NG0") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "N" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)]) THEN
    USE_THEN "A1" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) THEN
    USE_THEN "ops" (fun th -> ASM_SIMP_TAC[CONJUNCT1 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants
     (infinite_decomposition_group(k,l) (h:A->B) (\x. norm((g0:B->complex) x)))
     (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)}),
               \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)})) x n)
     (infinite_adele_transport (l,l)) =
    {z | z IN infinite_ideles_at l {\x. norm(g0 x)} /\ cnj(z g0) = z g0}`
  (LABEL_TAC "INV") THENL
   [ASM_REWRITE_TAC[group_invariants; INFINITE_IDELES_AT_SUBGROUP_GENERATED;
     FST; SND; FORALL_IN_INSERT;
                    NOT_IN_EMPTY] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:(B->complex)->complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "U" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) THEN
    USE_THEN "A1" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) THEN
    ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_I] THEN
    MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`;
                   `infinite_adele_transport (l:B ring,l) f1 z`;
                   `z:(B->complex)->complex`] INFINITE_IDELES_AT_PLACE_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image
     (subgroup_generated (unit_group(infinite_adele_ring (l:B ring)))
       (infinite_ideles_at l {\x. norm((g0:B->complex) x)}),
      subgroup_generated (unit_group(infinite_adele_ring l))
       (infinite_ideles_at l {\x. norm(g0 x)}))
     (group_module_norm
       (infinite_decomposition_group(k,l) (h:A->B) (\x. norm(g0 x)))
       (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)}),
               \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)})) x n)
       (infinite_adele_transport (l,l))) =
    {z | z IN infinite_ideles_at l {\x. norm(g0 x)} /\ cnj(z g0) = z g0 /\
         &0 < Re(z g0)}`
  (LABEL_TAC "IMG") THENL
   [REWRITE_TAC[group_image;
     INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `z:(B->complex)->complex` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:(B->complex)->complex`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "NG0" (MP_TAC o SPEC `y:(B->complex)->complex`) THEN
      USE_THEN "U" (MP_TAC o SPEC `y:(B->complex)->complex`) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CNJ_CX; RE_CX] THEN
      MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[COMPLEX_NORM_NZ] THEN
      USE_THEN "U" (MP_TAC o SPEC `y:(B->complex)->complex`) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`;
                   `Cx(sqrt(Re((z:(B->complex)->complex) g0)))`]
      INFINITE_IDELES_AT_PLACE_EXISTS) THEN
    ASM_SIMP_TAC[CX_INJ; SQRT_EQ_0; REAL_LT_IMP_NZ; CNJ_CX] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:(B->complex)->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:(B->complex)->complex` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "NG0" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `y IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) THEN
    MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`; `z:(B->complex)->complex`;
                   `group_module_norm
                     (infinite_decomposition_group(k,l) (h:A->B)
                       (\x. norm((g0:B->complex) x)))
                     (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)}),
               \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                (infinite_ideles_at l {\x. norm(g0 x)})) x n)
                     (infinite_adele_transport (l,l)) y`]
      INFINITE_IDELES_AT_PLACE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_CX; GSYM CX_MUL] THEN
    ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_LT_IMP_LE] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN REWRITE_TAC[GSYM REAL; REAL_CNJ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; dw; mw; act]
    GROUP_TATE_COHOMOLOGY_QUOTIENT_GROUPS) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_SING] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `CARD {I, f1:B->B} = 2` SUBST1_TAC THENL
     [SUBGOAL_THEN `~(I:B->B = f1)` ASSUME_TAC THENL
       [ASM_SMT_TAC[];
        ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                     NOT_IN_EMPTY; ARITH]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`; `Cx(--(&1))`]
      INFINITE_IDELES_AT_PLACE_EXISTS) THEN
    ASM_REWRITE_TAC[CX_INJ; CNJ_CX] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_THEN `zm:(B->complex)->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_SIZE_QUOTIENT_GROUP_TWO_COSETS THEN
    EXISTS_TAC `zm:(B->complex)->complex` THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated
       (subgroup_generated (unit_group(infinite_adele_ring (l:B ring)))
       (infinite_ideles_at l {\x. norm((g0:B->complex) x)}))
       {z | z IN infinite_ideles_at l {\x. norm(g0 x)} /\ cnj(z g0) = z g0}) =
      {z | z IN infinite_ideles_at l {\x. norm(g0 x)} /\ cnj(z g0) = z g0}`
    (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "INV" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_div; CONJUNCT2 SUBGROUP_GENERATED;
      INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [USE_THEN "INV" (fun i -> USE_THEN "IMG" (fun m ->
        REWRITE_TAC[GSYM i; GSYM m])) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CNJ_CX; RE_CX] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    X_GEN_TAC `x:(B->complex)->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "ops" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `zm IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`) o
     CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "ops" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ (ASSUME
     `x IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)
     (ASSUME
     `ring_inv (infinite_adele_ring l) zm IN
      infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) o
     CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "U" (MP_TAC o SPEC `x:(B->complex)->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(x:(B->complex)->complex) g0 = Cx(Re(x g0))` MP_TAC THENL
     [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN REWRITE_TAC[GSYM REAL; REAL_CNJ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th] THEN
      RULE_ASSUM_TAC(ONCE_REWRITE_RULE[th])) THEN
    REWRITE_TAC[GSYM CX_NEG; GSYM CX_INV; GSYM CX_MUL; CNJ_CX; RE_CX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RE_CX; CX_INJ]) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; dw; mw; act]
    TRIVIAL_GROUP_TATE_COHOMOLOGY_MINUS1) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_SING] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM;
    INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND] THEN
  X_GEN_TAC `z:(B->complex)->complex` THEN STRIP_TAC THEN
  USE_THEN "NG0" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) THEN
  SUBGOAL_THEN `(z:(B->complex)->complex) g0 * cnj(z g0) = Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `(z:(B->complex)->complex) g0 * cnj(z g0)`)) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ops" (fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]);
    ALL_TAC] THEN
  USE_THEN "U" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `z IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) THEN
  MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`;
                 `cnj(csqrt((z:(B->complex)->complex) g0))`]
    INFINITE_IDELES_AT_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[CNJ_EQ_0; CSQRT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(B->complex)->complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "A1" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `y IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) THEN
  USE_THEN "ops" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `y IN infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`) o
   CONJUNCT1 o CONJUNCT2) THEN
  USE_THEN "ops" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ (ASSUME
   `infinite_adele_transport (l,l) (f1:B->B) y IN
    infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`) (ASSUME
   `ring_inv (infinite_adele_ring l) y IN
    infinite_ideles_at (l:B ring) {\x. norm((g0:B->complex) x)}`)) o
   CONJUNCT1) THEN
  SUBGOAL_THEN
   `z = ring_mul (infinite_adele_ring l)
         (infinite_adele_transport (l,l) (f1:B->B) y)
         (ring_inv (infinite_adele_ring (l:B ring)) y)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `g0:B->complex`; `z:(B->complex)->complex`;
                   `ring_mul (infinite_adele_ring l)
                     (infinite_adele_transport (l,l) (f1:B->B) y)
                     (ring_inv (infinite_adele_ring (l:B ring)) y)`]
      INFINITE_IDELES_AT_PLACE_EQ) THEN
    ASM_REWRITE_TAC[CNJ_CNJ] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_augmentation_span] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
    [`integer_ring`;
     `subgroup_generated (unit_group(infinite_adele_ring (l:B ring)))
       (infinite_ideles_at l {\x. norm((g0:B->complex) x)})`;
     `\n x. group_zpow (subgroup_generated
       (unit_group(infinite_adele_ring (l:B ring)))
       (infinite_ideles_at l {\x. norm((g0:B->complex) x)})) x n`;
     rand(rand w)] MODULE_SPAN_SUPERSET_GEN)) THEN
  REWRITE_TAC[PAIR; SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[INFINITE_IDELES_AT_SUBGROUP_GENERATED; FST; SND; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`f1:B->B`; `y:(B->complex)->complex`] THEN
  ASM_REWRITE_TAC[IN_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* The infinite ideles as coinduced modules and their Tate cohomology. The   *)
(* support decomposition applies to the units of the infinite adele ring     *)
(* with G acting on the places by f.w = w o f^-1, the projections to the     *)
(* places as the endomorphisms e w, and the places a v as the orbit          *)
(* representatives; the stabilizer of a v is D_(a v), and the zpow of the    *)
(* subgroup generated by the ideles at a v is the zpow of the units          *)
(* (GROUP_ZPOW_SUBGROUP_GENERATED). For the counts the decomposition gives   *)
(* isomorphic Tate groups (GROUP_TATE_COHOMOLOGY_ISOMORPHIC), the product    *)
(* gives the product of the Tate groups of the coinduced factors, Shapiro's  *)
(* lemma turns each factor into the Tate group of D_(a v) on the ideles at a *)
(* v, of size |D_(a v)| (INFINITE_DECOMPOSITION_TATE_COHOMOLOGY), and |D_(a  *)
(* v)| = |G| / #{w | v} (INFINITE_DECOMPOSITION_GROUP_INDEX). The places a v *)
(* are distinct for distinct v, so the product over them is the product over *)
(* the infinite places of k (NPRODUCT_IMAGE). For H^-1_T every factor is     *)
(* trivial, so the product is trivial (TRIVIAL_PRODUCT_GROUP).               *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELES_COINDUCED = prove
 (`!k l (h:A->B) a.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        (!v. v IN infinite_places k
             ==> a v IN infinite_places l /\
                 !x. x IN ring_carrier k ==> a v (h x) = v x)
        ==> ?e. group_module_homomorphism integer_ring (galois_group(k,l) h)
                 ((unit_group(infinite_adele_ring l),
                   \n x. group_zpow (unit_group(infinite_adele_ring l)) x n),
                  product_module (IMAGE a (infinite_places k))
                   (\w. group_coinduced (galois_group(k,l) h)
                         (group_carrier(infinite_decomposition_group(k,l) h w))
                         (subgroup_generated
                           (unit_group(infinite_adele_ring l))
                           (infinite_ideles_at l {w}),
                          \n x. group_zpow
                                 (subgroup_generated
                                   (unit_group(infinite_adele_ring l))
                                   (infinite_ideles_at l {w})) x n)
                         (infinite_adele_transport (l,l))))
                 (infinite_adele_transport (l,l),
                  \f z. RESTRICTION (IMAGE a (infinite_places k))
                         (\w. group_coinduced_action (galois_group(k,l) h) f
                                                     (z w)))
                 e /\
                IMAGE e (group_carrier(unit_group(infinite_adele_ring l))) =
                group_carrier(FST(product_module (IMAGE a (infinite_places k))
                   (\w. group_coinduced (galois_group(k,l) h)
                         (group_carrier(infinite_decomposition_group(k,l) h w))
                         (subgroup_generated
                           (unit_group(infinite_adele_ring l))
                           (infinite_ideles_at l {w}),
                          \n x. group_zpow
                                 (subgroup_generated
                                   (unit_group(infinite_adele_ring l))
                                   (infinite_ideles_at l {w})) x n)
                         (infinite_adele_transport (l,l))))) /\
                (!z z'.
                   z IN group_carrier(unit_group(infinite_adele_ring l)) /\
                   z' IN group_carrier(unit_group(infinite_adele_ring l)) /\
                   e z = e z'
                   ==> z = z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED; INFINITE_DECOMPOSITION_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(infinite_adele_ring (l:B ring)),
      \n x. group_zpow (unit_group(infinite_adele_ring l)) x n)`;
    `infinite_adele_transport (l:B ring,l)`;
    `infinite_places(l:B ring)`; `\(f:B->B) (w:B->real). w o inverse f`;
    `\(w:B->real) (z:(B->complex)->complex).
        RESTRICTION (complex_embeddings (l:B ring))
         (\g. if (\x. norm(g x)) = w then z g else Cx(&1))`;
    `IMAGE (a:(A->real)->(B->real)) (infinite_places k)`]
   GROUP_MODULE_DECOMPOSITION_COINDUCED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FST; SND; GALOIS_GROUP_ACTION_INFINITE_PLACES] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->real)->(B->real)`]
      INFINITE_PLACES_ORBIT_REPRESENTATIVES) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
    DISCH_THEN(K ALL_TAC) THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_UNIT_GROUP_ACTION THEN
      REWRITE_TAC[INFINITE_ADELE_GALOIS_ACTION];
      X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
      MP_TAC(CONJUNCT1(ISPECL [`l:B ring`; `w:B->real`]
        INFINITE_IDELES_PROJECTION)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
        SIMP_TAC[BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)]);
      MAP_EVERY X_GEN_TAC
       [`f:B->B`; `w:B->real`; `z:(B->complex)->complex`] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        INFINITE_IDELES_PROJECTION_TRANSPORT) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[INFINITE_IDELES_PROJECTION_GLUE];
      REWRITE_TAC[INFINITE_IDELES_PROJECTION; INFINITE_IDELES_PROJECTION_GLUE]];
    ALL_TAC] THEN
  REWRITE_TAC[group_stabilizer; FST; SND; INFINITE_IDELES_PROJECTION] THEN
  DISCH_TAC THEN FIRST_ASSUM(EXISTS_TAC o rand o concl o CONJUNCT1) THEN
  REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);;

let INFINITE_IDELES_TATE_COHOMOLOGY = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> group_module integer_ring (galois_group(k,l) h)
             (unit_group(infinite_adele_ring l),
              \n x. group_zpow (unit_group(infinite_adele_ring l)) x n)
             (infinite_adele_transport (l,l)) /\
            group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) h)
              (unit_group(infinite_adele_ring l),
               \n x. group_zpow (unit_group(infinite_adele_ring l)) x n)
              (infinite_adele_transport (l,l))))
            HAS_SIZE
            nproduct (infinite_places k)
             (\v. CARD(group_carrier(galois_group(k,l) h)) DIV
                  CARD {w | w IN infinite_places l /\
                            !x. x IN ring_carrier k ==> w(h x) = v x}) /\
            (cyclic_group(galois_group(k,l) h)
             ==> trivial_group(FST(group_tate_cohomology_minus1 integer_ring
                  (galois_group(k,l) h)
                  (unit_group(infinite_adele_ring l),
                   \n x. group_zpow (unit_group(infinite_adele_ring l)) x n)
                  (infinite_adele_transport (l,l)))))`,
  let cm = `\w:B->real.
     group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
      (group_carrier(infinite_decomposition_group(k,l) h w))
      (subgroup_generated (unit_group(infinite_adele_ring l))
                          (infinite_ideles_at l {w}),
       \n x. group_zpow (subgroup_generated (unit_group(infinite_adele_ring l))
                                            (infinite_ideles_at l {w})) x n)
      (infinite_adele_transport (l,l))`
  and ca = `\w:B->real.
     (group_coinduced_action (galois_group(k:A ring,l:B ring) (h:A->B)):
      (B->B)->((B->B)->(B->complex)->complex)->(B->B)->(B->complex)->complex)`
  and rr = `IMAGE (a:(A->real)->(B->real)) (infinite_places(k:A ring))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. !v. v IN infinite_places k
            ==> a v IN infinite_places l /\
                !x. x IN ring_carrier k ==> a v ((h:A->B) x) = v x`
  (X_CHOOSE_THEN `a:(A->real)->(B->real)` (LABEL_TAC "a")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_PLACE_ABOVE THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring (galois_group(k,l) (h:A->B))
     (unit_group(infinite_adele_ring l),
      \n x. group_zpow (unit_group(infinite_adele_ring l)) x n)
     (infinite_adele_transport (l,l))`
  (LABEL_TAC "gm") THENL
   [MATCH_MP_TAC GROUP_MODULE_UNIT_GROUP_ACTION THEN
    REWRITE_TAC[INFINITE_ADELE_GALOIS_ACTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(IMAGE (a:(A->real)->(B->real)) (infinite_places k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN IMAGE (a:(A->real)->(B->real)) (infinite_places k)
        ==> w IN infinite_places l /\
            group_carrier(infinite_decomposition_group(k,l) (h:A->B) w)
            subgroup_of galois_group(k,l) h /\
            subgroup_generated (galois_group(k,l) h)
             (group_carrier(infinite_decomposition_group(k,l) h w)) =
            infinite_decomposition_group(k,l) h w`
  (LABEL_TAC "dw") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `v:A->real` THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      REWRITE_TAC[infinite_decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      REWRITE_TAC[INFINITE_DECOMPOSITION_GROUP;
                  GSYM infinite_decomposition_group]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->real)->(B->real)`]
    INFINITE_IDELES_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `e:((B->complex)->complex)->(B->real)->(B->B)->(B->complex)->complex`
   (LABEL_TAC "e")) THEN
  SUBGOAL_THEN
   `!w. w IN IMAGE (a:(A->real)->(B->real)) (infinite_places k)
        ==> group_module integer_ring (galois_group(k,l) (h:A->B))
             (group_coinduced (galois_group(k,l) h)
               (group_carrier(infinite_decomposition_group(k,l) h w))
               (subgroup_generated (unit_group(infinite_adele_ring l))
                                   (infinite_ideles_at l {w}),
                \n x. group_zpow
                       (subgroup_generated (unit_group(infinite_adele_ring l))
                                           (infinite_ideles_at l {w})) x n)
               (infinite_adele_transport (l,l)))
             (group_coinduced_action (galois_group(k,l) h))`
  (LABEL_TAC "cm") THENL
   [X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
    USE_THEN "dw" (MP_TAC o C MATCH_MP (ASSUME
     `(w:B->real) IN IMAGE (a:(A->real)->(B->real)) (infinite_places k)`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->real`]
      INFINITE_DECOMPOSITION_TATE_COHOMOLOGY) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                           rr; cm; ca] GROUP_MODULE_PRODUCT_MODULE)) THEN
  USE_THEN "cm" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "pm") THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
    `(unit_group(infinite_adele_ring (l:B ring)),
      \n x. group_zpow (unit_group(infinite_adele_ring l)) x n)`;
    list_mk_icomb "product_module" [rr; cm];
    `infinite_adele_transport (l:B ring,l)`;
    `\(f:B->B) (z:(B->real)->(B->B)->(B->complex)->complex).
        RESTRICTION (IMAGE (a:(A->real)->(B->real)) (infinite_places k))
         (\w. group_coinduced_action
               (galois_group(k:A ring,l:B ring) (h:A->B)) f (z w))`;
    `e:((B->complex)->complex)->(B->real)->(B->B)->(B->complex)->complex`]
   GROUP_TATE_COHOMOLOGY_ISOMORPHIC) THEN
  USE_THEN "e" (fun th -> ASM_REWRITE_TAC[th]) THEN
  USE_THEN "pm" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i0") (LABEL_TAC "i1")) THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`integer_ring`;
     `galois_group(k:A ring,l:B ring) h`;
                             rr; cm; ca] GROUP_TATE_COHOMOLOGY_0_PRODUCT)) THEN
    USE_THEN "cm" (fun th -> ASM_REWRITE_TAC[th]) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!w. w IN IMAGE (a:(A->real)->(B->real)) (infinite_places k)
          ==> group_carrier(FST(group_tate_cohomology_0
                (galois_group(k,l) (h:A->B))
                  (group_coinduced (galois_group(k,l) h)
               (group_carrier(infinite_decomposition_group(k,l) h w))
               (subgroup_generated (unit_group(infinite_adele_ring l))
                                   (infinite_ideles_at l {w}),
                \n x. group_zpow
                       (subgroup_generated (unit_group(infinite_adele_ring l))
                                           (infinite_ideles_at l {w})) x n)
               (infinite_adele_transport (l,l)))
                (group_coinduced_action (galois_group(k,l) h))))
              HAS_SIZE CARD(group_carrier(infinite_decomposition_group(k,l) h
                w))`
    (LABEL_TAC "c0") THENL
     [X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
      USE_THEN "dw" (MP_TAC o C MATCH_MP (ASSUME
       `(w:B->real) IN IMAGE (a:(A->real)->(B->real))
         (infinite_places k)`)) THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->real`]
        INFINITE_DECOMPOSITION_TATE_COHOMOLOGY) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
        `(subgroup_generated (unit_group(infinite_adele_ring (l:B ring)))
                             (infinite_ideles_at l {w}),
          \n x. group_zpow
                 (subgroup_generated (unit_group(infinite_adele_ring l))
                                     (infinite_ideles_at l {w})) x n)`;
        `infinite_adele_transport (l:B ring,l)`;
        `group_carrier(infinite_decomposition_group(k,l) (h:A->B) w)`]
       GROUP_TATE_COHOMOLOGY_0_SHAPIRO) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "i0" (fun th ->
      REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th]) THEN
    FIRST_X_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th]) THEN
    MP_TAC(ISPECL [rr; `\w:B->real. FST(group_tate_cohomology_0
                (galois_group(k:A ring,l:B ring) (h:A->B))
                  (group_coinduced (galois_group(k,l) h)
               (group_carrier(infinite_decomposition_group(k,l) h w))
               (subgroup_generated (unit_group(infinite_adele_ring l))
                                   (infinite_ideles_at l {w}),
                \n x. group_zpow
                       (subgroup_generated (unit_group(infinite_adele_ring l))
                                           (infinite_ideles_at l {w})) x n)
               (infinite_adele_transport (l,l)))
                (group_coinduced_action (galois_group(k,l) h)))`]
      CARD_PRODUCT_GROUP) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[HAS_SIZE; th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NPRODUCT_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`v:A->real`; `v':A->real`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `v':A->real`]
        INFINITE_PLACES_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NPRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "c0" (MP_TAC o SPEC `(a:(A->real)->(B->real)) v`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[HAS_SIZE]] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "a" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
      `(v:A->real) IN infinite_places k`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`;
                   `(a:(A->real)->(B->real)) v`]
      INFINITE_DECOMPOSITION_GROUP_INDEX) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cyclic_group] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                           rr; cm; ca; `s:B->B`]
    GROUP_TATE_COHOMOLOGY_MINUS1_PRODUCT)) THEN
  USE_THEN "cm" (fun th -> ASM_REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY) THEN
  USE_THEN "i1" (fun th ->
    REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY th]) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TRIVIAL_PRODUCT_GROUP] THEN
  X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
  USE_THEN "dw" (MP_TAC o C MATCH_MP (ASSUME
   `(w:B->real) IN IMAGE (a:(A->real)->(B->real)) (infinite_places k)`)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->real`]
    INFINITE_DECOMPOSITION_TATE_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
    `(subgroup_generated (unit_group(infinite_adele_ring (l:B ring)))
                         (infinite_ideles_at l {w}),
      \n x. group_zpow
             (subgroup_generated (unit_group(infinite_adele_ring l))
                                 (infinite_ideles_at l {w})) x n)`;
    `infinite_adele_transport (l:B ring,l)`;
    `group_carrier(infinite_decomposition_group(k,l) (h:A->B) w)`]
   GROUP_TATE_COHOMOLOGY_MINUS1_SHAPIRO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[cyclic_group] THEN ASM_SMT_TAC[];
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[MATCH_MP
      ISOMORPHIC_GROUP_TRIVIALITY th])]);;

(* ------------------------------------------------------------------------- *)
(* The Herbrand quotient of the S-units. The Galois group acts on the places *)
(* W in T and at infinity, the S-units are a Z[G]-module, and place_log is   *)
(* invariant under the action. The family E is the average over G of one     *)
(* chosen element per place, g(u(g^-1 w)); its logarithms are the            *)
(* transported sums, each term of which has the sign of the chosen element   *)
(* at a place, since the action is injective on W. For a kernel vector z of  *)
(* chi the rows of the logarithms at the primes force z(INL Q) = 0, and the  *)
(* rows at the infinite places are the kernel equations of the infinite      *)
(* block, which has negative off-diagonal entries and, by the product        *)
(* formula and the zero entries at the primes, zero column sums; so the      *)
(* difference of two kernel vectors is positive everywhere, negative         *)
(* everywhere or zero at the infinite places. Hence g z = z (the sum over    *)
(* the infinite places is permuted), evaluation at one infinite place is     *)
(* injective on the kernel, and the kernel is nonzero by the dependence      *)
(* lemma (with the vector e_w - e_w' when E(w) = E(w') for w /= w'): it is   *)
(* infinite cyclic with the trivial action. E is injective off one infinite  *)
(* place v0, and for an S-unit u outside the values of E off v0, the         *)
(* dependence lemma for u and those values gives a relation in which u has a *)
(* nonzero exponent, since a kernel vector vanishing at v0 is zero; so a     *)
(* power of every S-unit is a value of chi, and the cokernel, a finitely     *)
(* generated abelian group in which every element has finite order, is       *)
(* finite. Finally the orbit representatives of W are the INL of a prime     *)
(* above each p in S and the INR of a place above each infinite place of k   *)
(* (transitivity, NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE and                   *)
(* INFINITE_PLACES_ORBIT_REPRESENTATIVES), their stabilizers are the         *)
(* decomposition groups, and the counts                                      *)
(* NUMBER_FIELD_DECOMPOSITION_GROUP_INDEX and                                *)
(* INFINITE_DECOMPOSITION_GROUP_INDEX give the product.                      *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_ACTION_PLACES = prove
 (`!k l (h:A->B) S (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)).
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        (!p. p IN S ==> prime_ideal (ring_of_integers k) p) /\
        (!f Q. b f (INL Q) = INL(IMAGE f Q)) /\
        (!f v. b f (INR v) = INR(v o inverse f))
        ==> group_action (galois_group(k,l) h)
             (IMAGE INL {Q | prime_ideal (ring_of_integers l) Q /\
                             ?p. p IN S /\ IMAGE h p SUBSET Q} UNION
              IMAGE INR (infinite_places l)) b`,
  let lemma = prove
   (`!(s:A->bool) (t:B->bool) x y.
        (INL x IN IMAGE INL s UNION IMAGE INR t <=> x IN s) /\
        (INR y IN IMAGE INL s UNION IMAGE INR t <=> y IN t)`,
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GALOIS_GROUP_ACTION_INFINITE_PLACES)) THEN
  REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_UNION;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[lemma; sum_INJECTIVE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; IMAGE_I; IMAGE_o] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ALL_TAC; REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `Q:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `ring_of_integers l:B ring`; `f:B->B`; `Q:B->bool`]
      GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                    RING_IDEAL_IMP_SUBSET];
      STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) x` THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers k) (p:A->bool)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
               MATCH_MP PRIME_IMP_RING_IDEAL) THEN
    MP_TAC(CONJUNCT1 RING_OF_INTEGERS_SUBRING) THEN
    DISCH_THEN(MP_TAC o SPEC `k:A ring`) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let GROUP_MODULE_S_UNIT_GROUP_GALOIS = prove
 (`!k l (h:A->B) Sl.
        number_field l /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl)
        ==> group_module integer_ring (galois_group(k,l) h)
             (s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n)
             (\f x. f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(k,l) (h:A->B)`; `l:B ring`; `\f:B->B x:B. f x`;
    `{x:B | x IN ring_carrier l /\ ~(x = ring_0 l) /\
            !P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
                ~(P IN Sl)
                ==> dedekind_valuation (ring_of_integers l,l) I P x = &0}`]
   GROUP_MODULE_UNIT_SUBGROUP_ACTION) THEN
  REWRITE_TAC[GSYM s_unit_group] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GALOIS_GROUP_ACTION] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism; ETA_AX] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`] S_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    REWRITE_TAC[s_unit_group; SUBGROUP_SUBGROUP_GENERATED];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; PERMUTES_INVERSES];
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC] THEN
    ABBREV_TAC `Q = IMAGE (inverse(f:B->B)) P` THEN
    SUBGOAL_THEN `IMAGE (f:B->B) Q = P` ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[GSYM IMAGE_o] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `IMAGE (\x:B. x) P` THEN
      CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IMAGE_ID]] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:B. (f:B->B) x = g x) ==> IMAGE f (s:B->bool) = IMAGE g s`) THEN
      ASM_SMT_TAC[PERMUTES_INVERSES; o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `inverse(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_INV; GALOIS_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `ring_of_integers l:B ring`; `inverse(f:B->B)`;
                   `P:B->bool`] GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                    RING_IDEAL_IMP_SUBSET];
      STRIP_TAC] THEN
    SUBGOAL_THEN `~(Q = {ring_0 (l:B ring)})` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(P = {ring_0 (l:B ring)})` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `IMAGE (f:B->B) Q = P`)) THEN
      ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((Q:B->bool) IN Sl)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((P:B->bool) IN Sl)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `IMAGE (f:B->B) Q = P`)) THEN
      REWRITE_TAC[TAUT `(~p ==> F) <=> p`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `IMAGE (f:B->B) Q = P`)) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`;
                   `Q:B->bool`; `x:B`]
      NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let PLACE_LOG_GALOIS_PLACE_ACTION = prove
 (`!k l (h:A->B) (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) f x.
        number_field l /\ f IN group_carrier(galois_group(k,l) h) /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        (!f Q. b f (INL Q) = INL(IMAGE f Q)) /\
        (!f v. b f (INR v) = INR(v o inverse f))
        ==> !w. (!Q. w = INL Q
                     ==> prime_ideal (ring_of_integers l) Q /\
                         ~(Q = {ring_0 l}))
                ==> place_log l (f x) (b f w) = place_log l x w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`; `x:B`]
    NUMBER_FIELD_PLACE_LOG_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_SUM_THM; sum_INJECTIVE; sum_DISTINCT] THEN
  ASM_SIMP_TAC[]);;

let PLACE_LOG_GALOIS_SUM = prove
 (`!k l (h:A->B) Sl X
    (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) (y:(B->B)->B) w.
        number_field l /\ FINITE(group_carrier(galois_group(k,l) h)) /\
        group_action (galois_group(k,l) h) X b /\
        (!f Q. b f (INL Q) = INL(IMAGE f Q)) /\
        (!f v. b f (INR v) = INR(v o inverse f)) /\
        (!Q. INL Q IN X
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
        (!v. INR v IN X ==> v IN infinite_places l) /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> y g IN group_carrier(s_unit_group l Sl) /\
                 g(y g) IN group_carrier(s_unit_group l Sl)) /\
        w IN X
        ==> place_log l (group_sum (s_unit_group l Sl)
                          (group_carrier(galois_group(k,l) h)) (\g. g(y g)))
                        w =
            sum (group_carrier(galois_group(k,l) h))
                (\g. place_log l (y g)
                       (b (group_inv (galois_group(k,l) h) g) w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_sum (s_unit_group l Sl)
      (group_carrier(galois_group(k,l) (h:A->B)))
      (\g. g((y:(B->B)->B) g)) =
    group_sum (s_unit_group l Sl) (group_carrier(galois_group(k,l) h))
      (\g. group_zpow (s_unit_group l Sl) (g(y g)) ((\g:B->B. &1) g))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[GROUP_ZPOW_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`;
                 `\x:B. place_log l x (w:(B->bool)+(B->real))`;
                 `group_carrier(galois_group(k,l) (h:A->B))`;
                 `\g:B->B. g((y:(B->B)->B) g)`; `\g:B->B. (&1:int)`]
    GROUP_SUM_ZPOW_ADDITIVE_REAL) THEN
  REWRITE_TAC[ABELIAN_S_UNIT_GROUP] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `z:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:B`; `z:B`] NUMBER_FIELD_PLACE_LOG_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(w:(B->bool)+(B->real)) IN X` THEN
    SPEC_TAC(`w:(B->bool)+(B->real)`,`w:(B->bool)+(B->real)`) THEN
    REWRITE_TAC[FORALL_SUM_THM] THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_MUL_LID; int_of_num_th] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) (group_inv
      (galois_group(k,l) (h:A->B)) g) w IN X`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_action; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
     `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`; `g:B->B`;
     `(y:(B->B)->B) g`] PLACE_LOG_GALOIS_PLACE_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:(B->B)->B) g IN group_carrier(s_unit_group l Sl)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP S_UNIT_GROUP (ASSUME `number_field(l:B ring)`)] THEN
    SIMP_TAC[IN_ELIM_THM];
    DISCH_THEN(MP_TAC o SPEC
     `(b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) (group_inv
        (galois_group(k,l) (h:A->B)) g) w`)] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`;
       `X:(B->bool)+(B->real)->bool`;
       `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
       `g:B->B`; `w:(B->bool)+(B->real)`] GROUP_ACTION_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let NUMBER_FIELD_S_UNIT_DOMINANT_FAMILY = prove
 (`!k l (h:A->B) Sl
    (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)).
        number_field l /\ FINITE(group_carrier(galois_group(k,l) h)) /\
        (!Q. Q IN Sl
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
        group_action (galois_group(k,l) h)
          (IMAGE INL Sl UNION IMAGE INR (infinite_places l)) b /\
        (!f Q. b f (INL Q) = INL(IMAGE f Q)) /\
        (!f v. b f (INR v) = INR(v o inverse f))
        ==> ?E. (!w. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l)
                     ==> E w IN group_carrier(s_unit_group l Sl)) /\
                (!f w. f IN group_carrier(galois_group(k,l) h) /\
                       w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l)
                       ==> f(E w) = E(b f w)) /\
                (!w Q. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l) /\
                       Q IN Sl /\ ~(w = INL Q)
                       ==> place_log l (E w) (INL Q) = &0) /\
                (!Q. Q IN Sl ==> place_log l (E(INL Q)) (INL Q) < &0) /\
                (!v v'. v IN infinite_places l /\ v' IN infinite_places l /\
                        ~(v' = v)
                        ==> place_log l (E(INR v)) (INR v') < &0)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `W = IMAGE INL (Sl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!Q:B->bool. INL Q IN (W:(B->bool)+(B->real)->bool) <=> Q IN Sl) /\
    (!v:B->real. INR v IN W <=> v IN infinite_places l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> (?Q:B->bool. w = INL Q /\ Q IN Sl) \/
            (?v:B->real. w = INR v /\ v IN infinite_places l)`
  (LABEL_TAC "cases") THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f Q. f IN group_carrier G /\ Q IN Sl ==> IMAGE (f:B->B) Q IN Sl`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) f
                    (INL Q) IN W` MP_TAC THENL
     [ASM_SMT_TAC[group_action]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_MODULE_S_UNIT_GROUP_GALOIS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 (l:B ring)})
        ==> &0 < log(&(ideal_norm (ring_of_integers l) Q))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[prime_ideal; proper_ideal; PSUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?uR. !v. v IN infinite_places l
             ==> uR v IN group_carrier(s_unit_group l Sl) /\
                 (!Q. prime_ideal (ring_of_integers l) Q /\
                      ~(Q = {ring_0 (l:B ring)})
                      ==> place_log l (uR v) (INL Q) = &0) /\
                 (!v'. v' IN infinite_places l /\ ~(v' = v)
                       ==> place_log l (uR v) (INR v') < &0)`
  (X_CHOOSE_THEN `uR:(B->real)->B` (LABEL_TAC "uR")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `v:B->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->real`]
      NUMBER_FIELD_PLACE_LOG_DOMINANT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `u:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `{}:(B->bool)->bool`; `Sl:(B->bool)->bool`]
      S_UNIT_GROUP_MONO) THEN
    REWRITE_TAC[EMPTY_SUBSET; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[S_UNIT_GROUP_EMPTY; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?uL. !Q. Q IN Sl
             ==> uL Q IN group_carrier(s_unit_group l Sl) /\
                 (!Q'. prime_ideal (ring_of_integers l) Q' /\
                       ~(Q' = {ring_0 (l:B ring)}) /\ ~(Q' = Q)
                       ==> place_log l (uL Q) (INL Q') = &0) /\
                 place_log l (uL Q) (INL Q) < &0`
  (X_CHOOSE_THEN `uL:(B->bool)->B` (LABEL_TAC "uL")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `Q:B->bool`]
      NUMBER_FIELD_S_UNIT_PRIME_GENERATOR) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[place_log] THEN
    REWRITE_TAC[int_of_num_th; REAL_NEG_0; REAL_MUL_LZERO] THEN
    REWRITE_TAC[REAL_MUL_LNEG; REAL_NEG_LT0] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_OF_NUM_LT] THEN
    MATCH_MP_TAC(ARITH_RULE `1 <= n ==> 0 < n`) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_CLASS_NUMBER_POS];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = \w:(B->bool)+(B->real).
          if ?Q. w = INL Q then (uL:(B->bool)->B)(OUTL w)
          else (uR:(B->real)->B)(OUTR w)` THEN
  SUBGOAL_THEN
   `(!Q. (u:(B->bool)+(B->real)->B)(INL Q) = uL Q) /\
    (!v. u(INR v) = uR v)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT; GSYM sum_DISTINCT; OUTL; OUTR] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W ==> (u:(B->bool)+(B->real)->B) w IN
                   group_carrier(s_unit_group l Sl)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:(B->bool)+(B->real)` THEN DISCH_TAC THEN
    USE_THEN "cases" (DISJ_CASES_THEN STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(w:(B->bool)+(B->real)) IN W`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\ x IN group_carrier(s_unit_group l Sl)
          ==> (g:B->B) x IN group_carrier(s_unit_group l Sl)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    REWRITE_TAC[FST] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g w. g IN group_carrier G /\ w IN W
          ==> (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                (group_inv G g) w IN W`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_action; GROUP_INV]; ALL_TAC] THEN
  EXISTS_TAC
   `\w. group_sum (s_unit_group l Sl) (group_carrier G)
          (\g. (g:B->B)((u:(B->bool)+(B->real)->B)
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv G g) w)))` THEN
  REWRITE_TAC[GROUP_SUM] THEN
  SUBGOAL_THEN
   `!w w'. w IN W /\ w' IN W
           ==> place_log l (group_sum (s_unit_group l Sl) (group_carrier G)
                 (\g. (g:B->B)((u:(B->bool)+(B->real)->B)
                   ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                    (group_inv G g) w)))) w' =
               sum (group_carrier G)
                 (\g. place_log l (u(b (group_inv G g) w))
                                   (b (group_inv G g) w'))`
  (LABEL_TAC "tr") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
      `W:(B->bool)+(B->real)->bool`;
      `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
      `\g:B->B. (u:(B->bool)+(B->real)->B)
                   ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                    (group_inv G g) w)`;
      `w':(B->bool)+(B->real)`] PLACE_LOG_GALOIS_SUM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `G:(B->B)group`;
      `(s_unit_group (l:B ring) (Sl:(B->bool)->bool),
        \n x. group_zpow (s_unit_group l Sl) x n)`;
      `\f:B->B x:B. f x`; `W:(B->bool)+(B->real)->bool`;
      `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
      `u:(B->bool)+(B->real)->B`] GROUP_MODULE_EQUIVARIANT_AVERAGE) THEN
    ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`w:(B->bool)+(B->real)`; `Q:B->bool`] THEN
    STRIP_TAC THEN REMOVE_THEN "tr" (MP_TAC o SPECL
     [`w:(B->bool)+(B->real)`; `INL(Q:B->bool):(B->bool)+(B->real)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_inv G (g:B->B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (group_inv G (g:B->B)) Q IN Sl` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
          (group_inv G g) w = INL(IMAGE (group_inv G g) Q))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o SPECL
       [`group_inv G (g:B->B)`; `Q:B->bool`] o check (fun th ->
         can (term_match [] `!f Q. (b:(B->B)->(B->bool)+(B->real)->
              (B->bool)+(B->real)) f (INL Q) = INL(IMAGE f Q)`) (concl th)))
      THEN DISCH_TAC THEN
      UNDISCH_TAC `~((w:(B->bool)+(B->real)) = INL Q)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
        `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
        `group_inv G (g:B->B)`; `w:(B->bool)+(B->real)`] GROUP_ACTION_LINV) THEN
      MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
        `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
        `group_inv G (g:B->B)`; `INL(Q:B->bool):(B->bool)+(B->real)`]
        GROUP_ACTION_LINV) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
        (group_inv G g) w IN W`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "cases" (DISJ_CASES_THEN2
     (X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `v:B->real` STRIP_ASSUME_TAC) o C MATCH_MP (ASSUME
     `(b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
        (group_inv G g) w IN W`)) THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "uL" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
                     C MATCH_MP (ASSUME `(P:B->bool) IN Sl`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC
       `~((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
           (group_inv G g) w = INL(IMAGE (group_inv G g) Q))` THEN
      ASM_REWRITE_TAC[sum_INJECTIVE] THEN MESON_TAC[];
      USE_THEN "uR" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP
        (ASSUME `(v:B->real) IN infinite_places l`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "tr" (MP_TAC o SPECL
     [`INL(Q:B->bool):(B->bool)+(B->real)`;
      `INL(Q:B->bool):(B->bool)+(B->real)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ONCE_REWRITE_TAC[GSYM REAL_NEG_GT0] THEN REWRITE_TAC[GSYM SUM_NEG] THEN
    MATCH_MP_TAC SUM_POS_LT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier (G:(B->B)group)
          ==> place_log l ((uL:(B->bool)->B) (IMAGE (group_inv G g) Q))
                (INL(IMAGE (group_inv G g) Q)) < &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "uL" (MP_TAC o SPEC `IMAGE (group_inv G (g:B->B)) Q`) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= --x <=> x <= &0:real`; REAL_LT_IMP_LE];
      EXISTS_TAC `group_id G:B->B` THEN
      ASM_SIMP_TAC[GROUP_ID; REAL_NEG_GT0]];
    MAP_EVERY X_GEN_TAC [`v:B->real`; `v':B->real`] THEN STRIP_TAC THEN
    REMOVE_THEN "tr" (MP_TAC o SPECL
     [`INR(v:B->real):(B->bool)+(B->real)`;
      `INR(v':B->real):(B->bool)+(B->real)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ONCE_REWRITE_TAC[GSYM REAL_NEG_GT0] THEN REWRITE_TAC[GSYM SUM_NEG] THEN
    MATCH_MP_TAC SUM_POS_LT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier (G:(B->B)group)
          ==> place_log l
                ((uR:(B->real)->B) ((v:B->real) o inverse(group_inv G g)))
                (INR((v':B->real) o inverse(group_inv G g))) < &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `group_inv G (g:B->B) IN group_carrier G` ASSUME_TAC
      THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `INR((v:B->real) o inverse(group_inv (G:(B->B)group) g)) IN
          (W:(B->bool)+(B->real)->bool) /\
        INR((v':B->real) o inverse(group_inv G g)) IN W /\
        ~((INR((v':B->real) o inverse(group_inv G g)):(B->bool)+(B->real)) =
          INR(v o inverse(group_inv G g)))`
      MP_TAC THENL
       [REWRITE_TAC[GSYM(SPEC `group_inv G (g:B->B)` (ASSUME
          `!f v. (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) f
                 (INR v) = INR(v o inverse f)`))] THEN
        REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[group_action];
          ASM_SMT_TAC[group_action];
          DISCH_TAC THEN UNDISCH_TAC `~((v':B->real) = v)` THEN
          REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
            `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
            `group_inv G (g:B->B)`; `INR(v:B->real):(B->bool)+(B->real)`]
            GROUP_ACTION_LINV) THEN
          MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
            `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
            `group_inv G (g:B->B)`; `INR(v':B->real):(B->bool)+(B->real)`]
            GROUP_ACTION_LINV) THEN
          ASM_REWRITE_TAC[sum_INJECTIVE] THEN MESON_TAC[]];
        ASM_REWRITE_TAC[sum_INJECTIVE] THEN STRIP_TAC THEN
        USE_THEN "uR" (MP_TAC o CONJUNCT2 o CONJUNCT2 o C MATCH_MP
          (ASSUME `(v:B->real) o inverse(group_inv (G:(B->B)group) g) IN
                   infinite_places(l:B ring)`)) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= --x <=> x <= &0:real`; REAL_LT_IMP_LE];
      EXISTS_TAC `group_id G:B->B` THEN
      ASM_SIMP_TAC[GROUP_ID; REAL_NEG_GT0]]]);;

let NUMBER_FIELD_S_UNIT_LOG_ROWS = prove
 (`!l Sl (E:(B->bool)+(B->real)->B) (z:(B->bool)+(B->real)->int).
        number_field l /\ FINITE Sl /\
        (!Q. Q IN Sl
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
        (!w. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l)
             ==> E w IN group_carrier(s_unit_group l Sl)) /\
        (!w Q. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l) /\
               Q IN Sl /\ ~(w = INL Q)
               ==> place_log l (E w) (INL Q) = &0) /\
        (!Q. Q IN Sl ==> place_log l (E(INL Q)) (INL Q) < &0) /\
        group_sum (s_unit_group l Sl)
          (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
          (\w. group_zpow (s_unit_group l Sl) (E w) (z w)) = ring_1 l
        ==> (!Q. Q IN Sl ==> z(INL Q) = &0) /\
            (!v'. v' IN infinite_places l
                  ==> sum (infinite_places l)
                        (\v. place_log l (E(INR v)) (INR v') *
                             real_of_int(z(INR v))) = &0)`,
  let wsplit = prove
   (`!(f:(A->bool)+(A->real)->real) s t.
        FINITE s /\ FINITE t
        ==> sum (IMAGE INL s UNION IMAGE INR t) f =
            sum s (\Q. f(INL Q)) + sum t (\v. f(INR v))`,
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
      MESON_TAC[sum_DISTINCT];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[SUM_IMAGE; sum_INJECTIVE; o_DEF]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `W = IMAGE INL (Sl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  SUBGOAL_THEN `FINITE(W:(B->bool)+(B->real)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!Q:B->bool. INL Q IN (W:(B->bool)+(B->real)->bool) <=> Q IN Sl) /\
    (!v:B->real. INR v IN W <=> v IN infinite_places l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w'. w' IN (W:(B->bool)+(B->real)->bool)
         ==> !x y. x IN group_carrier(s_unit_group (l:B ring) Sl) /\
                   y IN group_carrier(s_unit_group l Sl)
                   ==> place_log l (group_mul (s_unit_group l Sl) x y) w' =
                       place_log l x w' + place_log l y w'`
  ASSUME_TAC THENL
   [X_GEN_TAC `w':(B->bool)+(B->real)` THEN DISCH_TAC THEN
    REWRITE_TAC[MATCH_MP S_UNIT_GROUP (ASSUME `number_field(l:B ring)`)] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:B`; `y:B`] NUMBER_FIELD_PLACE_LOG_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(w':(B->bool)+(B->real)) IN W` THEN
    SPEC_TAC(`w':(B->bool)+(B->real)`,`w':(B->bool)+(B->real)`) THEN
    REWRITE_TAC[FORALL_SUM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w'. w' IN (W:(B->bool)+(B->real)->bool)
         ==> sum W (\w. real_of_int((z:(B->bool)+(B->real)->int) w) *
                        place_log (l:B ring) ((E:(B->bool)+(B->real)->B) w)
                                  w') = &0`
  (LABEL_TAC "row") THENL
   [X_GEN_TAC `w':(B->bool)+(B->real)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`;
                   `\x:B. place_log l x (w':(B->bool)+(B->real))`;
                   `W:(B->bool)+(B->real)->bool`;
                   `E:(B->bool)+(B->real)->B`;
                   `z:(B->bool)+(B->real)->int`]
      GROUP_SUM_ZPOW_ADDITIVE_REAL) THEN
    ASM_SIMP_TAC[ABELIAN_S_UNIT_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`group_id(s_unit_group l Sl):B`;
      `group_id(s_unit_group l Sl):B`] o C MATCH_MP
      (ASSUME `(w':(B->bool)+(B->real)) IN W`)) THEN
    REWRITE_TAC[GROUP_ID] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
    REWRITE_TAC[MATCH_MP S_UNIT_GROUP (ASSUME `number_field(l:B ring)`)] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!Q. Q IN Sl ==> (z:(B->bool)+(B->real)->int)(INL Q) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `INL(Q:B->bool) IN (W:(B->bool)+(B->real)->bool)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "row" (MP_TAC o C MATCH_MP (ASSUME
      `INL(Q:B->bool) IN (W:(B->bool)+(B->real)->bool)`)) THEN
    EXPAND_TAC "W" THEN
    SIMP_TAC[wsplit; ASSUME `FINITE(Sl:(B->bool)->bool)`;
             ASSUME `FINITE(infinite_places(l:B ring))`] THEN
    SUBGOAL_THEN
     `sum (infinite_places l)
       (\v. real_of_int((z:(B->bool)+(B->real)->int)(INR v)) *
            place_log l ((E:(B->bool)+(B->real)->B)(INR v)) (INL Q)) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `v:B->real` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[sum_DISTINCT] THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\Q'. real_of_int((z:(B->bool)+(B->real)->int)(INL Q')) *
            place_log l ((E:(B->bool)+(B->real)->B)(INL Q')) (INL Q)`;
      `Sl:(B->bool)->bool`; `Q:B->bool`] SUM_DELETE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `sum (Sl DELETE Q)
       (\Q'. real_of_int((z:(B->bool)+(B->real)->int)(INL Q')) *
             place_log l ((E:(B->bool)+(B->real)->B)(INL Q')) (INL Q)) =
      &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `P:B->bool` THEN
      REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[sum_INJECTIVE] THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&0 = s - x <=> s = x:real`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_ADD_RID; REAL_ENTIRE] THEN
    SUBGOAL_THEN
     `~(place_log l ((E:(B->bool)+(B->real)->B)(INL Q)) (INL Q) = &0)`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC REAL_LT_IMP_NE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v':B->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `INR(v':B->real) IN (W:(B->bool)+(B->real)->bool)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "row" (MP_TAC o C MATCH_MP (ASSUME
    `INR(v':B->real) IN (W:(B->bool)+(B->real)->bool)`)) THEN
  EXPAND_TAC "W" THEN
  SIMP_TAC[wsplit; ASSUME `FINITE(Sl:(B->bool)->bool)`;
           ASSUME `FINITE(infinite_places(l:B ring))`] THEN
  SUBGOAL_THEN
   `sum Sl (\Q. real_of_int((z:(B->bool)+(B->real)->int)(INL Q)) *
                place_log l ((E:(B->bool)+(B->real)->B)(INL Q))
                          (INR(v':B->real))) = &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_0 THEN
    ASM_SIMP_TAC[int_of_num_th; REAL_MUL_LZERO];
    REWRITE_TAC[REAL_ADD_LID; REAL_MUL_SYM]]);;

let NUMBER_FIELD_S_UNIT_LOG_COLUMNS = prove
 (`!l Sl (x:B).
        number_field l /\ FINITE Sl /\
        (!Q. Q IN Sl
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
        x IN group_carrier(s_unit_group l Sl) /\
        (!Q. Q IN Sl ==> place_log l x (INL Q) = &0)
        ==> sum (infinite_places l) (\v. place_log l x (INR v)) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `x:B`]
    NUMBER_FIELD_PLACE_LOG_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{P | P IN Sl /\ prime_ideal (ring_of_integers l) P /\
         ~(P = {ring_0 l})} = Sl:(B->bool)->bool`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INFINITE_PLACES] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[sum_DISTINCT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SUM_IMAGE; sum_INJECTIVE; o_DEF; SUM_0; REAL_ADD_LID]);;

let NUMBER_FIELD_S_UNIT_KERNEL_LINE = prove
 (`!l Sl (E:(B->bool)+(B->real)->B) z z'.
        number_field l /\ FINITE Sl /\
        (!Q. Q IN Sl
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
        (!w. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l)
             ==> E w IN group_carrier(s_unit_group l Sl)) /\
        (!w Q. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l) /\
               Q IN Sl /\ ~(w = INL Q)
               ==> place_log l (E w) (INL Q) = &0) /\
        (!Q. Q IN Sl ==> place_log l (E(INL Q)) (INL Q) < &0) /\
        (!v v'. v IN infinite_places l /\ v' IN infinite_places l /\
                ~(v' = v)
                ==> place_log l (E(INR v)) (INR v') < &0) /\
        z IN group_carrier(product_group
              (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
              (\w. integer_group)) /\
        z' IN group_carrier(product_group
              (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
              (\w. integer_group)) /\
        group_sum (s_unit_group l Sl)
          (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
          (\w. group_zpow (s_unit_group l Sl) (E w) (z w)) = ring_1 l /\
        group_sum (s_unit_group l Sl)
          (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
          (\w. group_zpow (s_unit_group l Sl) (E w) (z' w)) = ring_1 l
        ==> (!v0. v0 IN infinite_places l /\ z(INR v0) = z'(INR v0)
                  ==> z = z') /\
            (sum (infinite_places l) (\v. real_of_int(z(INR v))) =
             sum (infinite_places l) (\v. real_of_int(z'(INR v)))
             ==> z = z')`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `W = IMAGE INL (Sl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  SUBGOAL_THEN `~(infinite_places(l:B ring) = {})` ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`;
                 `E:(B->bool)+(B->real)->B`; `z':(B->bool)+(B->real)->int`]
    NUMBER_FIELD_S_UNIT_LOG_ROWS) THEN
  MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`;
                 `E:(B->bool)+(B->real)->B`; `z:(B->bool)+(B->real)->int`]
    NUMBER_FIELD_S_UNIT_LOG_ROWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zl") (LABEL_TAC "zr")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zl'") (LABEL_TAC "zr'")) THEN
  MP_TAC(ISPECL
   [`infinite_places(l:B ring)`;
    `\i j:B->real. place_log l ((E:(B->bool)+(B->real)->B)(INR j)) (INR i)`;
    `\v:B->real. real_of_int((z:(B->bool)+(B->real)->int)(INR v)) -
                 real_of_int((z':(B->bool)+(B->real)->int)(INR v))`]
    REAL_KERNEL_ZERO_COLUMN_SUMS_SIGN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:B->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC NUMBER_FIELD_S_UNIT_LOG_COLUMNS THEN
      EXISTS_TAC `Sl:(B->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `INR(j:B->real) IN (W:(B->bool)+(B->real)->bool)`
      ASSUME_TAC THENL
       [EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ASM_SIMP_TAC[sum_DISTINCT]];
      X_GEN_TAC `i:B->real` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_SUB_LDISTRIB] THEN
      ASM_SIMP_TAC[SUM_SUB] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v. v IN infinite_places l
         ==> real_of_int((z:(B->bool)+(B->real)->int)(INR v)) -
             real_of_int((z':(B->bool)+(B->real)->int)(INR v)) = &0)
    ==> z = z'`
  ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `W:(B->bool)+(B->real)->bool` THEN
    UNDISCH_TAC `(z:(B->bool)+(B->real)->int) IN
      group_carrier(product_group W (\w. integer_group))` THEN
    UNDISCH_TAC `(z':(B->bool)+(B->real)->int) IN
      group_carrier(product_group W (\w. integer_group))` THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN] THEN
    UNDISCH_TAC `(x:(B->bool)+(B->real)) IN W` THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_SUB_0; GSYM int_eq]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `v0:B->real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v0:B->real`) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\v:B->real. real_of_int((z:(B->bool)+(B->real)->int)(INR v)) -
                     real_of_int((z':(B->bool)+(B->real)->int)(INR v))`;
        `infinite_places(l:B ring)`] SUM_POS_LT) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; SUM_SUB] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; REAL_ARITH_TAC]];
    CONJ_TAC THENL
     [X_GEN_TAC `v0:B->real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v0:B->real`) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\v:B->real. real_of_int((z':(B->bool)+(B->real)->int)(INR v)) -
                     real_of_int((z:(B->bool)+(B->real)->int)(INR v))`;
        `infinite_places(l:B ring)`] SUM_POS_LT) THEN
      ASM_SIMP_TAC[SUM_SUB; REAL_ARITH `&0 <= y - x <=> x - y <= &0:real`;
                   REAL_ARITH `&0 < y - x <=> x - y < &0:real`;
                   REAL_LT_IMP_LE] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; REAL_ARITH_TAC]];
    ASM_SIMP_TAC[]]);;

let NUMBER_FIELD_S_UNIT_FAMILY_DEPENDENT = prove
 (`!l Sl (s:K->bool) (e:K->B).
        number_field l /\ FINITE Sl /\ FINITE s /\
        (!i. i IN s ==> e i IN group_carrier(s_unit_group l Sl)) /\
        CARD {P | P IN Sl /\ prime_ideal (ring_of_integers l) P /\
                  ~(P = {ring_0 l})} +
        CARD(infinite_places l) <= CARD s
        ==> ?n. (?i. i IN s /\ ~(n i = &0)) /\
                group_sum (s_unit_group l Sl) s
                  (\i. group_zpow (s_unit_group l Sl) (e i) (n i)) =
                ring_1 l`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `!i j. i IN s /\ j IN s /\ (e:K->B) i = e j ==> i = j`
  THENL
   [MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`;
                   `IMAGE (e:K->B) s`] NUMBER_FIELD_S_UNITS_DEPENDENT) THEN
    MP_TAC(ISPECL [`e:K->B`; `s:K->bool`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B->int` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) MP_TAC)) THEN
    MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`; `e:K->B`;
                   `\x:B. group_zpow (s_unit_group l Sl) x (m x)`;
                   `s:K->bool`] GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF] THEN DISCH_TAC THEN
    EXISTS_TAC `(m:B->int) o (e:K->B)` THEN
    ASM_REWRITE_TAC[o_DEF] THEN
    UNDISCH_TAC `(u:B) IN IMAGE (e:K->B) s` THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((m:B->int) u = &0)` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:K` (X_CHOOSE_THEN `j:K`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\k:K. if k = i then &1 else if k = j then -- &1 else &0:int`
    THEN CONJ_TAC THENL
     [EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`; `s:K->bool`;
                   `e:K->B`; `i:K`; `j:K`] GROUP_SUM_ZPOW_TWO_POINTS) THEN
    ASM_SIMP_TAC[ABELIAN_S_UNIT_GROUP] THEN
    REWRITE_TAC[MATCH_MP S_UNIT_GROUP (ASSUME `number_field(l:B ring)`)]]);;

let NUMBER_FIELD_S_UNIT_HERBRAND_KERNEL = prove
 (`!k l (h:A->B) Sl
    (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
    (E:(B->bool)+(B->real)->B).
        number_field l /\ FINITE(group_carrier(galois_group(k,l) h)) /\
        FINITE Sl /\
        (!Q. Q IN Sl
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
        group_action (galois_group(k,l) h)
          (IMAGE INL Sl UNION IMAGE INR (infinite_places l)) b /\
        (!f Q. b f (INL Q) = INL(IMAGE f Q)) /\
        (!f v. b f (INR v) = INR(v o inverse f)) /\
        (!w. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l)
             ==> E w IN group_carrier(s_unit_group l Sl)) /\
        (!f w. f IN group_carrier(galois_group(k,l) h) /\
               w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l)
               ==> f(E w) = E(b f w)) /\
        (!w Q. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l) /\
               Q IN Sl /\ ~(w = INL Q)
               ==> place_log l (E w) (INL Q) = &0) /\
        (!Q. Q IN Sl ==> place_log l (E(INL Q)) (INL Q) < &0) /\
        (!v v'. v IN infinite_places l /\ v' IN infinite_places l /\
                ~(v' = v)
                ==> place_log l (E(INR v)) (INR v') < &0)
        ==> group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) h)
             (subgroup_generated
               (product_group
                 (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                 (\w. integer_group))
               (group_kernel
                 (product_group
                   (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                   (\w. integer_group),
                  s_unit_group l Sl)
                 (\z. group_sum (s_unit_group l Sl)
                       (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                       (\w. group_zpow (s_unit_group l Sl) (E w) (z w)))),
              \n z. group_zpow (product_group
                 (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                 (\w. integer_group)) z n)
             (\g z. RESTRICTION
                     (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                     (\x. z(b (group_inv (galois_group(k,l) h) g) x)))))
            HAS_SIZE CARD(group_carrier(galois_group(k,l) h)) /\
            trivial_group(FST(group_tate_cohomology_minus1 integer_ring
             (galois_group(k,l) h)
             (subgroup_generated
               (product_group
                 (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                 (\w. integer_group))
               (group_kernel
                 (product_group
                   (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                   (\w. integer_group),
                  s_unit_group l Sl)
                 (\z. group_sum (s_unit_group l Sl)
                       (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                       (\w. group_zpow (s_unit_group l Sl) (E w) (z w)))),
              \n z. group_zpow (product_group
                 (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                 (\w. integer_group)) z n)
             (\g z. RESTRICTION
                     (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                     (\x. z(b (group_inv (galois_group(k,l) h) g) x)))))`,
  let kersub = prove
   (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f
        ==> group_submodule r G M act (group_kernel(FST M,FST N) f)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[group_module_homomorphism]))) THEN
    REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                     `SND(N:C group#(A->C->C))`; `f:B->C`]
        SUBMODULE_GROUP_KERNEL) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[group_module];
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
        concl th =
        `group_module r G (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
        concl th =
        `group_module r G (N:C group#(A->C->C)) (act':K->C->C)`)) THEN
      ASM_SIMP_TAC[]]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `W = IMAGE INL (Sl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  ABBREV_TAC `P = product_group (W:(B->bool)+(B->real)->bool)
                                (\w. integer_group)` THEN
  ABBREV_TAC
   `K = group_kernel (P,s_unit_group l Sl)
         (\z:(B->bool)+(B->real)->int.
            group_sum (s_unit_group l Sl) W
             (\w. group_zpow (s_unit_group l Sl)
                    ((E:(B->bool)+(B->real)->B) w) (z w)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!Q:B->bool. INL Q IN (W:(B->bool)+(B->real)->bool) <=> Q IN Sl) /\
    (!v:B->real. INR v IN W <=> v IN infinite_places l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f Q. f IN group_carrier G /\ Q IN Sl ==> IMAGE (f:B->B) Q IN Sl`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) f
                    (INL Q) IN W` MP_TAC THENL
     [ASM_SMT_TAC[group_action]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_MODULE_S_UNIT_GROUP_GALOIS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`]
    GROUP_MODULE_PERMUTATION_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
    `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
    `(s_unit_group (l:B ring) (Sl:(B->bool)->bool),
      \n x. group_zpow (s_unit_group l Sl) x n)`;
    `\f:B->B x:B. f x`; `E:(B->bool)+(B->real)->B`]
   GROUP_MODULE_PERMUTATION_INTEGERS_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
    EXPAND_TAC "W" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:(B->B)group`;
    `(P:((B->bool)+(B->real)->int)group,
      \n z. group_zpow (P:((B->bool)+(B->real)->int)group) z n)`;
    `(s_unit_group (l:B ring) (Sl:(B->bool)->bool),
      \n x. group_zpow (s_unit_group l Sl) x n)`;
    `\g z. RESTRICTION (W:(B->bool)+(B->real)->bool)
             (\x. (z:(B->bool)+(B->real)->int)
                   ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                    (group_inv G g) x))`;
    `\f:B->B x:B. f x`;
    `\z:(B->bool)+(B->real)->int.
       group_sum (s_unit_group l Sl) W
        (\x. group_zpow (s_unit_group l Sl)
               ((E:(B->bool)+(B->real)->B) x) (z x))`]
   kersub) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(K:((B->bool)+(B->real)->int)->bool) subgroup_of P`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN K <=>
        z IN group_carrier P /\
        group_sum (s_unit_group l Sl) W
         (\w. group_zpow (s_unit_group l Sl) ((E:(B->bool)+(B->real)->B) w)
                ((z:(B->bool)+(B->real)->int) w)) = ring_1 l`
  (LABEL_TAC "Kmem") THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[S_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z'. z IN K /\ z' IN K
           ==> (!v0. v0 IN infinite_places l /\
                     (z:(B->bool)+(B->real)->int)(INR v0) = z'(INR v0)
                     ==> z = z') /\
               (sum (infinite_places l) (\v. real_of_int(z(INR v))) =
                sum (infinite_places l) (\v. real_of_int(z'(INR v)))
                ==> z = z')`
  (LABEL_TAC "line") THENL
   [REPEAT GEN_TAC THEN USE_THEN "Kmem" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN MATCH_MP_TAC NUMBER_FIELD_S_UNIT_KERNEL_LINE THEN
    EXISTS_TAC `Sl:(B->bool)->bool` THEN
    EXISTS_TAC `E:(B->bool)+(B->real)->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  SUBGOAL_THEN `FINITE(W:(B->bool)+(B->real)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?v0:B->real. v0 IN infinite_places l`
  (X_CHOOSE_TAC `v0:B->real`) THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cyclic_group(subgroup_generated P K) /\
    INFINITE(K:((B->bool)+(B->real)->int)->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated P (K:((B->bool)+(B->real)->int)->bool)`;
      `\z:(B->bool)+(B->real)->int. z(INR(v0:B->real))`]
     INTEGER_GROUP_MONOMORPHISM_CYCLIC) THEN
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (ASSUME
      `(K:((B->bool)+(B->real)->int)->bool) subgroup_of P`)] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      EXPAND_TAC "P" THEN
      MP_TAC(ISPECL [`\w:(B->bool)+(B->real). integer_group`;
                     `W:(B->bool)+(B->real)->bool`;
                     `INR(v0:B->real):(B->bool)+(B->real)`]
        GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`z:(B->bool)+(B->real)->int`;
                           `z':(B->bool)+(B->real)->int`] THEN
      STRIP_TAC THEN
      USE_THEN "line" (MP_TAC o SPECL [`z:(B->bool)+(B->real)->int`;
                                       `z':(B->bool)+(B->real)->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      EXISTS_TAC `v0:B->real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[trivial_group; MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
      (ASSUME `(K:((B->bool)+(B->real)->int)->bool) subgroup_of P`)] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`;
                   `W:(B->bool)+(B->real)->bool`;
                   `E:(B->bool)+(B->real)->B`]
      NUMBER_FIELD_S_UNIT_FAMILY_DEPENDENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `{P | P IN Sl /\ prime_ideal (ring_of_integers l) P /\
             ~(P = {ring_0 l})} = Sl:(B->bool)->bool`
      SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      EXPAND_TAC "W" THEN
      W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMAGE] THEN
        REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
        MESON_TAC[sum_DISTINCT];
        DISCH_THEN SUBST1_TAC] THEN
      BINOP_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_SIMP_TAC[sum_INJECTIVE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:(B->bool)+(B->real)->int` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `i:(B->bool)+(B->real)` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    DISCH_THEN(MP_TAC o SPEC `RESTRICTION W (n:(B->bool)+(B->real)->int)` o
      REWRITE_RULE[EXTENSION]) THEN
    REWRITE_TAC[IN_SING] THEN USE_THEN "Kmem" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN
    EXPAND_TAC "P" THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                INTEGER_GROUP; IN_UNIV] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      SIMP_TAC[RESTRICTION];
      DISCH_THEN(MP_TAC o C AP_THM `i:(B->bool)+(B->real)`) THEN
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_TRIVIAL_INFINITE_CYCLIC THEN
  REWRITE_TAC[FST; MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (ASSUME
    `(K:((B->bool)+(B->real)->int)->bool) subgroup_of P`)] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `G:(B->B)group`;
      `(P:((B->bool)+(B->real)->int)group,
        \n z. group_zpow (P:((B->bool)+(B->real)->int)group) z n)`;
      `\g z. RESTRICTION (W:(B->bool)+(B->real)->bool)
               (\x. (z:(B->bool)+(B->real)->int)
                     ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                      (group_inv G g) x))`;
      `K:((B->bool)+(B->real)->int)->bool`]
     GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:B->B`; `z:(B->bool)+(B->real)->int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:(B->bool)+(B->real)->int) IN K` ASSUME_TAC THENL
   [USE_THEN "Kmem" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION W (\x. (z:(B->bool)+(B->real)->int)
      ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
       (group_inv G g) x)) IN K`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[group_submodule] o
      check (fun th -> is_comb(concl th) &&
             fst(strip_comb(concl th)) = `group_submodule:int ring->
               (B->B)group->((B->bool)+(B->real)->int)group#
               (int->((B->bool)+(B->real)->int)->(B->bool)+(B->real)->int)->
               ((B->B)->((B->bool)+(B->real)->int)->(B->bool)+(B->real)->int)->
               (((B->bool)+(B->real)->int)->bool)->bool`)) THEN
    DISCH_THEN(MP_TAC o SPECL [`g:B->B`; `z:(B->bool)+(B->real)->int`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "line" (MP_TAC o SPECL
   [`RESTRICTION W (\x. (z:(B->bool)+(B->real)->int)
      ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
       (group_inv G g) x))`;
    `z:(B->bool)+(B->real)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GALOIS_GROUP_ACTION_INFINITE_PLACES)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_inv G (g:B->B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `sum (infinite_places l)
     (\v:B->real. real_of_int((z:(B->bool)+(B->real)->int)
                    (INR(v o inverse(group_inv G g)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:B->real` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION];
    CONV_TAC SYM_CONV] THEN
  MP_TAC(ISPECL
   [`\v:B->real. real_of_int((z:(B->bool)+(B->real)->int)(INR v))`;
    `\v:B->real. v o inverse(group_inv G (g:B->B))`;
    `infinite_places(l:B ring)`] SUM_BIJECTION) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `v:B->real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`group_inv G (g:B->B)`; `v:B->real`] o
      CONJUNCT1 o REWRITE_RULE[group_action] o check (fun th ->
        is_comb(concl th) &&
        rand(rator(concl th)) = `infinite_places(l:B ring)`)) THEN
    ASM_REWRITE_TAC[o_DEF];
    MP_TAC(ISPECL [`G:(B->B)group`; `infinite_places(l:B ring)`;
                   `\f:B->B w:B->real. w o inverse f`;
                   `group_inv G (g:B->B)`] GROUP_ACTION_BIJECTIVE) THEN
    ASM_REWRITE_TAC[o_DEF]]);;

let NUMBER_FIELD_S_UNIT_HERBRAND_COKERNEL = prove
 (`!l Sl (E:(B->bool)+(B->real)->B) v0.
        number_field l /\ FINITE Sl /\
        (!Q. Q IN Sl
             ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
        v0 IN infinite_places l /\
        (!w. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l)
             ==> E w IN group_carrier(s_unit_group l Sl)) /\
        (!w Q. w IN IMAGE INL Sl UNION IMAGE INR (infinite_places l) /\
               Q IN Sl /\ ~(w = INL Q)
               ==> place_log l (E w) (INL Q) = &0) /\
        (!Q. Q IN Sl ==> place_log l (E(INL Q)) (INL Q) < &0) /\
        (!v v'. v IN infinite_places l /\ v' IN infinite_places l /\
                ~(v' = v)
                ==> place_log l (E(INR v)) (INR v') < &0) /\
        group_homomorphism
         (product_group (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                        (\w. integer_group),
          s_unit_group l Sl)
         (\z. group_sum (s_unit_group l Sl)
                (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                (\w. group_zpow (s_unit_group l Sl) (E w) (z w)))
        ==> FINITE(group_carrier(quotient_group (s_unit_group l Sl)
             (IMAGE (\z. group_sum (s_unit_group l Sl)
                           (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                           (\w. group_zpow (s_unit_group l Sl) (E w) (z w)))
                    (group_carrier(product_group
                      (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                      (\w. integer_group))))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `W = IMAGE INL (Sl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `Img = IMAGE (\z:(B->bool)+(B->real)->int.
                  group_sum (s_unit_group l Sl) W
                   (\w. group_zpow (s_unit_group l Sl)
                          ((E:(B->bool)+(B->real)->B) w) (z w)))
                (group_carrier(product_group W (\w. integer_group)))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  SUBGOAL_THEN `FINITE(W:(B->bool)+(B->real)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!Q:B->bool. INL Q IN (W:(B->bool)+(B->real)->bool) <=> Q IN Sl) /\
    (!v:B->real. INR v IN W <=> v IN infinite_places l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Img:B->bool) subgroup_of s_unit_group l Sl` ASSUME_TAC THENL
   [EXPAND_TAC "Img" THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Img:B->bool) normal_subgroup_of s_unit_group l Sl`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_S_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(s_unit_group l Sl)
        ==> ?n. ~(n = 0) /\ group_pow (s_unit_group l Sl) (u:B) n IN Img`
  ASSUME_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC FINITE_FINITELY_GENERATED_ABELIAN_GROUP_TORSION THEN
    ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; ABELIAN_S_UNIT_GROUP;
                 NORMAL_SUBGROUP_IMP_SUBGROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITELY_GENERATED_GROUP_QUOTIENT_GROUP THEN
      ASM_SIMP_TAC[FINITELY_GENERATED_S_UNIT_GROUP];
      ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `u:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o C MATCH_MP
       (ASSUME `(u:B) IN group_carrier(s_unit_group l Sl)`)) THEN
      EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[QUOTIENT_GROUP_POW] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; GROUP_POW]]] THEN
  SUBGOAL_THEN
   `RESTRICTION W (\w:(B->bool)+(B->real). &0:int) IN
      group_carrier(product_group W (\w. integer_group)) /\
    group_sum (s_unit_group l Sl) W
     (\w. group_zpow (s_unit_group l Sl) ((E:(B->bool)+(B->real)->B) w)
            (RESTRICTION W (\w:(B->bool)+(B->real). &0:int) w)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                INTEGER_GROUP; IN_UNIV] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_id(s_unit_group l (Sl:(B->bool)->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ_ID THEN SIMP_TAC[RESTRICTION; GROUP_ZPOW_0];
      ASM_SIMP_TAC[S_UNIT_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(product_group W (\w. integer_group)) /\
        group_sum (s_unit_group l Sl) W
         (\w. group_zpow (s_unit_group l Sl) ((E:(B->bool)+(B->real)->B) w)
                (z w)) = ring_1 l /\
        z(INR v0) = &0
        ==> z = RESTRICTION W (\w:(B->bool)+(B->real). &0:int)`
  (LABEL_TAC "L1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`;
                   `E:(B->bool)+(B->real)->B`; `z:(B->bool)+(B->real)->int`;
                   `RESTRICTION W (\w:(B->bool)+(B->real). &0:int)`]
      NUMBER_FIELD_S_UNIT_KERNEL_LINE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    EXISTS_TAC `v0:B->real` THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `INR(v0:B->real) IN (W:(B->bool)+(B->real)->bool)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w1 w2. w1 IN W /\ w2 IN W /\ ~(w1 = INR v0) /\ ~(w2 = INR v0) /\
            (E:(B->bool)+(B->real)->B) w1 = E w2
            ==> w1 = w2`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `w1:(B->bool)+(B->real) = w2` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "L1" (MP_TAC o SPEC
     `RESTRICTION W (\k:(B->bool)+(B->real).
         if k = w1 then &1 else if k = w2 then -- &1 else &0:int)`) THEN
    REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                  INTEGER_GROUP; IN_UNIV];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `group_sum (s_unit_group l Sl) W
         (\k. group_zpow (s_unit_group l Sl)
                ((E:(B->bool)+(B->real)->B) k)
                (if k = w1 then &1 else if k = w2 then -- &1 else &0:int))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
      MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`;
                     `W:(B->bool)+(B->real)->bool`;
                     `E:(B->bool)+(B->real)->B`;
                     `w1:(B->bool)+(B->real)`; `w2:(B->bool)+(B->real)`]
        GROUP_SUM_ZPOW_TWO_POINTS) THEN
      ASM_SIMP_TAC[ABELIAN_S_UNIT_GROUP; S_UNIT_GROUP];
      ASM_REWRITE_TAC[RESTRICTION];
      DISCH_THEN(MP_TAC o C AP_THM `w1:(B->bool)+(B->real)`) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `u:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(u:B) IN IMAGE (E:(B->bool)+(B->real)->B) (W DELETE INR v0)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `w:(B->bool)+(B->real)` STRIP_ASSUME_TAC o
      REWRITE_RULE[IN_IMAGE; IN_DELETE]) THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[GROUP_POW_1] THEN EXPAND_TAC "Img" THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION W (\k:(B->bool)+(B->real).
                  if k = w then &1 else &0:int)` THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                INTEGER_GROUP; IN_UNIV] THEN
    MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`;
                   `W:(B->bool)+(B->real)->bool`;
                   `{w:(B->bool)+(B->real)}`;
                   `\k. group_zpow (s_unit_group l Sl)
                         ((E:(B->bool)+(B->real)->B) k)
                         (RESTRICTION W (\k:(B->bool)+(B->real).
                            if k = w then &1 else &0:int) k)`]
      GROUP_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
      SIMP_TAC[RESTRICTION; GROUP_ZPOW_0];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_SUM_SING; RESTRICTION; GROUP_ZPOW_1; GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(W:(B->bool)+(B->real)->bool) =
    CARD(Sl:(B->bool)->bool) + CARD(infinite_places(l:B ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
      MESON_TAC[sum_DISTINCT];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[sum_INJECTIVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `Sl:(B->bool)->bool`;
    `(u:B) INSERT IMAGE (E:(B->bool)+(B->real)->B) (W DELETE INR v0)`;
    `\x:B. x`] NUMBER_FIELD_S_UNIT_FAMILY_DEPENDENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_DELETE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_DELETE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{P | P IN Sl /\ prime_ideal (ring_of_integers l) P /\
           ~(P = {ring_0 l})} = Sl:(B->bool)->bool`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_IMAGE; FINITE_DELETE] THEN
    MP_TAC(ISPECL [`E:(B->bool)+(B->real)->B`;
                   `(W:(B->bool)+(B->real)->bool) DELETE INR v0`]
      CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CARD_DELETE] THEN
    SUBGOAL_THEN `~(CARD(W:(B->bool)+(B->real)->bool) = 0)` MP_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
      MP_TAC(ASSUME `CARD(W:(B->bool)+(B->real)->bool) =
                     CARD(Sl:(B->bool)->bool) +
                     CARD(infinite_places(l:B ring))`) THEN
      ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:B->int` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) MP_TAC)) THEN
  MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`; `u:B`;
                 `IMAGE (E:(B->bool)+(B->real)->B) (W DELETE INR v0)`;
                 `\x:B. group_zpow (s_unit_group l Sl) x ((n:B->int) x)`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_SIMP_TAC[ABELIAN_S_UNIT_GROUP; FINITE_RESTRICT; FINITE_IMAGE;
               FINITE_DELETE; GROUP_ZPOW] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`;
                 `E:(B->bool)+(B->real)->B`;
                 `\x:B. group_zpow (s_unit_group l Sl) x ((n:B->int) x)`;
                 `(W:(B->bool)+(B->real)->bool) DELETE INR v0`]
    GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABELIAN_S_UNIT_GROUP; IN_DELETE] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  ABBREV_TAC
   `z = RESTRICTION W (\w:(B->bool)+(B->real).
          if w = INR v0 then &0
          else (n:B->int)((E:(B->bool)+(B->real)->B) w))` THEN
  SUBGOAL_THEN
   `(z:(B->bool)+(B->real)->int) IN
    group_carrier(product_group W (\w. integer_group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                INTEGER_GROUP; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (s_unit_group l Sl) (W DELETE INR v0)
     (\w. group_zpow (s_unit_group l Sl) ((E:(B->bool)+(B->real)->B) w)
            ((n:B->int)(E w))) =
    group_sum (s_unit_group l Sl) W
     (\w. group_zpow (s_unit_group l Sl) (E w)
            ((z:(B->bool)+(B->real)->int) w))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`;
                   `W:(B->bool)+(B->real)->bool`;
                   `(W:(B->bool)+(B->real)->bool) DELETE INR v0`;
                   `\w. group_zpow (s_unit_group l Sl)
                          ((E:(B->bool)+(B->real)->B) w)
                          ((z:(B->bool)+(B->real)->int) w)`]
      GROUP_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[DELETE_SUBSET; IN_DELETE] THEN
      X_GEN_TAC `x:(B->bool)+(B->real)` THEN STRIP_TAC THEN
      SUBGOAL_THEN `x:(B->bool)+(B->real) = INR v0` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "z" THEN ASM_REWRITE_TAC[RESTRICTION; GROUP_ZPOW_0];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN EXPAND_TAC "z" THEN
    SIMP_TAC[IN_DELETE; RESTRICTION];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_sum (s_unit_group l Sl) W
     (\w. group_zpow (s_unit_group l Sl) ((E:(B->bool)+(B->real)->B) w)
            ((z:(B->bool)+(B->real)->int) w)) IN
    group_carrier(s_unit_group l Sl)`
  ASSUME_TAC THENL [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  ASM_CASES_TAC `(n:B->int) u = &0` THENL
   [UNDISCH_TAC
     `group_mul (s_unit_group l Sl)
        (group_zpow (s_unit_group l Sl) u ((n:B->int) u))
        (group_sum (s_unit_group l Sl) W
          (\w. group_zpow (s_unit_group l Sl) ((E:(B->bool)+(B->real)->B) w)
                 ((z:(B->bool)+(B->real)->int) w))) = ring_1 l` THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID] THEN DISCH_TAC THEN
    USE_THEN "L1" (MP_TAC o SPEC `z:(B->bool)+(B->real)->int`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "z" THEN
      ASM_REWRITE_TAC[RESTRICTION];
      DISCH_TAC] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~((n:B->int) x0 = &0)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x0:B) IN u INSERT IMAGE (E:(B->bool)+(B->real)->B) (W DELETE INR v0)`
    THEN REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_DELETE] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `w:(B->bool)+(B->real)` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `w:(B->bool)+(B->real)` o check
     (fun th -> is_eq(concl th) &&
                lhand(concl th) = `z:(B->bool)+(B->real)->int`)) THEN
    EXPAND_TAC "z" THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (s_unit_group l Sl) W
     (\w. group_zpow (s_unit_group l Sl) ((E:(B->bool)+(B->real)->B) w)
            ((z:(B->bool)+(B->real)->int) w)) IN Img`
  ASSUME_TAC THENL
   [EXPAND_TAC "Img" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `z:(B->bool)+(B->real)->int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (s_unit_group l Sl) (u:B) ((n:B->int) u) =
    group_inv (s_unit_group l Sl)
     (group_sum (s_unit_group l Sl) W
       (\w. group_zpow (s_unit_group l Sl) ((E:(B->bool)+(B->real)->B) w)
              ((z:(B->bool)+(B->real)->int) w)))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
    ASM_SIMP_TAC[GROUP_ZPOW; S_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (s_unit_group l Sl) (u:B) ((n:B->int) u) IN Img`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
   (SPEC `(n:B->int) u` INT_IMAGE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_NEG_EQ_0; INT_OF_NUM_EQ]) THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_TAC THEN EXISTS_TAC `m:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s_unit_group l (Sl:(B->bool)->bool)`; `Img:B->bool`;
                 `group_inv (s_unit_group l Sl)
                   (group_pow (s_unit_group l Sl) (u:B) m)`]
    IN_SUBGROUP_INV) THEN
  ASM_SIMP_TAC[GROUP_INV_INV; GROUP_POW]);;

let NUMBER_FIELD_PLACES_ORBIT_PRODUCT = prove
 (`!k l (h:A->B) S
    (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ FINITE S /\
        (!p. p IN S
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
        (!f Q. b f (INL Q) = INL(IMAGE f Q)) /\
        (!f v. b f (INR v) = INR(v o inverse f))
        ==> ?R. R SUBSET
                IMAGE INL {Q | prime_ideal (ring_of_integers l) Q /\
                               ?p. p IN S /\ IMAGE h p SUBSET Q} UNION
                IMAGE INR (infinite_places l) /\
                (!x. x IN
                     IMAGE INL {Q | prime_ideal (ring_of_integers l) Q /\
                                    ?p. p IN S /\ IMAGE h p SUBSET Q} UNION
                     IMAGE INR (infinite_places l)
                     ==> ?!x0. x0 IN R /\
                               group_orbit (galois_group(k,l) h)
                                (IMAGE INL
                                   {Q | prime_ideal (ring_of_integers l) Q /\
                                        ?p. p IN S /\ IMAGE h p SUBSET Q}
                                 UNION IMAGE INR (infinite_places l))
                                b x x0) /\
                nproduct R
                 (\x0. CARD(group_stabilizer (galois_group(k,l) h) b x0)) =
                nproduct S
                 (\p. CARD(group_carrier(galois_group(k,l) h)) DIV
                      CARD {Q | prime_ideal (ring_of_integers l) Q /\
                                IMAGE h p SUBSET Q}) *
                nproduct (infinite_places k)
                 (\v. CARD(group_carrier(galois_group(k,l) h)) DIV
                      CARD {w | w IN infinite_places l /\
                                !x. x IN ring_carrier k ==> w(h x) = v x})`,
  let memb = prove
   (`!(s:A->bool) (t:B->bool) x y.
        (INL x IN IMAGE INL s UNION IMAGE INR t <=> x IN s) /\
        (INR y IN IMAGE INL s UNION IMAGE INR t <=> y IN t)`,
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `Tl = {Q | prime_ideal (ring_of_integers l) Q /\
                        ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}` THEN
  ABBREV_TAC `W = IMAGE INL (Tl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:(B->B)group))` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION) THEN
  SUBGOAL_THEN
   `!p Q. p IN S /\ prime_ideal (ring_of_integers l) Q /\
          IMAGE (h:A->B) p SUBSET Q
          ==> {x | x IN ring_carrier k /\ h x IN Q} = p`
  (LABEL_TAC "contr") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. !p. p IN S
            ==> prime_ideal (ring_of_integers l) (q p) /\
                IMAGE (h:A->B) p SUBSET q p`
  (X_CHOOSE_THEN `q:(A->bool)->(B->bool)` (LABEL_TAC "q")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. !v. v IN infinite_places k
            ==> a v IN infinite_places l /\
                !x. x IN ring_carrier k ==> a v ((h:A->B) x) = v x`
  (X_CHOOSE_THEN `a:(A->real)->(B->real)` (LABEL_TAC "a")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_PLACE_ABOVE THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!Q:B->bool. INL Q IN (W:(B->bool)+(B->real)->bool) <=> Q IN Tl) /\
    (!v:B->real. INR v IN W <=> v IN infinite_places l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE INL (IMAGE (q:(A->bool)->(B->bool)) S) UNION
    IMAGE INR (IMAGE (a:(A->real)->(B->real)) (infinite_places k))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN EXPAND_TAC "Tl" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    X_GEN_TAC `x:(B->bool)+(B->real)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(?Q:B->bool. x = INL Q /\ Q IN Tl) \/
      (?v:B->real. x = INR v /\ v IN infinite_places l)`
    MP_TAC THENL
     [UNDISCH_TAC `(x:(B->bool)+(B->real)) IN W` THEN EXPAND_TAC "W" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `Q:B->bool` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `w:B->real` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
    THENL
     [UNDISCH_TAC `(Q:B->bool) IN Tl` THEN EXPAND_TAC "Tl" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `!x0. x0 IN
             IMAGE INL (IMAGE (q:(A->bool)->(B->bool)) S) UNION
             IMAGE INR (IMAGE (a:(A->real)->(B->real)) (infinite_places k)) /\
             group_orbit G W
               (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
               (INL Q) x0
             ==> x0 = INL(q p)`
      ASSUME_TAC THENL
       [X_GEN_TAC `x0:(B->bool)+(B->real)` THEN
        REWRITE_TAC[group_orbit; IN_UNION; IN_IMAGE] THEN
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC)))) THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[sum_DISTINCT; GSYM sum_DISTINCT; sum_INJECTIVE] THEN
        REWRITE_TAC[UNWIND_THM1; EXISTS_IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `p':A->bool` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `p':A->bool = p` (fun th -> ASM_REWRITE_TAC[th]) THEN
        SUBGOAL_THEN
         `{x | x IN ring_carrier k /\
               (h:A->B) x IN (q:(A->bool)->(B->bool)) p'} = p'`
        MP_TAC THENL
         [USE_THEN "contr" MATCH_MP_TAC THEN
          USE_THEN "q" (MP_TAC o C MATCH_MP (ASSUME `(p':A->bool) IN S`)) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `{x | x IN ring_carrier k /\ (h:A->B) x IN Q} = p`
        MP_TAC THENL
         [USE_THEN "contr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                       `ring_of_integers l:B ring`; `f:B->B`; `Q:B->bool`]
          GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN REPEAT CONJ_TAC THENL
           [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
            ASM_SMT_TAC[];
            ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET]];
          DISCH_THEN(MP_TAC o last o CONJUNCTS)] THEN
        ASM_REWRITE_TAC[] THEN SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      EXISTS_TAC `INL((q:(A->bool)->(B->bool)) p):(B->bool)+(B->real)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[group_orbit] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [EXPAND_TAC "Tl" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                     `Q:B->bool`; `(q:(A->bool)->(B->bool)) p`]
        NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "G" THEN
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[sum_INJECTIVE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `a:(A->real)->(B->real)`]
      INFINITE_PLACES_ORBIT_REPRESENTATIVES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "a" (fun th -> SIMP_TAC[th]);
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:B->real` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!x0. x0 IN
           IMAGE INL (IMAGE (q:(A->bool)->(B->bool)) S) UNION
           IMAGE INR (IMAGE (a:(A->real)->(B->real)) (infinite_places k)) /\
           group_orbit G W
             (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
             (INR w) x0 <=>
           ?w0. x0 = INR w0 /\ w0 IN IMAGE a (infinite_places k) /\
                group_orbit G (infinite_places l) (\f w. w o inverse f) w w0`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FORALL_SUM_THM; memb; group_orbit; sum_DISTINCT;
                  GSYM sum_DISTINCT; sum_INJECTIVE; UNWIND_THM1] THEN
      REWRITE_TAC[ASSUME
       `!f v. (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) f (INR v) =
              INR(v o inverse f)`] THEN
      REWRITE_TAC[sum_DISTINCT; GSYM sum_DISTINCT; sum_INJECTIVE] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `IMAGE (a:(A->real)->(B->real)) (infinite_places k) SUBSET
        infinite_places l`
      MP_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
        SET_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SMT_TAC[sum_INJECTIVE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES o check (fun th ->
    concl th = `number_field(k:A ring)`)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NPRODUCT_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[sum_DISTINCT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN BINOP_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) NPRODUCT_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`p:A->bool`; `p':A->bool`] THEN
      REWRITE_TAC[o_THM; sum_INJECTIVE] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `{x | x IN ring_carrier k /\
             (h:A->B) x IN (q:(A->bool)->(B->bool)) p} = p /\
        {x | x IN ring_carrier k /\ h x IN q p'} = p'`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "contr" MATCH_MP_TAC THENL
         [USE_THEN "q" (MP_TAC o C MATCH_MP (ASSUME `(p:A->bool) IN S`));
          USE_THEN "q" (MP_TAC o C MATCH_MP (ASSUME `(p':A->bool) IN S`))]
        THEN SIMP_TAC[] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `{x | x IN ring_carrier k /\
             (h:A->B) x IN (q:(A->bool)->(B->bool)) p}` THEN
      CONJ_TAC THENL
       [ACCEPT_TAC(SYM(ASSUME
         `{x | x IN ring_carrier k /\
               (h:A->B) x IN (q:(A->bool)->(B->bool)) p} = p`));
        REWRITE_TAC[ASSUME `(q:(A->bool)->(B->bool)) p = q p'`] THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "q" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(p:A->bool) IN S`)) THEN
    SUBGOAL_THEN
     `group_stabilizer (G:(B->B)group)
        (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
        (INL((q:(A->bool)->(B->bool)) p)) =
      group_carrier(decomposition_group(k,l) (h:A->B) (q p))`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN
      ASM_REWRITE_TAC[group_stabilizer; DECOMPOSITION_GROUP; sum_INJECTIVE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(q:(A->bool)->(B->bool)) p`]
      NUMBER_FIELD_DECOMPOSITION_GROUP_INDEX) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    W(MP_TAC o PART_MATCH (lhand o rand) NPRODUCT_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`v:A->real`; `v':A->real`] THEN
      REWRITE_TAC[o_THM; sum_INJECTIVE] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `v':A->real`]
        INFINITE_PLACES_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NPRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "a" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
      `(v:A->real) IN infinite_places k`)) THEN
    SUBGOAL_THEN
     `group_stabilizer (G:(B->B)group)
        (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
        (INR((a:(A->real)->(B->real)) v)) =
      group_carrier(infinite_decomposition_group(k,l) (h:A->B) (a v))`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN
      ASM_REWRITE_TAC[group_stabilizer; INFINITE_DECOMPOSITION_GROUP;
                      sum_INJECTIVE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`;
                   `(a:(A->real)->(B->real)) v`]
      INFINITE_DECOMPOSITION_GROUP_INDEX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

let NUMBER_FIELD_S_UNIT_TATE_COHOMOLOGY = prove
 (`!k l (h:A->B) S s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ FINITE S /\
        (!p. p IN S
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h
        ==> FINITE(group_carrier(FST(group_tate_cohomology_0
             (galois_group(k,l) h)
             (s_unit_group l {Q | prime_ideal (ring_of_integers l) Q /\
                                  ?p. p IN S /\ IMAGE h p SUBSET Q},
              \n x. group_zpow
                     (s_unit_group l
                       {Q | prime_ideal (ring_of_integers l) Q /\
                            ?p. p IN S /\ IMAGE h p SUBSET Q}) x n)
             (\f x. f x)))) /\
            FINITE(group_carrier(FST(group_tate_cohomology_minus1 integer_ring
             (galois_group(k,l) h)
             (s_unit_group l {Q | prime_ideal (ring_of_integers l) Q /\
                                  ?p. p IN S /\ IMAGE h p SUBSET Q},
              \n x. group_zpow
                     (s_unit_group l
                       {Q | prime_ideal (ring_of_integers l) Q /\
                            ?p. p IN S /\ IMAGE h p SUBSET Q}) x n)
             (\f x. f x)))) /\
            ~(CARD(group_carrier(FST(group_tate_cohomology_0
               (galois_group(k,l) h)
               (s_unit_group l {Q | prime_ideal (ring_of_integers l) Q /\
                                    ?p. p IN S /\ IMAGE h p SUBSET Q},
                \n x. group_zpow
                       (s_unit_group l
                         {Q | prime_ideal (ring_of_integers l) Q /\
                              ?p. p IN S /\ IMAGE h p SUBSET Q}) x n)
               (\f x. f x)))) = 0) /\
            CARD(group_carrier(FST(group_tate_cohomology_0
             (galois_group(k,l) h)
             (s_unit_group l {Q | prime_ideal (ring_of_integers l) Q /\
                                  ?p. p IN S /\ IMAGE h p SUBSET Q},
              \n x. group_zpow
                     (s_unit_group l
                       {Q | prime_ideal (ring_of_integers l) Q /\
                            ?p. p IN S /\ IMAGE h p SUBSET Q}) x n)
             (\f x. f x)))) *
            CARD(group_carrier(galois_group(k,l) h)) =
            (nproduct S
              (\p. CARD(group_carrier(galois_group(k,l) h)) DIV
                   CARD {Q | prime_ideal (ring_of_integers l) Q /\
                             IMAGE h p SUBSET Q}) *
             nproduct (infinite_places k)
              (\v. CARD(group_carrier(galois_group(k,l) h)) DIV
                   CARD {w | w IN infinite_places l /\
                             !x. x IN ring_carrier k ==> w(h x) = v x})) *
            CARD(group_carrier(FST(group_tate_cohomology_minus1 integer_ring
             (galois_group(k,l) h)
             (s_unit_group l {Q | prime_ideal (ring_of_integers l) Q /\
                                  ?p. p IN S /\ IMAGE h p SUBSET Q},
              \n x. group_zpow
                     (s_unit_group l
                       {Q | prime_ideal (ring_of_integers l) Q /\
                            ?p. p IN S /\ IMAGE h p SUBSET Q}) x n)
             (\f x. f x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real).
        (!f Q. b f (INL Q) = INL(IMAGE f Q)) /\
        (!f v. b f (INR v) = INR(v o inverse f))`
  (X_CHOOSE_THEN `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`
     STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `\f:B->B w:(B->bool)+(B->real).
        if ?Q. w = INL Q then INL(IMAGE f (OUTL w))
        else INR(OUTR w o inverse f):(B->bool)+(B->real)` THEN
    REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT; GSYM sum_DISTINCT; OUTL; OUTR] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`]
    NUMBER_FIELD_PLACES_ORBIT_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:((B->bool)+(B->real))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM)))) THEN
  ABBREV_TAC `Tl = {Q | prime_ideal (ring_of_integers l) Q /\
                        ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}` THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN Tl
        ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0(l:B ring)})`
  ASSUME_TAC THENL
   [EXPAND_TAC "Tl" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(Tl:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\p. {Q | prime_ideal (ring_of_integers l) Q /\
                              IMAGE (h:A->B) p SUBSET Q}) S)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `p:A->bool` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "Tl" THEN REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
      REWRITE_TAC[EXISTS_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`]
    GALOIS_GROUP_ACTION_PLACES) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  ABBREV_TAC `W = IMAGE INL (Tl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES o check (fun th ->
    concl th = `number_field(l:B ring)`)) THEN
  SUBGOAL_THEN `FINITE(W:(B->bool)+(B->real)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!Q:B->bool. INL Q IN (W:(B->bool)+(B->real)->bool) <=> Q IN Tl) /\
    (!v:B->real. INR v IN W <=> v IN infinite_places l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Tl:(B->bool)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`]
    NUMBER_FIELD_S_UNIT_DOMINANT_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:(B->bool)+(B->real)->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Tl:(B->bool)->bool`]
    GROUP_MODULE_S_UNIT_GROUP_GALOIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) f
                    (INL Q) IN W` MP_TAC THENL
     [ASM_SMT_TAC[group_action]; ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`]
    GROUP_MODULE_PERMUTATION_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
    `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
    `(s_unit_group (l:B ring) (Tl:(B->bool)->bool),
      \n x. group_zpow (s_unit_group l Tl) x n)`;
    `\f:B->B x:B. f x`; `E:(B->bool)+(B->real)->B`]
   GROUP_MODULE_PERMUTATION_INTEGERS_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(LABEL_TAC "chi") THEN
  SUBGOAL_THEN `?v0:B->real. v0 IN infinite_places l`
  (X_CHOOSE_TAC `v0:B->real`) THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `Tl:(B->bool)->bool`;
                 `E:(B->bool)+(B->real)->B`; `v0:B->real`]
    NUMBER_FIELD_S_UNIT_HERBRAND_COKERNEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "chi" (MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1 o REWRITE_RULE[group_module_homomorphism]) THEN
    REWRITE_TAC[FST];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Tl:(B->bool)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                 `E:(B->bool)+(B->real)->B`]
    NUMBER_FIELD_S_UNIT_HERBRAND_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k0") (LABEL_TAC "k1")) THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                 `R:((B->bool)+(B->real))->bool`]
    GROUP_TATE_COHOMOLOGY_PERMUTATION_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `cyclic_group(G:(B->B)group)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[cyclic_group] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m0") (LABEL_TAC "m1")) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                 `(s_unit_group (l:B ring) (Tl:(B->bool)->bool),
                   \n x. group_zpow (s_unit_group l Tl) x n)`;
                 `\f:B->B x:B. f x`]
    FINITE_GROUP_TATE_COHOMOLOGY_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[FST; FINITELY_GENERATED_S_UNIT_GROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:(B->B)group`;
    `(product_group (W:(B->bool)+(B->real)->bool) (\w. integer_group),
      \n z. group_zpow (product_group W (\w. integer_group)) z n)`;
    `(s_unit_group (l:B ring) (Tl:(B->bool)->bool),
      \n x. group_zpow (s_unit_group l Tl) x n)`;
    `\g z. RESTRICTION (W:(B->bool)+(B->real)->bool)
             (\x. (z:(B->bool)+(B->real)->int)
                   ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                    (group_inv G g) x))`;
    `\f:B->B x:B. f x`;
    `\z:(B->bool)+(B->real)->int.
       group_sum (s_unit_group l Tl) W
        (\x. group_zpow (s_unit_group l Tl)
               ((E:(B->bool)+(B->real)->B) x) (z x))`;
    `s:B->B`]
   GROUP_HERBRAND_QUOTIENT_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_S_UNIT_GROUP] THEN
    REWRITE_TAC[FINITELY_GENERATED_PRODUCT_GROUP] THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; CYCLIC_IMP_FINITELY_GENERATED_GROUP;
                 CYCLIC_INTEGER_GROUP];
    ALL_TAC] THEN
  REMOVE_THEN "m0" (SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[HAS_SIZE]) THEN
  REMOVE_THEN "m1" (SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[HAS_SIZE]) THEN
  REMOVE_THEN "k0" (SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[HAS_SIZE]) THEN
  REMOVE_THEN "k1" (SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[HAS_SIZE]) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    POP_ASSUM MP_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Completions at a prime as local fields. O_p is a complete DVR with finite *)
(* residue field and characteristic 0 (DEDEKIND_ADIC_COMPLETION and the      *)
(* residue field of FLT/localfield.ml; characteristic 0 since O_k embeds).   *)
(* A ring with a finite free basis over r is integral over r                 *)
(* (FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION through RING_SPAN_SUM), and the    *)
(* free basis of O_Q over O_p is built from a lifted residue basis and a     *)
(* uniformizer as in DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE. The integral *)
(* closure of O_p in L_Q is the image of O_Q in both directions by           *)
(* INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN, using that O_Q is a DVR and hence *)
(* integrally closed. The isomorphism D_Q -> Gal(L_Q/K_p) and the count      *)
(* |Gal(L_Q/K_p)| = |D_Q| = e f = [L_Q:K_p] (ANT's                           *)
(* NUMBER_FIELD_DECOMPOSITION_GROUP) make L_Q Galois                         *)
(* (GALOIS_EXTENSION_EQ_CARD). The local inertia group is generated by       *)
(* elements d f of the decomposition group, and f(x) - x in Q for x in O_l   *)
(* follows from the contraction of the completed maximal ideal               *)
(* (DEDEKIND_ADIC_COMPLETION_POW with n = 1), so it is trivial when I_Q is.  *)
(* When I_Q is trivial the residue homomorphism of ANT's                     *)
(* DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM is injective and onto the cyclic *)
(* Galois group of a finite field extension                                  *)
(* (CYCLIC_GALOIS_GROUP_FINITE_FIELD). Subgroups of cyclic groups and        *)
(* isomorphic images are cyclic (SUBGROUP_OF_CYCLIC_GROUP,                   *)
(* ISOMORPHIC_GROUP_CYCLICITY).                                              *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_ADIC_COMPLETION_LOCAL = prove
 (`!k:A ring p.
        number_field k /\ prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0 k})
        ==> DVR(adic_completion_ring (ring_of_integers k) p) /\
            maximal_ideal (adic_completion_ring (ring_of_integers k) p)
             (ideal_generated (adic_completion_ring (ring_of_integers k) p)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p)) /\
            adically_complete (adic_completion_ring (ring_of_integers k) p)
             (ideal_generated (adic_completion_ring (ring_of_integers k) p)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p)) /\
            FINITE(ring_carrier(quotient_ring
             (adic_completion_ring (ring_of_integers k) p)
             (ideal_generated (adic_completion_ring (ring_of_integers k) p)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) p)
                      p)))) /\
            ring_char(adic_completion_ring (ring_of_integers k) p) = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[ring_of_integers; RING_CHAR_SUBRING_GENERATED] THEN
    ASM_MESON_TAC[number_field]]);;

let FREE_BASIS_IMP_INTEGRAL_EXTENSION = prove
 (`!(h:A->B) k l n g.
        ring_homomorphism(k,l) h /\ free_basis (k,l) h n g
        ==> integral_extension (k,l) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [free_basis])) THEN
  MATCH_MP_TAC FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION THEN
  ASM_REWRITE_TAC[FINITE_ALGEBRA_RING_SPAN] THEN
  EXISTS_TAC `IMAGE (g:num->B) {i | i < n}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_sum:B ring->(num->bool)->(num->B)->B`))
        (concl th) &&
    not (can (find_term ((=) `ring_0:A ring->A`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_SUM THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let DEDEKIND_ADIC_COMPLETION_INTEGRAL_EXTENSION = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0)
        ==> integral_extension
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT DISCH_TAC THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(r,s) (g:A->B)`)) THEN
  SUBGOAL_THEN
   `prime_ideal r (P:A->bool) /\ ring_ideal r P /\ ring_ideal s (Q:B->bool) /\
    IMAGE (g:A->B) P SUBSET Q /\ maximal_ideal r P /\ maximal_ideal s Q`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL] THEN
    EXPAND_TAC "P" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
                 `residue_degree (r,s) (g:A->B) Q`]
    RESIDUE_DEGREE_LIFTED_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
                 `ramification_index (r,s) (g:A->B) Q`;
                 `residue_degree (r,s) (g:A->B) Q`; `t:B`; `w:num->B`]
    DEDEKIND_ADIC_COMPLETION_FREE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC FREE_BASIS_IMP_INTEGRAL_EXTENSION THEN
  MAP_EVERY EXISTS_TAC
   [`ramification_index (r,s) (g:A->B) Q * residue_degree (r,s) g Q`;
    `\k. adic_completion_ring_map s (Q:B->bool)
          (ring_mul s (ring_pow s (t:B) (k DIV residue_degree (r,s) g Q))
                      ((w:num->B)
                        (k MOD residue_degree (r,s) (g:A->B) Q)))`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_SIMP_TAC[]);;

let DEDEKIND_ADIC_COMPLETION_INTEGRAL_CLOSURE = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0)
        ==> {x | integral_element
                  (adic_completion_ring r P,
                   fraction_ring(adic_completion_ring s Q))
                  (adic_completion_field_hom (r,s) g P Q o
                   ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a}) x} =
            IMAGE (ring_fractionate (adic_completion_ring s Q)
                    {a | ring_regular (adic_completion_ring s Q) a})
                  (ring_carrier(adic_completion_ring s Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_INTEGRAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
                 `fraction_ring(adic_completion_ring r (P:A->bool))`;
                 `fraction_ring(adic_completion_ring s (Q:B->bool))`;
                 `adic_completion_field_hom (r,s) (g:A->B) P Q`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[adic_completion_field_hom]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [field_of_fractions])
   (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [field_of_fractions])
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (adic_completion_ring r (P:A->bool),
      fraction_ring(adic_completion_ring s (Q:B->bool)))
     (adic_completion_field_hom (r,s) (g:A->B) P Q o
      ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r P) a})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring r (P:A->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:(num->B->bool)#(num->B->bool)->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring r (P:A->bool)`;
      `fraction_ring(adic_completion_ring s (Q:B->bool))`;
      `adic_completion_ring s (Q:B->bool)`;
      `fraction_ring(adic_completion_ring s (Q:B->bool))`;
      `adic_completion_field_hom (r,s) (g:A->B) P Q o
       ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring r P) a}`;
      `ring_fractionate (adic_completion_ring s (Q:B->bool))
        {a | ring_regular (adic_completion_ring s Q) a}`;
      `adic_completion_ring_hom s (Q:B->bool) (g:A->B)`;
      `I:((num->B->bool)#(num->B->bool)->bool)->
         ((num->B->bool)#(num->B->bool)->bool)`;
      `x:(num->B->bool)#(num->B->bool)->bool`]
     INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 I_THM; o_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
      DEDEKIND_IMP_INTEGRALLY_CLOSED) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; integrally_closed];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->B->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring r (P:A->bool)`;
      `adic_completion_ring s (Q:B->bool)`;
      `adic_completion_ring r (P:A->bool)`;
      `fraction_ring(adic_completion_ring s (Q:B->bool))`;
      `adic_completion_ring_hom s (Q:B->bool) (g:A->B)`;
      `adic_completion_field_hom (r,s) (g:A->B) P Q o
       ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring r P) a}`;
      `I:(num->A->bool)->(num->A->bool)`;
      `ring_fractionate (adic_completion_ring s (Q:B->bool))
        {a | ring_regular (adic_completion_ring s Q) a}`;
      `y:num->B->bool`]
     INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 I_THM; o_THM] THEN
    ASM_SMT_TAC[integral_extension]]);;

let DEDEKIND_ADIC_COMPLETION_IMAGE_MAXIMAL = prove
 (`!s Q:B->bool.
        dedekind_domain s /\ prime_ideal s Q /\ ~(Q = {ring_0 s})
        ==> maximal_ideal
             (subring_generated (fraction_ring(adic_completion_ring s Q))
               (IMAGE (ring_fractionate (adic_completion_ring s Q)
                        {a | ring_regular (adic_completion_ring s Q) a})
                      (ring_carrier(adic_completion_ring s Q))))
             (IMAGE (ring_fractionate (adic_completion_ring s Q)
                      {a | ring_regular (adic_completion_ring s Q) a})
                    (ideal_generated (adic_completion_ring s Q)
                      (IMAGE (adic_completion_ring_map s Q) Q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MP_TAC(ISPECL
   [`ring_fractionate (adic_completion_ring s Q)
      {a | ring_regular (adic_completion_ring s (Q:B->bool)) a}`;
    `adic_completion_ring s (Q:B->bool)`;
    `fraction_ring(adic_completion_ring s (Q:B->bool))`]
   RING_ISOMORPHISM_ONTO_IMAGE) THEN
  ASM_REWRITE_TAC[ring_image] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring s (Q:B->bool)`;
    `subring_generated (fraction_ring(adic_completion_ring s Q))
      (IMAGE (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a})
             (ring_carrier(adic_completion_ring s (Q:B->bool))))`;
    `ring_fractionate (adic_completion_ring s Q)
      {a | ring_regular (adic_completion_ring s (Q:B->bool)) a}`;
    `ideal_generated (adic_completion_ring s Q)
      (IMAGE (adic_completion_ring_map s Q) (Q:B->bool))`]
   MAXIMAL_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; MAXIMAL_IMP_RING_IDEAL]);;

let NUMBER_FIELD_COMPLETION_GALOIS = prove
 (`!k:A ring l:B ring h p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> finite_extension
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p Q) /\
            galois_extension
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p Q) /\
            group_isomorphism
             (decomposition_group(k,l) h Q,
              galois_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) Q))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p Q))
             (\f x. if x IN ring_carrier
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers l) Q))
                    then adic_completion_field_hom
                          (ring_of_integers l,ring_of_integers l) f Q Q x
                    else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) p):
       ((num->A->bool)#(num->A->bool)->bool)ring`;
      `fraction_ring(adic_completion_ring (ring_of_integers l) Q):
       ((num->B->bool)#(num->B->bool)->bool)ring`;
      `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
        {a | ring_regular
              (adic_completion_ring (ring_of_integers (l:B ring)) Q) a}`;
      `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p Q`;
      `fraction_field_map (ring_of_integers l,l) I
        (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
        (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
          {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a} o
         adic_completion_ring_map (ring_of_integers l) (Q:B->bool))`;
      `\f x. if x IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q))
             then adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers (l:B ring)) f Q Q x
             else x`] th) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[adic_completion_field_hom]; STRIP_TAC])
   [NUMBER_FIELD_DECOMPOSITION_LOCAL_AUTOMORPHISM;
    NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension
     (fraction_ring(adic_completion_ring (ring_of_integers k) p),
      fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (adic_completion_field_hom
       (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP EXTENSION_DEGREE_EQ_0 o check
     (fun th -> fst(strip_comb(concl th)) = `field_extension:
       ((num->A->bool)#(num->A->bool)->bool)ring#
       ((num->B->bool)#(num->B->bool)->bool)ring->
       (((num->A->bool)#(num->A->bool)->bool)->
        ((num->B->bool)#(num->B->bool)->bool))->bool`)) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[GALOIS_EXTENSION_EQ_CARD] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MATCH_MP_TAC CARD_EQ_CARD_IMP THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group(k,l) (h:A->B))` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
      `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    REWRITE_TAC[decomposition_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN
    MATCH_MP_TAC CARD_EQ_GROUP_ISOMORPHIC_IMAGE THEN
    ASM_SMT_TAC[]]);;

let NUMBER_FIELD_COMPLETION_INERTIA = prove
 (`!k:A ring l:B ring h p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}
        ==> group_carrier
             (inertia_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) Q))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p Q)
               (subring_generated
                 (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (IMAGE (ring_fractionate
                          (adic_completion_ring (ring_of_integers l) Q)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers l) Q)
                                a})
                        (ring_carrier
                          (adic_completion_ring (ring_of_integers l) Q))))
               (IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers l) Q)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers l) Q)
                              a})
                      (ideal_generated
                        (adic_completion_ring (ring_of_integers l) Q)
                        (IMAGE (adic_completion_ring_map
                                 (ring_of_integers l) Q) Q)))) =
            {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(l:B ring)`)) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) p):
     ((num->A->bool)#(num->A->bool)->bool)ring`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) Q):
     ((num->B->bool)#(num->B->bool)->bool)ring`;
    `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
      {a | ring_regular
            (adic_completion_ring (ring_of_integers (l:B ring)) Q) a}`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_field_map (ring_of_integers l,l) I
      (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
      (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a} o
       adic_completion_ring_map (ring_of_integers l) (Q:B->bool))`;
    `\f x. if x IN ring_carrier
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers l) Q))
           then adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers (l:B ring)) f Q Q x
           else x`]
   NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[adic_completion_field_hom]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iso") (LABEL_TAC "compat")) THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers l,
                      fraction_ring(adic_completion_ring
                        (ring_of_integers l) Q))
     (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
       {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a} o
      adic_completion_ring_map (ring_of_integers l) (Q:B->bool))`
  (LABEL_TAC "jm") THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers l) (Q:B->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers l)
        ==> fraction_field_map (ring_of_integers l,l) I
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
               {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                     a} o
              adic_completion_ring_map (ring_of_integers l) (Q:B->bool)) x =
            ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
             {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a}
             (adic_completion_ring_map (ring_of_integers l) Q x)`
  (LABEL_TAC "jx") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
      `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
      `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a} o
       adic_completion_ring_map (ring_of_integers l) (Q:B->bool)`]
     FRACTION_FIELD_MAP) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; I_THM; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPEC
     `inertia_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p),
        fraction_ring(adic_completion_ring (ring_of_integers l) Q))
       (adic_completion_field_hom
         (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)
       (subring_generated
         (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
         (IMAGE (ring_fractionate
                  (adic_completion_ring (ring_of_integers l) Q)
                  {a | ring_regular
                        (adic_completion_ring (ring_of_integers l) Q) a})
                (ring_carrier(adic_completion_ring (ring_of_integers l) Q))))
       (IMAGE (ring_fractionate
                (adic_completion_ring (ring_of_integers l) Q)
                {a | ring_regular
                      (adic_completion_ring (ring_of_integers l) Q) a})
              (ideal_generated (adic_completion_ring (ring_of_integers l) Q)
                (IMAGE (adic_completion_ring_map (ring_of_integers l) Q) Q)))`
     GROUP_ID) THEN
    REWRITE_TAC[INERTIA_GROUP]] THEN
  REWRITE_TAC[inertia_group] THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  MP_TAC(ISPEC
   `galois_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) p),
      fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (adic_completion_field_hom
       (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`
   TRIVIAL_SUBGROUP_OF) THEN
  REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `t:((num->B->bool)#(num->B->bool)->bool)->
                (num->B->bool)#(num->B->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "tq"))) THEN
  USE_THEN "iso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `t:((num->B->bool)#(num->B->bool)->bool)->
      (num->B->bool)#(num->B->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `(f:B->B) = I` SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(f:B->B) IN
      group_carrier(inertia_group(k,l) (h:A->B) (ring_of_integers l) Q)`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
      `ring_of_integers l:B ring`;
                   `Q:B->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; PRIME_IMP_RING_IDEAL] THEN
      MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS;
                DECOMPOSITION_GROUP_RING_OF_INTEGERS];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ASSUME
     `(f:B->B) IN group_carrier(decomposition_group(k:A ring,l)
       (h:A->B) Q)`) THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:B->B) x IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`]
        GALOIS_GROUP_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (f:B->B) x IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET]
       RING_OF_INTEGERS_SUBSET) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(ring_of_integers l)
          ==> adic_completion_ring_map (ring_of_integers l) Q y IN
              ring_carrier(adic_completion_ring (ring_of_integers l) Q) /\
              ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
               {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                     a}
               (adic_completion_ring_map (ring_of_integers l) (Q:B->bool) y)
              IN ring_carrier
                  (fraction_ring(adic_completion_ring (ring_of_integers l) Q))`
    (LABEL_TAC "inc") THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `ring_of_integers l:B ring` THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        MP_TAC(ISPECL
         [`ring_of_integers l:B ring`;
          `fraction_ring(adic_completion_ring (ring_of_integers l) Q):
           ((num->B->bool)#(num->B->bool)->bool)ring`;
          `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
            {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                  a} o
           adic_completion_ring_map (ring_of_integers l) (Q:B->bool)`;
          `y:B`] RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; o_THM]];
      ALL_TAC] THEN
    USE_THEN "tq" (MP_TAC o SPEC
     `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
       {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a}
       (adic_completion_ring_map (ring_of_integers l) (Q:B->bool) x)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `adic_completion_ring (ring_of_integers l) (Q:B->bool)` THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "inc" (MP_TAC o SPEC `x:B`) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "jx" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(x:B) IN ring_carrier(ring_of_integers l)`))]) THEN
    USE_THEN "compat" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(f:B->B) IN
               group_carrier(decomposition_group(k:A ring,l) (h:A->B) Q)`)
      (ASSUME `(x:B) IN ring_carrier l`))]) THEN
    USE_THEN "jx" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(f:B->B) x IN ring_carrier(ring_of_integers l)`)]) THEN
    USE_THEN "jx" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(x:B) IN ring_carrier(ring_of_integers l)`)]) THEN
    MP_TAC(SPECL [`(f:B->B) x`; `x:B`] (MATCH_MP RING_HOMOMORPHISM_SUB
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
      `ring_monomorphism(ring_of_integers l,
                    fraction_ring(adic_completion_ring (ring_of_integers l) Q))
        (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
          {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                a} o
         adic_completion_ring_map (ring_of_integers l) (Q:B->bool))`)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_THM; RING_OF_INTEGERS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_sub l ((f:B->B) x) x IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `(f:B->B) x`; `x:B`]
        RING_SUB) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `adic_completion_ring_map (ring_of_integers l) (Q:B->bool)
       (ring_sub l ((f:B->B) x) x) = z`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_monomorphism
         (adic_completion_ring (ring_of_integers l) Q,
          fraction_ring(adic_completion_ring (ring_of_integers l) Q))
         (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
           {a | ring_regular (adic_completion_ring (ring_of_integers l)
                               (Q:B->bool)) a})` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "inc" (MP_TAC o SPEC `ring_sub l ((f:B->B) x) x`) THEN
        ASM_SIMP_TAC[];
        MP_TAC(MATCH_MP RING_IDEAL_IMP_SUBSET (MATCH_MP MAXIMAL_IMP_RING_IDEAL
         (ASSUME `maximal_ideal (adic_completion_ring (ring_of_integers l) Q)
           (ideal_generated (adic_completion_ring (ring_of_integers l) Q)
             (IMAGE (adic_completion_ring_map (ring_of_integers l) Q)
                    (Q:B->bool)))`))) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                   `ring_sub l ((f:B->B) x) x`; `1`]
      DEDEKIND_ADIC_COMPLETION_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[I_THM] THEN
  X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let NUMBER_FIELD_UNRAMIFIED_DECOMPOSITION_CYCLIC = prove
 (`!k:A ring l:B ring h p Q.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}
        ==> cyclic_group(decomposition_group(k,l) h Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subring_generated l (ring_carrier(ring_of_integers l)) =
    ring_of_integers (l:B ring) /\
    (!f. f IN group_carrier(galois_group(k,l) (h:A->B))
         ==> IMAGE f (ring_carrier(ring_of_integers l)) SUBSET
             ring_carrier(ring_of_integers l))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `Q:B->bool`]
    DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `Q:B->bool`]
    DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[DECOMPOSITION_GROUP_RING_OF_INTEGERS];
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  ABBREV_TAC
   `kP = subring_generated (quotient_ring (ring_of_integers l) Q)
          (IMAGE (ring_coset (ring_of_integers l) Q o (h:A->B))
                 {a | a IN ring_carrier k /\
                      h a IN ring_carrier(ring_of_integers l)})` THEN
  ABBREV_TAC
   `rho = \f X. if X IN ring_carrier(quotient_ring (ring_of_integers l) Q)
                then IMAGE (f:B->B) X else X` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `decomposition_group(k,l) (h:A->B) Q isomorphic_group
    galois_group(kP,quotient_ring (ring_of_integers l) (Q:B->bool)) I`
  MP_TAC THENL
   [REWRITE_TAC[isomorphic_group] THEN
    EXISTS_TAC `rho:(B->B)->(B->bool)->(B->bool)` THEN
    REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
    ASM_REWRITE_TAC[GROUP_MONOMORPHISM; DECOMPOSITION_GROUP];
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY)] THEN
  MATCH_MP_TAC CYCLIC_GALOIS_GROUP_FINITE_FIELD THEN
  ASM_REWRITE_TAC[field_extension] THEN
  SUBGOAL_THEN `field(quotient_ring (ring_of_integers l) (Q:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "kP" THEN
  REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_MONOMORPHISM_INCLUSION] THEN
  MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_IMP_FIELD THEN
  ASM_SIMP_TAC[FINITE_SUBRING_GENERATED; INTEGRAL_DOMAIN_SUBRING_GENERATED;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

let NUMBER_FIELD_COMPLETION_CYCLIC = prove
 (`!k:A ring l:B ring h p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> cyclic_group(decomposition_group(k,l) h Q) /\
            cyclic_group
             (galois_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) Q))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC SUBGROUP_OF_CYCLIC_GROUP THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`;
                   `{f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
                         IMAGE f Q = Q}`] SUBGROUP_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[GSYM decomposition_group; DECOMPOSITION_GROUP];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `decomposition_group(k,l) (h:A->B) Q isomorphic_group
    galois_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) p),
      fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h p Q)`
  MP_TAC THENL
   [REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite S-ideles and their Tate cohomology. The components of the      *)
(* finite unit ideles outside a finite set                                   *)
(* (FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS of FLT/unit_ideles.ml) give the    *)
(* module, projection, gluing and component lemmas. The decomposition is the *)
(* Library's GROUP_MODULE_DECOMPOSITION_COINDUCED with the action IMAGE on   *)
(* the nonzero primes, whose stabilizers are the decomposition groups (ANT's *)
(* DECOMPOSITION_GROUP). The component map x |-> x_Q is an equivariant       *)
(* isomorphism onto the units V_Q of L_Q or of O_Q, D_Q acting on L_Q by d   *)
(* f, which is the transport at Q (FINITE_ADELE_GALOIS_COMPONENT); the       *)
(* module structure of Gal(L_Q/K_p) on V_Q pulls back along d                *)
(* (GROUP_MODULE_PULLBACK), and GROUP_TATE_COHOMOLOGY_ISOMORPHIC and         *)
(* GROUP_TATE_COHOMOLOGY_REINDEX transfer the Tate groups. Outside Sl the    *)
(* integral closure of section 6 identifies V_Q with the integral units, in  *)
(* Sl V_Q is L_Q^x. For the count, the product over all representatives is   *)
(* isomorphic to the product over the representatives in Sl, the other       *)
(* factors being trivial (ISOMORPHIC_PRODUCT_GROUP_SYMDIFF), and the order   *)
(* of D_(a p) is |G| / #{Q | p} (NUMBER_FIELD_DECOMPOSITION_GROUP_INDEX).    *)
(* For the norm lemma, the image of a unit of O_p is a Galois-invariant      *)
(* integral unit of L_Q, hence by                                            *)
(* GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED a norm in the Tate sense, *)
(* the product of the conjugates of a unit y of O_Q, which is the image of   *)
(* the algebra norm of y.                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_FINITE_UNIT_IDELES_OUTSIDE = prove
 (`!k l (h:A->B) Sl.
        number_field l /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl)
        ==> group_module integer_ring (galois_group(k,l) h)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l) Sl),
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       (finite_unit_ideles_outside (ring_of_integers l) Sl))
                     x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FINITE_ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_UNIT_SUBGROUP_ACTION THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`f:B->B`; `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(finite_adele_ring(ring_of_integers l),
                      finite_adele_ring(ring_of_integers l))
     (finite_adele_transport (ring_of_integers l,ring_of_integers l)
       (f:B->B))`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
    finite_unit_ideles_outside (ring_of_integers l) Sl` THEN
  REWRITE_TAC[finite_unit_ideles_outside; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  ABBREV_TAC `P = IMAGE (inverse(f:B->B)) Q` THEN
  SUBGOAL_THEN `IMAGE (f:B->B) P = Q` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `IMAGE (\x:B. x) Q` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IMAGE_ID]] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:B. (f:B->B) x = g x) ==> IMAGE f (s:B->bool) = IMAGE g s`) THEN
    ASM_SMT_TAC[PERMUTES_INVERSES; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inverse(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `inverse(f:B->B)`;
                 `Q:B->bool`] GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                  RING_IDEAL_IMP_SUBSET];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0 (l:B ring)})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(Q = {ring_0 (l:B ring)})` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `IMAGE (f:B->B) P = Q`)) THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` MP_TAC THENL
     [UNDISCH_TAC `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      MESON_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((P:B->bool) IN Sl)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((Q:B->bool) IN Sl)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `IMAGE (f:B->B) P = Q`)) THEN
    REWRITE_TAC[TAUT `(~p ==> F) <=> p`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `f:B->B`; `P:B->bool`; `Q:B->bool`]
    ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM;
                  ring_automorphism];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "img")))] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `ring_inv:
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring->
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`)) (concl th))) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`;
                 `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                 `P:B->bool`; `Q:B->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`;
                 `ring_inv (finite_adele_ring(ring_of_integers(l:B ring)))
                   (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
                 `P:B->bool`; `Q:B->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cinv") THEN DISCH_THEN(LABEL_TAC "cx") THEN
  SUBGOAL_THEN
   `ring_inv (finite_adele_ring(ring_of_integers(l:B ring)))
     (finite_adele_transport (ring_of_integers l,ring_of_integers l)
       (f:B->B) x) =
    finite_adele_transport (ring_of_integers l,ring_of_integers l) f
     (ring_inv (finite_adele_ring(ring_of_integers l))
       (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    USE_THEN "hom" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cx" SUBST1_TAC THEN USE_THEN "cinv" SUBST1_TAC THEN
  USE_THEN "img" (SUBST1_TAC o SYM) THEN
  CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

let FINITE_S_IDELES_PROJECTION = prove
 (`!(l:B ring) Sl Q.
        number_field l /\ FINITE Sl
        ==> group_homomorphism
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l) Sl),
              subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l) Sl))
             (\x. RESTRICTION
                   {P | prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l})}
                   (\P. if P = Q then x P
                        else ring_1(fraction_ring
                              (adic_completion_ring
                                (ring_of_integers l) P)))) /\
            IMAGE (\x. RESTRICTION
                         {P | prime_ideal (ring_of_integers l) P /\
                              ~(P = {ring_0 l})}
                         (\P. if P = Q then x P
                              else ring_1(fraction_ring
                                    (adic_completion_ring
                                      (ring_of_integers l) P))))
                  (finite_unit_ideles_outside (ring_of_integers l) Sl) =
            {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                 !P. prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 l}) /\ ~(P = Q)
                     ==> x P = ring_1(fraction_ring
                                (adic_completion_ring
                                  (ring_of_integers l) P))} /\
            !x. x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                (!P. prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 l}) /\ ~(P = Q)
                     ==> x P = ring_1(fraction_ring
                                (adic_completion_ring (ring_of_integers l) P)))
                ==> RESTRICTION
                     {P | prime_ideal (ring_of_integers l) P /\
                          ~(P = {ring_0 l})}
                     (\P. if P = Q then x P
                          else ring_1(fraction_ring
                                (adic_completion_ring
                                  (ring_of_integers l) P))) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `Sl:(B->bool)->bool` o
    MATCH_MP FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  SUBGOAL_THEN
   `!x. x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
        (!P. prime_ideal (ring_of_integers l) P /\
             ~(P = {ring_0 l}) /\ ~(P = Q)
             ==> x P = ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers l) P)))
        ==> RESTRICTION
             {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})}
             (\P. if P = Q then x P
                  else ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers l) P))) =
            (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool)`
  (LABEL_TAC "fix") THENL
   [X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
    STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IN] EXTENSIONAL_EQ) THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers l) P
       /\ ~(P = {ring_0 (l:B ring)})}` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Sl:(B->bool)->bool`;
                     `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
        FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS) THEN
      ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; RING_OF_INTEGERS] THEN
      SIMP_TAC[];
      X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (ASSUME
     `finite_unit_ideles_outside (ring_of_integers l) Sl subgroup_of
      unit_group(finite_adele_ring(ring_of_integers (l:B ring)))`)] THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
        DISCH_TAC THEN CONJ_TAC THENL
       [ASM SET_TAC[];
        X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
        STRIP_TAC THEN EXISTS_TAC
        `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "fix" ACCEPT_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP] THEN
    ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
      STRIP_TAC THEN REWRITE_TAC[REWRITE_RULE[IN]
        RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONJ_TAC THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      (COND_CASES_TAC THENL
        [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[];
         REWRITE_TAC[RING_UNIT_1] THEN
         W(fun (_,w) -> MP_TAC(ISPEC (rand(rator w)) RING_UNIT_1)) THEN
         REWRITE_TAC[SUBRING_GENERATED]]);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
      `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
    STRIP_TAC THEN REWRITE_TAC[FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN MATCH_MP_TAC(GSYM RING_MUL_LID) THEN
      REWRITE_TAC[RING_1]]);;

let FINITE_S_IDELES_PROJECTION_TRANSPORT = prove
 (`!k l (h:A->B) f x Q.
        number_field l /\ f IN group_carrier(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> finite_adele_transport (ring_of_integers l,ring_of_integers l) f
             (RESTRICTION
               {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})}
               (\P. if P = Q then x P
                    else ring_1(fraction_ring
                          (adic_completion_ring (ring_of_integers l) P)))) =
            RESTRICTION
             {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})}
             (\P. if P = IMAGE f Q
                  then finite_adele_transport
                        (ring_of_integers l,ring_of_integers l) f x P
                  else ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers l) P)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `ring_isomorphism(ring_of_integers l,ring_of_integers l) (f:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fwd") (LABEL_TAC "bwd")) THEN
  REWRITE_TAC[finite_adele_transport; RING_OF_INTEGERS] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `Q':B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  USE_THEN "bwd" (MP_TAC o SPEC `Q':B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `P' = {a | a IN ring_carrier(ring_of_integers l) /\ (f:B->B) a IN Q'}` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `P':B->bool = Q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Q':B->bool = IMAGE (f:B->B) Q)` (fun th ->
    REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(P':B->bool = Q)` THEN
    REWRITE_TAC[] THEN EXPAND_TAC "P'" THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `Q':B->bool = IMAGE (f:B->B) Q`)) THEN
    USE_THEN "fwd" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `f:B->B`; `P':B->bool`; `Q':B->bool`]
    ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
    o CONJUNCT1) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_1]);;

let FINITE_S_IDELES_PROJECTION_GLUE = prove
 (`!(l:B ring) Sl.
        number_field l /\ FINITE Sl
        ==> (!x y. x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                   y IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                   (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
                        ==> RESTRICTION
                             {P | prime_ideal (ring_of_integers l) P /\
                                  ~(P = {ring_0 l})}
                             (\P. if P = Q then x P
                                  else ring_1(fraction_ring
                                        (adic_completion_ring
                                          (ring_of_integers l) P))) =
                            RESTRICTION
                             {P | prime_ideal (ring_of_integers l) P /\
                                  ~(P = {ring_0 l})}
                             (\P. if P = Q then y P
                                  else ring_1(fraction_ring
                                        (adic_completion_ring
                                          (ring_of_integers l) P))))
                   ==> x = y) /\
            (!u. (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
                      ==> u Q IN
                          IMAGE (\x. RESTRICTION
                                      {P | prime_ideal (ring_of_integers l) P /\
                                           ~(P = {ring_0 l})}
                                      (\P. if P = Q then x P
                                           else ring_1(fraction_ring
                                                 (adic_completion_ring
                                                   (ring_of_integers l) P))))
                                (finite_unit_ideles_outside
                                  (ring_of_integers l) Sl))
                 ==> ?x. x IN finite_unit_ideles_outside
                               (ring_of_integers l) Sl /\
                         !Q. prime_ideal (ring_of_integers l) Q /\
                             ~(Q = {ring_0 l})
                             ==> RESTRICTION
                                  {P | prime_ideal (ring_of_integers l) P /\
                                       ~(P = {ring_0 l})}
                                  (\P. if P = Q then x P
                                       else ring_1(fraction_ring
                                             (adic_completion_ring
                                               (ring_of_integers l) P))) =
                                 u Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
      `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "eq"))) THEN
    MATCH_MP_TAC(REWRITE_RULE[IN] EXTENSIONAL_EQ) THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers l) P
       /\ ~(P = {ring_0 (l:B ring)})}` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REMOVE_THEN "eq" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC
   `u:(B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `y:(B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool`
   (LABEL_TAC "y")) THEN
  EXISTS_TAC
   `RESTRICTION
     {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 (l:B ring)})}
     (\P. (y:(B->bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool)
           P P)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    USE_THEN "y" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    USE_THEN "y" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    USE_THEN "y" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]);;

let GALOIS_GROUP_ACTION_NONZERO_PRIMES = prove
 (`!k l (h:A->B).
        number_field l
        ==> group_action (galois_group(k,l) h)
             {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
             IMAGE`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN
  EXISTS_TAC `(:B->bool)` THEN
  REWRITE_TAC[GALOIS_GROUP_ACTION; SUBSET_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`f:B->B`; `Q:B->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[]]);;

let NUMBER_FIELD_PRIMES_ORBIT_REPRESENTATIVES = prove
 (`!k l (h:A->B) a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\
                 IMAGE h p SUBSET a p)
        ==> IMAGE a {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k})} SUBSET
            {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})} /\
            !Q. Q IN {Q | prime_ideal (ring_of_integers l) Q /\
                          ~(Q = {ring_0 l})}
                ==> ?!Q0. Q0 IN IMAGE a
                                 {p | prime_ideal (ring_of_integers k) p /\
                                      ~(p = {ring_0 k})} /\
                          group_orbit (galois_group(k,l) h)
                           {Q | prime_ideal (ring_of_integers l) Q /\
                                ~(Q = {ring_0 l})}
                           IMAGE Q Q0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "a"))))) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> prime_ideal (ring_of_integers l) ((a:(A->bool)->(B->bool)) p) /\
            ~(a p = {ring_0 l}) /\
            {x | x IN ring_carrier k /\ (h:A->B) x IN a p} = p`
  (LABEL_TAC "a'") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `(a:(A->bool)->(B->bool)) p`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "a'" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `p0 = {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p0:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `p0:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "a'" (MP_TAC o SPEC `p0:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE] THEN
  EXISTS_TAC `(a:(A->bool)->(B->bool)) p0` THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `p0:A->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[group_orbit; IN_ELIM_THM] THEN
    MATCH_MP_TAC NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE THEN
    EXISTS_TAC `p0:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `Q1:B->bool` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; group_orbit] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p1:A->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `Q1 = (a:(A->bool)->(B->bool)) p1`)) THEN
  AP_TERM_TAC THEN
  USE_THEN "a'" (MP_TAC o SPEC `p1:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `f:B->B`; `Q:B->bool`]
    GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; PRIME_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

let FINITE_S_IDELES_COINDUCED = prove
 (`!k l (h:A->B) Sl a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ FINITE Sl /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\
                 IMAGE h p SUBSET a p)
        ==> ?e. group_module_homomorphism integer_ring (galois_group(k,l) h)
                 ((subgroup_generated
                    (unit_group(finite_adele_ring(ring_of_integers l)))
                    (finite_unit_ideles_outside (ring_of_integers l) Sl),
                   \n x. group_zpow
                          (subgroup_generated
                            (unit_group(finite_adele_ring(ring_of_integers l)))
                            (finite_unit_ideles_outside
                              (ring_of_integers l) Sl))
                          x n),
                  product_module
                   (IMAGE a {p | prime_ideal (ring_of_integers k) p /\
                                 ~(p = {ring_0 k})})
                   (\Q. group_coinduced (galois_group(k,l) h)
                         (group_carrier(decomposition_group(k,l) h Q))
                         (subgroup_generated
                           (unit_group(finite_adele_ring(ring_of_integers l)))
                           {x | x IN finite_unit_ideles_outside
                             (ring_of_integers l) Sl /\
                                !P. prime_ideal (ring_of_integers l) P /\
                                    ~(P = {ring_0 l}) /\ ~(P = Q)
                                    ==> x P = ring_1(fraction_ring
                                              (adic_completion_ring
                                                (ring_of_integers l) P))},
                          \n x. group_zpow
                                 (subgroup_generated
                             (unit_group(finite_adele_ring(ring_of_integers l)))
                                   {x | x IN finite_unit_ideles_outside
                                     (ring_of_integers l) Sl /\
                                        !P. prime_ideal
                                          (ring_of_integers l) P /\
                                            ~(P = {ring_0 l}) /\ ~(P = Q)
                                            ==> x P = ring_1(fraction_ring
                                                      (adic_completion_ring
                                                        (ring_of_integers l)
                                                        P))}) x n)
                         (finite_adele_transport
                           (ring_of_integers l,ring_of_integers l))))
                 (finite_adele_transport
                   (ring_of_integers l,ring_of_integers l),
                  \f z. RESTRICTION
                         (IMAGE a {p | prime_ideal (ring_of_integers k) p /\
                                       ~(p = {ring_0 k})})
                         (\Q. group_coinduced_action (galois_group(k,l) h) f
                                                     (z Q)))
                 e /\
                IMAGE e (finite_unit_ideles_outside (ring_of_integers l) Sl) =
                group_carrier(FST(product_module
                   (IMAGE a {p | prime_ideal (ring_of_integers k) p /\
                                 ~(p = {ring_0 k})})
                   (\Q. group_coinduced (galois_group(k,l) h)
                         (group_carrier(decomposition_group(k,l) h Q))
                         (subgroup_generated
                           (unit_group(finite_adele_ring(ring_of_integers l)))
                           {x | x IN finite_unit_ideles_outside
                             (ring_of_integers l) Sl /\
                                !P. prime_ideal (ring_of_integers l) P /\
                                    ~(P = {ring_0 l}) /\ ~(P = Q)
                                    ==> x P = ring_1(fraction_ring
                                              (adic_completion_ring
                                                (ring_of_integers l) P))},
                          \n x. group_zpow
                                 (subgroup_generated
                             (unit_group(finite_adele_ring(ring_of_integers l)))
                                   {x | x IN finite_unit_ideles_outside
                                     (ring_of_integers l) Sl /\
                                        !P. prime_ideal
                                          (ring_of_integers l) P /\
                                            ~(P = {ring_0 l}) /\ ~(P = Q)
                                            ==> x P = ring_1(fraction_ring
                                                      (adic_completion_ring
                                                        (ring_of_integers l)
                                                        P))}) x n)
                         (finite_adele_transport
                           (ring_of_integers l,ring_of_integers l))))) /\
                (!z z'.
                   z IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                   z' IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                   e z = e z'
                   ==> z = z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(l:B ring)`)) THEN
  ASSUME_TAC(SPEC `Sl:(B->bool)->bool` (MATCH_MP
   FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP
   (ASSUME `dedekind_domain(ring_of_integers(l:B ring))`))) THEN
  MP_TAC(GEN `Q:B->bool` (MP
   (ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `Q:B->bool`]
     FINITE_S_IDELES_PROJECTION)
   (CONJ (ASSUME `number_field(l:B ring)`)
         (ASSUME `FINITE(Sl:(B->bool)->bool)`)))) THEN
  DISCH_THEN(LABEL_TAC "proj") THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(subgroup_generated
       (unit_group(finite_adele_ring(ring_of_integers l)))
       (finite_unit_ideles_outside (ring_of_integers l) Sl),
      \n x. group_zpow (unit_group(finite_adele_ring(ring_of_integers l)))
                       x n):
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)group#
     (int->((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`;
    `finite_adele_transport (ring_of_integers l,ring_of_integers (l:B ring))`;
    `{Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 (l:B ring)})}`;
    `IMAGE:(B->B)->(B->bool)->(B->bool)`;
    `\(Q:B->bool) (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool).
        RESTRICTION
         {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 (l:B ring)})}
         (\P. if P = Q then x P
              else ring_1(fraction_ring
                    (adic_completion_ring (ring_of_integers l) P)))`;
    `IMAGE (a:(A->bool)->(B->bool))
       {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}`]
   GROUP_MODULE_DECOMPOSITION_COINDUCED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
        GROUP_MODULE_FINITE_UNIT_IDELES_OUTSIDE) THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED];
      ASM_SIMP_TAC[GALOIS_GROUP_ACTION_NONZERO_PRIMES];
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
      USE_THEN "proj" (MP_TAC o CONJUNCT1 o SPEC `Q:B->bool`) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
        MP_TAC(BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th))) THEN
      REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`f:B->B`; `Q:B->bool`;
        `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        FINITE_S_IDELES_PROJECTION_TRANSPORT) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (ASSUME
       `finite_unit_ideles_outside (ring_of_integers l) Sl subgroup_of
        unit_group(finite_adele_ring(ring_of_integers (l:B ring)))`)] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`]
        FINITE_S_IDELES_PROJECTION_GLUE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (ASSUME
       `finite_unit_ideles_outside (ring_of_integers l) Sl subgroup_of
        unit_group(finite_adele_ring(ring_of_integers (l:B ring)))`)] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`]
        FINITE_S_IDELES_PROJECTION_GLUE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `a:(A->bool)->(B->bool)`]
        NUMBER_FIELD_PRIMES_ORBIT_REPRESENTATIVES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `a:(A->bool)->(B->bool)`]
        NUMBER_FIELD_PRIMES_ORBIT_REPRESENTATIVES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  REWRITE_TAC[group_stabilizer; FST; SND; DECOMPOSITION_GROUP] THEN
  REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (ASSUME
   `finite_unit_ideles_outside (ring_of_integers l) Sl subgroup_of
    unit_group(finite_adele_ring(ring_of_integers (l:B ring)))`)] THEN
  USE_THEN "proj" (fun th ->
    REWRITE_TAC[GEN `Q:B->bool`
      (CONJUNCT1(CONJUNCT2(SPEC `Q:B->bool` th)))]) THEN
  CONV_TAC(LAND_CONV(SIMP_CONV
   [SUBGROUP_GENERATED_IDEMPOT; SUBSET_RESTRICT])) THEN
  DISCH_TAC THEN FIRST_ASSUM(EXISTS_TAC o rand o concl o CONJUNCT1) THEN
  REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);;

let FINITE_S_IDELES_LOCAL_COMPONENT = prove
 (`!(l:B ring) Sl Q.
        number_field l /\ FINITE Sl /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                 !P. prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 l}) /\ ~(P = Q)
                     ==> x P = ring_1(fraction_ring
                               (adic_completion_ring (ring_of_integers l) P))}
            subgroup_of unit_group(finite_adele_ring(ring_of_integers l)) /\
            {y | ring_unit
                  (fraction_ring(adic_completion_ring
                    (ring_of_integers l) Q)) y /\
                 (~(Q IN Sl)
                  ==> ring_unit
                       (subring_generated
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) Q))
                         (IMAGE (ring_fractionate
                                  (adic_completion_ring (ring_of_integers l) Q)
                                  {a | ring_regular
                                        (adic_completion_ring
                                          (ring_of_integers l) Q) a})
                                (ring_carrier
                                  (adic_completion_ring
                                    (ring_of_integers l) Q)))) y)}
            subgroup_of
            unit_group(fraction_ring(adic_completion_ring
              (ring_of_integers l) Q)) /\
            group_homomorphism
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = Q)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              subgroup_generated
               (unit_group(fraction_ring
                 (adic_completion_ring (ring_of_integers l) Q)))
               {y | ring_unit
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q)) y /\
                    (~(Q IN Sl)
                     ==> ring_unit
                          (subring_generated
                            (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q))
                            (IMAGE (ring_fractionate
                                     (adic_completion_ring
                                       (ring_of_integers l) Q)
                                     {a | ring_regular
                                           (adic_completion_ring
                                             (ring_of_integers l) Q) a})
                                   (ring_carrier
                                     (adic_completion_ring
                                       (ring_of_integers l) Q)))) y)})
             (\x. x Q) /\
            IMAGE (\x. x Q)
              {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                                  !P. prime_ideal (ring_of_integers l) P /\
                                      ~(P = {ring_0 l}) /\ ~(P = Q)
                                      ==> x P = ring_1(fraction_ring
                                                (adic_completion_ring
                                                  (ring_of_integers l) P))} =
            {y | ring_unit
                  (fraction_ring(adic_completion_ring
                    (ring_of_integers l) Q)) y /\
                 (~(Q IN Sl)
                  ==> ring_unit
                       (subring_generated
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) Q))
                         (IMAGE (ring_fractionate
                                  (adic_completion_ring (ring_of_integers l) Q)
                                  {a | ring_regular
                                        (adic_completion_ring
                                          (ring_of_integers l) Q) a})
                                (ring_carrier
                                  (adic_completion_ring
                                    (ring_of_integers l) Q)))) y)} /\
            (!x y. x IN {x | x IN finite_unit_ideles_outside
              (ring_of_integers l) Sl /\
                             !P. prime_ideal (ring_of_integers l) P /\
                                 ~(P = {ring_0 l}) /\ ~(P = Q)
                                 ==> x P = ring_1(fraction_ring
                                           (adic_completion_ring
                                             (ring_of_integers l) P))} /\
                   y IN {x | x IN finite_unit_ideles_outside
                     (ring_of_integers l) Sl /\
                             !P. prime_ideal (ring_of_integers l) P /\
                                 ~(P = {ring_0 l}) /\ ~(P = Q)
                                 ==> x P = ring_1(fraction_ring
                                           (adic_completion_ring
                                             (ring_of_integers l) P))} /\
                   x Q = y Q
                   ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(l:B ring)`)) THEN
  ASSUME_TAC(SPEC `Sl:(B->bool)->bool` (MATCH_MP
   FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP
   (ASSUME `dedekind_domain(ring_of_integers(l:B ring))`))) THEN
  MP_TAC(MP
   (ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `Q:B->bool`]
     FINITE_S_IDELES_PROJECTION)
   (CONJ (ASSUME `number_field(l:B ring)`)
         (ASSUME `FINITE(Sl:(B->bool)->bool)`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (LABEL_TAC "img") (LABEL_TAC "fix"))) THEN
  SUBGOAL_THEN
   `finite_unit_ideles_outside (ring_of_integers l) Sl subgroup_of
    subgroup_generated (unit_group(finite_adele_ring(ring_of_integers l)))
     (finite_unit_ideles_outside (ring_of_integers (l:B ring)) Sl)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `
     {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
          !P. prime_ideal (ring_of_integers l) P /\
              ~(P = {ring_0 l}) /\ ~(P = Q)
              ==> x P = ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers l) P))}
                          subgroup_of
                          unit_group(finite_adele_ring(ring_of_integers
                          (l:B ring)))`
  (LABEL_TAC "sub") THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN
    USE_THEN "hom" (fun th -> MP_TAC(MATCH_MP SUBGROUP_OF_HOMOMORPHIC_IMAGE
      (CONJ th (ASSUME
        `finite_unit_ideles_outside (ring_of_integers l) Sl subgroup_of
         subgroup_generated (unit_group(finite_adele_ring(ring_of_integers l)))
          (finite_unit_ideles_outside
            (ring_of_integers (l:B ring)) Sl)`)))) THEN
    SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN finite_unit_ideles_outside (ring_of_integers l) Sl
        ==> ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             ((x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q) /\
            (~(Q IN Sl)
             ==> ring_unit
                  (subring_generated
                    (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                    (IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers l) Q)
                             {a | ring_regular
                                   (adic_completion_ring (ring_of_integers l) Q)
                                   a})
                           (ring_carrier
                             (adic_completion_ring (ring_of_integers l) Q))))
                  (x Q))`
  (LABEL_TAC "xq") THENL
   [X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Sl:(B->bool)->bool`;
                   `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
                     FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS) THEN
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated
       (unit_group(finite_adele_ring(ring_of_integers l))) 
     {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
          !P. prime_ideal (ring_of_integers l) P /\
              ~(P = {ring_0 l}) /\ ~(P = Q)
              ==> x P = ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers l) P))},
      unit_group(fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
     (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x Q)`
  (LABEL_TAC "ev") THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "sub" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`
       THEN STRIP_TAC THEN
      USE_THEN "xq" (MP_TAC o
        SPEC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`)
        THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
        `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[FINITE_ADELE_RING; RING_OF_INTEGERS; RESTRICTION;
                  IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x Q) 
     {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
          !P. prime_ideal (ring_of_integers l) P /\
              ~(P = {ring_0 l}) /\ ~(P = Q)
              ==> x P = ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers l) P))} = 
     {y | ring_unit
           (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) y /\
          (~(Q IN Sl)
           ==> ring_unit
                (subring_generated
                  (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                  (IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers l) Q)
                           {a | ring_regular
                                 (adic_completion_ring
                                   (ring_of_integers l) Q) a})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers l) Q)))) y)}`
                             (LABEL_TAC "im") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`
        THEN STRIP_TAC THEN
      USE_THEN "xq" (MP_TAC o
        SPEC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`)
        THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN STRIP_TAC THEN
    EXISTS_TAC
     `RESTRICTION
       {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 (l:B ring)})}
       (\P. if P = Q then y:(num->B->bool)#(num->B->bool)->bool
            else ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers l) P)))` THEN
    MATCH_MP_TAC(TAUT `(p /\ r) /\ q ==> p /\ q /\ r`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Sl:(B->bool)->bool`;
     `RESTRICTION
       {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 (l:B ring)})}
       (\P. if P = Q then y:(num->B->bool)#(num->B->bool)->bool
            else ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers l) P)))`]
     FINITE_UNIT_IDELES_OUTSIDE_COMPONENTS) THEN
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    (COND_CASES_TAC THENL
      [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[];
       REWRITE_TAC[RING_UNIT_1] THEN
       W(fun (_,w) -> MP_TAC(ISPEC (rand(rator w)) RING_UNIT_1)) THEN
       REWRITE_TAC[SUBRING_GENERATED]]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sub" ACCEPT_TAC;
    USE_THEN "im" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `subgroup_generated
       (unit_group(finite_adele_ring(ring_of_integers (l:B ring)))) 
     {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
          !P. prime_ideal (ring_of_integers l) P /\
              ~(P = {ring_0 l}) /\ ~(P = Q)
              ==> x P = ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers l) P))}` THEN
    USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    USE_THEN "sub" (fun th -> REWRITE_TAC[th; SUBSET_REFL;
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]);
    MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sub" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    USE_THEN "im" (fun th -> REWRITE_TAC[th; SUBSET_REFL]);
    USE_THEN "im" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
      `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION
       {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 (l:B ring)})}
       (\P. if P = Q then (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P
            else ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers l) P))) =
      RESTRICTION
       {P | prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})}
       (\P. if P = Q then (y:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P
            else ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers l) P)))`
    MP_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `P:B->bool` THEN
      DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(a:(B->bool)->(num->B->bool)#(num->B->bool)->bool) = x /\ b = y
      ==> a = b ==> x = y`) THEN
    CONJ_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GROUP_MODULE_FINITE_S_IDELES_AT = prove
 (`!k l (h:A->B) Sl Q.
        number_field l /\ FINITE Sl /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl) /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> group_module integer_ring (decomposition_group(k,l) h Q)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                 !P. prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 l}) /\ ~(P = Q)
                     ==> x P = ring_1(fraction_ring
                               (adic_completion_ring (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                 !P. prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 l}) /\ ~(P = Q)
                     ==> x P = ring_1(fraction_ring
                               (adic_completion_ring
                                 (ring_of_integers l) P))}) x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FINITE_ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_MODULE_FINITE_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(SPEC `Sl:(B->bool)->bool` (MATCH_MP
   FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP
   (ASSUME `dedekind_domain(ring_of_integers(l:B ring))`))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[FST;
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  REWRITE_TAC[group_action] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(MP
   (ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `Q:B->bool`]
     FINITE_S_IDELES_PROJECTION)
   (CONJ (ASSUME `number_field(l:B ring)`)
         (ASSUME `FINITE(Sl:(B->bool)->bool)`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "fix"))) THEN
  MATCH_MP_TAC GROUP_MODULE_UNIT_SUBGROUP_ACTION THEN
  REWRITE_TAC[decomposition_group] THEN
  ASM_SIMP_TAC[GROUP_ACTION_FROM_SUBGROUP] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(subgroup_generated (galois_group(k,l) h)
                            {f | f IN group_carrier(galois_group(k,l) h) /\
                                 IMAGE f Q = Q})
        ==> (g:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
            IMAGE g Q = Q`
  (LABEL_TAC "dq") THENL
   [REWRITE_TAC[GSYM decomposition_group; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    USE_THEN "dq" (MP_TAC o SPEC `g:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(MP
     (ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `Q:B->bool`]
       FINITE_S_IDELES_LOCAL_COMPONENT)
     (CONJ (ASSUME `number_field(l:B ring)`)
       (CONJ (ASSUME `FINITE(Sl:(B->bool)->bool)`)
         (CONJ (ASSUME `prime_ideal (ring_of_integers l) (Q:B->bool)`)
               (ASSUME `~(Q:B->bool = {ring_0 l})`))))) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:B->B`;
    `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  USE_THEN "dq" (MP_TAC o SPEC `g:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
    {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                 !P. prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 l}) /\ ~(P = Q)
                     ==> x P = ring_1(fraction_ring
                               (adic_completion_ring
                                 (ring_of_integers l) P))}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_adele_transport (ring_of_integers l,ring_of_integers l) g
     (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
       finite_unit_ideles_outside (ring_of_integers l) Sl`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
  USE_THEN "fix" (MP_TAC o
    SPEC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:B->B`;
    `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
                 `Q:B->bool`] FINITE_S_IDELES_PROJECTION_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    fst(strip_comb(lhs(concl th))) =
    `finite_adele_transport:B ring#B ring->(B->B)->
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`)) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]);;

let FINITE_S_IDELES_AT_LOCAL_TATE = prove
 (`!k:A ring l:B ring h Sl p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ FINITE Sl /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> FST(group_tate_cohomology_0 (decomposition_group(k,l) h Q)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = Q)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = Q)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l)))
            isomorphic_group
            FST(group_tate_cohomology_0
             (galois_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) Q))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p Q))
             (subgroup_generated
               (unit_group(fraction_ring(adic_completion_ring
                 (ring_of_integers l) Q)))
               {y | ring_unit
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q)) y /\
                    (~(Q IN Sl)
                     ==> ring_unit
                          (subring_generated
                            (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q))
                            (IMAGE (ring_fractionate
                                     (adic_completion_ring
                                       (ring_of_integers l) Q)
                                     {a | ring_regular
                                           (adic_completion_ring
                                             (ring_of_integers l) Q) a})
                                   (ring_carrier
                                     (adic_completion_ring
                                       (ring_of_integers l) Q)))) y)},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(fraction_ring
                          (adic_completion_ring (ring_of_integers l) Q)))
                       {y | ring_unit
                             (fraction_ring(adic_completion_ring
                               (ring_of_integers l) Q)) y /\
                            (~(Q IN Sl)
                             ==> ring_unit
                                  (subring_generated
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) Q))
                                    (IMAGE (ring_fractionate
                                             (adic_completion_ring
                                               (ring_of_integers l) Q)
                                             {a | ring_regular
                                                   (adic_completion_ring
                                                     (ring_of_integers l) Q) a})
                                           (ring_carrier
                                             (adic_completion_ring
                                               (ring_of_integers
                                               l) Q)))) y)}) x n)
             (\f x. f x)) /\
            FST(group_tate_cohomology_minus1 integer_ring
             (decomposition_group(k,l) h Q)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = Q)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = Q)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l)))
            isomorphic_group
            FST(group_tate_cohomology_minus1 integer_ring
             (galois_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) Q))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p Q))
             (subgroup_generated
               (unit_group(fraction_ring(adic_completion_ring
                 (ring_of_integers l) Q)))
               {y | ring_unit
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q)) y /\
                    (~(Q IN Sl)
                     ==> ring_unit
                          (subring_generated
                            (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q))
                            (IMAGE (ring_fractionate
                                     (adic_completion_ring
                                       (ring_of_integers l) Q)
                                     {a | ring_regular
                                           (adic_completion_ring
                                             (ring_of_integers l) Q) a})
                                   (ring_carrier
                                     (adic_completion_ring
                                       (ring_of_integers l) Q)))) y)},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(fraction_ring
                          (adic_completion_ring (ring_of_integers l) Q)))
                       {y | ring_unit
                             (fraction_ring(adic_completion_ring
                               (ring_of_integers l) Q)) y /\
                            (~(Q IN Sl)
                             ==> ring_unit
                                  (subring_generated
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) Q))
                                    (IMAGE (ring_fractionate
                                             (adic_completion_ring
                                               (ring_of_integers l) Q)
                                             {a | ring_regular
                                                   (adic_completion_ring
                                                     (ring_of_integers l) Q) a})
                                           (ring_carrier
                                             (adic_completion_ring
                                               (ring_of_integers
                                               l) Q)))) y)}) x n)
             (\f x. f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(l:B ring)`)) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(MP
   (ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `Q:B->bool`]
     FINITE_S_IDELES_LOCAL_COMPONENT)
   (CONJ (ASSUME `number_field(l:B ring)`)
     (CONJ (ASSUME `FINITE(Sl:(B->bool)->bool)`)
       (CONJ (ASSUME `prime_ideal (ring_of_integers l) (Q:B->bool)`)
             (ASSUME `~(Q:B->bool = {ring_0 l})`))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xsub") (CONJUNCTS_THEN2
   (LABEL_TAC "vsub") (CONJUNCTS_THEN2 (LABEL_TAC "ev") (CONJUNCTS_THEN2
   (LABEL_TAC "evim") (LABEL_TAC "evinj"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                 `Q:B->bool`] GROUP_MODULE_FINITE_S_IDELES_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gmx") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "diso"))) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(decomposition_group(k,l) (h:A->B) Q) /\
          x IN {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = Q)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))}
          ==> (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q IN
              ring_carrier
               (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) /\
              finite_adele_transport (ring_of_integers l,ring_of_integers l)
               g x Q =
              adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) g Q Q (x Q)`
  (LABEL_TAC "eqv") THENL
   [MAP_EVERY X_GEN_TAC [`g:B->B`;
     `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      SUBGOAL_THEN `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q
        IN {y | ring_unit
                          (fraction_ring(adic_completion_ring
                            (ring_of_integers l) Q)) y /\
                         (~(Q IN Sl)
                          ==> ring_unit
                               (subring_generated
                                 (fraction_ring(adic_completion_ring
                                   (ring_of_integers l) Q))
                                 (IMAGE (ring_fractionate
                                          (adic_completion_ring
                                            (ring_of_integers l) Q)
                                          {a | ring_regular
                                                (adic_completion_ring
                                                  (ring_of_integers l) Q) a})
                                        (ring_carrier
                                          (adic_completion_ring
                                            (ring_of_integers l) Q))))
                                            y)}` MP_TAC THENL
       [USE_THEN "evim" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC
          `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        FINITE_ADELE_GALOIS_COMPONENT) THEN
      UNDISCH_TAC
       `(g:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)` THEN
      ASM_SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring
     (galois_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
       fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))
      (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers l) (h:A->B) p Q))
     (subgroup_generated
       (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
       {y | ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) y /\
            (~(Q IN Sl)
             ==> ring_unit
                  (subring_generated
                    (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                    (IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers l) Q)
                             {a | ring_regular
                                   (adic_completion_ring
                                     (ring_of_integers l) Q) a})
                           (ring_carrier
                             (adic_completion_ring
                               (ring_of_integers l) Q)))) y)},
      \n x. group_zpow
             (subgroup_generated
               (unit_group(fraction_ring
                  (adic_completion_ring (ring_of_integers l) Q)))
               {y | ring_unit
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q)) y /\
                    (~(Q IN Sl)
                     ==> ring_unit
                          (subring_generated
                            (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q))
                            (IMAGE (ring_fractionate
                                     (adic_completion_ring
                                       (ring_of_integers l) Q)
                                     {a | ring_regular
                                           (adic_completion_ring
                                             (ring_of_integers l) Q) a})
                                   (ring_carrier
                                     (adic_completion_ring (ring_of_integers l)
                                       Q)))) y)}) x n) (\f x. f x)`
  (LABEL_TAC "gmn") THENL
   [MATCH_MP_TAC GROUP_MODULE_UNIT_SUBGROUP_ACTION THEN
    REWRITE_TAC[GALOIS_GROUP_ACTION] THEN
    USE_THEN "vsub" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
      [`t:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
          bool)->bool)`; `y:(num->B->bool)#(num->B->bool)->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "diso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
      `t:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
          bool)->bool)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->B` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)) THEN
    SUBGOAL_THEN `?x. x IN
      {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                          !P. prime_ideal (ring_of_integers l) P /\
                              ~(P = {ring_0 l}) /\ ~(P = Q)
                              ==> x P = ring_1(fraction_ring
                                        (adic_completion_ring
                                          (ring_of_integers l) P))}
                                          /\ y =
                                          (x:(B->bool)->(num->B->bool)#(num->
                                              B->bool)->bool) Q`
    (X_CHOOSE_THEN `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
    THENL
     [UNDISCH_TAC `(y:(num->B->bool)#(num->B->bool)->bool) IN {y | ring_unit
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) Q)) y /\
                        (~(Q IN Sl)
                         ==> ring_unit
                              (subring_generated
                                (fraction_ring(adic_completion_ring
                                  (ring_of_integers l) Q))
                                (IMAGE (ring_fractionate
                                         (adic_completion_ring
                                           (ring_of_integers l) Q)
                                         {a | ring_regular
                                               (adic_completion_ring
                                                 (ring_of_integers l) Q) a})
                                       (ring_carrier
                                         (adic_completion_ring
                                           (ring_of_integers l) Q)))) y)}` THEN
      USE_THEN "evim" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "eqv" (MP_TAC o
      SPECL [`g:B->B`; `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
      (SUBST1_TAC o SYM)) THEN
    USE_THEN "evim" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `finite_adele_transport (ring_of_integers l,ring_of_integers l)
                 (g:B->B)
                   (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    REWRITE_TAC[] THEN
    USE_THEN "gmx" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP GROUP_MODULE_ACTION) THEN
    USE_THEN "xsub" (fun th -> REWRITE_TAC[FST;
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring (decomposition_group(k,l) (h:A->B) Q)
     (subgroup_generated
       (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
       {y | ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) y /\
            (~(Q IN Sl)
             ==> ring_unit
                  (subring_generated
                    (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                    (IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers l) Q)
                             {a | ring_regular
                                   (adic_completion_ring
                                     (ring_of_integers l) Q) a})
                           (ring_carrier
                             (adic_completion_ring
                               (ring_of_integers l) Q)))) y)},
      \n x. group_zpow
             (subgroup_generated
               (unit_group(fraction_ring
                  (adic_completion_ring (ring_of_integers l) Q)))
               {y | ring_unit
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q)) y /\
                    (~(Q IN Sl)
                     ==> ring_unit
                          (subring_generated
                            (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q))
                            (IMAGE (ring_fractionate
                                     (adic_completion_ring
                                       (ring_of_integers l) Q)
                                     {a | ring_regular
                                           (adic_completion_ring
                                             (ring_of_integers l) Q) a})
                                   (ring_carrier
                                     (adic_completion_ring (ring_of_integers l)
                                       Q)))) y)}) x n)
                                       (\f x. if x IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q))
             then adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers (l:B ring)) f Q Q x
             else x)`
  (LABEL_TAC "gmd") THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `galois_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
        fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))
       (adic_completion_field_hom
         (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`;
           `decomposition_group(k,l) (h:A->B) Q`;
      `(subgroup_generated
        (unit_group(fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) Q)))
        {y | ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) y /\
             (~(Q IN Sl)
              ==> ring_unit
                   (subring_generated
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q))
                     (IMAGE (ring_fractionate
                              (adic_completion_ring (ring_of_integers l) Q)
                              {a | ring_regular
                                    (adic_completion_ring
                                      (ring_of_integers l) Q) a})
                            (ring_carrier
                              (adic_completion_ring
                                (ring_of_integers l) Q)))) y)},
       \n x. group_zpow
              (subgroup_generated
                (unit_group(fraction_ring
                   (adic_completion_ring (ring_of_integers l) Q)))
                {y | ring_unit
                      (fraction_ring(adic_completion_ring
                        (ring_of_integers l) Q)) y /\
                     (~(Q IN Sl)
                      ==> ring_unit
                           (subring_generated
                             (fraction_ring(adic_completion_ring
                               (ring_of_integers l) Q))
                             (IMAGE (ring_fractionate
                                      (adic_completion_ring
                                        (ring_of_integers l) Q)
                                      {a | ring_regular
                                            (adic_completion_ring
                                              (ring_of_integers l) Q) a})
                                    (ring_carrier
                                      (adic_completion_ring (ring_of_integers l)
                                        Q)))) y)}) x n)`;
      `\f:((num->B->bool)#(num->B->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool).
        \x:(num->B->bool)#(num->B->bool)->bool. f x`;
      `(\f x. if x IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q))
             then adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers (l:B ring)) f Q Q x
             else x)`]
     GROUP_MODULE_PULLBACK) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "gmn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "diso" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `decomposition_group(k,l) (h:A->B) Q`; `(subgroup_generated
      (unit_group(finite_adele_ring(ring_of_integers (l:B ring))))
      {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
           !P. prime_ideal (ring_of_integers l) P /\
               ~(P = {ring_0 l}) /\ ~(P = Q)
               ==> x P = ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers l) P))},
     \n x. group_zpow
            (subgroup_generated
              (unit_group(finite_adele_ring(ring_of_integers l)))
              {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                   !P. prime_ideal (ring_of_integers l) P /\
                       ~(P = {ring_0 l}) /\ ~(P = Q)
                       ==> x P = ring_1(fraction_ring
                                 (adic_completion_ring (ring_of_integers l)
                                   P))}) x n)`; `(subgroup_generated
      (unit_group(fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) Q)))
      {y | ring_unit
            (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) y /\
           (~(Q IN Sl)
            ==> ring_unit
                 (subring_generated
                   (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                   (IMAGE (ring_fractionate
                            (adic_completion_ring (ring_of_integers l) Q)
                            {a | ring_regular
                                  (adic_completion_ring
                                    (ring_of_integers l) Q) a})
                          (ring_carrier
                            (adic_completion_ring
                              (ring_of_integers l) Q)))) y)},
     \n x. group_zpow
            (subgroup_generated
              (unit_group(fraction_ring
                 (adic_completion_ring (ring_of_integers l) Q)))
              {y | ring_unit
                    (fraction_ring(adic_completion_ring
                      (ring_of_integers l) Q)) y /\
                   (~(Q IN Sl)
                    ==> ring_unit
                         (subring_generated
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers l) Q))
                           (IMAGE (ring_fractionate
                                    (adic_completion_ring
                                      (ring_of_integers l) Q)
                                    {a | ring_regular
                                          (adic_completion_ring
                                            (ring_of_integers l) Q) a})
                                  (ring_carrier
                                    (adic_completion_ring (ring_of_integers l)
                                      Q)))) y)}) x n)`;
    `finite_adele_transport (ring_of_integers l,ring_of_integers (l:B ring))`;
    `(\f x. if x IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q))
             then adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers (l:B ring)) f Q Q x
             else x)`; `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x Q`]
   GROUP_TATE_COHOMOLOGY_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [USE_THEN "gmx" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gmd" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FST; SND] THEN
    USE_THEN "xsub" (fun th -> REWRITE_TAC[
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    USE_THEN "vsub" (fun th -> REWRITE_TAC[
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    USE_THEN "evim" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "evinj" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(k,l) (h:A->B))` THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
      REWRITE_TAC[decomposition_group;
                  GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                FST; SND] THEN
    USE_THEN "ev" (fun th -> REWRITE_TAC[th] THEN
      MP_TAC(BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th))) THEN
    USE_THEN "xsub" (fun th -> REWRITE_TAC[
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY X_GEN_TAC [`g:B->B`;
      `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN STRIP_TAC THEN
    USE_THEN "eqv" (MP_TAC o
      SPECL [`g:B->B`; `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
      fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))
     (adic_completion_field_hom
       (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`;
         `decomposition_group(k,l) (h:A->B) Q`;
    `(subgroup_generated
      (unit_group(fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) Q)))
      {y | ring_unit
            (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) y /\
           (~(Q IN Sl)
            ==> ring_unit
                 (subring_generated
                   (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                   (IMAGE (ring_fractionate
                            (adic_completion_ring (ring_of_integers l) Q)
                            {a | ring_regular
                                  (adic_completion_ring
                                    (ring_of_integers l) Q) a})
                          (ring_carrier
                            (adic_completion_ring
                              (ring_of_integers l) Q)))) y)},
     \n x. group_zpow
            (subgroup_generated
              (unit_group(fraction_ring
                 (adic_completion_ring (ring_of_integers l) Q)))
              {y | ring_unit
                    (fraction_ring(adic_completion_ring
                      (ring_of_integers l) Q)) y /\
                   (~(Q IN Sl)
                    ==> ring_unit
                         (subring_generated
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers l) Q))
                           (IMAGE (ring_fractionate
                                    (adic_completion_ring
                                      (ring_of_integers l) Q)
                                    {a | ring_regular
                                          (adic_completion_ring
                                            (ring_of_integers l) Q) a})
                                  (ring_carrier
                                    (adic_completion_ring (ring_of_integers l)
                                      Q)))) y)}) x n)`;
      `\f:((num->B->bool)#(num->B->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool).
        \x:(num->B->bool)#(num->B->bool)->bool. f x`;
      `(\f x. if x IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q))
             then adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers (l:B ring)) f Q Q x
             else x)`; `(\f x. if x IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q))
             then adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers (l:B ring)) f Q Q x
             else x)`]
   GROUP_TATE_COHOMOLOGY_REINDEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FST] THEN
    SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP] THEN
    USE_THEN "diso" (fun th ->
      REWRITE_TAC[REWRITE_RULE[GROUP_ISOMORPHISM] th]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN SIMP_TAC[]);;

let FINITE_S_IDELES_AT_UNRAMIFIED = prove
 (`!k:A ring l:B ring h Sl p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE Sl /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        ~(Q IN Sl) /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}
        ==> trivial_group(FST(group_tate_cohomology_0
             (decomposition_group(k,l) h Q)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = Q)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = Q)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport
               (ring_of_integers l,ring_of_integers l)))) /\
            trivial_group(FST(group_tate_cohomology_minus1 integer_ring
             (decomposition_group(k,l) h Q)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = Q)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = Q)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport
               (ring_of_integers l,ring_of_integers l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                 `p:A->bool`; `Q:B->bool`] FINITE_S_IDELES_AT_LOCAL_TATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o MATCH_MP
    ISOMORPHIC_GROUP_TRIVIALITY)) THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(k:A ring)`)) THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(l:B ring)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_INTEGRAL_CLOSURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `p:A->bool`] NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `s:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group] o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_IMAGE_MAXIMAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (p:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `ideal_generated (adic_completion_ring (ring_of_integers k) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) (p:A->bool))`;
    `s:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)`;
    `IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
             {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                   a})
           (ideal_generated (adic_completion_ring (ring_of_integers l) Q)
             (IMAGE (adic_completion_ring_map (ring_of_integers l) Q)
                    (Q:B->bool)))`]
   GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  SUBGOAL_THEN
   `{u | ring_unit
          (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) u /\
         u IN IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers l) Q)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers l) Q) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers l) Q)) /\
         ring_inv (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          u IN
         IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers l) Q)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) Q) a})
               (ring_carrier
                 (adic_completion_ring (ring_of_integers l) (Q:B->bool)))} =
    {y | ring_unit
          (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) Q)) y /\
         (~(Q IN Sl)
          ==> ring_unit
               (subring_generated
                 (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (IMAGE (ring_fractionate
                          (adic_completion_ring (ring_of_integers l) Q)
                          {a | ring_regular
                                (adic_completion_ring
                                  (ring_of_integers l) Q) a})
                        (ring_carrier
                          (adic_completion_ring (ring_of_integers l) Q)))) y)}`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC
    `y:(num->B->bool)#(num->B->bool)->bool` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
             {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                   a})
           (ring_carrier(adic_completion_ring (ring_of_integers l)
                          (Q:B->bool)))`;
    `y:(num->B->bool)#(num->B->bool)->bool`] RING_UNIT_SUBRING_GENERATED) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers l) (Q:B->bool)`;
      `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
      `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
        {a | ring_regular (adic_completion_ring (ring_of_integers l)
                            (Q:B->bool)) a}`]
     SUBRING_RING_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ring_image];
    DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT]);;

let FINITE_S_IDELES_AT_HILBERT90 = prove
 (`!k:A ring l:B ring h Sl p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE Sl /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\ Q IN Sl
        ==> trivial_group(FST(group_tate_cohomology_minus1 integer_ring
             (decomposition_group(k,l) h Q)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = Q)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = Q)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport
               (ring_of_integers l,ring_of_integers l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                 `p:A->bool`; `Q:B->bool`] FINITE_S_IDELES_AT_LOCAL_TATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY o CONJUNCT2) THEN
  REWRITE_TAC[GSYM(CONJUNCT1 UNIT_GROUP); SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `s:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group] o CONJUNCT2) THEN
  MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_MINUS1_GALOIS_UNIT_GROUP THEN
  EXISTS_TAC
    `s:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_SIMP_TAC[]);;

let FINITE_S_IDELES_AT_LOCAL_COUNT = prove
 (`!k:A ring l:B ring h Sl p Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE Sl /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\ Q IN Sl
        ==> group_carrier(FST(group_tate_cohomology_0
             (decomposition_group(k,l) h Q)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = Q)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = Q)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport
               (ring_of_integers l,ring_of_integers l))))
            HAS_SIZE CARD(group_carrier(decomposition_group(k,l) h Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                 `p:A->bool`; `Q:B->bool`] FINITE_S_IDELES_AT_LOCAL_TATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER
    (CONJUNCT1 th)]) THEN
  REWRITE_TAC[GSYM(CONJUNCT1 UNIT_GROUP); SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(group_carrier(decomposition_group(k,l) (h:A->B) Q)) =
    CARD(group_carrier(galois_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
       fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))
      (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_GALOIS_GROUP];
      MATCH_MP_TAC CARD_EQ_GROUP_ISOMORPHIC_IMAGE THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `s:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group] o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `p:A->bool`] NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP THEN
  MAP_EVERY EXISTS_TAC
   [`ideal_generated (adic_completion_ring (ring_of_integers k) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) (p:A->bool))`;
    `s:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)`] THEN
  ASM_REWRITE_TAC[]);;

let FINITE_S_IDELES_TATE_PRODUCT = prove
 (`!k:A ring l:B ring h Sl a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE Sl /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\
                 IMAGE h p SUBSET a p)
        ==> group_module integer_ring (galois_group(k,l) h)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l) Sl),
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       (finite_unit_ideles_outside (ring_of_integers l) Sl))
                     x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l)) /\
            FST(group_tate_cohomology_0 (galois_group(k,l) h)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l) Sl),
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       (finite_unit_ideles_outside (ring_of_integers l) Sl))
                     x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l)))
            isomorphic_group
            product_group
             (IMAGE a {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})})
             (\Q. FST(group_tate_cohomology_0 (decomposition_group(k,l) h Q)
                   (subgroup_generated
                     (unit_group(finite_adele_ring(ring_of_integers l)))
                     {x | x IN finite_unit_ideles_outside
                       (ring_of_integers l) Sl /\
                          !P. prime_ideal (ring_of_integers l) P /\
                              ~(P = {ring_0 l}) /\ ~(P = Q)
                              ==> x P = ring_1(fraction_ring
                                        (adic_completion_ring
                                          (ring_of_integers l) P))},
                    \n x. group_zpow
                           (subgroup_generated
                             (unit_group(finite_adele_ring(ring_of_integers l)))
                             {x | x IN finite_unit_ideles_outside
                               (ring_of_integers l) Sl /\
                                  !P. prime_ideal (ring_of_integers l) P /\
                                      ~(P = {ring_0 l}) /\ ~(P = Q)
                                      ==> x P = ring_1(fraction_ring
                                                (adic_completion_ring
                                                  (ring_of_integers l) P))}) x
                                                  n)
                   (finite_adele_transport
                     (ring_of_integers l,ring_of_integers l)))) /\
            FST(group_tate_cohomology_minus1 integer_ring (galois_group(k,l) h)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l) Sl),
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       (finite_unit_ideles_outside (ring_of_integers l) Sl))
                     x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l)))
            isomorphic_group
            product_group
             (IMAGE a {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})})
             (\Q. FST(group_tate_cohomology_minus1 integer_ring
                   (decomposition_group(k,l) h Q)
                   (subgroup_generated
                     (unit_group(finite_adele_ring(ring_of_integers l)))
                     {x | x IN finite_unit_ideles_outside
                       (ring_of_integers l) Sl /\
                          !P. prime_ideal (ring_of_integers l) P /\
                              ~(P = {ring_0 l}) /\ ~(P = Q)
                              ==> x P = ring_1(fraction_ring
                                        (adic_completion_ring
                                          (ring_of_integers l) P))},
                    \n x. group_zpow
                           (subgroup_generated
                             (unit_group(finite_adele_ring(ring_of_integers l)))
                             {x | x IN finite_unit_ideles_outside
                               (ring_of_integers l) Sl /\
                                  !P. prime_ideal (ring_of_integers l) P /\
                                      ~(P = {ring_0 l}) /\ ~(P = Q)
                                      ==> x P = ring_1(fraction_ring
                                                (adic_completion_ring
                                                  (ring_of_integers l) P))}) x
                                                  n)
                   (finite_adele_transport
                     (ring_of_integers l,ring_of_integers l))))`,
  let cm = `\Q:B->bool.
     group_coinduced (galois_group(k:A ring,l:B ring) (h:A->B))
      (group_carrier(decomposition_group(k,l) h Q))
      (subgroup_generated
        (unit_group(finite_adele_ring(ring_of_integers (l:B ring))))
        {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
             !P. prime_ideal (ring_of_integers l) P /\
                 ~(P = {ring_0 l}) /\ ~(P = Q)
                 ==> x P = ring_1(fraction_ring
                           (adic_completion_ring (ring_of_integers l) P))},
       \n x. group_zpow
              (subgroup_generated
                (unit_group(finite_adele_ring(ring_of_integers l)))
                {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                     !P. prime_ideal (ring_of_integers l) P /\
                         ~(P = {ring_0 l}) /\ ~(P = Q)
                         ==> x P = ring_1(fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers l) P))}) x n)
      (finite_adele_transport (ring_of_integers l,ring_of_integers l))`
  and ca = `\Q:B->bool.
     (group_coinduced_action (galois_group(k:A ring,l:B ring) (h:A->B)):
      (B->B)->((B->B)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))->(B->
          B)->((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
  and rr = `IMAGE (a:(A->bool)->(B->bool))
             {p | prime_ideal (ring_of_integers k) p /\
                  ~(p = {ring_0 (k:A ring)})}` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(l:B ring)`)) THEN
  ASSUME_TAC(SPEC `Sl:(B->bool)->bool` (MATCH_MP
   FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP
   (ASSUME `dedekind_domain(ring_of_integers(l:B ring))`))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_MODULE_FINITE_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gm") THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->bool)->(B->bool)`]
    NUMBER_FIELD_PRIMES_ORBIT_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!Q. Q IN IMAGE (a:(A->bool)->(B->bool))
               {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
        ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
            group_carrier(decomposition_group(k,l) (h:A->B) Q) subgroup_of
            galois_group(k,l) h /\
            subgroup_generated (galois_group(k,l) h)
             (group_carrier(decomposition_group(k,l) h Q)) =
            decomposition_group(k,l) h Q`
  (LABEL_TAC "dq") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM SET_TAC[];
      REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      REWRITE_TAC[DECOMPOSITION_GROUP; GSYM decomposition_group]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                 `a:(A->bool)->(B->bool)`] FINITE_S_IDELES_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->(B->bool)->(B->B)->
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    (LABEL_TAC "e")) THEN
  SUBGOAL_THEN
   `!Q. Q IN IMAGE (a:(A->bool)->(B->bool))
               {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
        ==> group_module integer_ring (galois_group(k,l) (h:A->B))
             (group_coinduced (galois_group(k,l) h)
               (group_carrier(decomposition_group(k,l) h Q))
               (subgroup_generated
                 (unit_group(finite_adele_ring(ring_of_integers l)))
                 {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                      !P. prime_ideal (ring_of_integers l) P /\
                          ~(P = {ring_0 l}) /\ ~(P = Q)
                          ==> x P = ring_1(fraction_ring
                                    (adic_completion_ring
                                      (ring_of_integers l) P))},
                \n x. group_zpow
                       (subgroup_generated
                         (unit_group(finite_adele_ring(ring_of_integers l)))
                         {x | x IN finite_unit_ideles_outside
                           (ring_of_integers l) Sl /\
                              !P. prime_ideal (ring_of_integers l) P /\
                                  ~(P = {ring_0 l}) /\ ~(P = Q)
                                  ==> x P = ring_1(fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers l) P))}) x n)
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l)))
             (group_coinduced_action (galois_group(k,l) h))`
  (LABEL_TAC "cm") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
    USE_THEN "dq" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MODULE_FINITE_S_IDELES_AT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                           rr; cm; ca] GROUP_MODULE_PRODUCT_MODULE)) THEN
  USE_THEN "cm" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "pm") THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
    `(subgroup_generated
       (unit_group(finite_adele_ring(ring_of_integers l)))
       (finite_unit_ideles_outside (ring_of_integers (l:B ring)) Sl),
      \n x. group_zpow
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l) Sl)) x n)`;
    list_mk_icomb "product_module" [rr; cm];
    `finite_adele_transport (ring_of_integers l,ring_of_integers (l:B ring))`;
    `\(f:B->B)
      (z:(B->bool)->(B->B)->((B->bool)->(num->B->bool)#(num->B->bool)->bool)).
        RESTRICTION (IMAGE (a:(A->bool)->(B->bool))
           {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})})
         (\Q. group_coinduced_action
               (galois_group(k:A ring,l:B ring) (h:A->B)) f (z Q))`;
    `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->(B->bool)->(B->B)->
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   GROUP_TATE_COHOMOLOGY_ISOMORPHIC) THEN
  REWRITE_TAC[FST] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  USE_THEN "e" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "gm" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pm" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i0") (LABEL_TAC "i1")) THEN
  SUBGOAL_THEN
   `!Q. Q IN IMAGE (a:(A->bool)->(B->bool))
               {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
        ==> FST(group_tate_cohomology_0 (galois_group(k,l) (h:A->B))
             (group_coinduced (galois_group(k,l) h)
               (group_carrier(decomposition_group(k,l) h Q))
               (subgroup_generated
                 (unit_group(finite_adele_ring(ring_of_integers l)))
                 {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                      !P. prime_ideal (ring_of_integers l) P /\
                          ~(P = {ring_0 l}) /\ ~(P = Q)
                          ==> x P = ring_1(fraction_ring
                                    (adic_completion_ring
                                      (ring_of_integers l) P))},
                \n x. group_zpow
                       (subgroup_generated
                         (unit_group(finite_adele_ring(ring_of_integers l)))
                         {x | x IN finite_unit_ideles_outside
                           (ring_of_integers l) Sl /\
                              !P. prime_ideal (ring_of_integers l) P /\
                                  ~(P = {ring_0 l}) /\ ~(P = Q)
                                  ==> x P = ring_1(fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers l) P))}) x n)
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l)))
             (group_coinduced_action (galois_group(k,l) h)))
            isomorphic_group
            FST(group_tate_cohomology_0 (decomposition_group(k,l) h Q)
               (subgroup_generated
                 (unit_group(finite_adele_ring(ring_of_integers l)))
                 {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                      !P. prime_ideal (ring_of_integers l) P /\
                          ~(P = {ring_0 l}) /\ ~(P = Q)
                          ==> x P = ring_1(fraction_ring
                                    (adic_completion_ring
                                      (ring_of_integers l) P))},
                \n x. group_zpow
                       (subgroup_generated
                         (unit_group(finite_adele_ring(ring_of_integers l)))
                         {x | x IN finite_unit_ideles_outside
                           (ring_of_integers l) Sl /\
                              !P. prime_ideal (ring_of_integers l) P /\
                                  ~(P = {ring_0 l}) /\ ~(P = Q)
                                  ==> x P = ring_1(fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers l) P))}) x n)
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l))) /\
            FST(group_tate_cohomology_minus1 integer_ring
             (galois_group(k,l) h)
             (group_coinduced (galois_group(k,l) h)
               (group_carrier(decomposition_group(k,l) h Q))
               (subgroup_generated
                 (unit_group(finite_adele_ring(ring_of_integers l)))
                 {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                      !P. prime_ideal (ring_of_integers l) P /\
                          ~(P = {ring_0 l}) /\ ~(P = Q)
                          ==> x P = ring_1(fraction_ring
                                    (adic_completion_ring
                                      (ring_of_integers l) P))},
                \n x. group_zpow
                       (subgroup_generated
                         (unit_group(finite_adele_ring(ring_of_integers l)))
                         {x | x IN finite_unit_ideles_outside
                           (ring_of_integers l) Sl /\
                              !P. prime_ideal (ring_of_integers l) P /\
                                  ~(P = {ring_0 l}) /\ ~(P = Q)
                                  ==> x P = ring_1(fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers l) P))}) x n)
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l)))
             (group_coinduced_action (galois_group(k,l) h)))
            isomorphic_group
            FST(group_tate_cohomology_minus1 integer_ring
               (decomposition_group(k,l) h Q)
               (subgroup_generated
                 (unit_group(finite_adele_ring(ring_of_integers l)))
                 {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                      !P. prime_ideal (ring_of_integers l) P /\
                          ~(P = {ring_0 l}) /\ ~(P = Q)
                          ==> x P = ring_1(fraction_ring
                                    (adic_completion_ring
                                      (ring_of_integers l) P))},
                \n x. group_zpow
                       (subgroup_generated
                         (unit_group(finite_adele_ring(ring_of_integers l)))
                         {x | x IN finite_unit_ideles_outside
                           (ring_of_integers l) Sl /\
                              !P. prime_ideal (ring_of_integers l) P /\
                                  ~(P = {ring_0 l}) /\ ~(P = Q)
                                  ==> x P = ring_1(fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers l) P))}) x n)
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l)))`
  (LABEL_TAC "sh") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "dq" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                   `Q:B->bool`] GROUP_MODULE_FINITE_S_IDELES_AT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`integer_ring`; `galois_group(k:A ring,l:B ring) h`; `(subgroup_generated
        (unit_group(finite_adele_ring(ring_of_integers (l:B ring))))
        {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
             !P. prime_ideal (ring_of_integers l) P /\
                 ~(P = {ring_0 l}) /\ ~(P = Q)
                 ==> x P = ring_1(fraction_ring
                           (adic_completion_ring (ring_of_integers l) P))},
       \n x. group_zpow
              (subgroup_generated
                (unit_group(finite_adele_ring(ring_of_integers l)))
                {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                     !P. prime_ideal (ring_of_integers l) P /\
                         ~(P = {ring_0 l}) /\ ~(P = Q)
                         ==> x P = ring_1(fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers l) P))}) x n)`;
      `finite_adele_transport (ring_of_integers l,ring_of_integers (l:B ring))`;
      `group_carrier(decomposition_group(k,l) (h:A->B) Q)`]
     GROUP_TATE_COHOMOLOGY_0_SHAPIRO) THEN
    MP_TAC(ISPECL
     [`integer_ring`; `galois_group(k:A ring,l:B ring) h`; `(subgroup_generated
        (unit_group(finite_adele_ring(ring_of_integers (l:B ring))))
        {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
             !P. prime_ideal (ring_of_integers l) P /\
                 ~(P = {ring_0 l}) /\ ~(P = Q)
                 ==> x P = ring_1(fraction_ring
                           (adic_completion_ring (ring_of_integers l) P))},
       \n x. group_zpow
              (subgroup_generated
                (unit_group(finite_adele_ring(ring_of_integers l)))
                {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                     !P. prime_ideal (ring_of_integers l) P /\
                         ~(P = {ring_0 l}) /\ ~(P = Q)
                         ==> x P = ring_1(fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers l) P))}) x n)`;
      `finite_adele_transport (ring_of_integers l,ring_of_integers (l:B ring))`;
      `group_carrier(decomposition_group(k,l) (h:A->B) Q)`]
     GROUP_TATE_COHOMOLOGY_MINUS1_SHAPIRO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`integer_ring`;
      `galois_group(k:A ring,l:B ring) h`; rr; cm; ca]
      GROUP_TATE_COHOMOLOGY_0_PRODUCT)) THEN
    USE_THEN "cm" (fun th -> ASM_REWRITE_TAC[th]) THEN DISCH_TAC THEN
    USE_THEN "i0" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_TRANS)) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_TRANS)) THEN
    MATCH_MP_TAC ISOMORPHIC_GROUP_PRODUCT_GROUP THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "sh" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group]) THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                           rr; cm; ca; `s:B->B`]
    GROUP_TATE_COHOMOLOGY_MINUS1_PRODUCT)) THEN
  USE_THEN "cm" (fun th -> ASM_REWRITE_TAC[th]) THEN DISCH_TAC THEN
  USE_THEN "i1" (MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_TRANS)) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_TRANS)) THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_PRODUCT_GROUP THEN
  X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "sh" (MP_TAC o SPEC `Q:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

let NUMBER_FIELD_PRIMES_ABOVE_SET = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        FINITE S /\
        (!p. p IN S ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
        ==> FINITE {Q | prime_ideal (ring_of_integers l) Q /\
                        ?p. p IN S /\ IMAGE h p SUBSET Q} /\
            (!f Q. f IN group_carrier(galois_group(k,l) h) /\
                   Q IN {Q | prime_ideal (ring_of_integers l) Q /\
                             ?p. p IN S /\ IMAGE h p SUBSET Q} /\
                   prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
                   ==> IMAGE f Q IN
                       {Q | prime_ideal (ring_of_integers l) Q /\
                            ?p. p IN S /\ IMAGE h p SUBSET Q})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{Q | prime_ideal (ring_of_integers l) Q /\
           ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q} =
      UNIONS (IMAGE (\p. {Q | prime_ideal (ring_of_integers l) Q /\
                              IMAGE h p SUBSET Q}) S)`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_IMAGE] THEN SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_UNIONS] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:B->B`; `Q:B->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `f:B->B`; `Q:B->bool`]
    GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS; PRIME_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `l:B ring`; `x:A`]
    GALOIS_GROUP_FIXES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  UNDISCH_TAC `IMAGE (h:A->B) p SUBSET Q` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;

let FINITE_S_IDELES_TATE_COHOMOLOGY = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!p. p IN S ==> prime_ideal (ring_of_integers k) p
          /\ ~(p = {ring_0 k})) /\
        (!p Q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
               ~(p IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I})
        ==> group_module integer_ring (galois_group(k,l) h)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l)
                 {Q | prime_ideal (ring_of_integers l) Q /\
                      ?p. p IN S /\ IMAGE h p SUBSET Q}),
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       (finite_unit_ideles_outside (ring_of_integers l)
                         {Q | prime_ideal (ring_of_integers l) Q /\
                               ?p. p IN S /\ IMAGE h p SUBSET Q}))
                     x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l)) /\
            group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) h)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l)
                 {Q | prime_ideal (ring_of_integers l) Q /\
                      ?p. p IN S /\ IMAGE h p SUBSET Q}),
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       (finite_unit_ideles_outside (ring_of_integers l)
                         {Q | prime_ideal (ring_of_integers l) Q /\
                               ?p. p IN S /\ IMAGE h p SUBSET Q}))
                     x n)
             (finite_adele_transport (ring_of_integers l,ring_of_integers l))))
            HAS_SIZE
            nproduct S
             (\p. CARD(group_carrier(galois_group(k,l) h)) DIV
                  CARD {Q | prime_ideal (ring_of_integers l) Q /\
                            IMAGE h p SUBSET Q}) /\
            trivial_group(FST(group_tate_cohomology_minus1 integer_ring
             (galois_group(k,l) h)
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l)
                 {Q | prime_ideal (ring_of_integers l) Q /\
                      ?p. p IN S /\ IMAGE h p SUBSET Q}),
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       (finite_unit_ideles_outside (ring_of_integers l)
                         {Q | prime_ideal (ring_of_integers l) Q /\
                               ?p. p IN S /\ IMAGE h p SUBSET Q}))
                     x n)
             (finite_adele_transport
               (ring_of_integers l,ring_of_integers l))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Sl = {Q | prime_ideal (ring_of_integers l) Q /\
              ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "S") (LABEL_TAC "unr")))))))) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
    NUMBER_FIELD_PRIMES_ABOVE_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p Q. p IN S /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
               ==> group_carrier(FST(group_tate_cohomology_0
                    (decomposition_group(k:A ring,l:B ring) (h:A->B) Q)
                    (subgroup_generated
                      (unit_group(finite_adele_ring(ring_of_integers l)))
                      {x | x IN finite_unit_ideles_outside
                        (ring_of_integers l) Sl /\
                           !P. prime_ideal (ring_of_integers l) P /\
                               ~(P = {ring_0 l}) /\ ~(P = Q)
                               ==> x P = ring_1(fraction_ring
                                         (adic_completion_ring
                                           (ring_of_integers l) P))},
                     \n x. group_zpow
                            (subgroup_generated
                              (unit_group(finite_adele_ring(ring_of_integers
                                l)))
                              {x | x IN finite_unit_ideles_outside
                                (ring_of_integers l) Sl /\
                                   !P. prime_ideal (ring_of_integers l) P /\
                                       ~(P = {ring_0 l}) /\ ~(P = Q)
                                       ==> x P = ring_1(fraction_ring
                                                 (adic_completion_ring
                                                   (ring_of_integers l) P))}) x
                                                   n)
                    (finite_adele_transport
                      (ring_of_integers l,ring_of_integers l))))
                   HAS_SIZE CARD(group_carrier(decomposition_group(k,l) h Q))`
  (LABEL_TAC "loc") THENL
   [MAP_EVERY X_GEN_TAC [`p:A->bool`; `Q:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC FINITE_S_IDELES_AT_LOCAL_COUNT THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Sl" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p Q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) p SUBSET Q
          ==> (Q IN Sl <=> p IN S)`
  (LABEL_TAC "insl") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Sl" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `p':A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "S" (MP_TAC o SPEC `p':A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p':A->bool`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
            ==> prime_ideal (ring_of_integers l)
                 ((a:(A->bool)->(B->bool)) p) /\
                IMAGE (h:A->B) p SUBSET a p`
  (X_CHOOSE_THEN `a:(A->bool)->(B->bool)` (LABEL_TAC "a")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                 `a:(A->bool)->(B->bool)`] FINITE_S_IDELES_TATE_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
   (CONJUNCTS_THEN2 (LABEL_TAC "i0") (LABEL_TAC "i1"))) THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN S)
        ==> trivial_group(FST(group_tate_cohomology_0
             (decomposition_group(k,l) (h:A->B)
               ((a:(A->bool)->(B->bool)) p))
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = a p)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = a p)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport
               (ring_of_integers l,ring_of_integers l)))) /\
            trivial_group(FST(group_tate_cohomology_minus1 integer_ring
             (decomposition_group(k,l) h (a p))
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = a p)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = a p)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport
               (ring_of_integers l,ring_of_integers l))))`
  (LABEL_TAC "out") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC FINITE_S_IDELES_AT_UNRAMIFIED THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "insl" (MP_TAC o SPECL [`p:A->bool`;
                                         `(a:(A->bool)->(B->bool)) p`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "unr" MATCH_MP_TAC THEN EXISTS_TAC `p:A->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "i1" (fun th ->
      REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY th]) THEN
    REWRITE_TAC[TRIVIAL_PRODUCT_GROUP; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:A->bool) IN S` THENL
     [ALL_TAC; USE_THEN "out" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_SIMP_TAC[]] THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC FINITE_S_IDELES_AT_HILBERT90 THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "insl" (MP_TAC o SPECL [`p:A->bool`;
                                       `(a:(A->bool)->(B->bool)) p`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]] THEN
  USE_THEN "i0" (fun th ->
    REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th]) THEN
  MP_TAC(ISPECL
   [`IMAGE (a:(A->bool)->(B->bool))
      {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}`;
    `IMAGE (a:(A->bool)->(B->bool)) S`;
    `\Q. FST(group_tate_cohomology_0 (decomposition_group(k,l) (h:A->B) Q)
          (subgroup_generated
            (unit_group(finite_adele_ring(ring_of_integers (l:B ring))))
            {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                 !P. prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 l}) /\ ~(P = Q)
                     ==> x P = ring_1(fraction_ring
                               (adic_completion_ring (ring_of_integers l) P))},
           \n x. group_zpow
                  (subgroup_generated
                    (unit_group(finite_adele_ring(ring_of_integers l)))
                    {x | x IN finite_unit_ideles_outside
                      (ring_of_integers l) Sl /\
                         !P. prime_ideal (ring_of_integers l) P /\
                             ~(P = {ring_0 l}) /\ ~(P = Q)
                             ==> x P = ring_1(fraction_ring
                                       (adic_completion_ring
                                         (ring_of_integers l) P))}) x n)
          (finite_adele_transport (ring_of_integers l,ring_of_integers l)))`]
   ISOMORPHIC_PRODUCT_GROUP_SYMDIFF) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_DIFF; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `p:A->bool`
        STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "out" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th]) THEN
  SUBGOAL_THEN
   `!p. p IN S
        ==> group_carrier(FST(group_tate_cohomology_0
             (decomposition_group(k,l) (h:A->B)
               ((a:(A->bool)->(B->bool)) p))
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                    !P. prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l}) /\ ~(P = a p)
                        ==> x P = ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers l) P))},
              \n x. group_zpow
                     (subgroup_generated
                       (unit_group(finite_adele_ring(ring_of_integers l)))
                       {x | x IN finite_unit_ideles_outside
                         (ring_of_integers l) Sl /\
                            !P. prime_ideal (ring_of_integers l) P /\
                                ~(P = {ring_0 l}) /\ ~(P = a p)
                                ==> x P = ring_1(fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers l) P))}) x n)
             (finite_adele_transport
               (ring_of_integers l,ring_of_integers l))))
            HAS_SIZE
            CARD(group_carrier(galois_group(k,l) h)) DIV
            CARD {Q | prime_ideal (ring_of_integers l) Q /\
                      IMAGE h p SUBSET Q}`
  (LABEL_TAC "c0") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "loc" (MP_TAC o
      SPECL [`p:A->bool`; `(a:(A->bool)->(B->bool)) p`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `n = m ==> ((s:Z->bool) HAS_SIZE n ==> s HAS_SIZE m)`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(a:(A->bool)->(B->bool)) p`]
      NUMBER_FIELD_DECOMPOSITION_GROUP_INDEX) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`IMAGE (a:(A->bool)->(B->bool)) S`;
    `\Q. FST(group_tate_cohomology_0 (decomposition_group(k,l) (h:A->B) Q)
          (subgroup_generated
            (unit_group(finite_adele_ring(ring_of_integers (l:B ring))))
            {x | x IN finite_unit_ideles_outside (ring_of_integers l) Sl /\
                 !P. prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0 l}) /\ ~(P = Q)
                     ==> x P = ring_1(fraction_ring
                               (adic_completion_ring (ring_of_integers l) P))},
           \n x. group_zpow
                  (subgroup_generated
                    (unit_group(finite_adele_ring(ring_of_integers l)))
                    {x | x IN finite_unit_ideles_outside
                      (ring_of_integers l) Sl /\
                         !P. prime_ideal (ring_of_integers l) P /\
                             ~(P = {ring_0 l}) /\ ~(P = Q)
                             ==> x P = ring_1(fraction_ring
                                       (adic_completion_ring
                                         (ring_of_integers l) P))}) x n)
          (finite_adele_transport (ring_of_integers l,ring_of_integers l)))`]
   CARD_PRODUCT_GROUP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[HAS_SIZE];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[HAS_SIZE; th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NPRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:A->bool`; `p':A->bool`] THEN STRIP_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC `p:A->bool`) THEN
    USE_THEN "S" (MP_TAC o SPEC `p':A->bool`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    USE_THEN "a" (MP_TAC o SPEC `p':A->bool`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `(a:(A->bool)->(B->bool)) p`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p':A->bool`;
                   `(a:(A->bool)->(B->bool)) p'`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "c0" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[HAS_SIZE]]);;

let NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM = prove
 (`!k:A ring l:B ring h p Q u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I} /\
        ring_unit
         (subring_generated
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           (IMAGE (ring_fractionate
             (adic_completion_ring (ring_of_integers k) p)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) p) a})
                  (ring_carrier(adic_completion_ring (ring_of_integers k) p))))
         u
        ==> ?y. ring_unit
                 (subring_generated
                   (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                   (IMAGE (ring_fractionate
                            (adic_completion_ring (ring_of_integers l) Q)
                            {a | ring_regular
                                  (adic_completion_ring (ring_of_integers l) Q)
                                  a})
                          (ring_carrier
                            (adic_completion_ring (ring_of_integers l) Q))))
                 y /\
                algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p Q) y = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(k:A ring)`)) THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(l:B ring)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`; `p:A->bool`;
                 `fraction_ring(adic_completion_ring (ring_of_integers k) p):
                  ((num->A->bool)#(num->A->bool)->bool)ring`;
                 `fraction_ring(adic_completion_ring (ring_of_integers l) Q):
                  ((num->B->bool)#(num->B->bool)->bool)ring`;
                 `adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p Q`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[adic_completion_field_hom; RING_OF_INTEGERS];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [field_of_fractions])
   (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [field_of_fractions])
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm")))) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_INTEGRAL_CLOSURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
    DISCH_THEN(LABEL_TAC "icl")] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `p:A->bool`] NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cyclic_group(galois_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
       fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))
      (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers l) (h:A->B) p Q))`
  MP_TAC THENL
   [SUBGOAL_THEN
     `decomposition_group(k,l) (h:A->B) Q isomorphic_group galois_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) p),
       fraction_ring(adic_completion_ring (ring_of_integers l) Q))
      (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers l) h p Q)`
    (SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THENL
     [REWRITE_TAC[isomorphic_group] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NUMBER_FIELD_UNRAMIFIED_DECOMPOSITION_CYCLIC THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cyclic_group] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `s:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_COMPLETION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_IMAGE_MAXIMAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (p:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `ideal_generated (adic_completion_ring (ring_of_integers k) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) (p:A->bool))`;
    `s:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)`;
    `IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
             {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                   a})
           (ideal_generated (adic_completion_ring (ring_of_integers l) Q)
             (IMAGE (adic_completion_ring_map (ring_of_integers l) Q)
                    (Q:B->bool)))`]
   GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED) THEN
  USE_THEN "icl" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (p:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`] GROUP_SUBMODULE_INTEGRAL_UNITS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
       fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))
      (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`;
    `(unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
                                (Q:B->bool))),
      \n x. group_zpow (unit_group(fraction_ring
             (adic_completion_ring (ring_of_integers l) Q))) x n)`;
          `\f:((num->B->bool)#(num->B->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool).
        \x:(num->B->bool)#(num->B->bool)->bool. f x`;
    `{x | ring_unit
           (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
             (Q:B->bool))) x /\
          integral_element
           (adic_completion_ring (ring_of_integers (k:A ring)) (p:A->bool),
            fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) (h:A->B) p Q o
            ring_fractionate (adic_completion_ring (ring_of_integers k) p)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
           x /\
          integral_element
           (adic_completion_ring (ring_of_integers k) p,
            fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h p Q o
            ring_fractionate (adic_completion_ring (ring_of_integers k) p)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
           (ring_inv
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) x)}`]
               GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
       fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))
      (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`;
    `(subgroup_generated
       (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
                                  (Q:B->bool))))
       {x | ring_unit
           (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
             (Q:B->bool))) x /\
          integral_element
           (adic_completion_ring (ring_of_integers (k:A ring)) (p:A->bool),
            fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) (h:A->B) p Q o
            ring_fractionate (adic_completion_ring (ring_of_integers k) p)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
           x /\
          integral_element
           (adic_completion_ring (ring_of_integers k) p,
            fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h p Q o
            ring_fractionate (adic_completion_ring (ring_of_integers k) p)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
           (ring_inv
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) x)},
      \n x. group_zpow (unit_group(fraction_ring
             (adic_completion_ring (ring_of_integers l) Q))) x n)`;
          `\f:((num->B->bool)#(num->B->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool).
        \x:(num->B->bool)#(num->B->bool)->bool. f x`]
          TRIVIAL_GROUP_TATE_COHOMOLOGY_0) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
  REWRITE_TAC[SUBSET; group_invariants; group_image; IN_ELIM_THM; IN_IMAGE;
              FST] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) p)) u /\
    ?a b. a IN ring_carrier(adic_completion_ring (ring_of_integers k) p) /\
          b IN ring_carrier(adic_completion_ring (ring_of_integers k) p) /\
          u = ring_fractionate (adic_completion_ring (ring_of_integers k) p)
               {a | ring_regular (adic_completion_ring (ring_of_integers k) p)
                     a} a /\
          ring_inv (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           u =
          ring_fractionate (adic_completion_ring (ring_of_integers k) p)
           {a | ring_regular (adic_completion_ring (ring_of_integers k)
                               (p:A->bool)) a} b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
      `IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
               {a | ring_regular (adic_completion_ring (ring_of_integers k) p)
                     a})
             (ring_carrier(adic_completion_ring (ring_of_integers k)
                            (p:A->bool)))`;
      `u:(num->A->bool)#(num->A->bool)->bool`] RING_UNIT_SUBRING_GENERATED) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`adic_completion_ring (ring_of_integers k) (p:A->bool)`;
        `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
        `ring_fractionate (adic_completion_ring (ring_of_integers k) p)
          {a | ring_regular (adic_completion_ring (ring_of_integers k)
                              (p:A->bool)) a}`]
       SUBRING_RING_IMAGE) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ring_image];
      DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o EQ_MP th))] THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (adic_completion_ring (ring_of_integers k) (p:A->bool),
      fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool)))
     (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) p Q o
      ring_fractionate (adic_completion_ring (ring_of_integers k) p)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers k)
                               (p:A->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
     (h:A->B) p Q u`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers k)
                                 (p:A->bool))` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`adic_completion_ring (ring_of_integers k) (p:A->bool)`;
        `fraction_ring(adic_completion_ring (ring_of_integers l)
                        (Q:B->bool))`;
        `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) p Q o
         ring_fractionate (adic_completion_ring (ring_of_integers k) p)
          {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}`;
        `a:num->A->bool`] INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_REWRITE_TAC[o_THM];
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_INV (MATCH_MP
        RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
       `ring_monomorphism
         (fraction_ring(adic_completion_ring (ring_of_integers k) p),
          fraction_ring(adic_completion_ring (ring_of_integers l) Q))
         (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           (h:A->B) p Q)`))) THEN
      DISCH_THEN(MP_TAC o SPEC `u:(num->A->bool)#(num->A->bool)->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`adic_completion_ring (ring_of_integers k) (p:A->bool)`;
        `fraction_ring(adic_completion_ring (ring_of_integers l)
                        (Q:B->bool))`;
        `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) p Q o
         ring_fractionate (adic_completion_ring (ring_of_integers k) p)
          {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}`;
        `b:num->A->bool`] INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_REWRITE_TAC[o_THM];
      X_GEN_TAC
        `t:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
            bool)->bool)` THEN DISCH_TAC THEN
      MATCH_MP_TAC GALOIS_GROUP_FIXES THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(num->B->bool)#(num->B->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
      `IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
               {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                     a})
             (ring_carrier(adic_completion_ring (ring_of_integers l)
                            (Q:B->bool)))`;
      `y:(num->B->bool)#(num->B->bool)->bool`] RING_UNIT_SUBRING_GENERATED) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`adic_completion_ring (ring_of_integers l) (Q:B->bool)`;
        `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
        `ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
          {a | ring_regular (adic_completion_ring (ring_of_integers l)
                              (Q:B->bool)) a}`]
       SUBRING_RING_IMAGE) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ring_image];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "icl" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE
      [REWRITE_RULE[EXTENSION; IN_ELIM_THM] th])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_monomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers k) p),
      fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) p Q)` THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`;
    `y:(num->B->bool)#(num->B->bool)->bool`] ALGEBRA_TRACE_NORM_GALOIS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
     DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(rand(concl th))))) =
         "group_module_norm" with Failure _ -> false))) THEN
  REWRITE_TAC[group_module_norm; FST] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p),
           fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) (h:A->B) p Q))
        ==> (g:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
            bool)->bool)) y IN {x | ring_unit
           (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
             (Q:B->bool))) x /\
          integral_element
           (adic_completion_ring (ring_of_integers (k:A ring)) (p:A->bool),
            fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) (h:A->B) p Q o
            ring_fractionate (adic_completion_ring (ring_of_integers k) p)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
           x /\
          integral_element
           (adic_completion_ring (ring_of_integers k) p,
            fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h p Q o
            ring_fractionate (adic_completion_ring (ring_of_integers k) p)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
           (ring_inv
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) x)}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_submodule] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_submodule" with Failure _ -> false)) THEN
    DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN
      MP_TAC(BETA_RULE(SPECL
        [`g:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
            bool)->bool)`; `y:(num->B->bool)#(num->B->bool)->bool`] th))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_SUBGROUP_GENERATED o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; FINITE_GALOIS_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC UNIT_GROUP_SUM THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
  X_GEN_TAC
    `g:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `g:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->bool)->
        bool)`) THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The idele class group and its Herbrand quotient. Units stable under ring  *)
(* automorphisms form a submodule; the Herbrand quotient of the third term   *)
(* of a short exact sequence; the ideles, the principal ideles and the       *)
(* S-ideles as G-modules, a Galois-equivariant group homomorphism from the   *)
(* S-ideles to the ideles being a module homomorphism                        *)
(* (SIDELE_EQUIVARIANT_GROUP_MODULE_HOMOMORPHISM); the two short exact       *)
(* sequences 0 -> J_inf -> I_S -> S0 -> 0 and 0 -> O_S^x -> I_S -> C_L -> 0; *)
(* a finite set S of primes containing the ramified ones, with the primes    *)
(* above it generating the class group; and h(C_L) = [L:K] for a cyclic      *)
(* extension (IDELE_CLASS_GROUP_TATE_COHOMOLOGY), so that H^0_T(G, C_L) and  *)
(* H^2(G, C_L) have [L:K] elements when H^1(G, C_L) is trivial               *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE).                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUBMODULE_UNIT_SUBGROUP_ACTION = prove
 (`!G (R:B ring) (act:K->B->B) s.
        group_action G (ring_carrier R) act /\
        (!g. g IN group_carrier G ==> ring_homomorphism(R,R) (act g)) /\
        s subgroup_of unit_group R /\
        (!g x. g IN group_carrier G /\ x IN s ==> act g x IN s)
        ==> group_submodule integer_ring G
             (unit_group R,\n x. group_zpow (unit_group R) x n) act s`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_submodule; SUBMODULE_GEN; FST; SND; IN_SUBGROUP_ZPOW]);;

let GROUP_HERBRAND_QUOTIENT_QUOTIENT = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v s.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        FINITE(group_carrier G) /\
        s IN group_carrier G /\ subgroup_generated G {s} = G /\
        FINITE(group_carrier(FST(group_tate_cohomology_0 G M1 act1))) /\
        FINITE(group_carrier(FST(group_tate_cohomology_minus1 r G M1 act1))) /\
        FINITE(group_carrier(FST(group_tate_cohomology_0 G M2 act2))) /\
        FINITE(group_carrier(FST(group_tate_cohomology_minus1 r G M2 act2)))
        ==> FINITE(group_carrier(FST(group_tate_cohomology_0 G M3 act3))) /\
            FINITE(group_carrier
             (FST(group_tate_cohomology_minus1 r G M3 act3))) /\
            CARD(group_carrier(FST(group_tate_cohomology_0 G M2 act2))) *
            CARD(group_carrier
             (FST(group_tate_cohomology_minus1 r G M1 act1))) *
            CARD(group_carrier
             (FST(group_tate_cohomology_minus1 r G M3 act3))) =
            CARD(group_carrier
             (FST(group_tate_cohomology_minus1 r G M2 act2))) *
            CARD(group_carrier(FST(group_tate_cohomology_0 G M1 act1))) *
            CARD(group_carrier(FST(group_tate_cohomology_0 G M3 act3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                   `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                   `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`;
                   `v:C->D`; `s:K`] GROUP_HERBRAND_QUOTIENT_MULTIPLICATIVE) THEN
    ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`;
                 `v:C->D`; `s:K`] GROUP_MODULE_PERIODIC_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                 `act3:K->D->D`; `s:K`] GROUP_TATE_COHOMOLOGY_PERIODIC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `s:K`] GROUP_TATE_COHOMOLOGY_PERIODIC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `s:K`] GROUP_TATE_COHOMOLOGY_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])))) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_GROUP_EXACTNESS) o MATCH_MP GROUP_PERIODIC_HOMOLOGY_EXACT_2) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_GROUP_EXACTNESS) o MATCH_MP GROUP_PERIODIC_HOMOLOGY_EXACT_2 o
      GEN_REWRITE_RULE I [GROUP_PERIODIC_SHORT_EXACT_SYM]) THEN
    ASM_REWRITE_TAC[]]);;

let GROUP_MODULE_IDELES = prove
 (`!k l (h:A->B).
        number_field l
        ==> group_module integer_ring (galois_group(k,l) h)
             (unit_group(adele_ring l),
              \n x. group_zpow (unit_group(adele_ring l)) x n)
             (adele_transport (l,l)) /\
            group_submodule integer_ring (galois_group(k,l) h)
             (unit_group(adele_ring l),
              \n x. group_zpow (unit_group(adele_ring l)) x n)
             (adele_transport (l,l)) (principal_ideles l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "aut")) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_homomorphism(adele_ring l,adele_ring l)
             (adele_transport (l,l) f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_UNIT_GROUP_ACTION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_SUBMODULE_UNIT_SUBGROUP_ACTION THEN
    ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP]] THEN
  MAP_EVERY X_GEN_TAC
   [`f:B->B`;
    `x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool)`]
  THEN
  REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `(f:B->B) y` THEN
  USE_THEN "aut" (MP_TAC o C MATCH_MP (ASSUME
   `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
  DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `l:B ring` THEN ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]);;

let GROUP_SUBMODULE_UNIT_IDELES_OUTSIDE = prove
 (`!k l (h:A->B) Sl.
        number_field l /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl)
        ==> group_submodule integer_ring (galois_group(k,l) h)
             (unit_group(adele_ring l),
              \n x. group_zpow (unit_group(adele_ring l)) x n)
             (adele_transport (l,l)) (unit_ideles_outside l Sl)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "aut")) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_homomorphism(adele_ring l,adele_ring l)
             (adele_transport (l,l) f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUBMODULE_UNIT_SUBGROUP_ACTION THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_MODULE_FINITE_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  ASSUME_TAC(SPEC `Sl:(B->bool)->bool` (MATCH_MP
   FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP
   (MATCH_MP DEDEKIND_RING_OF_INTEGERS (ASSUME `number_field(l:B ring)`)))) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[FST;
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  REWRITE_TAC[group_action] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY X_GEN_TAC
   [`f:B->B`;
    `x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool)`]
  THEN
  REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(l:B ring)` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[adele_transport] THEN ASM_SIMP_TAC[]]);;

let UNIT_IDELES_OUTSIDE_SHORT_EXACT = prove
 (`!k l (h:A->B) Sl.
        number_field l /\ FINITE Sl /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl)
        ==> group_module integer_ring (galois_group(k,l) h)
             (subgroup_generated (unit_group(adele_ring l))
                                 (unit_ideles_outside l Sl),
              \n x. group_zpow (subgroup_generated (unit_group(adele_ring l))
                                 (unit_ideles_outside l Sl)) x n)
             (adele_transport (l,l)) /\
            group_module_homomorphism integer_ring (galois_group(k,l) h)
             ((unit_group(infinite_adele_ring l),
               \n x. group_zpow (unit_group(infinite_adele_ring l)) x n),
              (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl),
               \n x. group_zpow (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl)) x n))
             (infinite_adele_transport (l,l),adele_transport (l,l))
             (\z. z,ring_1(finite_adele_ring(ring_of_integers l))) /\
            group_module_homomorphism integer_ring (galois_group(k,l) h)
             ((subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl),
               \n x. group_zpow (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl)) x n),
              (subgroup_generated
                (unit_group(finite_adele_ring(ring_of_integers l)))
                (finite_unit_ideles_outside (ring_of_integers l) Sl),
               \n x. group_zpow
                      (subgroup_generated
                        (unit_group(finite_adele_ring(ring_of_integers l)))
                        (finite_unit_ideles_outside (ring_of_integers l) Sl))
                      x n))
             (adele_transport (l,l),
              finite_adele_transport (ring_of_integers l,ring_of_integers l))
             SND /\
            short_exact_module_sequence integer_ring
             ((unit_group(infinite_adele_ring l),
               \n x. group_zpow (unit_group(infinite_adele_ring l)) x n),
              (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl),
               \n x. group_zpow (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl)) x n),
              (subgroup_generated
                (unit_group(finite_adele_ring(ring_of_integers l)))
                (finite_unit_ideles_outside (ring_of_integers l) Sl),
               \n x. group_zpow
                      (subgroup_generated
                        (unit_group(finite_adele_ring(ring_of_integers l)))
                        (finite_unit_ideles_outside (ring_of_integers l) Sl))
                      x n))
             ((\z. z,ring_1(finite_adele_ring(ring_of_integers l))),SND)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS
   (ASSUME `number_field(l:B ring)`)) THEN
  ASSUME_TAC(SPEC `Sl:(B->bool)->bool` (MATCH_MP
   FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP
   (ASSUME `dedekind_domain(ring_of_integers(l:B ring))`))) THEN
  ASSUME_TAC(SPEC `Sl:(B->bool)->bool` (MATCH_MP UNIT_IDELES_OUTSIDE_SUBGROUP
   (ASSUME `number_field(l:B ring)`))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_SUBMODULE_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FINITE_ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fa" o CONJUNCT2) THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `galois_group(k,l) (h:A->B)`;
      `(unit_group(adele_ring l),
        \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
      `adele_transport (l:B ring,l)`; `unit_ideles_outside (l:B ring) Sl`]
     GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. ring_unit (infinite_adele_ring l) z
         ==> (z,ring_1(finite_adele_ring(ring_of_integers l))) IN
             unit_ideles_outside (l:B ring) Sl) /\
    (!x. x IN unit_ideles_outside l Sl
         ==> SND x IN finite_unit_ideles_outside (ring_of_integers l) Sl) /\
    (!x. x IN finite_unit_ideles_outside (ring_of_integers l) Sl
         ==> (ring_1(infinite_adele_ring l),x) IN unit_ideles_outside l Sl) /\
    (!x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool). x IN unit_ideles_outside l Sl
         ==> ring_unit (infinite_adele_ring l) (FST x) /\
             ring_unit (finite_adele_ring(ring_of_integers l)) (SND x))`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fs")))) THENL
   [REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM; adele_ring;
                FORALL_PAIR_THM; RING_UNIT_PROD_RING] THEN
    SIMP_TAC[RING_UNIT_1] THEN
    MP_TAC(GEN_REWRITE_RULE I [subgroup_of] (ASSUME
     `finite_unit_ideles_outside (ring_of_integers (l:B ring)) Sl subgroup_of
      unit_group(finite_adele_ring(ring_of_integers l))`)) THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group(infinite_adele_ring l),
      subgroup_generated (unit_group(adele_ring l))
       (unit_ideles_outside (l:B ring) Sl))
     (\z. z,ring_1(finite_adele_ring(ring_of_integers l))) /\
    group_homomorphism
     (subgroup_generated (unit_group(adele_ring l))
       (unit_ideles_outside l Sl),
      subgroup_generated (unit_group(finite_adele_ring(ring_of_integers l)))
       (finite_unit_ideles_outside (ring_of_integers l) Sl))
     (SND:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
         bool)->(B->bool)->(num->B->bool)#(num->B->bool)->bool)`
  (CONJUNCTS_THEN (fun th -> ASSUME_TAC th THEN
     ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th))) THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBSET; FORALL_IN_IMAGE; CONJUNCT2 SUBGROUP_GENERATED;
                 UNIT_GROUP; IN_ELIM_THM] THEN
    REWRITE_TAC[adele_ring; FORALL_PAIR_THM; PROD_RING] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GROUP_ZPOW_SUBGROUP_GENERATED]) THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN; FST; SND;
              SHORT_EXACT_MODULE_SEQUENCE; SHORT_EXACT_SEQUENCE] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_transport; FST; SND] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:B->B`; `z:(B->complex)->complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    USE_THEN "fa" (MP_TAC o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o
      MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism] o CONJUNCT1) THEN
    SIMP_TAC[];
    REWRITE_TAC[group_monomorphism; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[group_epimorphism] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
    DISCH_TAC THEN
    EXISTS_TAC `ring_1(infinite_adele_ring l):(B->complex)->complex,
                (y:(B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[group_image; group_kernel] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`z:(B->complex)->complex`;
      `y:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `w:(B->complex)->complex` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN EXISTS_TAC `z:(B->complex)->complex` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "fs" (MP_TAC o SPEC
       `(z:(B->complex)->complex,
         y:(B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
      REWRITE_TAC[FST] THEN ASM_SIMP_TAC[]]]);;

let UNIT_IDELES_OUTSIDE_CLASS_SHORT_EXACT = prove
 (`!k l (h:A->B) Sl.
        number_field l /\
        (!f Q. f IN group_carrier(galois_group(k,l) h) /\ Q IN Sl /\
               prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
               ==> IMAGE f Q IN Sl) /\
        (!c. c IN group_carrier(class_group(ring_of_integers l))
             ==> ?j. ring_ideal (ring_of_integers l) j /\ ~(j = {ring_0 l}) /\
                     ideal_class (ring_of_integers l) j = c /\
                     !v. prime_ideal (ring_of_integers l) v /\
                         ~(v = {ring_0 l}) /\ j SUBSET v
                         ==> v IN Sl)
        ==> group_module integer_ring (galois_group(k,l) h)
             (quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (group_quotient_module_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l))) /\
            group_module_homomorphism integer_ring (galois_group(k,l) h)
             ((s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n),
              (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl),
               \n x. group_zpow (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl)) x n))
             ((\f x. f x),adele_transport (l,l)) (adele_map l) /\
            group_module_homomorphism integer_ring (galois_group(k,l) h)
             ((subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl),
               \n x. group_zpow (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl)) x n),
              quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (adele_transport (l,l),
              group_quotient_module_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l)))
             (right_coset (unit_group(adele_ring l)) (principal_ideles l)) /\
            short_exact_module_sequence integer_ring
             ((s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n),
              (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl),
               \n x. group_zpow (subgroup_generated (unit_group(adele_ring l))
                                  (unit_ideles_outside l Sl)) x n),
              quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (adele_map l,
              right_coset (unit_group(adele_ring l)) (principal_ideles l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(SPEC `Sl:(B->bool)->bool` (MATCH_MP UNIT_IDELES_OUTSIDE_SUBGROUP
   (ASSUME `number_field(l:B ring)`))) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(l:B ring)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_SUBMODULE_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "aut" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(adele_ring l),
      \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
    `adele_transport (l:B ring,l)`; `principal_ideles (l:B ring)`]
   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "rc") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(adele_ring l),
      \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
    `adele_transport (l:B ring,l)`; `unit_ideles_outside (l:B ring) Sl`]
   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "inc") (K ALL_TAC)))))) THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (galois_group(k,l) (h:A->B))
     ((subgroup_generated (unit_group(adele_ring l))
                          (unit_ideles_outside l Sl),
       \n x. group_zpow (unit_group(adele_ring l)) x n),
      quotient_module
       (unit_group(adele_ring l),
        \n x. group_zpow (unit_group(adele_ring l)) x n)
       (principal_ideles l))
     (adele_transport (l,l),
      group_quotient_module_action
       (unit_group(adele_ring l),
        \n x. group_zpow (unit_group(adele_ring l)) x n)
       (principal_ideles l) (adele_transport (l,l)))
     (right_coset (unit_group(adele_ring l)) (principal_ideles l))`
  (LABEL_TAC "vm") THENL
   [REMOVE_THEN "inc" (fun th1 -> REMOVE_THEN "rc" (fun th2 ->
      MP_TAC(MATCH_MP GROUP_MODULE_HOMOMORPHISM_COMPOSE (CONJ th1 th2)))) THEN
    REWRITE_TAC[o_DEF; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(s_unit_group l Sl)
        ==> x IN ring_carrier l /\ ring_unit l (x:B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (adele_map l) (group_carrier(s_unit_group l Sl)) SUBSET
    unit_ideles_outside (l:B ring) Sl`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM PRINCIPAL_IDELES_INTER_UNIT_IDELES_OUTSIDE] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (s_unit_group l Sl,
      subgroup_generated (unit_group(adele_ring l))
                         (unit_ideles_outside l Sl))
     (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ] THEN
    REWRITE_TAC[s_unit_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (galois_group(k,l) (h:A->B))
     ((s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n),
      (subgroup_generated (unit_group(adele_ring l))
                          (unit_ideles_outside l Sl),
       \n x. group_zpow (unit_group(adele_ring l)) x n))
     ((\f x. f x),adele_transport (l,l)) (adele_map l)`
  (LABEL_TAC "um") THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                FST; SND] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
      SIMP_TAC[GROUP_ZPOW_SUBGROUP_GENERATED];
      MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN STRIP_TAC THEN
      USE_THEN "aut" (MP_TAC o SPEC `f:B->B`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
              MODULE_EPIMORPHISM_GEN; MODULE_EXACTNESS_GEN] THEN
  USE_THEN "um" (fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
    [group_module_homomorphism] th)]) THEN
  USE_THEN "vm" (fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
    [group_module_homomorphism] th)]) THEN
  REWRITE_TAC[FST] THEN
  SUBGOAL_THEN `abelian_group(unit_group(adele_ring(l:B ring)))`
  ASSUME_TAC THENL [REWRITE_TAC[ABELIAN_UNIT_GROUP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(MATCH_MP RING_MONOMORPHISM_ADELE_MAP
     (ASSUME `number_field(l:B ring)`)) THEN
    REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[];
    REWRITE_TAC[group_image; group_kernel; QUOTIENT_MODULE_ALT; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; QUOTIENT_GROUP;
                 ABELIAN_GROUP_NORMAL_SUBGROUP;
                 GSYM PRINCIPAL_IDELES_INTER_UNIT_IDELES_OUTSIDE] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
        bool)->bool)` THEN
    ASM_CASES_TAC `(x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
        B->bool)->bool)) IN unit_ideles_outside l Sl` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
        B->bool)->bool)) IN group_carrier(unit_group(adele_ring l))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
      X_GEN_TAC `x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
          bool)->bool)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`]
        IDELES_PRINCIPAL_UNIT_IDELES_OUTSIDE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `x:((B->complex)->complex)#((B->bool)->(num->B->
          bool)#(num->B->bool)->bool)` o MATCH_MP (SET_RULE
       `s = t ==> !x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
           B->bool)->bool). x IN t ==> x IN s`)) THEN
      ASM_REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:((B->complex)->complex)#((B->bool)->(num->B->
          bool)#(num->B->bool)->bool)`
       (X_CHOOSE_THEN `y:((B->complex)->complex)#((B->bool)->(num->B->
           bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
          B->bool)->bool)` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(p:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
           bool)) IN group_carrier(unit_group(adele_ring l)) /\
        (y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
            bool)) IN group_carrier(unit_group(adele_ring l))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]]]);;

let NUMBER_FIELD_TATE_PRIMES_EXIST = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ?S. FINITE S /\
                (!p. p IN S
                     ==> prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k})) /\
                (!p. prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\ ~(p IN S)
                     ==> weakly_unramified
                          (ring_of_integers k,ring_of_integers l)
                          h p) /\
                (!c. c IN group_carrier(class_group(ring_of_integers l))
                     ==> ?j. ring_ideal (ring_of_integers l) j /\
                             ~(j = {ring_0 l}) /\
                             ideal_class (ring_of_integers l) j = c /\
                             !v. prime_ideal (ring_of_integers l) v /\
                                 ~(v = {ring_0 l}) /\ j SUBSET v
                                 ==> v IN
                                     {Q | prime_ideal (ring_of_integers l) Q /\
                                          ?p. p IN S /\ IMAGE h p SUBSET Q})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(l:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] (prove
     (`!k:A ring l:B ring h.
         field k /\ number_field l /\ ring_homomorphism(k,l) h
         ==> FINITE
              {p | prime_ideal (ring_of_integers k) p /\
                   ~(p = {ring_0 k}) /\
                   ~weakly_unramified
                     (ring_of_integers k,ring_of_integers l) h p}`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{p | prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0 k}) /\
             ~unramified (ring_of_integers k,ring_of_integers l)
                         (h:A->B) p}` THEN
      ASM_SIMP_TAC[FINITE_RAMIFIED] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED]))) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?J. !c. c IN group_carrier(class_group(ring_of_integers l))
            ==> ring_ideal (ring_of_integers l) (J c) /\
                ~(J c = {ring_0(l:B ring)}) /\
                ideal_class (ring_of_integers l) (J c) = c`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SIMP_TAC[CLASS_GROUP; ideal_classes; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `V = UNIONS (IMAGE (\c. {v | prime_ideal (ring_of_integers l) v /\
                                ~(v = {ring_0 l}) /\
                                (J:((B->bool)->bool)->B->bool) c SUBSET v})
                      (group_carrier(class_group(ring_of_integers
                                                  (l:B ring)))))` THEN
  SUBGOAL_THEN `FINITE(V:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; CLASS_GROUP;
      NUMBER_FIELD_CLASS_GROUP_FINITE] THEN
    X_GEN_TAC `c:(B->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`;
                   `(J:((B->bool)->bool)->B->bool) c`]
      DEDEKIND_IDEAL_FACTORIZATION) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:(B->bool)->bool`) THEN
    ASM_SIMP_TAC[CLASS_GROUP; RING_OF_INTEGERS];
    ALL_TAC] THEN
  EXISTS_TAC
   `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
         ~weakly_unramified (ring_of_integers k,ring_of_integers l) h p} UNION
    IMAGE (\v. {x | x IN ring_carrier(ring_of_integers k) /\
                    (h:A->B) x IN v}) V` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  SUBGOAL_THEN
   `!v. v IN V
        ==> prime_ideal (ring_of_integers l) v /\ ~(v = {ring_0 l}) /\
            prime_ideal (ring_of_integers k)
             {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN v} /\
            ~({x | x IN ring_carrier(ring_of_integers k) /\ h x IN v} =
              {ring_0 k}) /\
            IMAGE h {x | x IN ring_carrier(ring_of_integers k) /\ h x IN v}
            SUBSET v`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers l) v /\
                  ~(v = {ring_0(l:B ring)})` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(v:B->bool) IN V` THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[];
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN SMT_TAC[];
    X_GEN_TAC `c:(B->bool)->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `(J:((B->bool)->bool)->B->bool) c` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:B->bool) IN V` ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN v}` THEN
    ASM_SIMP_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]]);;

let IDELE_CLASS_GROUP_TATE_COHOMOLOGY = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> group_module integer_ring (galois_group(k,l) h)
             (quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (group_quotient_module_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l))) /\
            FINITE(group_carrier(FST(group_tate_cohomology_0
             (galois_group(k,l) h)
             (quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (group_quotient_module_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l)))))) /\
            FINITE(group_carrier(FST(group_tate_cohomology_minus1 integer_ring
             (galois_group(k,l) h)
             (quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (group_quotient_module_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l)))))) /\
            CARD(group_carrier(FST(group_tate_cohomology_0
             (galois_group(k,l) h)
             (quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (group_quotient_module_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l)))))) =
            extension_degree(k,l) h *
            CARD(group_carrier(FST(group_tate_cohomology_minus1 integer_ring
             (galois_group(k,l) h)
             (quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (group_quotient_module_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree(k,l) (h:A->B) = CARD(group_carrier(galois_group(k,l) h))`
  SUBST1_TAC THENL [ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    NUMBER_FIELD_TATE_PRIMES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
    NUMBER_FIELD_PRIMES_ABOVE_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p Q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN S) /\
          prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) p SUBSET Q
          ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
              {I}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[weakly_unramified]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    INFINITE_IDELES_TATE_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
    FINITE_S_IDELES_TATE_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`;
                 `s:B->B`] NUMBER_FIELD_S_UNIT_TATE_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->
      B`; `{Q | prime_ideal (ring_of_integers (l:B ring)) Q /\
                           ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}`]
    GROUP_MODULE_S_UNIT_GROUP_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->
      B`; `{Q | prime_ideal (ring_of_integers (l:B ring)) Q /\
                           ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}`]
    UNIT_IDELES_OUTSIDE_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->
      B`; `{Q | prime_ideal (ring_of_integers (l:B ring)) Q /\
                           ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}`]
    UNIT_IDELES_OUTSIDE_CLASS_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(infinite_adele_ring (l:B ring)),
      \n x. group_zpow (unit_group(infinite_adele_ring l)) x n)`;
    `infinite_adele_transport (l:B ring,l)`;
    `(subgroup_generated (unit_group(adele_ring (l:B ring)))
       (unit_ideles_outside l
         {Q | prime_ideal (ring_of_integers (l:B ring)) Q /\
              ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}),
      \n x. group_zpow
             (subgroup_generated (unit_group(adele_ring l))
               (unit_ideles_outside l
                 {Q | prime_ideal (ring_of_integers l) Q /\
                      ?p. p IN S /\ IMAGE h p SUBSET Q})) x n)`;
    `adele_transport (l:B ring,l)`;
    `(subgroup_generated
       (unit_group(finite_adele_ring(ring_of_integers (l:B ring))))
       (finite_unit_ideles_outside (ring_of_integers l)
         {Q | prime_ideal (ring_of_integers l) Q /\
              ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}),
      \n x. group_zpow
             (subgroup_generated
               (unit_group(finite_adele_ring(ring_of_integers l)))
               (finite_unit_ideles_outside (ring_of_integers l)
                 {Q | prime_ideal (ring_of_integers l) Q /\
                      ?p. p IN S /\ IMAGE h p SUBSET Q})) x n)`;
    `finite_adele_transport (ring_of_integers l,ring_of_integers (l:B ring))`;
    `\z:(B->complex)->complex.
       z,ring_1(finite_adele_ring(ring_of_integers (l:B ring)))`;
    `SND:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool)
         ->(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
    `s:B->B`] GROUP_HERBRAND_QUOTIENT_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(s_unit_group l
       {Q | prime_ideal (ring_of_integers (l:B ring)) Q /\
            ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q},
      \n x. group_zpow
             (s_unit_group l
               {Q | prime_ideal (ring_of_integers l) Q /\
                    ?p. p IN S /\ IMAGE h p SUBSET Q}) x n)`;
    `\f:B->B x:B. f x`;
    `(subgroup_generated (unit_group(adele_ring (l:B ring)))
       (unit_ideles_outside l
         {Q | prime_ideal (ring_of_integers (l:B ring)) Q /\
              ?p. p IN S /\ IMAGE (h:A->B) p SUBSET Q}),
      \n x. group_zpow
             (subgroup_generated (unit_group(adele_ring l))
               (unit_ideles_outside l
                 {Q | prime_ideal (ring_of_integers l) Q /\
                      ?p. p IN S /\ IMAGE h p SUBSET Q})) x n)`;
    `adele_transport (l:B ring,l)`;
    `(quotient_module
       (unit_group(adele_ring (l:B ring)),
        \n x. group_zpow (unit_group(adele_ring l)) x n)
       (principal_ideles l))`;
    `(group_quotient_module_action
       (unit_group(adele_ring (l:B ring)),
        \n x. group_zpow (unit_group(adele_ring l)) x n)
       (principal_ideles l) (adele_transport (l,l)))`;
    `adele_map (l:B ring)`;
    `right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)`;
    `s:B->B`] GROUP_HERBRAND_QUOTIENT_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(CARD(group_carrier(FST(group_tate_cohomology_minus1 integer_ring
       (galois_group(k,l) (h:A->B))
       (subgroup_generated (unit_group(adele_ring l))
         (unit_ideles_outside l
           {Q | prime_ideal (ring_of_integers l) Q /\
                ?p. p IN S /\ IMAGE h p SUBSET Q}),
        \n x. group_zpow
               (subgroup_generated (unit_group(adele_ring l))
                 (unit_ideles_outside l
                   {Q | prime_ideal (ring_of_integers l) Q /\
                        ?p. p IN S /\ IMAGE h p SUBSET Q})) x n)
       (adele_transport (l,l))))) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]; ALL_TAC] THEN
  MATCH_MP_TAC(NUM_RING
   `!i0 i1 u0 u1 x0 x1 a b g:num.
        ~(i1 = 0) /\ ~(u0 = 0) /\ i0 * 1 * 1 = i1 * a * b /\
        i0 * u1 * x1 = i1 * u0 * x0 /\ u0 * g = (b * a) * u1
        ==> x0 = g * x1`) THEN
  ASM_SMT_TAC[]);;

let IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        trivial_group(FST(group_cohomology (galois_group(k,l) h)
                           (quotient_module
                             (unit_group(adele_ring l),\n x. group_zpow
                             (unit_group(adele_ring l)) x n)
                             (principal_ideles l))
                             (group_quotient_module_action
                             (unit_group(adele_ring l),\n x. group_zpow
                             (unit_group(adele_ring l)) x n)
                             (principal_ideles l) (adele_transport (l,l))) 1))
        ==> group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))))) HAS_SIZE
            extension_degree(k,l) h /\
            group_carrier(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 2)) HAS_SIZE
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_GROUP_TATE_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group]) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->
        B`] NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->
      B)`; `quotient_module
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))`;
                 `group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport ((l:B ring),(l:B ring)))`;
                   `s:B->B`] GROUP_COHOMOLOGY_1_TATE_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((num->B->B)->((B->complex)->complex)#((B->
      bool)->(num->B->bool)#(num->B->bool)->bool)->bool)->bool)->(((B->
          complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
              bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_carrier(FST(group_tate_cohomology_minus1 integer_ring
      (galois_group(k,l) (h:A->
          B)) (quotient_module
            (unit_group(adele_ring l),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles l))
            (group_quotient_module_action
            (unit_group(adele_ring l),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles l)
            (adele_transport (l,l))))) HAS_SIZE 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_CARRIER_HAS_SIZE_1] THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY o
      MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "module_isomorphism")) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) (h:A->B))
      (quotient_module (unit_group(adele_ring l),\n x. group_zpow
        (unit_group(adele_ring l)) x n) (principal_ideles l))
        (group_quotient_module_action
        (unit_group(adele_ring l),\n x. group_zpow (unit_group(adele_ring l)) x
        n) (principal_ideles l) (adele_transport (l,l))))) HAS_SIZE
        extension_degree(k,l) h`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[MULT_CLAUSES];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->
      B)`; `quotient_module
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))`;
                 `group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport ((l:B ring),(l:B ring)))`;
                   `s:B->B`] GROUP_COHOMOLOGY_2_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ASM_SMT_TAC[CARD_EQ_CARD]);;
