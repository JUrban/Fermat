(* ========================================================================= *)
(* The S-units modulo p as a Galois module, the input from the S-units to    *)
(* the global Euler characteristic (gseuler.ml).                             *)
(* Let l/k be a Galois extension of number fields with group G, p a prime    *)
(* not dividing |G|, S a finite set of nonzero primes of k and Sl the primes *)
(* of l above S. Let U be the S-unit group O_{l,Sl}^x modulo p-th powers, Mu *)
(* the p-th roots of unity in l, and F_p[X_inf] and F_p[Sl] the permutation  *)
(* modules on the infinite places of l and on Sl. Then there is a finite     *)
(* F_p[G]-module L with U ~ Mu (+) L and F_p (+) L ~ F_p[X_inf] (+) F_p[Sl]  *)
(* (NUMBER_FIELD_S_UNITS_MOD_P_GALOIS_MODULE), and for every finite          *)
(* F_p[G]-module M, dim (U (x) M)^G + dim M^G = dim (F_p[X_inf] (x) M)^G +   *)
(* dim (F_p[Sl] (x) M)^G + dim (Mu (x) M)^G                                  *)
(* (NUMBER_FIELD_S_UNITS_MOD_P_INVARIANTS_TENSOR_DIMENSION).                 *)
(* The statements introduce Sl, U, its action actU and Mu through defining   *)
(* equations among the hypotheses.                                           *)
(*                                                                           *)
(* Reduction modulo p. For a Z[G]-module M (a module over integer_ring with  *)
(* G acting) the reduction is quotient_module M (IMAGE (SND M (&p))          *)
(* (group_carrier(FST M))) with the induced action, and it is an             *)
(* integer_mod_ring p module with the same scalar action because p kills it  *)
(* (MODULE_INTEGER_MOD_RING_KILLED, GROUP_MODULE_REDUCTION). Reduction is    *)
(* exact on a short exact sequence whose cokernel has no p-torsion           *)
(* (GROUP_MODULE_REDUCTION_SHORT_EXACT), and over the field F_p, with |G|    *)
(* prime to p, every short exact sequence of F_p[G]-modules splits           *)
(* equivariantly (GROUP_MODULE_SHORT_EXACT_SPLIT, from tatereduction's       *)
(* equivariant liftings). A finite cyclic torsion module T has T/p           *)
(* isomorphic to its p-torsion T[p] (GROUP_MODULE_REDUCTION_CYCLIC), and an  *)
(* infinite cyclic lattice with trivial action reduces to F_p                *)
(* (GROUP_MODULE_REDUCTION_TRIVIAL_INFINITE_CYCLIC). A permutation lattice   *)
(* Z[X] reduces to the permutation module F_p[X] = product_module X (\x.     *)
(* ring_module F_p) (GROUP_MODULE_REDUCTION_PERMUTATION), and an invariant   *)
(* subset Y of X splits it, F_p[X] ~ F_p[Y] (+) F_p[X - Y]                   *)
(* (GROUP_MODULE_PERMUTATION_MODULE_SPLIT).                                  *)
(*                                                                           *)
(* Lattices: if L is a G-submodule of finite index in a lattice B with no    *)
(* p-torsion then L/p and B/p are isomorphic F_p[G]-modules                  *)
(* (GROUP_MODULE_REDUCTION_FINITE_INDEX), by induction on the index: an      *)
(* index prime to p through the inclusion, and when pB <= L <= B the two     *)
(* splittings L/p ~ B/L (+) L/pB and B/p ~ L/pB (+) B/L                      *)
(* (GROUP_MODULE_REDUCTION_P_STEP). Two consequences for the S-units: a      *)
(* lattice V whose torsion t is finite cyclic, with V/t free of p-torsion,   *)
(* has V/p ~ V[p] (+) (V/t)/p (GROUP_MODULE_REDUCTION_TORSION_SPLIT); and a  *)
(* G-map u from P to a lattice L without p-torsion, with image of finite     *)
(* index and kernel infinite cyclic with trivial action, gives P/p ~ F_p (+) *)
(* L/p (GROUP_MODULE_REDUCTION_CYCLIC_KERNEL_SPLIT).                         *)
(*                                                                           *)
(* Dimensions of invariants of M (x) N: equal along equivariant isomorphisms *)
(* (GROUP_INVARIANTS_DIMENSION_ISOMORPHIC, over any ring; not a corollary of *)
(* the Library's GROUP_INVARIANTS_DIMENSION, which computes the dimension by *)
(* averaging the character), additive over prod_module, and dim (F (x) N)^G  *)
(* = dim N^G.                                                                *)
(*                                                                           *)
(* The S-units. The roots of unity of l form a finite cyclic G-submodule of  *)
(* the S-unit group, and an S-unit with a power that is a root of unity is   *)
(* one (GROUP_SUBMODULE_S_UNIT_GROUP_ROOTS_OF_UNITY). sidele_cohomology.ml   *)
(* gives a G-equivariant family E of S-units indexed by the places W of l    *)
(* over Sl and infinity (NUMBER_FIELD_S_UNIT_DOMINANT_FAMILY) such that z    *)
(* |-> prod E(w)^z(w) from Z[W] to the S-units has finite cokernel           *)
(* (NUMBER_FIELD_S_UNIT_HERBRAND_COKERNEL) and kernel a line                 *)
(* (NUMBER_FIELD_S_UNIT_KERNEL_LINE). The preimage of the roots of unity is  *)
(* then an infinite cyclic group on which G acts trivially                   *)
(* (NUMBER_FIELD_S_UNIT_ROOTS_KERNEL_LINE). With L the reduction of the      *)
(* S-units modulo the roots of unity, the torsion split gives U ~ Mu (+) L   *)
(* and the cyclic-kernel split gives F_p[W] ~ F_p (+) L, and F_p[W] ~        *)
(* F_p[X_inf] (+) F_p[Sl] by the permutation split. The dimension form       *)
(* follows by invariance under isomorphism and additivity over prod_module.  *)
(* ========================================================================= *)

needs "Library/isum.ml";;
needs "Library/representations.ml";;
needs "FLT/tatereduction.ml";;
needs "FLT/sidele_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* The S-units modulo p: the roots of unity, the kernel line over them, the  *)
(* module form and the dimension form.                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUBMODULE_S_UNIT_GROUP_ROOTS_OF_UNITY = prove
 (`!k l (h:A->B) Sl.
        number_field l
        ==> group_submodule integer_ring (galois_group(k,l) h)
             (s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n)
             (\f x. f x)
             {x | x IN ring_carrier l /\
                  ?n. 1 <= n /\ ring_pow l x n = ring_1 l} /\
            FINITE {x | x IN ring_carrier l /\
                        ?n. 1 <= n /\ ring_pow l x n = ring_1 l} /\
            cyclic_group
             (subgroup_generated (s_unit_group l Sl)
               {x | x IN ring_carrier l /\
                    ?n. 1 <= n /\ ring_pow l x n = ring_1 l}) /\
            (!x n. x IN ring_carrier l /\ 1 <= n /\
                   (?m. 1 <= m /\ ring_pow l (ring_pow l x n) m = ring_1 l)
                   ==> ?m. 1 <= m /\ ring_pow l x m = ring_1 l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `t = {x | x IN ring_carrier l /\
                       ?n. 1 <= n /\ ring_pow l x n = ring_1 (l:B ring)}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `t SUBSET group_carrier(s_unit_group (l:B ring) Sl)`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `x:B`; `n:num`]
      NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `t subgroup_of s_unit_group (l:B ring) Sl` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[subgroup_of] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP S_UNIT_GROUP th]) THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_1];
      EXISTS_TAC `1` THEN REWRITE_TAC[RING_POW_ONE; LE_REFL];
      X_GEN_TAC `x:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `~(x = ring_0(l:B ring))` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ring_pow l (ring_0 l:B) n = ring_1 l` THEN
        ASM_SIMP_TAC[RING_POW_ZERO; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
        ASM_MESON_TAC[FIELD_NONTRIVIAL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV] THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[RING_POW_INV; FIELD_UNIT; RING_INV_1];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `n * m:num` THEN
      ASM_SIMP_TAC[MESON[MULT_EQ_0; ARITH_RULE `1 <= n <=> ~(n = 0)`]
                    `!n m. 1 <= n /\ 1 <= m ==> 1 <= n * m`;
                   RING_MUL_POW] THEN
      SUBGOAL_THEN `ring_pow l (y:B) (n * m) = ring_1 l` SUBST1_TAC THENL
       [ONCE_REWRITE_TAC[MULT_SYM] THEN
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE; RING_MUL_LID; RING_1]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_submodule; SUBMODULE_GEN; FST; SND] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_ZPOW]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    UNDISCH_TAC `(x:B) IN t` THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> rand(concl th) = `f:B->B`)) THEN
      ASM SET_TAC[];
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM((fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) o
        check (fun th -> rand(concl th) = `f:B->B`)) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
    EXPAND_TAC "t" THEN MATCH_MP_TAC NUMBER_FIELD_ROOTS_OF_UNITY_FINITE THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPEC `l:B ring` NUMBER_FIELD_ROOTS_OF_UNITY_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[CYCLIC_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_ZPOW_SUBGROUP_GENERATED] THEN
    EXISTS_TAC `z:B` THEN
    SUBGOAL_THEN `(z:B) IN t` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `x:B` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `?j. x = ring_pow l (z:B) j` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `(x:B) IN t` THEN EXPAND_TAC "t" THEN
        REWRITE_TAC[IN_ELIM_THM];
        DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
        EXISTS_TAC `&j:int` THEN
        REWRITE_TAC[GROUP_NPOW; S_UNIT_GROUP_POW]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV] THEN
      ASM_MESON_TAC[IN_SUBGROUP_ZPOW]];
    REPEAT STRIP_TAC THEN EXISTS_TAC `n * m:num` THEN
    ASM_SIMP_TAC[MESON[MULT_EQ_0; ARITH_RULE `1 <= n <=> ~(n = 0)`]
                  `!n m. 1 <= n /\ 1 <= m ==> 1 <= n * m`;
                 GSYM RING_POW_POW]]);;

let NUMBER_FIELD_S_UNIT_ROOTS_KERNEL_LINE = prove
 (`!k l (h:A->B) Sl (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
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
        ==> (!g z. g IN group_carrier(galois_group(k,l) h) /\
                   z IN group_carrier(product_group
                         (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                         (\w. integer_group)) /\
                   group_sum (s_unit_group l Sl)
                    (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                    (\w. group_zpow (s_unit_group l Sl) (E w) (z w)) IN
                   {x | x IN ring_carrier l /\
                        ?n. 1 <= n /\ ring_pow l x n = ring_1 l}
                   ==> RESTRICTION
                        (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                        (\w. z(b (group_inv (galois_group(k,l) h) g) w)) = z) /\
            cyclic_group
             (subgroup_generated
               (product_group
                 (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                 (\w. integer_group))
               {z | z IN group_carrier(product_group
                          (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                          (\w. integer_group)) /\
                    group_sum (s_unit_group l Sl)
                     (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                     (\w. group_zpow (s_unit_group l Sl) (E w) (z w)) IN
                    {x | x IN ring_carrier l /\
                         ?n. 1 <= n /\ ring_pow l x n = ring_1 l}}) /\
            INFINITE
             {z | z IN group_carrier(product_group
                        (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                        (\w. integer_group)) /\
                  group_sum (s_unit_group l Sl)
                   (IMAGE INL Sl UNION IMAGE INR (infinite_places l))
                   (\w. group_zpow (s_unit_group l Sl) (E w) (z w)) IN
                  {x | x IN ring_carrier l /\
                       ?n. 1 <= n /\ ring_pow l x n = ring_1 l}}`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `W = IMAGE INL (Sl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  ABBREV_TAC `t = {x | x IN ring_carrier l /\
                       ?n. 1 <= n /\ ring_pow l x n = ring_1 (l:B ring)}` THEN
  ABBREV_TAC
   `ev = \z:(B->bool)+(B->real)->int.
           group_sum (s_unit_group l Sl) W
            (\w. group_zpow (s_unit_group (l:B ring) Sl)
                   ((E:(B->bool)+(B->real)->B) w) (z w))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z:(B->bool)+(B->real)->int.
      group_sum (s_unit_group l Sl) W
        (\w. group_zpow (s_unit_group (l:B ring) Sl)
               ((E:(B->bool)+(B->real)->B) w) (z w)) = ev z`
  ASSUME_TAC THENL [EXPAND_TAC "ev" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f Q. f IN group_carrier G /\ Q IN Sl /\
          prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 (l:B ring)})
          ==> IMAGE (f:B->B) Q IN Sl`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_action]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`f:B->B`; `INL(Q:B->bool):(B->bool)+(B->real)`]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
    REWRITE_TAC[UNWIND_THM1] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_MODULE_S_UNIT_GROUP_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_SUBMODULE_S_UNIT_GROUP_ROOTS_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(W:(B->bool)+(B->real)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_INFINITE_PLACES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                 `(s_unit_group l Sl,
                   \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                 `\f:B->B x:B. f x`; `E:(B->bool)+(B->real)->B`]
    GROUP_MODULE_PERMUTATION_INTEGERS_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[FST; ETA_AX] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_module_homomorphism; FST; SND] o
    check (fun th -> rand(concl th) = `ev:((B->bool)+(B->real)->int)->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `ev:((B->bool)+(B->real)->int)->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  ABBREV_TAC `m = CARD(t:B->bool)` THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ring_1(l:B ring)` THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM; RING_1] THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[RING_POW_ONE; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN t ==> ring_pow l x m = ring_1 l` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated (s_unit_group l Sl) (t:B->bool)`;
                   `x:B`] GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED; S_UNIT_GROUP_POW;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP S_UNIT_GROUP th]) o
      check (fun th -> concl th = `number_field(l:B ring)`));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places l ==> INR v IN (W:(B->bool)+(B->real)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(product_group W
                (\w:(B->bool)+(B->real). integer_group)) /\
        (ev:((B->bool)+(B->real)->int)->B) z IN t /\
        isum (infinite_places l) (\v. z(INR v)) = &0
        ==> z = RESTRICTION W (\w. &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(B->bool)+(B->real)->int` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`;
                   `E:(B->bool)+(B->real)->B`;
                   `group_zpow (product_group W
                      (\w:(B->bool)+(B->real). integer_group)) z (&m)`;
                   `group_id(product_group W
                      (\w:(B->bool)+(B->real). integer_group))`]
      NUMBER_FIELD_S_UNIT_KERNEL_LINE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_ZPOW; GROUP_ID] THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_OF_ID th;
                               MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) o
        check (fun th -> rand(concl th) = `ev:((B->bool)+(B->real)->int)->B` &&
          (try fst(dest_const(fst(strip_comb(concl th)))) =
               "group_homomorphism" with Failure _ -> false))) THEN
      ASM_SIMP_TAC[GROUP_NPOW; S_UNIT_GROUP_POW] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP S_UNIT_GROUP th]) o
        check (fun th -> concl th = `number_field(l:B ring)`));
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GROUP_ZPOW_PRODUCT_GROUP; PRODUCT_GROUP;
                GROUP_ZPOW_INTEGER_GROUP; INTEGER_GROUP] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `(x:real) = &0 /\ y = &0 ==> x = y`) THEN
      CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS `sum (infinite_places l)
                             (\v:B->real. &m * real_of_int
                                ((z:(B->bool)+(B->real)->int) (INR v)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUM_EQ THEN
          ASM_SIMP_TAC[RESTRICTION; int_mul_th; int_of_num_th];
          REWRITE_TAC[SUM_LMUL; GSYM int_isum] THEN
          ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_RZERO]];
        MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[RESTRICTION; int_of_num_th]];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
    UNDISCH_TAC `(z:(B->bool)+(B->real)->int) IN
                 group_carrier (product_group W (\w. integer_group))` THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `w:(B->bool)+(B->real)` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:(B->bool)+(B->real)` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `&m:int`)) (concl th))) THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= m ==> ~(m = 0)`];
    ALL_TAC] THEN
  ABBREV_TAC
   `K' = {z | z IN group_carrier(product_group W
                 (\w:(B->bool)+(B->real). integer_group)) /\
              (ev:((B->bool)+(B->real)->int)->B) z IN t}` THEN
  SUBGOAL_THEN
   `K' subgroup_of product_group W (\w:(B->bool)+(B->real). integer_group)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K'" THEN
    MP_TAC(ISPECL [`product_group W (\w:(B->bool)+(B->real). integer_group)`;
                   `s_unit_group (l:B ring) Sl`;
                   `ev:((B->bool)+(B->real)->int)->B`; `t:B->bool`]
      SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z1 z2. z1 IN K' /\ z2 IN K' /\
            isum (infinite_places l) (\v. z1(INR v)) =
            isum (infinite_places (l:B ring))
              (\v. (z2:(B->bool)+(B->real)->int)(INR v))
            ==> z1 = z2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`product_group W (\w:(B->bool)+(B->real). integer_group)`;
                   `z1:(B->bool)+(B->real)->int`;
                   `z2:(B->bool)+(B->real)->int`] GROUP_DIV_EQ_ID) THEN
    SUBGOAL_THEN
     `(z1:(B->bool)+(B->real)->int) IN
        group_carrier(product_group W (\w. integer_group)) /\
      (z2:(B->bool)+(B->real)->int) IN
        group_carrier(product_group W (\w. integer_group))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[PRODUCT_GROUP; INTEGER_GROUP] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `RESTRICTION (W:(B->bool)+(B->real)->bool)
                              (\w. &0:int)`)) (concl th) &&
      is_forall(concl th))) THEN
    SUBGOAL_THEN
     `group_div (product_group W (\w:(B->bool)+(B->real). integer_group))
                z1 z2 IN K'`
    MP_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_DIV]; ALL_TAC] THEN
    EXPAND_TAC "K'" THEN REWRITE_TAC[IN_ELIM_THM; PRODUCT_GROUP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_div; PRODUCT_GROUP; INTEGER_GROUP] THEN
    TRANS_TAC EQ_TRANS
     `isum (infinite_places l)
        (\v. (z1:(B->bool)+(B->real)->int)(INR v) +
             --(z2:(B->bool)+(B->real)->int)(INR v))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[ISUM_ADD; ISUM_NEG; FINITE_INFINITE_PLACES; INT_ADD_RINV]];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GALOIS_GROUP_ACTION_INFINITE_PLACES)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!g x:B. g IN group_carrier G /\ x IN t ==> g x IN t`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_submodule] o
      check (fun th -> can (find_term ((=) `t:B->bool`)) (concl th) &&
        can (fun t -> fst(dest_const(fst(strip_comb t))) = "group_submodule")
            (concl th))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:B->B`; `z:(B->bool)+(B->real)->int`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `K':((B->bool)+(B->real)->int)->bool`))
          (concl th))) THEN
    SUBGOAL_THEN `group_inv G (g:B->B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    EXPAND_TAC "K'" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                INTEGER_GROUP; IN_UNIV] THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `isum (infinite_places l)
        ((\v. (z:(B->bool)+(B->real)->int)(INR v)) o
         (\w:B->real. w o inverse(group_inv G (g:B->B))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[RESTRICTION; o_THM];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_BIJECTION THEN
      MP_TAC(ISPECL [`G:(B->B)group`; `infinite_places(l:B ring)`;
                     `\f:B->B w:B->real. w o inverse f`;
                     `group_inv G (g:B->B)`] GROUP_ACTION_BIJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_action] o
        check (fun th -> can (find_term ((=) `infinite_places(l:B ring)`))
                             (concl th) &&
          can (fun t -> fst(dest_const(fst(strip_comb t))) = "group_action")
              (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (product_group W
       (\w:(B->bool)+(B->real). integer_group)) K'`;
    `\z:(B->bool)+(B->real)->int.
       isum (infinite_places (l:B ring)) (\v. z(INR v))`]
   INTEGER_GROUP_MONOMORPHISM_CYCLIC) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET; IN_UNIV] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[PRODUCT_GROUP; INTEGER_GROUP] THEN
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `isum (infinite_places l)
        (\v. (x:(B->bool)+(B->real)->int)(INR v) +
             (y:(B->bool)+(B->real)->int)(INR v))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[ISUM_ADD; FINITE_INFINITE_PLACES]];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[trivial_group] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[PRODUCT_GROUP; INTEGER_GROUP] THEN
  MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`;
                 `W:(B->bool)+(B->real)->bool`; `E:(B->bool)+(B->real)->B`]
    NUMBER_FIELD_S_UNIT_FAMILY_DEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `{P | P IN Sl /\ prime_ideal (ring_of_integers l) P /\
           ~(P = {ring_0 (l:B ring)})} = Sl`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `(e:num) = c + b ==> c + b <= e`) THEN
    EXPAND_TAC "W" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INFINITE_PLACES] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
      MESON_TAC[sum_DISTINCT];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES; sum_INJECTIVE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:(B->bool)+(B->real)->int`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:(B->bool)+(B->real)` STRIP_ASSUME_TAC)
                     ASSUME_TAC)) THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION W (n:(B->bool)+(B->real)->int)`) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN CONJ_TAC THENL
   [EXPAND_TAC "K'" THEN
    REWRITE_TAC[IN_ELIM_THM; PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                INTEGER_GROUP; IN_UNIV] THEN
    SUBGOAL_THEN
     `(ev:((B->bool)+(B->real)->int)->B) (RESTRICTION W n) = ev n`
    SUBST1_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_sum"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `ev:((B->bool)+(B->real)->int)->B`))
            (concl th))) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM; RING_1] THEN
      EXISTS_TAC `1` THEN REWRITE_TAC[RING_POW_ONE; LE_REFL]];
    DISCH_THEN(MP_TAC o SPEC `i:(B->bool)+(B->real)`) THEN
    ASM_REWRITE_TAC[RESTRICTION]]);;

let NUMBER_FIELD_S_UNITS_MOD_P_GALOIS_MODULE = prove
 (`!k l (h:A->B) S Sl p U actU Mu.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ FINITE S /\
        (!q. q IN S
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})) /\
        Sl = {Q | prime_ideal (ring_of_integers l) Q /\
                  ?q. q IN S /\ IMAGE h q SUBSET Q} /\
        prime p /\ coprime(CARD(group_carrier(galois_group(k,l) h)),p) /\
        U = quotient_module
             (s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n)
             (IMAGE (\x. group_zpow (s_unit_group l Sl) x (&p))
                    (group_carrier(s_unit_group l Sl))) /\
        actU = group_quotient_module_action
                (s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n)
                (IMAGE (\x. group_zpow (s_unit_group l Sl) x (&p))
                       (group_carrier(s_unit_group l Sl)))
                (\f x. f x) /\
        Mu = (subgroup_generated (s_unit_group l Sl)
                {x | x IN ring_carrier l /\ ring_pow l x p = ring_1 l},
              \n x. group_zpow (s_unit_group l Sl) x n)
        ==> ?(L:((B->bool)->bool) group#
                (int->((B->bool)->bool)->((B->bool)->bool))) actL.
              group_module (integer_mod_ring p) (galois_group(k,l) h) L actL /\
              FINITE(group_carrier(FST L)) /\
              (?f. group_module_homomorphism (integer_mod_ring p)
                    (galois_group(k,l) h)
                    (prod_module Mu L,U)
                    ((\g z. g(FST z),actL g (SND z)),actU) f /\
                   module_isomorphism (integer_mod_ring p)
                    (prod_module Mu L,U) f) /\
              (?f. group_module_homomorphism (integer_mod_ring p)
                    (galois_group(k,l) h)
                    (prod_module (ring_module(integer_mod_ring p)) L,
                     prod_module
                      (product_module (infinite_places l)
                        (\v. ring_module(integer_mod_ring p)))
                      (product_module Sl (\Q. ring_module(integer_mod_ring p))))
                    ((\g z. FST z,actL g (SND z)),
                     (\g z. RESTRICTION (infinite_places l)
                              (\v. FST z (v o inverse
                                     (group_inv (galois_group(k,l) h) g))),
                            RESTRICTION Sl
                              (\Q. SND z (IMAGE
                                     (group_inv (galois_group(k,l) h) g) Q))))
                    f /\
                   module_isomorphism (integer_mod_ring p)
                    (prod_module (ring_module(integer_mod_ring p)) L,
                     prod_module
                      (product_module (infinite_places l)
                        (\v. ring_module(integer_mod_ring p)))
                      (product_module Sl (\Q. ring_module(integer_mod_ring p))))
                    f)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = v)))
   [`U:(B->bool)group#(int->(B->bool)->(B->bool))`;
    `actU:(B->B)->(B->bool)->(B->bool)`; `Mu:B group#(int->B->B)`] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `Sl:(B->bool)->bool`)) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:(B->B)group))` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN Sl
        ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0(l:B ring)})`
  ASSUME_TAC THENL
   [EXPAND_TAC "Sl" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `q:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
    NUMBER_FIELD_PRIMES_ABOVE_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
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
    GALOIS_GROUP_ACTION_PLACES) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `W = IMAGE INL (Sl:(B->bool)->bool) UNION
                  IMAGE INR (infinite_places(l:B ring))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES o check (fun th ->
    concl th = `number_field(l:B ring)`)) THEN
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
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`]
    NUMBER_FIELD_S_UNIT_DOMINANT_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:(B->bool)+(B->real)->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_MODULE_S_UNIT_GROUP_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_SUBMODULE_S_UNIT_GROUP_ROOTS_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `tor = {x | x IN ring_carrier l /\
                       ?n. 1 <= n /\ ring_pow l x n = ring_1 (l:B ring)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier(s_unit_group l Sl) ==> x IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP S_UNIT_GROUP th]) o check
      (fun th -> concl th = `number_field(l:B ring)`)) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `G:(B->B)group`;
                 `(s_unit_group l Sl,
                   \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                 `\f:B->B x:B. f x`; `tor:B->bool`]
    GROUP_MODULE_REDUCTION_TORSION_SPLIT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_NPOW; S_UNIT_GROUP_POW] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_pow l (x:B) p IN tor` THEN EXPAND_TAC "tor" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_pow (l:B ring)`)) (concl th) &&
      can (find_term (fun t -> is_var t && fst(dest_var t) = "m"))
        (concl th))) THEN
    EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`] THEN
    ASM_SMT_TAC[];
    SUBGOAL_THEN
     `{x | x IN group_carrier(s_unit_group l Sl) /\
           group_zpow (s_unit_group l Sl) x (&p) =
           group_id(s_unit_group l Sl)} =
      {x:B | x IN ring_carrier l /\ ring_pow l x p = ring_1 l}`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GROUP_NPOW; S_UNIT_GROUP_POW] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(SPEC_ALL
        (MATCH_MP S_UNIT_GROUP th)))]) o check
        (fun th -> concl th = `number_field(l:B ring)`)) THEN
      X_GEN_TAC `x:B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `x:B`; `p:num`]
        NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT) THEN
      ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`];
      DISCH_THEN(X_CHOOSE_THEN `f1:B#((B->bool)->bool)->(B->bool)`
        STRIP_ASSUME_TAC)]] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`]
    GROUP_MODULE_PERMUTATION_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                 `(s_unit_group l Sl,
                   \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                 `\f:B->B x:B. f x`; `E:(B->bool)+(B->real)->B`]
    GROUP_MODULE_PERMUTATION_INTEGERS_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  ABBREV_TAC
   `ev = \z:(B->bool)+(B->real)->int.
           group_sum (s_unit_group l Sl) W
            (\w. group_zpow (s_unit_group (l:B ring) Sl)
                   ((E:(B->bool)+(B->real)->B) w) (z w))` THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                 `(s_unit_group l Sl,
                   \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                 `\f:B->B x:B. f x`; `tor:B->bool`]
                   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                 `E:(B->bool)+(B->real)->B`]
    NUMBER_FIELD_S_UNIT_ROOTS_KERNEL_LINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_kernel (FST(product_group W (\w:(B->bool)+(B->real). integer_group),
                      \n z. group_zpow (product_group W
                              (\w:(B->bool)+(B->real). integer_group)) z n),
                  FST(quotient_module
                       (s_unit_group l Sl,
                        \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)
                       tor))
                 (right_coset (s_unit_group l Sl) tor o
                  (ev:((B->bool)+(B->real)->int)->B)) =
    {z | z IN group_carrier(product_group W (\w. integer_group)) /\
         ev z IN tor}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; QUOTIENT_MODULE_ALT; FST; o_THM] THEN
    SUBGOAL_THEN `(tor:B->bool) normal_subgroup_of s_unit_group l Sl`
    ASSUME_TAC THENL
     [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_S_UNIT_GROUP] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP o check
        (fun th -> can (find_term ((=) `tor:B->bool`)) (concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) = "group_submodule"
           with Failure _ -> false))) THEN
      REWRITE_TAC[FST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:(B->bool)+(B->real)->int` THEN
    ASM_CASES_TAC
     `(z:(B->bool)+(B->real)->int) IN
      group_carrier(product_group W (\w. integer_group))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN
    CONJ_TAC THENL [ASM_SMT_TAC[normal_subgroup_of]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      CONJUNCT1 o GEN_REWRITE_RULE I [group_module_homomorphism] o
      check (fun th -> rand(concl th) =
             `ev:((B->bool)+(B->real)->int)->B`)) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier(s_unit_group l Sl) /\
          group_zpow (s_unit_group l Sl) x (&p) IN tor ==> x IN tor`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_NPOW; S_UNIT_GROUP_POW] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_pow l (x:B) p IN tor` THEN EXPAND_TAC "tor" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_pow (l:B ring)`)) (concl th) &&
      can (find_term (fun t -> is_var t && fst(dest_var t) = "m"))
        (concl th))) THEN
    EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring G
     ((product_group W (\w:(B->bool)+(B->real). integer_group),
       \n z. group_zpow (product_group W
               (\w:(B->bool)+(B->real). integer_group)) z n),
      quotient_module (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor)
     ((\g z. RESTRICTION W
       (\x. z ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                (group_inv G g) x))),
      group_quotient_module_action (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor
         (\f:B->B x:B. f x))
     (right_coset (s_unit_group l Sl) tor o
      (ev:((B->bool)+(B->real)->int)->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(s_unit_group l Sl,
                 \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)` THEN
    EXISTS_TAC `\f:B->B x:B. f x` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(tor:B->bool) subgroup_of s_unit_group l Sl` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP o check
      (fun th -> can (find_term ((=) `tor:B->bool`)) (concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) = "group_submodule"
         with Failure _ -> false))) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tor:B->bool) normal_subgroup_of s_unit_group l Sl`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_S_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group (s_unit_group l Sl)
      (IMAGE (ev:((B->bool)+(B->real)->int)->B)
        (group_carrier(product_group W (\w. integer_group))))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `?v0:B->real. v0 IN infinite_places l`
    (X_CHOOSE_TAC `v0:B->real`) THENL
     [REWRITE_TAC[MEMBER_NOT_EMPTY; infinite_places; IMAGE_EQ_EMPTY] THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`;
                   `E:(B->bool)+(B->real)->B`; `v0:B->real`]
      NUMBER_FIELD_S_UNIT_HERBRAND_COKERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        CONJUNCT1 o GEN_REWRITE_RULE I [group_module_homomorphism] o
        check (fun th -> rand(concl th) =
               `ev:((B->bool)+(B->real)->int)->B`)) THEN
      REWRITE_TAC[FST] THEN EXPAND_TAC "ev" THEN REWRITE_TAC[];
      EXPAND_TAC "ev" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group
      (FST(quotient_module (s_unit_group l Sl,
         \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor))
      (IMAGE (right_coset (s_unit_group l Sl) tor o
              (ev:((B->bool)+(B->real)->int)->B))
        (group_carrier(FST(product_group W
                           (\w:(B->bool)+(B->real). integer_group),
           \n z. group_zpow (product_group W
             (\w:(B->bool)+(B->real). integer_group)) z n))))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
    MATCH_MP_TAC(ISPECL
     [`s_unit_group (l:B ring) Sl`;
      `quotient_group (s_unit_group (l:B ring) Sl) tor`;
      `right_coset (s_unit_group (l:B ring) Sl) tor`;
      `IMAGE (ev:((B->bool)+(B->real)->int)->B)
         (group_carrier(product_group W
                        (\w:(B->bool)+(B->real). integer_group)))`;
      `IMAGE (right_coset (s_unit_group (l:B ring) Sl) tor o
              (ev:((B->bool)+(B->real)->int)->B))
         (group_carrier(product_group W
                        (\w:(B->bool)+(B->real). integer_group)))`]
     FINITE_QUOTIENT_GROUP_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET; IMAGE_o; SUBSET_REFL] THEN
    SUBGOAL_THEN
     `group_homomorphism
       (product_group W (\w:(B->bool)+(B->real). integer_group),
        s_unit_group (l:B ring) Sl) (ev:((B->bool)+(B->real)->int)->B)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        CONJUNCT1 o GEN_REWRITE_RULE I [group_module_homomorphism] o
        check (fun th -> rand(concl th) =
               `ev:((B->bool)+(B->real)->int)->B`)) THEN
      REWRITE_TAC[FST];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_S_UNIT_GROUP] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
      REWRITE_TAC[group_image];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s_unit_group (l:B ring) Sl`; `tor:B->bool`]
      ABELIAN_QUOTIENT_GROUP) THEN
    ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP] THEN
    SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MP_TAC(ISPECL
     [`product_group W (\w:(B->bool)+(B->real). integer_group)`;
      `quotient_group (s_unit_group (l:B ring) Sl) tor`;
      `right_coset (s_unit_group (l:B ring) Sl) tor o
       (ev:((B->bool)+(B->real)->int)->B)`] SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `s_unit_group (l:B ring) Sl` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(quotient_module (s_unit_group l Sl,
           \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor)) /\
        SND(quotient_module (s_unit_group l Sl,
           \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor) (&p) y =
        group_id(FST(quotient_module (s_unit_group l Sl,
           \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor))
        ==> y = group_id(FST(quotient_module (s_unit_group l Sl,
           \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `integer_ring` QUOTIENT_MODULE_SMUL_EQ_ID) THEN
    REWRITE_TAC[FST; SND; INTEGER_RING; IN_UNIV] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
      REWRITE_TAC[ABELIAN_S_UNIT_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_submodule] o
        check (fun th -> can (find_term ((=) `tor:B->bool`)) (concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) = "group_submodule"
           with Failure _ -> false))) THEN
      REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `G:(B->B)group`;
    `(product_group W (\w:(B->bool)+(B->real). integer_group),
      \n z. group_zpow (product_group W
              (\w:(B->bool)+(B->real). integer_group)) z n)`;
    `quotient_module (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor`;
    `\g z. RESTRICTION (W:(B->bool)+(B->real)->bool)
             (\x. (z:(B->bool)+(B->real)->int)
                   ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                    (group_inv (G:(B->B)group) g) x))`;
    `group_quotient_module_action (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor
       (\f:B->B x:B. f x)`;
    `right_coset (s_unit_group l Sl) tor o
     (ev:((B->bool)+(B->real)->int)->B)`]
   GROUP_MODULE_REDUCTION_CYCLIC_KERNEL_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "ev" THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:int#((B->bool)->bool)->
                               (((B->bool)+(B->real)->int)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`]
    GROUP_MODULE_REDUCTION_PERMUTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f3:(((B->bool)+(B->real)->int)->bool)->
                               ((B->bool)+(B->real)->int)`
                                 STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `G:(B->B)group`; `W:(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                 `IMAGE INR
                  (infinite_places(l:B ring)):(B->bool)+(B->real)->bool`]
    GROUP_MODULE_PERMUTATION_MODULE_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "W" THEN SET_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN X_GEN_TAC `v:B->real` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) g
                      (INR v) IN W` MP_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [group_action] o check (fun th ->
            can (find_term ((=) `W:(B->bool)+(B->real)->bool`)) (concl th) &&
            (try fst(dest_const(fst(strip_comb(concl th)))) = "group_action"
             with Failure _ -> false))) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        ASM_SMT_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN `f4:(((B->bool)+(B->real)->int)#
                                  ((B->bool)+(B->real)->int))->
                                 ((B->bool)+(B->real)->int)`
                                   STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `W DIFF IMAGE INR (infinite_places l) =
    IMAGE INL (Sl:(B->bool)->bool):(B->bool)+(B->real)->bool`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[EXTENSION; IN_DIFF; IN_UNION; IN_IMAGE] THEN
    MESON_TAC[sum_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GALOIS_GROUP_ACTION_INFINITE_PLACES)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_action G (Sl:(B->bool)->bool) IMAGE` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN EXISTS_TAC `(:B->bool)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP_ACTION]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X:(B->bool)+(B->real)->bool.
        X SUBSET W /\
        (!g x. g IN group_carrier (G:(B->B)group) /\ x IN X
               ==> (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) g x IN
                 X)
        ==> group_action G X b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN
    EXISTS_TAC `W:(B->bool)+(B->real)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
                 `infinite_places(l:B ring)`;
                 `\f:B->B w:B->real. w o inverse f`;
                 `IMAGE INR
                  (infinite_places(l:B ring)):(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                 `ring_module(integer_mod_ring p)`; `\g:B->B x:int. x`;
                 `INR:(B->real)->(B->bool)+(B->real)`]
    GROUP_MODULE_ISOMORPHISM_PERMUTATION_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_RING_MODULE] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [EXPAND_TAC "W" THEN SET_TAC[];
        REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN
        FIRST_ASSUM(MATCH_MP_TAC o BETA_RULE o CONJUNCT1 o GEN_REWRITE_RULE I
          [group_action] o check (fun th ->
            can (find_term ((=) `infinite_places(l:B ring)`)) (concl th) &&
            (try fst(dest_const(fst(strip_comb(concl th)))) = "group_action"
             with Failure _ -> false))) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[BIJ; INJ; SURJ; IN_IMAGE; sum_INJECTIVE] THEN MESON_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
                 `Sl:(B->bool)->bool`; `IMAGE:(B->B)->(B->bool)->(B->bool)`;
                 `IMAGE INL (Sl:(B->bool)->bool):(B->bool)+(B->real)->bool`;
                 `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                 `ring_module(integer_mod_ring p)`; `\g:B->B x:int. x`;
                 `INL:(B->bool)->(B->bool)+(B->real)`]
    GROUP_MODULE_ISOMORPHISM_PERMUTATION_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_RING_MODULE] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [EXPAND_TAC "W" THEN SET_TAC[];
        REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN
        FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [group_action] o check (fun th ->
            can (find_term ((=) `Sl:(B->bool)->bool`)) (concl th) &&
            (try fst(dest_const(fst(strip_comb(concl th)))) = "group_action"
             with Failure _ -> false))) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[BIJ; INJ; SURJ; IN_IMAGE; sum_INJECTIVE] THEN MESON_TAC[]];
    STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN RULE_ASSUM_TAC BETA_RULE THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
    `product_module (IMAGE INR (infinite_places l))
       (\y:(B->bool)+(B->real). ring_module(integer_mod_ring p))`;
    `product_module (infinite_places(l:B ring))
       (\x:B->real. ring_module(integer_mod_ring p))`;
    `product_module (IMAGE INL (Sl:(B->bool)->bool))
       (\y:(B->bool)+(B->real). ring_module(integer_mod_ring p))`;
    `product_module (Sl:(B->bool)->bool)
       (\x:B->bool. ring_module(integer_mod_ring p))`;
    `\g f. RESTRICTION (IMAGE INR (infinite_places(l:B ring)))
             (\y. (f:(B->bool)+(B->real)->int)
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv (G:(B->B)group) g) y))`;
    `\g f. RESTRICTION (infinite_places(l:B ring))
             (\x. (f:(B->real)->int)
              (x o inverse(group_inv (G:(B->B)group) g)))`;
    `\g f. RESTRICTION (IMAGE INL (Sl:(B->bool)->bool))
             (\y. (f:(B->bool)+(B->real)->int)
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv (G:(B->B)group) g) y))`;
    `\g f. RESTRICTION (Sl:(B->bool)->bool)
             (\x. (f:(B->bool)->int) (IMAGE (group_inv (G:(B->B)group) g) x))`;
    `\f. RESTRICTION (infinite_places(l:B ring))
           ((f:(B->bool)+(B->real)->int) o INR)`;
    `\f. RESTRICTION (Sl:(B->bool)->bool)
           ((f:(B->bool)+(B->real)->int) o INL)`]
   GROUP_MODULE_ISOMORPHISM_PROD_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_action G (IMAGE INR (infinite_places(l:B ring)))
      (b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)) /\
    group_action G (IMAGE INL (Sl:(B->bool)->bool)) b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(CONJUNCT1(GEN_REWRITE_RULE I [group_action] (ASSUME
     `group_action (G:(B->B)group) (infinite_places(l:B ring))
        (\f w. w o inverse f)`)))) THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_action] (ASSUME
     `group_action (G:(B->B)group) (Sl:(B->bool)->bool) IMAGE`))) THEN
    REPEAT DISCH_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "group_action"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `W:(B->bool)+(B->real)->bool`)) (concl th))) THEN
    (CONJ_TAC THENL [EXPAND_TAC "W" THEN SET_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. group_action G (X:(B->bool)+(B->real)->bool) b
        ==> group_module (integer_mod_ring p) (G:(B->B)group)
             (product_module X (\x. ring_module(integer_mod_ring p)))
             (\g f. RESTRICTION X (\x. (f:(B->bool)+(B->real)->int)
                ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                 (group_inv G g) x)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
                   `X:(B->bool)+(B->real)->bool`;
                   `b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real)`;
                   `ring_module(integer_mod_ring p)`; `\g:B->B x:int. x`]
      GROUP_MODULE_PERMUTATION_MODULE) THEN
    ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
    `FST(product_module (IMAGE INR (infinite_places(l:B ring)))
       (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))`;
    `SND(product_module (IMAGE INR (infinite_places(l:B ring)))
       (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))`;
    `FST(product_module (IMAGE INL (Sl:(B->bool)->bool))
       (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))`;
    `SND(product_module (IMAGE INL (Sl:(B->bool)->bool))
       (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))`;
    `\g f. RESTRICTION (IMAGE INR (infinite_places(l:B ring)))
             (\x. (f:(B->bool)+(B->real)->int)
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv (G:(B->B)group) g) x))`;
    `\g f. RESTRICTION (IMAGE INL (Sl:(B->bool)->bool))
             (\x. (f:(B->bool)+(B->real)->int)
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv (G:(B->B)group) g) x))`]
   GROUP_MODULE_PROD_MODULE) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_module(integer_mod_ring p)`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "group_action"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
    `prod_module
      (product_module (IMAGE INR (infinite_places(l:B ring)))
        (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))
      (product_module (IMAGE INL (Sl:(B->bool)->bool))
        (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))`;
    `product_module W
       (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p))`;
    `\g z. RESTRICTION (IMAGE INR (infinite_places(l:B ring)))
             (\x. FST z
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv (G:(B->B)group) g) x):int),
           RESTRICTION (IMAGE INL (Sl:(B->bool)->bool))
             (\x. SND z (b (group_inv G g) x):int)`;
    `\g f. RESTRICTION (W:(B->bool)+(B->real)->bool)
             (\x. (f:(B->bool)+(B->real)->int)
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv (G:(B->B)group) g) x))`;
    `f4:(((B->bool)+(B->real)->int)#((B->bool)+(B->real)->int))->
        ((B->bool)+(B->real)->int)`]
   GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_module(integer_mod_ring p)`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "group_action"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g4:((B->bool)+(B->real)->int)->
        (((B->bool)+(B->real)->int)#((B->bool)+(B->real)->int))`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `quotient_module (quotient_module (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor)
     (IMAGE (SND(quotient_module (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor) (&p))
       (group_carrier(FST(quotient_module (s_unit_group l Sl,
         \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor))))` THEN
  EXISTS_TAC
   `group_quotient_module_action (quotient_module (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor)
     (IMAGE (SND(quotient_module (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor) (&p))
       (group_carrier(FST(quotient_module (s_unit_group l Sl,
         \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor))))
     (group_quotient_module_action (s_unit_group l Sl,
       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor
       (\f:B->B x:B. f x))` THEN
  SUBGOAL_THEN
   `group_module (integer_mod_ring p) G
     (quotient_module (quotient_module (s_unit_group l Sl,
         \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor)
       (IMAGE (SND(quotient_module (s_unit_group l Sl,
         \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor) (&p))
         (group_carrier(FST(quotient_module (s_unit_group l Sl,
           \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor)))))
     (group_quotient_module_action (quotient_module (s_unit_group l Sl,
         \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor)
       (IMAGE (SND(quotient_module (s_unit_group l Sl,
         \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor) (&p))
         (group_carrier(FST(quotient_module (s_unit_group l Sl,
           \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor))))
       (group_quotient_module_action (s_unit_group l Sl,
         \n x. group_zpow (s_unit_group (l:B ring) Sl) x n) tor
         (\f:B->B x:B. f x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_REDUCTION THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(TAUT `b /\ c /\ (c ==> a) ==> a /\ b /\ c`) THEN REPEAT
    CONJ_TAC THENL
   [EXISTS_TAC `f1:B#((B->bool)->bool)->(B->bool)` THEN ASM_REWRITE_TAC[];
    (RULE_ASSUM_TAC BETA_RULE THEN EXISTS_TAC
   `(\(x,y). (\f. RESTRICTION (infinite_places(l:B ring))
                    ((f:(B->bool)+(B->real)->int) o INR)) x,
             (\f. RESTRICTION (Sl:(B->bool)->bool)
                    ((f:(B->bool)+(B->real)->int) o INL)) y) o
    (g4:((B->bool)+(B->real)->int)->
        (((B->bool)+(B->real)->int)#((B->bool)+(B->real)->int))) o
    (f3:(((B->bool)+(B->real)->int)->bool)->((B->bool)+(B->real)->int)) o
    (f2:int#((B->bool)->bool)->(((B->bool)+(B->real)->int)->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`prod_module
   (product_module (IMAGE INR (infinite_places(l:B ring)))
     (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))
   (product_module (IMAGE INL (Sl:(B->bool)->bool))
     (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))`;
     `\g z. RESTRICTION (IMAGE INR (infinite_places(l:B ring)))
             (\x. FST z
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv (G:(B->B)group) g) x):int),
           RESTRICTION (IMAGE INL (Sl:(B->bool)->bool))
             (\x. SND z (b (group_inv G g) x):int)`] THEN CONJ_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`product_module W
   (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p))`;
   `\g f. RESTRICTION (W:(B->bool)+(B->real)->bool)
             (\x. (f:(B->bool)+(B->real)->int)
                  ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
                   (group_inv (G:(B->B)group) g) x))`] THEN CONJ_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`quotient_module
   (product_group W (\w:(B->bool)+(B->real). integer_group),
    \n z. group_zpow
      (product_group W (\w:(B->bool)+(B->real). integer_group)) z n)
   (IMAGE (\z. group_zpow (product_group W
              (\w:(B->bool)+(B->real). integer_group)) z (&p))
     (group_carrier (product_group W
                     (\w:(B->bool)+(B->real). integer_group))))`;
     `group_quotient_module_action
   (product_group W (\w:(B->bool)+(B->real). integer_group),
    \n z. group_zpow
      (product_group W (\w:(B->bool)+(B->real). integer_group)) z n)
   (IMAGE (\z. group_zpow (product_group W
              (\w:(B->bool)+(B->real). integer_group)) z (&p))
     (group_carrier (product_group W (\w:(B->bool)+(B->real). integer_group))))
   (\g z. RESTRICTION W (\x. (z:(B->bool)+(B->real)->int)
      ((b:(B->B)->(B->bool)+(B->real)->(B->bool)+(B->real))
       (group_inv (G:(B->B)group) g) x)))`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `prod_module
   (product_module (IMAGE INR (infinite_places(l:B ring)))
     (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))
   (product_module (IMAGE INL (Sl:(B->bool)->bool))
     (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p)))` THEN
     CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `product_module W
   (\x:(B->bool)+(B->real). ring_module(integer_mod_ring p))` THEN
   CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_module
   (product_group W (\w:(B->bool)+(B->real). integer_group),
    \n z. group_zpow
      (product_group W (\w:(B->bool)+(B->real). integer_group)) z n)
   (IMAGE (\z. group_zpow (product_group W
              (\w:(B->bool)+(B->real). integer_group)) z (&p))
     (group_carrier (product_group W
                     (\w:(B->bool)+(B->real). integer_group))))` THEN
     ASM_REWRITE_TAC[]]);
    (DISCH_THEN(X_CHOOSE_THEN
                `ff:int#((B->bool)->bool)->((B->real)->int)#((B->bool)->int)`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
                [MODULE_ISOMORPHISM_GEN] o
    check (fun th -> rand(concl th) =
           `ff:int#((B->bool)->bool)->((B->real)->int)#((B->bool)->int)` &&
      (try fst(dest_const(fst(strip_comb(concl th)))) = "module_isomorphism"
       with Failure _ -> false))) THEN
  REWRITE_TAC[PROD_MODULE_ALT; FST; GROUP_ISOMORPHISM; PROD_GROUP] THEN
  REWRITE_TAC[product_module; ring_module; FST; PRODUCT_GROUP;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
    SUBGOAL_THEN
   `FINITE(cartesian_product (infinite_places(l:B ring))
             (\i:B->real. ring_carrier(integer_mod_ring p)) CROSS
           cartesian_product (Sl:(B->bool)->bool)
             (\i:B->bool. ring_carrier(integer_mod_ring p)))`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_CROSS THEN
    CONJ_TAC THEN
  MATCH_MP_TAC(SMT[CARD_CARTESIAN_PRODUCT]
   `!k (s:K->A->bool). FINITE k /\ (!i. i IN k ==> FINITE(s i))
                       ==> FINITE(cartesian_product k s)`) THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ];
    ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
    check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
       with Failure _ -> false) &&
      can (find_term (fun s -> try fst(dest_var s) = "ff" with Failure
                      _ -> false))
          (concl th))) THEN
    ASM_SIMP_TAC[FINITE_IMAGE_INJ_EQ] THEN
    W(fun (asl,w) ->
    let im = rand(lhand w) in
    let f = rand(rator im) and s = rand im in
    MP_TAC(ISPECL [f; s] FINITE_IMAGE_INJ_EQ)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FINITE_CROSS_EQ] THEN
  MATCH_MP_TAC(TAUT `~a /\ ~b ==> (a \/ b \/ c /\ d ==> d)`) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_0(integer_mod_ring p)` THEN REWRITE_TAC[RING_0];
    MESON_TAC[GROUP_ID]])]);;

let NUMBER_FIELD_S_UNITS_MOD_P_INVARIANTS_TENSOR_DIMENSION = prove
 (`!k l (h:A->B) S Sl p U actU Mu (M:C group#(int->C->C))
    (actM:(B->B)->C->C).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ FINITE S /\
        (!q. q IN S
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})) /\
        Sl = {Q | prime_ideal (ring_of_integers l) Q /\
                  ?q. q IN S /\ IMAGE h q SUBSET Q} /\
        prime p /\ coprime(CARD(group_carrier(galois_group(k,l) h)),p) /\
        U = quotient_module
             (s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n)
             (IMAGE (\x. group_zpow (s_unit_group l Sl) x (&p))
                    (group_carrier(s_unit_group l Sl))) /\
        actU = group_quotient_module_action
                (s_unit_group l Sl,\n x. group_zpow (s_unit_group l Sl) x n)
                (IMAGE (\x. group_zpow (s_unit_group l Sl) x (&p))
                       (group_carrier(s_unit_group l Sl)))
                (\f x. f x) /\
        Mu = (subgroup_generated (s_unit_group l Sl)
                {x | x IN ring_carrier l /\ ring_pow l x p = ring_1 l},
              \n x. group_zpow (s_unit_group l Sl) x n) /\
        group_module (integer_mod_ring p) (galois_group(k,l) h) M actM /\
        FINITE(group_carrier(FST M))
        ==> module_dimension (integer_mod_ring p)
             (subgroup_generated (FST(tensor_module (integer_mod_ring p) (U,M)))
               (group_invariants (galois_group(k,l) h)
                 (tensor_module (integer_mod_ring p) (U,M))
                 (\g. tensor_module_map (integer_mod_ring p) (U,M) (U,M)
                        (actU g) (actM g))),
              SND(tensor_module (integer_mod_ring p) (U,M))) +
            module_dimension (integer_mod_ring p)
             (subgroup_generated (FST M)
                (group_invariants (galois_group(k,l) h) M actM),SND M) =
            module_dimension (integer_mod_ring p)
             (subgroup_generated
               (FST(tensor_module (integer_mod_ring p)
                     (product_module (infinite_places l)
                        (\v. ring_module(integer_mod_ring p)),M)))
               (group_invariants (galois_group(k,l) h)
                 (tensor_module (integer_mod_ring p)
                   (product_module (infinite_places l)
                      (\v. ring_module(integer_mod_ring p)),M))
                 (\g. tensor_module_map (integer_mod_ring p)
                        (product_module (infinite_places l)
                           (\v. ring_module(integer_mod_ring p)),M)
                        (product_module (infinite_places l)
                           (\v. ring_module(integer_mod_ring p)),M)
                        (\z. RESTRICTION (infinite_places l)
                               (\v. z (v o inverse
                                      (group_inv (galois_group(k,l) h) g))))
                        (actM g))),
              SND(tensor_module (integer_mod_ring p)
                   (product_module (infinite_places l)
                      (\v. ring_module(integer_mod_ring p)),M))) +
            module_dimension (integer_mod_ring p)
             (subgroup_generated
               (FST(tensor_module (integer_mod_ring p)
                     (product_module Sl (\Q. ring_module(integer_mod_ring p)),
                      M)))
               (group_invariants (galois_group(k,l) h)
                 (tensor_module (integer_mod_ring p)
                   (product_module Sl (\Q. ring_module(integer_mod_ring p)),M))
                 (\g. tensor_module_map (integer_mod_ring p)
                        (product_module Sl
                           (\Q. ring_module(integer_mod_ring p)),M)
                        (product_module Sl
                           (\Q. ring_module(integer_mod_ring p)),M)
                        (\z. RESTRICTION Sl
                               (\Q. z (IMAGE
                                      (group_inv (galois_group(k,l) h) g) Q)))
                        (actM g))),
              SND(tensor_module (integer_mod_ring p)
                   (product_module Sl (\Q. ring_module(integer_mod_ring p)),
                    M))) +
            module_dimension (integer_mod_ring p)
             (subgroup_generated
               (FST(tensor_module (integer_mod_ring p) (Mu,M)))
               (group_invariants (galois_group(k,l) h)
                 (tensor_module (integer_mod_ring p) (Mu,M))
                 (\g. tensor_module_map (integer_mod_ring p) (Mu,M) (Mu,M)
                        g (actM g))),
              SND(tensor_module (integer_mod_ring p) (Mu,M)))`,
  let mu_tm = `(subgroup_generated (s_unit_group l Sl)
                 {x | x IN ring_carrier l /\
                      ring_pow l x p = ring_1 (l:B ring)},
                \n x. group_zpow (s_unit_group l Sl) x n)`
  and u_tm = `quotient_module
               (s_unit_group l Sl,
                \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)
               (IMAGE (\x. group_zpow (s_unit_group l Sl) x (&p))
                      (group_carrier(s_unit_group l Sl)))`
  and au_tm = `group_quotient_module_action
                (s_unit_group l Sl,
                 \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)
                (IMAGE (\x. group_zpow (s_unit_group l Sl) x (&p))
                       (group_carrier(s_unit_group l Sl)))
                (\f:B->B x:B. f x)`
  and finf_tm = `product_module (infinite_places(l:B ring))
                   (\v:B->real. ring_module(integer_mod_ring p))`
  and afinf_tm = `\g z. RESTRICTION (infinite_places(l:B ring))
                    (\v. (z:(B->real)->int)
                           (v o inverse(group_inv (G:(B->B)group) g)))`
  and fsl_tm = `product_module (Sl:(B->bool)->bool)
                  (\Q:B->bool. ring_module(integer_mod_ring p))`
  and afsl_tm = `\g z. RESTRICTION (Sl:(B->bool)->bool)
                   (\Q. (z:(B->bool)->int)
                          (IMAGE (group_inv (G:(B->B)group) g) Q))`
  and f_tm = `ring_module(integer_mod_ring p)`
  and l_tm = `L:((B->bool)->bool)group#
                (int->((B->bool)->bool)->((B->bool)->bool))`
  and al_tm = `actL:(B->B)->((B->bool)->bool)->((B->bool)->bool)`
  and m_tm = `M:C group#(int->C->C)`
  and am_tm = `actM:(B->B)->C->C` in
  let x1_tm = list_mk_icomb "prod_module" [mu_tm; l_tm]
  and x2_tm = list_mk_icomb "prod_module" [f_tm; l_tm]
  and y2_tm = list_mk_icomb "prod_module" [finf_tm; fsl_tm]
  and ax1_tm =
   `\g:B->B z:B#((B->bool)->bool).
      g (FST z),(actL:(B->B)->((B->bool)->bool)->((B->bool)->bool)) g (SND z)`
  and ax2_tm =
   `\g:B->B z:int#((B->bool)->bool).
      FST z,(actL:(B->B)->((B->bool)->bool)->((B->bool)->bool)) g (SND z)`
  and ay2_tm =
   `\g:B->B z:((B->real)->int)#((B->bool)->int).
      RESTRICTION (infinite_places(l:B ring))
        (\v. FST z (v o inverse(group_inv (G:(B->B)group) g))),
      RESTRICTION (Sl:(B->bool)->bool) (\Q. SND z (IMAGE (group_inv G g) Q))` in
  let prodtac x y ax ay =
    let th = ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
                     x; y; m_tm; ax; ay; am_tm]
      GROUP_INVARIANTS_TENSOR_DIMENSION_PROD_MODULE in
    SUBGOAL_THEN (concl((REWRITE_RULE[ETA_AX] o BETA_RULE)(UNDISCH_ALL th)))
    ASSUME_TAC THENL
     [MP_TAC th THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP];
        REWRITE_TAC[ETA_AX]];
      ALL_TAC]
  and isotac x y ax ay f prods =
    let th = ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
                     x; y; m_tm; ax; ay; am_tm; f]
      GROUP_INVARIANTS_TENSOR_DIMENSION_ISOMORPHIC in
    SUBGOAL_THEN (concl(BETA_RULE(UNDISCH_ALL th))) ASSUME_TAC THENL
     [MP_TAC th THEN ANTS_TAC THENL
       [MAP_EVERY (fun (x1,x2,ax1,ax2) ->
          MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
                         x1; x2; ax1; ax2]
            GROUP_MODULE_PROD_MODULE_GEN)) prods THEN
        ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(ACCEPT_TAC o BETA_RULE)];
      ALL_TAC] in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = v)))
   [`U:(B->bool)group#(int->(B->bool)->(B->bool))`;
    `actU:(B->B)->(B->bool)->(B->bool)`; `Mu:B group#(int->B->B)`] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `Sl:(B->bool)->bool`)) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`;
                `Sl:(B->bool)->bool`; `p:num`; u_tm; au_tm; mu_tm]
    NUMBER_FIELD_S_UNITS_MOD_P_GALOIS_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `L:((B->bool)->bool) group#(int->((B->bool)->bool)->((B->bool)->bool))`
   (X_CHOOSE_THEN `actL:(B->B)->((B->bool)->bool)->((B->bool)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `f1:B#((B->bool)->bool)->(B->bool)` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN
        `f2:int#((B->bool)->bool)->((B->real)->int)#((B->bool)->int)`
          STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `field(integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`]
    NUMBER_FIELD_PRIMES_ABOVE_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN Sl
        ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0(l:B ring)})`
  ASSUME_TAC THENL
   [EXPAND_TAC "Sl" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `q:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Sl:(B->bool)->bool`]
    GROUP_MODULE_S_UNIT_GROUP_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `G:(B->B)group`;
                 `(s_unit_group l Sl,
                   \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                 `\f:B->B x:B. f x`] GROUP_MODULE_REDUCTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_submodule integer_ring G
     (s_unit_group l Sl,\n x. group_zpow (s_unit_group (l:B ring) Sl) x n)
     (\f:B->B x:B. f x)
     {x | x IN ring_carrier l /\ ring_pow l x p = ring_1 l}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                   `(s_unit_group l Sl,
                     \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                   `(s_unit_group l Sl,
                     \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                   `\f:B->B x:B. f x`; `\f:B->B x:B. f x`;
                   `\x:B. group_zpow (s_unit_group (l:B ring) Sl) x (&p)`]
      GROUP_SUBMODULE_KERNEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                     `(s_unit_group l Sl,
                       \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                     `\f:B->B x:B. f x`; `&p:int`]
        GROUP_MODULE_HOMOMORPHISM_SMUL) THEN
      ASM_REWRITE_TAC[SND; INTEGER_RING; IN_UNIV];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[group_kernel; FST; EXTENSION; IN_ELIM_THM;
                GROUP_NPOW; S_UNIT_GROUP_POW] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(SPEC_ALL
      (MATCH_MP S_UNIT_GROUP th)))]) o check
      (fun th -> concl th = `number_field(l:B ring)`)) THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `(x:B) IN group_carrier(s_unit_group l Sl)`)) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP S_UNIT_GROUP th])
        o check (fun th -> concl th = `number_field(l:B ring)`)) THEN
      SIMP_TAC[IN_ELIM_THM];
      MP_TAC(ISPECL [`l:B ring`; `Sl:(B->bool)->bool`; `x:B`; `p:num`]
        NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT) THEN
      ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP o
              check (fun th ->
    can (find_term ((=) `ring_pow (l:B ring)`)) (concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = "group_submodule"
     with Failure _ -> false))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  MP_TAC(ISPECL [`s_unit_group (l:B ring) Sl`;
                 `{x | x IN ring_carrier l /\ ring_pow l x p = ring_1
                   (l:B ring)}`]
    CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_module (integer_mod_ring p) G
     (subgroup_generated (s_unit_group l Sl)
       {x | x IN ring_carrier l /\ ring_pow l x p = ring_1 (l:B ring)},
      \n x. group_zpow (s_unit_group l Sl) x n)
     (\f:B->B x:B. f x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_INTEGER_MOD_RING_KILLED THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                   `(s_unit_group l Sl,
                     \n x. group_zpow (s_unit_group (l:B ring) Sl) x n)`;
                   `\f:B->B x:B. f x`;
                   `{x | x IN ring_carrier l /\ ring_pow l x p = ring_1
                     (l:B ring)}`]
      GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; IN_ELIM_THM; GROUP_NPOW;
                S_UNIT_GROUP_POW] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(SPEC_ALL
      (MATCH_MP S_UNIT_GROUP th)))]) o check
      (fun th -> concl th = `number_field(l:B ring)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {x | x IN ring_carrier l /\ ring_pow l x p = ring_1 (l:B ring)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x | x IN ring_carrier l /\
                     ?n. 1 <= n /\ ring_pow l x n = ring_1 (l:B ring)}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_ROOTS_OF_UNITY_FINITE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GALOIS_GROUP_ACTION_INFINITE_PLACES)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_action G (Sl:(B->bool)->bool) IMAGE` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN EXISTS_TAC `(:B->bool)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP_ACTION]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
                 `infinite_places(l:B ring)`;
                 `\f:B->B w:B->real. w o inverse f`;
                 `ring_module(integer_mod_ring p)`; `\g:B->B x:int. x`]
    GROUP_MODULE_PERMUTATION_MODULE) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_RING_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`;
                 `Sl:(B->bool)->bool`; `IMAGE:(B->B)->(B->bool)->(B->bool)`;
                 `ring_module(integer_mod_ring p)`; `\g:B->B x:int. x`]
    GROUP_MODULE_PERMUTATION_MODULE) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_RING_MODULE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_module (integer_mod_ring p) (G:(B->B)group)
      (ring_module(integer_mod_ring p)) (\g:B->B x:int. x)`
  ASSUME_TAC THENL
   [SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_RING_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(integer_mod_ring p)) /\
    FINITE(group_carrier(FST(product_module (infinite_places(l:B ring))
              (\v:B->real. ring_module(integer_mod_ring p))))) /\
    FINITE(group_carrier(FST(product_module (Sl:(B->bool)->bool)
              (\Q:B->bool. ring_module(integer_mod_ring p)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN
    REWRITE_TAC[product_module; FST; PRODUCT_GROUP; ring_module;
                RING_ADDITIVE_GROUP] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(SMT[CARD_CARTESIAN_PRODUCT]
     `!k (s:K->A->bool). FINITE k /\ (!i. i IN k ==> FINITE(s i))
                         ==> FINITE(cartesian_product k s)`) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ;
                 FINITE_INFINITE_PLACES];
    ALL_TAC] THEN
  prodtac mu_tm l_tm `\f:B->B x:B. f x` al_tm THEN
  prodtac f_tm l_tm `\g:B->B x:int. x` al_tm THEN
  prodtac finf_tm fsl_tm afinf_tm afsl_tm THEN
  isotac x1_tm u_tm ax1_tm au_tm `f1:B#((B->bool)->bool)->(B->bool)`
    [mu_tm,l_tm,`\f:B->B x:B. f x`,al_tm] THEN
  isotac x2_tm y2_tm ax2_tm ay2_tm
    `f2:int#((B->bool)->bool)->((B->real)->int)#((B->bool)->int)`
    [f_tm,l_tm,`\g:B->B x:int. x`,al_tm; finf_tm,fsl_tm,afinf_tm,afsl_tm] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(B->B)group`; m_tm; am_tm]
    GROUP_INVARIANTS_TENSOR_DIMENSION_RING_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "module_dimension"))
      (lhs(concl th))))) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN ARITH_TAC);;
