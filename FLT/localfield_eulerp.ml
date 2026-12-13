(* ========================================================================= *)
(* Euler characteristics of p-adic Galois modules in the residue             *)
(* characteristic (CFT_LOCAL_EULER_P). For K finite over Q_q and M a finite  *)
(* discrete module over a finite field of characteristic q, the route is     *)
(* Tate's reduction (Serre, Galois Cohomology, II.5.7;                       *)
(* Neukirch-Schmidt-Wingberg, Cohomology of Number Fields, 7.3): the defect  *)
(* e(M) = h^0 - h^1 + h^2 + [K:Q_q] dim M is additive on short exact         *)
(* sequences and vanishes on modules coinduced from cyclic subgroups of      *)
(* order prime to q of a finite quotient of G_K, where the tame case is      *)
(* computed from Kummer theory and the units modulo q-th powers, so e = 0 by *)
(* ADDITIVE_ON_GROUP_MODULES_EQ_0_CYCLIC_COINDUCED (FLT/tatereduction.ml).   *)
(*                                                                           *)
(* Section 1 is generic. Along a nine-term exact sequence of                 *)
(* finite-dimensional modules over a field, injective at the start and onto  *)
(* at the end, the alternating sum of the dimensions vanishes                *)
(* (MODULE_EXACTNESS_DIMENSION_NINE), so h^0 - h^1 + h^2 is additive on a    *)
(* short exact sequence of discrete modules whose H^i (i <= 2) are finite    *)
(* and whose H^2 is right exact                                              *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_EULER_CHARACTERISTIC_ADDITIVE). For U closed *)
(* normal in G acting trivially on a finite module W, H^n(U,X (x) W) is      *)
(* isomorphic to H^n(U,X) (x) W, compatibly with the conjugation actions of  *)
(* G (GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_TENSOR). For G acting through a    *)
(* finite quotient whose order is invertible in the field r, the invariants  *)
(* of the dual module have the dimension of the invariants                   *)
(* (GROUP_INVARIANTS_DUAL_MODULE_DIMENSION). Section 1 also has the generic  *)
(* lemmas of the later sections, on group modules (the descent of a module   *)
(* along an epimorphism whose kernel acts trivially, twists by characters,   *)
(* pullbacks of homomorphisms, the dimension of coinduced modules and of     *)
(* modules over subfields of finite fields) and on continuous cohomology     *)
(* (discreteness of twists and pullbacks, H^1 of G as the invariants of H^1  *)
(* of an open normal subgroup of index invertible in the field, the          *)
(* conjugation actions, and the dimensions of the cohomology of isomorphic   *)
(* modules).                                                                 *)
(*                                                                           *)
(* Section 2 shows that H^0, H^1 and H^2 of a finite discrete module over    *)
(* any finite field are finite (PADIC_GALOIS_COHOMOLOGY_FINITE), with        *)
(* Mazur's lemma for H^1 since G_K satisfies the p-finiteness condition for  *)
(* every prime p (PADIC_GALOIS_P_FINITENESS_CONDITION), and local duality    *)
(* for H^2. Section 3 shows that an open subgroup S of G_K is the absolute   *)
(* Galois group of its fixed field K_S, with the subspace topology, and that *)
(* [K_S:Q_q] = [K:Q_q] [G_K:S] (PADIC_GALOIS_OPEN_SUBGROUP_FIXED_FIELD).     *)
(*                                                                           *)
(* Section 4 is Kummer theory at a finite Galois level L of K that contains  *)
(* the q-th roots of unity mu_q: L^x/L^xq is isomorphic to                   *)
(* H^1(Gal(c/L),F_q(1)), with G_K acting on L^x through its restriction to L *)
(* and on H^1 by conjugation (PADIC_LEVEL_KUMMER_COHOMOLOGY_1). The pieces   *)
(* are the Kummer connecting map                                             *)
(* (GROUP_CONTINUOUS_KUMMER_CONNECTING_EPIMORPHISM), the unit group of a     *)
(* level as a Galois module (GROUP_MODULE_GALOIS_LEVEL_UNIT_GROUP), and mu_q *)
(* as F_q(1) (KUMMER_ROOTS_CYCLOTOMIC_MODULE_ISOMORPHISM: a group            *)
(* isomorphism between cyclic groups of order q is equivariant), with        *)
(* KUMMER_ROOTS_UNIT_GROUP_EQ and CYCLOTOMIC_CHARACTER_SUBFIELD for the      *)
(* roots of unity of a subfield.                                             *)
(*                                                                           *)
(* Section 5 counts the units modulo q-th powers U of a Galois extension of  *)
(* a complete discrete valuation ring, of degree prime to q: for a finite    *)
(* F_q[D]-module M, dim (U (x) M)^D = dim M^D + dim (mu_q (x) M)^D + d dim   *)
(* M, where q^d is the size of the residue ring modulo q                     *)
(* (DVR_UNITS_MOD_P_INVARIANTS_TENSOR_DIMENSION). For the integers of K, d   *)
(* = [K:Q_q] (PADIC_FINITE_EXTENSION_INTEGERS_MOD_P).                        *)
(*                                                                           *)
(* Section 6 is the tame case (PADIC_GALOIS_TAME_EULER_CHARACTERISTIC): if a *)
(* finite Galois level L of K contains mu_q, [L:K] is prime to q and         *)
(* Gal(c/L) acts trivially on M, then h^1 = h^0(M) + h^0(M(-1)) + [K:Q_q]    *)
(* dim M and e(M) = 0. H^1(G_K,M) is the invariants of H^1(Gal(c/L),M),      *)
(* which is (L^x/L^xq) (x) M(-1) by Section 4 and                            *)
(* GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_TENSOR; Section 5 at L (the integers  *)
(* of L by PADIC_FINITE_GALOIS_COMPLETE_DVR) counts its invariants, and      *)
(* local duality gives h^2 = h^0(M(-1)).                                     *)
(*                                                                           *)
(* Section 7 is the reduction. The defect is additive on short exact         *)
(* sequences (PADIC_GALOIS_EULER_DEFECT_ADDITIVE, by                         *)
(* GROUP_CONTINUOUS_COHOMOLOGY_EULER_CHARACTERISTIC_ADDITIVE, Section 2 and  *)
(* the right exactness of H^2), invariant under isomorphisms                 *)
(* (PADIC_GALOIS_EULER_DEFECT_ISOMORPHIC), and 0 on the module coinduced     *)
(* from an open subgroup S that contains Gal(c/L) for a level L containing   *)
(* mu_q, when the image of S in Gal(L/K) has order prime to q                *)
(* (PADIC_GALOIS_EULER_DEFECT_COINDUCED: Shapiro's lemma, the tame case over *)
(* the fixed field K_S of S, and [K_S:Q_q] = [K:Q_q] [G_K:S]). For a finite  *)
(* M, a level L containing mu_q on which Gal(c/L) acts trivially makes M the *)
(* pullback of a finite Gal(L/K)-module, and the defect of pullbacks         *)
(* satisfies the two hypotheses of tatereduction's                           *)
(* ADDITIVE_ON_GROUP_MODULES_EQ_0_CYCLIC_COINDUCED, so e(M) = 0              *)
(* (PADIC_GALOIS_EULER_CHARACTERISTIC_P). Restriction of scalars to F_q      *)
(* gives CFT_LOCAL_EULER_P for modules over any finite field of              *)
(* characteristic q.                                                         *)
(*                                                                           *)
(* Needs: FLT/sunitgalois.ml, for these lemmas of the files it adds to the   *)
(* closure: from FLT/tatereduction.ml, which is in its closure,              *)
(* FINITE_QUOTIENT_GROUP_EPIMORPHIC_IMAGE,                                   *)
(* ADDITIVE_ON_GROUP_MODULES_EQ_0_CYCLIC_COINDUCED and                       *)
(* GROUP_MODULE_ISOMORPHIC_NUM_COPY. Two proofs carry proof-local copies of  *)
(* lemmas: PADIC_GALOIS_TAME_EULER_CHARACTERISTIC has                        *)
(* GROUP_CONTINUOUS_COHOMOLOGY_0_DIMENSION_FINITE (h0dim,                    *)
(* FLT/contcohomology.ml), and PADIC_GALOIS_EULER_CHARACTERISTIC_P has       *)
(* GROUP_COINDUCED_INFLATION_ISOMORPHISM (coinfl,                            *)
(* Library/group_cohomology.ml). OPEN_IN_DISCRETE_GROUP_MODULE_KERNEL is     *)
(* FLT/contcohomology.ml's.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 41 theorems of this file are kept.  *)

needs "FLT/localfield_duality.ml";;
needs "Library/representations.ml";;
needs "FLT/pfiniteness.ml";;
needs "FLT/sunitgalois.ml";;

(* ------------------------------------------------------------------------- *)
(* Euler characteristics. Exactness along the nine-term long exact sequence  *)
(* of H^0, H^1, H^2 (GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE), with  *)
(* H^2 onto at the end, gives the additivity of h^0 - h^1 + h^2 through      *)
(* MODULE_EXACTNESS_DIMENSION at the seven interior points and               *)
(* MODULE_DIMENSION_KERNEL_IMAGE at the start.                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_EXACTNESS_DIMENSION_NINE = prove
 (`!(r:A ring) (A1:X1 group#(A->X1->X1)) (A2:X2 group#(A->X2->X2))
   (A3:X3 group#(A->X3->X3))
    (A4:X4 group#(A->X4->X4)) (A5:X5 group#(A->X5->X5))
      (A6:X6 group#(A->X6->X6))
    (A7:X7 group#(A->X7->X7)) (A8:X8 group#(A->X8->X8))
      (A9:X9 group#(A->X9->X9))
    f1 f2 f3 f4 f5 f6 f7 f8.
     field r /\
     module r A1 /\ module r A2 /\ module r A3 /\ module r A4 /\ module r A5 /\
     module r A6 /\ module r A7 /\ module r A8 /\ module r A9 /\
     finitely_generated_module r A1 /\ finitely_generated_module r A2 /\
     finitely_generated_module r A3 /\ finitely_generated_module r A4 /\
     finitely_generated_module r A5 /\ finitely_generated_module r A6 /\
     finitely_generated_module r A7 /\ finitely_generated_module r A8 /\
     finitely_generated_module r A9 /\
     module_monomorphism r (A1,A2) f1 /\
     module_exactness r (A1,A2,A3) (f1,f2) /\ module_exactness r
       (A2,A3,A4) (f2,f3) /\
     module_exactness r (A3,A4,A5) (f3,f4) /\ module_exactness r
       (A4,A5,A6) (f4,f5) /\
     module_exactness r (A5,A6,A7) (f5,f6) /\ module_exactness r
       (A6,A7,A8) (f6,f7) /\
     module_exactness r (A7,A8,A9) (f7,f8) /\
     IMAGE f8 (group_carrier(FST A8)) = group_carrier(FST A9)
     ==> &(module_dimension r A1) - &(module_dimension r A2) +
       &(module_dimension r A3) -
         &(module_dimension r A4) + &(module_dimension r A5) -
           &(module_dimension r A6) +
         &(module_dimension r A7) - &(module_dimension r A8) +
           &(module_dimension r A9):int = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `A1:X1 group#(A->X1->X1)`;
                 `A2:X2 group#(A->X2->X2)`; `A3:X3 group#(A->X3->X3)`;
                 `f1:X1->X2`; `f2:X2->X3`] MODULE_EXACTNESS_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `A2:X2 group#(A->X2->X2)`;
                 `A3:X3 group#(A->X3->X3)`; `A4:X4 group#(A->X4->X4)`;
                 `f2:X2->X3`; `f3:X3->X4`] MODULE_EXACTNESS_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `A3:X3 group#(A->X3->X3)`;
                 `A4:X4 group#(A->X4->X4)`; `A5:X5 group#(A->X5->X5)`;
                 `f3:X3->X4`; `f4:X4->X5`] MODULE_EXACTNESS_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `A4:X4 group#(A->X4->X4)`;
                 `A5:X5 group#(A->X5->X5)`; `A6:X6 group#(A->X6->X6)`;
                 `f4:X4->X5`; `f5:X5->X6`] MODULE_EXACTNESS_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `A5:X5 group#(A->X5->X5)`;
                 `A6:X6 group#(A->X6->X6)`; `A7:X7 group#(A->X7->X7)`;
                 `f5:X5->X6`; `f6:X6->X7`] MODULE_EXACTNESS_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `A6:X6 group#(A->X6->X6)`;
                 `A7:X7 group#(A->X7->X7)`; `A8:X8 group#(A->X8->X8)`;
                 `f6:X6->X7`; `f7:X7->X8`] MODULE_EXACTNESS_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `A7:X7 group#(A->X7->X7)`;
                 `A8:X8 group#(A->X8->X8)`; `A9:X9 group#(A->X9->X9)`;
                 `f7:X7->X8`; `f8:X8->X9`] MODULE_EXACTNESS_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the start: f1 is injective, so its image has the dimension of A1 *)
  SUBGOAL_THEN `module_dimension r
                (subgroup_generated (FST(A2:X2 group#(A->X2->X2)))
                  (group_image (FST(A1:X1 group#(A->X1->X1)),FST A2)
                   f1),SND A2) =
                module_dimension (r:A ring) A1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(A1:X1 group#(A->X1->X1))`;
                   `SND(A1:X1 group#(A->X1->X1))`;
                   `FST(A2:X2 group#(A->X2->X2))`;
                   `SND(A2:X2 group#(A->X2->X2))`; `f1:X1->X2`]
      MODULE_DIMENSION_KERNEL_IMAGE) THEN
    REWRITE_TAC[PAIR] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [MODULE_MONOMORPHISM_GEN]); STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `(subgroup_generated (FST(A1:X1 group#(A->X1->X1)))
                     (group_kernel (FST A1,FST(A2:X2 group#(A->X2->X2)))
                      f1),SND A1)`]
      MODULE_DIMENSION_TRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FST] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SUBMODULE THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[PAIR];
          MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN EXISTS_TAC
            `SND(A2:X2 group#(A->X2->X2))` THEN
          ASM_REWRITE_TAC[PAIR] THEN
          FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                      [MODULE_MONOMORPHISM_GEN])];
        MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
        REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `x:X1` THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN]) THEN
        DISCH_THEN(MP_TAC o SPECL
                   [`x:X1`; `group_id(FST(A1:X1 group#(A->X1->X1)))`] o
                   CONJUNCT2) THEN
        ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
                    [group_homomorphism] o
          MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1 o
          GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN])];
      STRIP_TAC] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the end: f8 is onto *)
  SUBGOAL_THEN `module_dimension r
                (subgroup_generated (FST(A9:X9 group#(A->X9->X9)))
                  (group_image (FST(A8:X8 group#(A->X8->X8)),FST A9)
                   f8),SND A9) =
                module_dimension (r:A ring) A9` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_image; SUBGROUP_GENERATED_GROUP_CARRIER; PAIR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cohomology of U with coefficients in X (x) W when U acts trivially on W.  *)
(* The map f = tensor_lift of (x,w) |-> H^n(a |-> a (x) w)(x) is equivariant *)
(* for the conjugation actions by the functoriality of compatible maps       *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE), and bijective: for  *)
(* a basis b of W with coordinate maps pi_i, y |-> sum_i H^n(pi_i)(y) (x) i  *)
(* is an inverse (MODULE_TENSOR_BASIS_EXPANSION, and                         *)
(* GROUP_CONTINUOUS_COHOMOLOGY_MAP_GROUP_SUM for the cohomology maps of      *)
(* sums). The tensor product of discrete modules is discrete                 *)
(* (DISCRETE_GROUP_MODULE_TENSOR_MODULE).                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_TENSOR_MODULE_MAP_PURE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u v x y.
        module r M /\ module r N /\
        module_homomorphism r (M,M) u /\ module_homomorphism r (N,N) v /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
        ==> tensor_module_map r (M,N) (M,N) u v (module_tensor r (M,N) x y) =
            module_tensor r (M,N) (u x) (v y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`;
                 `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
                 `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
                 `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
                 `u:B->B`; `v:C->C`] TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[]);;

let DISCRETE_GROUP_MODULE_TENSOR_MODULE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) act'.
        topological_group G top /\
        discrete_group_module r G top M act /\
        discrete_group_module r G top N act'
        ==> discrete_group_module r G top (tensor_module r (M,N))
             (\g. tensor_module_map r (M,N) (M,N) (act g) (act' g))`,
  let is_mh th =
    can (find_term (fun t -> is_const t && name_of t = "module_homomorphism"))
        (concl th) in
  let is_helper th =
    let c = concl th in
    is_forall c && length(fst(strip_forall c)) = 2 &&
    can (find_term (fun t -> is_const t && name_of t = "open_in")) c in
  let stab_tac w = FIRST_ASSUM(MATCH_MP_TAC o check is_helper) THEN
                   EXISTS_TAC w in
  let mhg_tac =
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:K) IN group_carrier G`) o
                SPEC `g:K` o check is_mh) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
    ASM_SIMP_TAC[] in
  let xwsmul =
    let th = ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                     `N:C group#(A->C->C)`] MODULE_TENSOR_MODULE in
    MATCH_MP MODULE_SMUL (SUBS [SYM(ISPEC (rand(concl th)) PAIR)] th) in
  REPEAT GEN_TAC THEN REWRITE_TAC[discrete_group_module] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`]
    GROUP_MODULE_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module r (M:B group#(A->B->B)) /\ module r (N:C group#(A->C->C))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(tensor_module r (M:B group#(A->B->B),
                                       N:C group#(A->C->C)))) SUBSET
    {z | z IN group_carrier(FST(tensor_module r (M,N))) /\
             open_in top
              (group_stabilizer G
                (\g. tensor_module_map r (M,N) (M,N)
                       ((act:K->B->B) g) ((act':K->C->C) g)) z)}`
  MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`;
                 `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`]
    MODULE_SPAN_MODULE_TENSOR) THEN
  REWRITE_TAC[PAIR] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV) [SYM th]) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN REWRITE_TAC[PAIR] THEN
  SUBGOAL_THEN
   `!z w. z IN group_carrier(FST(tensor_module r (M:B group#(A->B->B),
                                                  N:C group#(A->C->C)))) /\
          open_in top w /\ group_id G IN w /\
          w SUBSET group_stabilizer G
                (\g. tensor_module_map r (M,N) (M,N)
                       ((act:K->B->B) g) ((act':K->C->C) g)) z
          ==> open_in top (group_stabilizer G
                (\g. tensor_module_map r (M,N) (M,N)
                       ((act:K->B->B) g) ((act':K->C->C) g)) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `w:K->bool`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `group_carrier(FST(tensor_module r (M:B group#(A->B->B),
                                                   N:C group#(A->C->C))))` THEN
    ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = group_carrier(G:K group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism r
             (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)),
              tensor_module r (M,N))
             (tensor_module_map r (M,N) (M,N)
                ((act:K->B->B) g) ((act':K->C->C) g))`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier G
         ==> tensor_module_map r (M,N) (M,N)
              ((act:K->B->B) g) ((act':K->C->C) g)
              (group_id(FST(tensor_module r (M:B group#(A->B->B),
                                             N:C group#(A->C->C))))) =
             group_id(FST(tensor_module r (M,N)))) /\
    (!g x. g IN group_carrier G /\
           x IN group_carrier(FST(tensor_module r (M,N)))
           ==> tensor_module_map r (M,N) (M,N) (act g) (act' g)
                (group_inv (FST(tensor_module r (M,N))) x) =
               group_inv (FST(tensor_module r (M,N)))
                (tensor_module_map r (M,N) (M,N) (act g) (act' g) x)) /\
    (!g x y. g IN group_carrier G /\
             x IN group_carrier(FST(tensor_module r (M,N))) /\
             y IN group_carrier(FST(tensor_module r (M,N)))
             ==> tensor_module_map r (M,N) (M,N) (act g) (act' g)
                  (group_mul (FST(tensor_module r (M,N))) x y) =
                 group_mul (FST(tensor_module r (M,N)))
                  (tensor_module_map r (M,N) (M,N) (act g) (act' g) x)
                  (tensor_module_map r (M,N) (M,N) (act g) (act' g) y)) /\
    (!g a x. g IN group_carrier G /\ a IN ring_carrier r /\
             x IN group_carrier(FST(tensor_module r (M,N)))
             ==> tensor_module_map r (M,N) (M,N) (act g) (act' g)
                  (SND(tensor_module r (M,N)) a x) =
                 SND(tensor_module r (M,N)) a
                  (tensor_module_map r (M,N) (M,N) (act g) (act' g) x)) /\
    (!x. x IN group_carrier(FST(tensor_module r (M,N)))
         ==> tensor_module_map r (M,N) (M,N)
              (act(group_id G)) (act'(group_id G)) x = x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [mhg_tac; mhg_tac; mhg_tac; mhg_tac;
      UNDISCH_TAC
       `group_module r G
         (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))
         (\g. tensor_module_map r (M,N) (M,N)
                ((act:K->B->B) g) ((act':K->C->C) g))` THEN
      REWRITE_TAC[group_module; group_action] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)) =
      (FST(tensor_module r (M,N)),SND(tensor_module r (M,N)))`
    (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
    [REWRITE_TAC[PAIR]; ALL_TAC] THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[GROUP_ID];
     stab_tac `group_carrier(G:K group)` THEN REWRITE_TAC[GROUP_ID] THEN
     REPEAT CONJ_TAC THENL
      [UNDISCH_TAC `topspace top = group_carrier(G:K group)` THEN
       DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[OPEN_IN_TOPSPACE];
       REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN
       X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
     X_GEN_TAC `x:(B#C->A)->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
      [ASM_SIMP_TAC[GROUP_INV];
       stab_tac `group_stabilizer G (\g. tensor_module_map r (M,N) (M,N)
                   ((act:K->B->B) g) ((act':K->C->C) g))
                   (x:(B#C->A)->bool)` THEN
       ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THENL
        [REWRITE_TAC[group_stabilizer; IN_ELIM_THM; GROUP_ID] THEN
         ASM_SIMP_TAC[];
         REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN
         X_GEN_TAC `g:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]];
     MAP_EVERY X_GEN_TAC [`x:(B#C->A)->bool`; `y:(B#C->A)->bool`] THEN
     STRIP_TAC THEN CONJ_TAC THENL
      [ASM_SIMP_TAC[GROUP_MUL];
       stab_tac `group_stabilizer G (\g. tensor_module_map r (M,N) (M,N)
                   ((act:K->B->B) g) ((act':K->C->C) g))
                   (x:(B#C->A)->bool) INTER
                 group_stabilizer G (\g. tensor_module_map r (M,N) (M,N)
                   ((act:K->B->B) g) ((act':K->C->C) g))
                   (y:(B#C->A)->bool)` THEN
       ASM_SIMP_TAC[GROUP_MUL; OPEN_IN_INTER] THEN CONJ_TAC THENL
        [REWRITE_TAC[group_stabilizer; IN_ELIM_THM; GROUP_ID; IN_INTER] THEN
         ASM_SIMP_TAC[];
         REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM; IN_INTER] THEN
         X_GEN_TAC `g:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]];
     MAP_EVERY X_GEN_TAC [`a:A`; `x:(B#C->A)->bool`] THEN STRIP_TAC THEN
     CONJ_TAC THENL
      [ASM_SIMP_TAC[xwsmul];
       stab_tac `group_stabilizer G (\g. tensor_module_map r (M,N) (M,N)
                   ((act:K->B->B) g) ((act':K->C->C) g))
                   (x:(B#C->A)->bool)` THEN
       ASM_SIMP_TAC[xwsmul] THEN CONJ_TAC THENL
        [REWRITE_TAC[group_stabilizer; IN_ELIM_THM; GROUP_ID] THEN
         ASM_SIMP_TAC[];
         REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN
         X_GEN_TAC `g:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `z:(B#C->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  stab_tac `group_stabilizer G (act:K->B->B) x INTER
            group_stabilizer G (act':K->C->C) y` THEN
  ASM_SIMP_TAC[OPEN_IN_INTER] THEN
  UNDISCH_TAC
   `(z:(B#C->A)->bool) IN
    group_carrier(FST(tensor_module r (M:B group#(A->B->B),
                                       N:C group#(A->C->C))))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_action G (group_carrier(FST(M:B group#(A->B->B)))) (act:K->B->B) /\
    group_action G (group_carrier(FST(N:C group#(A->C->C)))) (act':K->C->C) /\
    (!g. g IN group_carrier G ==> module_homomorphism r (M,M) (act g)) /\
    (!g. g IN group_carrier G ==> module_homomorphism r (N,N) (act' g))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_stabilizer; IN_INTER; IN_ELIM_THM; GROUP_ID] THEN
    ASM_SMT_TAC[group_action];
    REWRITE_TAC[SUBSET; group_stabilizer; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `g:K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                   `(act:K->B->B) g`; `(act':K->C->C) g`; `x:B`; `y:C`]
      MODULE_TENSOR_MODULE_MAP_PURE) THEN
    ASM_SIMP_TAC[]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_MAP_GROUP_MUL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (N:C group#(A->C->C)) (act':K->C->C) u1 u2 n x.
        profinite_group G top /\
        discrete_group_module r G top M act /\
        discrete_group_module r G top N act' /\
        group_module_homomorphism r G (M,N) (act,act') u1 /\
        group_module_homomorphism r G (M,N) (act,act') u2 /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> group_continuous_cohomology_map G top N act' n
              (\y. group_mul (FST N) (u1 y) (u2 y)) x =
            group_mul (FST(group_continuous_cohomology G top N act' n))
              (group_continuous_cohomology_map G top N act' n u1 x)
              (group_continuous_cohomology_map G top N act' n u2 x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module_homomorphism (r:A ring) (G:K group)
      (M:B group#(A->B->B),N:C group#(A->C->C)) (act:K->B->B,act':K->C->C)
      (\y. group_mul (FST N) ((u1:B->C) y) ((u2:B->C) y))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
    REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL_GEN THEN
      ASM_SMT_TAC[discrete_group_module; group_module];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `module_homomorphism (r:A ring) (N:C group#(A->C->C),N)
          ((act':K->C->C) g)`
      MP_TAC THENL [ASM_SMT_TAC[discrete_group_module; group_module];
                    ALL_TAC] THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `x IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
                            (M:B group#(A->B->B)) (act:K->B->B) n))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `N:C group#(A->C->C)`; `act':K->C->C`; t; `n:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
   [`u1:B->C`; `u2:B->C`;
    `\y. group_mul (FST(N:C group#(A->C->C))) ((u1:B->C) y) ((u2:B->C) y)`] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `N:C group#(A->C->C)`; `act':K->C->C`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`group_cochain_map G n (u1:B->C) (c:(num->K)->B)`;
     `group_cochain_map G n (u2:B->C) (c:(num->K)->B)`] o CONJUNCT1) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_CONTINUOUS_COCHAIN_MAP_COCYCLES THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
    ASM_SMT_TAC[discrete_group_module];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[group_cochain_map; group_cochains; SUBGROUP_GENERATED;
              PRODUCT_GROUP] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION]);;

let MODULE_TENSOR_BASIS_EXPANSION = prove
 (`!r (P:B group#(A->B->B)) (W:C group#(A->C->C)) (b:C->bool) c p w.
        module r P /\ module r W /\ FINITE b /\
        b SUBSET group_carrier(FST W) /\
        (!i. i IN b ==> c i IN ring_carrier r) /\
        w = group_sum (FST W) b (\i. SND W (c i) i) /\
        p IN group_carrier(FST P)
        ==> module_tensor r (P,W) p w =
            group_sum (FST(tensor_module r (P,W))) b
             (\i. module_tensor r (P,W) (SND P (c i) p) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group#(A->B->B)`; `W:C group#(A->C->C)`]
    MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`FST(W:C group#(A->C->C))`;
                 `FST(tensor_module r (P:B group#(A->B->B),
                                       W:C group#(A->C->C)))`;
                 `module_tensor r (P:B group#(A->B->B),W:C group#(A->C->C)) p`;
                 `b:C->bool`; `\i:C. SND (W:C group#(A->C->C)) ((c:C->A) i) i`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN];
      MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN; MODULE_TENSOR_MODULE];
      FIRST_ASSUM(ACCEPT_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN);
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `b:C->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `i:C` THEN DISCH_TAC THEN BETA_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN o check (fun th ->
        concl th = `module r (W:C group#(A->C->C))`)) THEN
      ASM SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group#(A->B->B)`; `W:C group#(A->C->C)`]
    MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i:C) IN group_carrier(FST(W:C group#(A->C->C)))` ASSUME_TAC
  THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_MAP_GROUP_SUM = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (N:C group#(A->C->C)) (act':K->C->C) (u:I->B->C) n x s.
        profinite_group G top /\
        discrete_group_module r G top M act /\
        discrete_group_module r G top N act' /\
        FINITE s /\
        (!i. i IN s
             ==> group_module_homomorphism r G (M,N) (act,act') (u i)) /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> group_module_homomorphism r G (M,N) (act,act')
              (\y. group_sum (FST N) s (\i. u i y)) /\
            group_continuous_cohomology_map G top N act' n
              (\y. group_sum (FST N) s (\i. u i y)) x =
            group_sum (FST(group_continuous_cohomology G top N act' n)) s
              (\i. group_continuous_cohomology_map G top N act' n (u i) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  SUBGOAL_THEN
   `group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\
    group_module r G (N:C group#(A->C->C)) (act':K->C->C) /\
    module r M /\ module r N /\
    module r (group_continuous_cohomology G (top:K topology) N act' n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module;
                  MODULE_GROUP_CONTINUOUS_COHOMOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism (r:A ring) (G:K group)
      (M:B group#(A->B->B),N:C group#(A->C->C)) (act:K->B->B,act':K->C->C)
      (\y:B. group_id(FST(N:C group#(A->C->C))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_ZERO] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `module_homomorphism (r:A ring) (N:C group#(A->C->C),N)
                    ((act':K->C->C) g)` MP_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SIMP_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; NOT_IN_EMPTY] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `N:C group#(A->C->C)`; `act':K->C->C`;
                   `\y:B. group_id(FST(N:C group#(A->C->C)))`;
                   `\y:B. group_id(FST(N:C group#(A->C->C)))`; `n:num`;
                   `x:((num->K)->B)->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_GROUP_MUL) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `N:C group#(A->C->C)`; `act':K->C->C`;
                   `\y:B. group_id(FST(N:C group#(A->C->C)))`; `n:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`group_continuous_cohomology_map G (top:K topology)
               (N:C group#(A->C->C)) (act':K->C->C) n
               (\y:B. group_id(FST N)) x`,
             `h:((num->K)->C)->bool`) THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_MUL_LCANCEL_IMP THEN
    EXISTS_TAC `FST(group_continuous_cohomology G (top:K topology)
                     (N:C group#(A->C->C)) (act':K->C->C) n)` THEN
    EXISTS_TAC `h:((num->K)->C)->bool` THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th))));
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i0:I`; `t:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN DISCH_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(M:B group#(A->B->B)))
        ==> group_sum (FST(N:C group#(A->C->C))) (i0 INSERT t)
              (\i. (u:I->B->C) i y) =
            group_mul (FST N) (u i0 y) (group_sum (FST N) t (\i. u i y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`FST(N:C group#(A->C->C))`; `i0:I`; `t:I->bool`;
                   `\i. (u:I->B->C) i y`] ABELIAN_GROUP_SUM_CLAUSES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP_GEN]; ALL_TAC] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:I->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:I->B->C) i0 y IN group_carrier(FST(N:C group#(A->C->C)))`
      (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism (r:A ring) (G:K group)
      (M:B group#(A->B->B),N:C group#(A->C->C)) (act:K->B->B,act':K->C->C)
      (\y. group_mul (FST N) ((u:I->B->C) i0 y)
                     (group_sum (FST(N:C group#(A->C->C))) t (\i. u i y)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                   `(u:I->B->C) i0`;
                   `\y. group_sum (FST(N:C group#(A->C->C))) t
                          (\i. (u:I->B->C) i y)`]
      GROUP_MODULE_HOMOMORPHISM_GROUP_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_EQ_ON THEN
    EXISTS_TAC `\y. group_mul (FST N) ((u:I->B->C) i0 y)
                     (group_sum (FST(N:C group#(A->C->C))) t (\i. u i y))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':K->C->C`;
                 `\y. group_mul (FST N) ((u:I->B->C) i0 y)
                     (group_sum (FST(N:C group#(A->C->C))) t (\i. u i y))`;
                 `\y. group_sum (FST(N:C group#(A->C->C))) (i0 INSERT t)
                     (\i. (u:I->B->C) i y)`; `n:num`; `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':K->C->C`;
                 `(u:I->B->C) i0`;
                 `\y. group_sum (FST(N:C group#(A->C->C))) t
                        (\i. (u:I->B->C) i y)`; `n:num`;
                        `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`FST(group_continuous_cohomology G (top:K topology)
                   (N:C group#(A->C->C)) (act':K->C->C) n)`; `i0:I`;
                   `t:I->bool`;
                 `\i. group_continuous_cohomology_map G (top:K topology)
                   (N:C group#(A->C->C)) (act':K->C->C) n ((u:I->B->C) i)
                   (x:((num->K)->B)->bool)`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP_GEN]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:I->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':K->C->C`;
                 `(u:I->B->C) i0`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
  ASM_SIMP_TAC[]);;

let GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_TENSOR = prove
 (`!k G (top:K topology) U (X:B group#(A->B->B)) (actX:K->B->B)
    (W:C group#(A->C->C)) (actW:K->C->C) n.
    field k /\ profinite_group G top /\
    U normal_subgroup_of G /\ closed_in top U /\
    discrete_group_module k G top X actX /\
    discrete_group_module k G top W actW /\ FINITE(group_carrier(FST W)) /\
    (!g w. g IN U /\ w IN group_carrier(FST W) ==> actW g w = w)
    ==> ?f. group_module_homomorphism k G
              (tensor_module k
                 (group_continuous_cohomology (subgroup_generated G U)
                    (subtopology top U) X actX n,W),
               group_continuous_cohomology (subgroup_generated G U)
                 (subtopology top U) (tensor_module k (X,W))
                 (\y. tensor_module_map k (X,W) (X,W) (actX y) (actW y)) n)
              ((\g. tensor_module_map k
                      (group_continuous_cohomology (subgroup_generated G U)
                         (subtopology top U) X actX n,W)
                      (group_continuous_cohomology (subgroup_generated G U)
                         (subtopology top U) X actX n,W)
                      (group_continuous_compatible_cohomology_map
                         (subgroup_generated G U) (subtopology top U)
                         X actX n
                         (\x. group_mul G (group_inv G g) (group_mul G x g))
                         (actX g))
                      (actW g)),
               (\g. group_continuous_compatible_cohomology_map
                      (subgroup_generated G U) (subtopology top U)
                      (tensor_module k (X,W))
                      (\y. tensor_module_map k (X,W) (X,W) (actX y) (actW y))
                      n
                      (\x. group_mul G (group_inv G g) (group_mul G x g))
                      (tensor_module_map k (X,W) (X,W) (actX g) (actW g))))
              f /\
            module_isomorphism k
              (tensor_module k
                 (group_continuous_cohomology (subgroup_generated G U)
                    (subtopology top U) X actX n,W),
               group_continuous_cohomology (subgroup_generated G U)
                 (subtopology top U) (tensor_module k (X,W))
                 (\y. tensor_module_map k (X,W) (X,W) (actX y) (actW y)) n)
              f`,
  let has_const s th =
    can (find_term (fun t -> is_const t && name_of t = s)) (concl th) in
  let module_axioms_of th =
    let x = rand(concl th) in
    let th1 = SUBS [SYM(ISPEC x PAIR)] th in
    CONJ (REWRITE_RULE[module_def] th1) (MATCH_MP MODULE_SMUL_SMUL_SYM th1) in
  let hmap_hom_tac =
    SUBGOAL_THEN `module_homomorphism (k:A ring)
                  (group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (X:B group#(A->B->B)) (actX:K->B->B) n,
                   group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)))
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
                  (group_continuous_cohomology_map
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)))
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                   (\a. module_tensor (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) a w))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                       `subtopology (top:K topology) (U:K->bool)`;
                       `X:B group#(A->B->B)`; `actX:K->B->B`;
                       `tensor_module (k:A ring)
                        (X:B group#(A->B->B),W:C group#(A->C->C))`;
                       `(\y. tensor_module_map k
                         (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                         ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                       `(\a. module_tensor (k:A ring)
                         (X:B group#(A->B->B),W:C group#(A->C->C)) a
                         w)`; `n:num`]
          GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
        ASM_SIMP_TAC[] THEN SIMP_TAC[];
        ALL_TAC] in
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `topological_group (G:K group) (top:K topology) /\ (U:K->bool)
    subgroup_of G /\
    profinite_group (subgroup_generated G U) (subtopology top U)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP;
                 PROFINITE_GROUP_CLOSED_SUBGROUP] THEN
    ASM_SMT_TAC[profinite_group];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `discrete_group_module (k:A ring) (G:K group) (top:K topology)
      (tensor_module k (X:B group#(A->B->B),W:C group#(A->C->C)))
      (\y. tensor_module_map k (X,W) (X,W) ((actX:K->B->B) y)
       ((actW:K->C->C) y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TENSOR_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `discrete_group_module (k:A ring) (subgroup_generated (G:K group) U)
      (subtopology (top:K topology) U) (X:B group#(A->B->B)) (actX:K->B->B) /\
    discrete_group_module k (subgroup_generated G U) (subtopology top U)
      (W:C group#(A->C->C)) (actW:K->C->C) /\
    discrete_group_module k (subgroup_generated G U) (subtopology top U)
      (tensor_module k (X,W))
      (\y. tensor_module_map k (X,W) (X,W) (actX y) (actW y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `module (k:A ring) (X:B group#(A->B->B)) /\ module k (W:C group#(A->C->C)) /\
    module k (tensor_module k (X,W)) /\
    module k (group_continuous_cohomology (subgroup_generated (G:K group) U)
                (subtopology (top:K topology) U) X (actX:K->B->B) n) /\
    module k (group_continuous_cohomology (subgroup_generated G U)
                (subtopology top U) (tensor_module k (X,W))
                (\y. tensor_module_map k (X,W) (X,W) (actX y)
                 ((actW:K->C->C) y)) n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
        ASM_REWRITE_TAC[]) THEN
    ASM_SMT_TAC[discrete_group_module; group_module];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `?b. FINITE b /\ module_basis (k:A ring)
                 (W:C group#(A->C->C)) b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `FST(W:C group#(A->C->C))`;
                   `SND(W:C group#(A->C->C))`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(b:C->bool) SUBSET
                 group_carrier(FST(W:C group#(A->C->C)))` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`k:A ring`; `FST(W:C group#(A->C->C))`;
                   `SND(W:C group#(A->C->C))`;
                   `b:C->bool`] MODULE_BASIS_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `W:C group#(A->C->C)`; `b:C->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `free_module (k:A ring) (b:C->bool)`;
                 `W:C group#(A->C->C)`;
                 `\c. group_sum (FST(W:C group#(A->C->C))) b
                        (\x. SND W ((c:C->A) x) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw:C->C->A` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN
   `(!w. w IN group_carrier(FST(W:C group#(A->C->C)))
         ==> (!i. i IN b ==> (cw:C->C->A) w i IN ring_carrier k) /\
             w = group_sum (FST W) b (\i. SND W (cw w i) i)) /\
    (!w1 w2 i. w1 IN group_carrier(FST W) /\ w2 IN group_carrier(FST W) /\
               i IN b
               ==> cw (group_mul (FST W) w1 w2) i =
                   ring_add k (cw w1 i) (cw w2 i)) /\
    (!c w i. c IN ring_carrier k /\ w IN group_carrier(FST W) /\ i IN b
             ==> cw (SND W c w) i = ring_mul k c (cw w i))`
               STRIP_ASSUME_TAC THENL
   [(FIRST_ASSUM(MP_TAC o
                 REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; group_homomorphism] o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        rand(concl th) = `cw:C->C->A`))) THEN
    (REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC) THEN
    (REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[RESTRICTION]]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN (`group_carrier(subgroup_generated (G:K group) (U:K->bool)) =
                  U`) ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC]) THEN
  (SUBGOAL_THEN (`!w. w IN group_carrier(FST(W:C group#(A->C->C))) ==>
                  group_module_homomorphism k
                  (subgroup_generated (G:K group) (U:K->bool))
                  (X,tensor_module (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)))
                  (actX,(\y. tensor_module_map k
                         (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                         ((actX:K->B->B) y) ((actW:K->C->C) y)))
                  (\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a w)`)
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C` THEN DISCH_TAC THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`]
        MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`u:K`; `a:B`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`;
                     `(actX:K->B->B) u`; `(actW:K->C->C) u`; `a:B`; `w:C`]
        MODULE_TENSOR_MODULE_MAP_PURE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[discrete_group_module; group_module];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   (`!i. i IN b ==> module_bilinear (k:A ring)
     (X:B group#(A->B->B),W:C group#(A->C->C),X)
     (\a w. SND X ((cw:C->C->A) w i) a)`)
  ASSUME_TAC THENL
   [X_GEN_TAC `i:C` THEN DISCH_TAC THEN REWRITE_TAC[MODULE_BILINEAR_GEN] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o module_axioms_of o check (fun th ->
      concl th = `module (k:A ring) (X:B group#(A->B->B))`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   (`!i. i IN b ==> module_homomorphism (k:A ring)
     (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)),X)
     (tensor_lift (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) X
      (\a w. SND X ((cw:C->C->A) w i) a)) /\
     (!a w. a IN group_carrier(FST X) /\ w IN group_carrier(FST W) ==>
      tensor_lift (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) X
      (\a w. SND X ((cw:C->C->A) w i) a) (module_tensor k (X,W) a w) = SND X
      ((cw:C->C->A) w i) a)`)
  ASSUME_TAC THENL
   [X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC TENSOR_LIFT_GEN THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   (`!i. i IN b ==> group_module_homomorphism (k:A ring)
     (subgroup_generated (G:K group) (U:K->bool))
     (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)),X)
     ((\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
       ((actX:K->B->B) y) ((actW:K->C->C) y)),actX)
     (tensor_lift (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) X
      (\a w. SND X ((cw:C->C->A) w i) a))`)
  ASSUME_TAC THENL
   [X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:C) IN b`) o SPEC `i:C` o
    check (fun th -> has_const "tensor_lift" th &&
           not(has_const "group_module_homomorphism" th))) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  MAP_EVERY X_GEN_TAC [`u:K`; `z:(B#C->A)->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (k:A ring) (X:B group#(A->B->B),X) ((actX:K->B->B) u) /\
    module_homomorphism k (W:C group#(A->C->C),W) ((actW:K->C->C) u) /\
    module_homomorphism k (tensor_module k (X,W),tensor_module k (X,W))
      (tensor_module_map k (X,W) (X,W) (actX u) (actW u))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  UNDISCH_TAC `(z:(B#C->A)->bool) IN
               group_carrier(FST(tensor_module (k:A ring)
                                 (X:B group#(A->B->B),
                                  W:C group#(A->C->C))))` THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`;
    `X:B group#(A->B->B)`;
    `\z. tensor_lift (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) X
     (\a w. SND X ((cw:C->C->A) w i) a)
     (tensor_module_map k (X,W) (X,W) ((actX:K->B->B) u) ((actW:K->C->C) u) z)`;
    `\z. (actX:K->B->B) u
     (tensor_lift (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) X
      (\a w. SND X ((cw:C->C->A) w i) a) z)`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C))`;
                   `tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C))`;
                   `X:B group#(A->B->B)`;
                   `tensor_module_map (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) u) ((actW:K->C->C) u)`;
                   `tensor_lift (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) X
                    (\a w. SND X ((cw:C->C->A) w i) a)`]
                     MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    MP_TAC(ISPECL [`k:A ring`;
                   `tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C))`;
                   `X:B group#(A->B->B)`; `X:B group#(A->B->B)`;
                   `tensor_lift (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) X
                    (\a w. SND X ((cw:C->C->A) w i) a)`; `(actX:K->B->B) u`]
                     MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];(MAP_EVERY X_GEN_TAC [`a:B`; `w:C`] THEN
                            STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`;
                 `(actX:K->B->B) u`; `(actW:K->C->C) u`; `a:B`; `w:C`]
    MODULE_TENSOR_MODULE_MAP_PURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(actW:K->C->C) u w = w` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(actX:K->B->B) u a IN group_carrier(FST(X:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `module_homomorphism (k:A ring) (X:B group#(A->B->B),X)
               ((actX:K->B->B) u)` THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(MATCH_MP_TAC o GSYM o CONJUNCT2) THEN
  ASM_SIMP_TAC[])];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (`module_bilinear (k:A ring)
                  (group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C),
                   group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)))
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
                  (\x w. group_continuous_cohomology_map
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)))
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                   (\a. module_tensor (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`)
   ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_BILINEAR_GEN] THEN REPEAT CONJ_TAC THENL
     [(MAP_EVERY X_GEN_TAC [`x:((num->K)->B)->bool`; `w:C`] THEN STRIP_TAC THEN
  hmap_hom_tac THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[]);
      (MAP_EVERY X_GEN_TAC
       [`x:((num->K)->B)->bool`; `x':((num->K)->B)->bool`; `w:C`] THEN
  STRIP_TAC THEN hmap_hom_tac THEN
  FIRST_X_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MUL] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]));
      (MAP_EVERY X_GEN_TAC [`x:((num->K)->B)->bool`; `w:C`; `w':C`] THEN
       STRIP_TAC THEN
  SUBGOAL_THEN (`group_module_homomorphism (k:A ring)
                 (subgroup_generated (G:K group) (U:K->bool))
                 (X:B group#(A->B->B),tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C)))
                 (actX:K->B->B,(\y. tensor_module_map k
                                (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                                ((actX:K->B->B) y) ((actW:K->C->C) y)))
                 (\a. group_mul (FST(tensor_module (k:A ring)
                                     (X:B group#(A->B->B),W:C group#(A->C->C))))
                  ((\a. module_tensor (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) a w) a)
                  ((\a. module_tensor (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) a w') a))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_GROUP_MUL THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[discrete_group_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                 `subtopology (top:K topology) (U:K->bool)`;
                 `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `(\a. group_mul (FST(tensor_module (k:A ring)
                                      (X:B group#(A->B->B),
                                       W:C group#(A->C->C))))
                   ((\a. module_tensor (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) a w) a)
                   ((\a. module_tensor (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) a w') a))`;
                 `(\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a
                   (group_mul (FST(W:C group#(A->C->C))) w w'))`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`]
      MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                 `subtopology (top:K topology) (U:K->bool)`;
                 `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `(\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a w)`;
                 `(\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a w')`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_GROUP_MUL) THEN
  ASM_SIMP_TAC[]);
      (MAP_EVERY X_GEN_TAC [`c:A`; `x:((num->K)->B)->bool`; `w:C`] THEN
       STRIP_TAC THEN
  hmap_hom_tac THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN] o
                check (fun th ->
    has_const "module_homomorphism" th && not(is_forall(concl th)))) THEN
  ASM_SIMP_TAC[]);
      ((MAP_EVERY X_GEN_TAC [`c:A`; `x:((num->K)->B)->bool`; `w:C`] THEN
        STRIP_TAC THEN
  SUBGOAL_THEN (`group_module_homomorphism (k:A ring)
                 (subgroup_generated (G:K group) (U:K->bool))
                 (tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C)),tensor_module
                  (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
                 ((\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y)),
                  (\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y)))
                 (SND(tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C))) c)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN] THEN
    MAP_EVERY X_GEN_TAC [`u:K`; `z:(B#C->A)->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (k:A ring)
        (tensor_module k (X:B group#(A->B->B),W:C group#(A->C->C)),
         tensor_module k (X,W))
        (tensor_module_map k (X,W) (X,W) ((actX:K->B->B) u) ((actW:K->C->C) u))`
    MP_TAC THENL [ASM_SMT_TAC[discrete_group_module; group_module];
                  ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
      (MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                      `subtopology (top:K topology) (U:K->bool)`;
                      `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `SND(tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C))) c o
                  (\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a w)`;
                 `(\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a
                   (SND (W:C group#(A->C->C)) c w))`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC (`tensor_module (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C))`) THEN EXISTS_TAC
        (`(\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C))
           (X,W) ((actX:K->B->B) y) ((actW:K->C->C) y))`) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`]
        MODULE_TENSOR_BILINEAR_GEN) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC]) THEN
      (MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                      `subtopology (top:K topology) (U:K->bool)`;
                      `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `(\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a w)`;
                 `SND(tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C))) c`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC)) THEN
      (MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_MAP_SMUL THEN
       ASM_REWRITE_TAC[]) THEN
      (EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN hmap_hom_tac THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
              check (fun th ->
    has_const "module_homomorphism" th && not(is_forall(concl th)) &&
    has_const "group_continuous_cohomology_map" th)) THEN
  ASM_REWRITE_TAC[]))];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`;
                  `group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (X:B group#(A->B->B)) (actX:K->B->B) n`;
                  `W:C group#(A->C->C)`;
                  `group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)))
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)) n`;
                  `(\x w. group_continuous_cohomology_map
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                    (\a. module_tensor (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`]
          TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  EXISTS_TAC (`tensor_lift (k:A ring)
               (group_continuous_cohomology
                (subgroup_generated (G:K group) (U:K->bool))
                (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
                (actX:K->B->B) n,W:C group#(A->C->C))
               (group_continuous_cohomology
                (subgroup_generated (G:K group) (U:K->bool))
                (subtopology (top:K topology) (U:K->bool))
                (tensor_module (k:A ring)
                 (X:B group#(A->B->B),W:C group#(A->C->C)))
                (\y. tensor_module_map k
                 (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                 ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
               (\x w. group_continuous_cohomology_map
                (subgroup_generated (G:K group) (U:K->bool))
                (subtopology (top:K topology) (U:K->bool))
                (tensor_module (k:A ring)
                 (X:B group#(A->B->B),W:C group#(A->C->C)))
                (\y. tensor_module_map k
                 (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                 ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                (\a. module_tensor (k:A ring)
                 (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`) THEN
  CONJ_TAC THENL
  [((ASM_REWRITE_TAC[group_module_homomorphism] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `z:((((num->K)->B)->bool)#C->A)->bool`] THEN
  STRIP_TAC) THEN
  (MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                  `X:B group#(A->B->B)`;
                 `actX:K->B->B`; `U:K->bool`; `g:K`]
                   GROUP_CONJUGATION_COMPATIBLE_SUBGROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `U:K->bool`; `g:K`] GROUP_CONJUGATION_COMPATIBLE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  STRIP_TAC THEN ANTS_TAC THENL
  [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  STRIP_TAC) THEN
  (MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                  `X:B group#(A->B->B)`;
                 `actX:K->B->B`; `U:K->bool`; `n:num`]
    GROUP_MODULE_CONTINUOUS_COHOMOLOGY_CONJUGATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `U:K->bool`; `n:num`]
    GROUP_MODULE_CONTINUOUS_COHOMOLOGY_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:K` o last o CONJUNCTS o
             REWRITE_RULE[group_module]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `g:K` o last o CONJUNCTS o
             REWRITE_RULE[group_module]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `module_homomorphism (k:A ring) (W:C group#(A->C->C),W)
                 ((actW:K->C->C) g)` ASSUME_TAC
  THENL [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC]) THEN
  (SUBGOAL_THEN (`module_homomorphism (k:A ring)
                  (tensor_module (k:A ring)
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C)),
                   tensor_module (k:A ring)
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C)))
                  (tensor_module_map k
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n,W)
                   (group_continuous_compatible_cohomology_map
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n
                    (\x. group_mul (G:K group) (group_inv G g)
                     (group_mul G x g)) (actX g))
                   ((actW:K->C->C) g))`) ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `FST(group_continuous_cohomology
                        (subgroup_generated (G:K group) (U:K->bool))
                        (subtopology (top:K topology) (U:K->bool))
                        (X:B group#(A->B->B)) (actX:K->B->B) n)`;
                   `SND(group_continuous_cohomology
                        (subgroup_generated (G:K group) (U:K->bool))
                        (subtopology (top:K topology) (U:K->bool))
                        (X:B group#(A->B->B)) (actX:K->B->B) n)`;
                   `FST(W:C group#(A->C->C))`; `SND(W:C group#(A->C->C))`;
                   `FST(group_continuous_cohomology
                        (subgroup_generated (G:K group) (U:K->bool))
                        (subtopology (top:K topology) (U:K->bool))
                        (X:B group#(A->B->B)) (actX:K->B->B) n)`;
                   `SND(group_continuous_cohomology
                        (subgroup_generated (G:K group) (U:K->bool))
                        (subtopology (top:K topology) (U:K->bool))
                        (X:B group#(A->B->B)) (actX:K->B->B) n)`;
                   `FST(W:C group#(A->C->C))`; `SND(W:C group#(A->C->C))`;
                   `group_continuous_compatible_cohomology_map
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n
                    (\x. group_mul (G:K group) (group_inv G g)
                     (group_mul G x g)) (actX g)`; `(actW:K->C->C) g`]
                     TENSOR_MODULE_MAP) THEN
    ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[];
    ALL_TAC]) THEN
  (UNDISCH_TAC (`(z:((((num->K)->B)->bool)#C->A)->bool) IN
                 group_carrier(FST(tensor_module (k:A ring)
                                   (group_continuous_cohomology
                                    (subgroup_generated (G:K group) (U:K->bool))
                                    (subtopology (top:K topology) (U:K->bool))
                                    (X:B group#(A->B->B)) (actX:K->B->B) n,
                                    W:C group#(A->C->C))))`) THEN
  SPEC_TAC(`z:((((num->K)->B)->bool)#C->A)->bool`,
           `z:((((num->K)->B)->bool)#C->A)->bool`) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `group_continuous_cohomology
                 (subgroup_generated (G:K group) (U:K->bool))
                 (subtopology (top:K topology) (U:K->bool))
                 (X:B group#(A->B->B)) (actX:K->B->B) n`; `W:C group#(A->C->C)`;
    `group_continuous_cohomology (subgroup_generated (G:K group) (U:K->bool))
     (subtopology (top:K topology) (U:K->bool))
     (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
     (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
      ((actX:K->B->B) y) ((actW:K->C->C) y)) n`;
    `\z. tensor_lift (k:A ring)
     (group_continuous_cohomology (subgroup_generated (G:K group) (U:K->bool))
      (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
      (actX:K->B->B) n,W:C group#(A->C->C))
     (group_continuous_cohomology (subgroup_generated (G:K group) (U:K->bool))
      (subtopology (top:K topology) (U:K->bool))
      (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
      (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
       ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
     (\x w. group_continuous_cohomology_map
      (subgroup_generated (G:K group) (U:K->bool))
      (subtopology (top:K topology) (U:K->bool))
      (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
      (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
       ((actX:K->B->B) y) ((actW:K->C->C) y)) n
      (\a. module_tensor (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) a
       w) x) (tensor_module_map (k:A ring)
              (group_continuous_cohomology
               (subgroup_generated (G:K group) (U:K->bool))
               (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
               (actX:K->B->B) n,W:C group#(A->C->C))
              (group_continuous_cohomology
               (subgroup_generated (G:K group) (U:K->bool))
               (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
               (actX:K->B->B) n,W)
              (group_continuous_compatible_cohomology_map
               (subgroup_generated (G:K group) (U:K->bool))
               (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
               (actX:K->B->B) n
               (\x. group_mul (G:K group) (group_inv G g) (group_mul G x g))
               (actX g)) ((actW:K->C->C) g) z)`;
    `\z. group_continuous_compatible_cohomology_map
     (subgroup_generated (G:K group) (U:K->bool))
     (subtopology (top:K topology) (U:K->bool))
     (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
     (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
      ((actX:K->B->B) y) ((actW:K->C->C) y)) n
     (\x. group_mul (G:K group) (group_inv G g) (group_mul G x g))
     (tensor_module_map (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C))
      (X,W) ((actX:K->B->B) g) ((actW:K->C->C) g))
     (tensor_lift (k:A ring)
      (group_continuous_cohomology (subgroup_generated (G:K group) (U:K->bool))
       (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
       (actX:K->B->B) n,W:C group#(A->C->C))
      (group_continuous_cohomology (subgroup_generated (G:K group) (U:K->bool))
       (subtopology (top:K topology) (U:K->bool))
       (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
       (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
        ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
      (\x w. group_continuous_cohomology_map
       (subgroup_generated (G:K group) (U:K->bool))
       (subtopology (top:K topology) (U:K->bool))
       (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
       (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
        ((actX:K->B->B) y) ((actW:K->C->C) y)) n
       (\a. module_tensor (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C))
        a w) x) z)`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `tensor_module (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,
                     W:C group#(A->C->C))`;
                   `tensor_module (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,
                     W:C group#(A->C->C))`;
                   `group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n`;
                   `tensor_module_map (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,W)
                    (group_continuous_compatible_cohomology_map
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n
                     (\x. group_mul (G:K group) (group_inv G g)
                      (group_mul G x g)) (actX g)) ((actW:K->C->C) g)`;
                   `tensor_lift (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)))
                     (\y. tensor_module_map k
                      (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                      ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
                    (\x w. group_continuous_cohomology_map
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)))
                     (\y. tensor_module_map k
                      (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                      ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                     (\a. module_tensor (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`]
           MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    MP_TAC(ISPECL [`k:A ring`;
                   `tensor_module (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,
                     W:C group#(A->C->C))`;
                   `group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n`;
                   `group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n`;
                   `tensor_lift (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)))
                     (\y. tensor_module_map k
                      (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                      ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
                    (\x w. group_continuous_cohomology_map
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)))
                     (\y. tensor_module_map k
                      (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                      ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                     (\a. module_tensor (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`;
                   `group_continuous_compatible_cohomology_map
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                    (\x. group_mul (G:K group) (group_inv G g)
                     (group_mul G x g))
                    (tensor_module_map (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) g) ((actW:K->C->C) g))`]
           MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];((MAP_EVERY X_GEN_TAC
                             [`x:((num->K)->B)->bool`; `y:C`] THEN
                             STRIP_TAC THEN
  SUBGOAL_THEN (`(group_continuous_compatible_cohomology_map
                  (subgroup_generated (G:K group) (U:K->bool))
                  (subtopology (top:K topology) (U:K->bool))
                  (X:B group#(A->B->B)) (actX:K->B->B) n
                  (\x. group_mul (G:K group) (group_inv G g) (group_mul G x g))
                  (actX g)) x IN group_carrier(FST(group_continuous_cohomology
                                                   (subgroup_generated
                                                    (G:K group) (U:K->bool))
                                                   (subtopology (top:K topology)
                                                    (U:K->bool))
                                                   (X:B group#(A->B->B))
                                                   (actX:K->B->B) n)) /\
                 (actW:K->C->C) g y IN group_carrier(FST(W:C group#(A->C->C)))`)
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
                                MATCH_MP_TAC(MATCH_MP
                                        MODULE_HOMOMORPHISM_IN_CARRIER th)
                                  THEN ASSUME_TAC th) THEN
                                  ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`;
                  `group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (X:B group#(A->B->B)) (actX:K->B->B) n`;
                  `W:C group#(A->C->C)`;
                  `group_continuous_compatible_cohomology_map
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (X:B group#(A->B->B)) (actX:K->B->B) n
                   (\x. group_mul (G:K group) (group_inv G g) (group_mul G x g))
                   (actX g)`; `(actW:K->C->C) g`;
                 `x:((num->K)->B)->bool`; `y:C`]
                   MODULE_TENSOR_MODULE_MAP_PURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]) THEN
  (REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                  `subtopology (top:K topology) (U:K->bool)`;
                  `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `subgroup_generated (G:K group) (U:K->bool)`;
                 `subtopology (top:K topology) (U:K->bool)`;
                 `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `subgroup_generated (G:K group) (U:K->bool)`;
                 `subtopology (top:K topology) (U:K->bool)`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `(\x. group_mul (G:K group) (group_inv G g)
                   (group_mul G x g))`; `(actX:K->B->B) g`; `(\x:K. x)`;
                 `(\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a
                   ((actW:K->C->C) g y))`;
                 `n:num`; `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE)) THEN
  ANTS_TAC THENL
  [(ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
  FIRST_ASSUM(MP_TAC o C MP
              (ASSUME `(actW:K->C->C) g y IN
                       group_carrier(FST(W:C group#(A->C->C)))`) o
    SPEC `(actW:K->C->C) g y` o check
      (fun th -> has_const "group_module_homomorphism" th &&
      is_forall(concl th) && has_const "module_tensor" th)) THEN
  REWRITE_TAC[group_module_homomorphism] THEN SIMP_TAC[]) THEN
  (ASM_REWRITE_TAC[] THEN SMT_TAC[]);
   (DISCH_THEN(SUBST1_TAC o SYM)) THEN
   (MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                   `subtopology (top:K topology) (U:K->bool)`;
                   `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `subgroup_generated (G:K group) (U:K->bool)`;
                 `subtopology (top:K topology) (U:K->bool)`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `subgroup_generated (G:K group) (U:K->bool)`;
                 `subtopology (top:K topology) (U:K->bool)`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `(\x:K. x)`; `(\a. module_tensor (k:A ring)
                                (X:B group#(A->B->B),W:C group#(A->C->C)) a y)`;
                 `(\x. group_mul (G:K group) (group_inv G g)
                   (group_mul G x g))`;
                 `(tensor_module_map (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) g) ((actW:K->C->C) g))`;
                 `n:num`; `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
    FIRST_ASSUM(MP_TAC o C MP
                (ASSUME `(y:C) IN group_carrier(FST(W:C group#(A->C->C)))`) o
      SPEC `y:C` o check (fun th -> has_const "group_module_homomorphism" th &&
        is_forall(concl th) && has_const "module_tensor" th)) THEN
    REWRITE_TAC[group_module_homomorphism] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)]) THEN
   SUBGOAL_THEN (`module_homomorphism (k:A ring)
                  (X:B group#(A->B->B),tensor_module (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)))
                  ((tensor_module_map (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) g) ((actW:K->C->C) g)) o
                   (\a. module_tensor (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) a y)) /\
                  (!h a. h IN group_carrier(subgroup_generated (G:K group)
                                            (U:K->bool)) /\ a IN
                   group_carrier(FST X) ==>
                   ((tensor_module_map (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) g) ((actW:K->C->C) g)) o
                    (\a. module_tensor (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) a y))
                   ((actX:K->B->B) ((\x. group_mul (G:K group) (group_inv G g)
                                     (group_mul G x g)) h) a) =
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)) h
                   (((tensor_module_map (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                      ((actX:K->B->B) g) ((actW:K->C->C) g)) o
                     (\a. module_tensor (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)) a y)) a))`)
     STRIP_ASSUME_TAC THENL
 [FIRST_ASSUM(MP_TAC o C MP
              (ASSUME `(y:C) IN group_carrier(FST(W:C group#(A->C->C)))`) o
      SPEC `y:C` o check (fun th -> has_const "group_module_homomorphism" th &&
        is_forall(concl th) && has_const "module_tensor" th)) THEN
    REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN CONJ_TAC THENL
  [(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
    (`tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C))`) THEN
    ASM_REWRITE_TAC[]);
   (MAP_EVERY X_GEN_TAC [`h:K`; `a:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM]) THEN
   SUBGOAL_THEN (`(\x. group_mul (G:K group) (group_inv G g) (group_mul G x g))
                  h IN group_carrier(subgroup_generated (G:K group)
                                     (U:K->bool))`) ASSUME_TAC THENL
   [(FIRST_ASSUM(MP_TAC o CONJUNCT1 o
                 REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
        check (fun th -> has_const "group_homomorphism" th &&
               not(is_forall(concl th))))) THEN
        (BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
    (RULE_ASSUM_TAC BETA_RULE) THEN
    SUBGOAL_THEN (`module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C))
                   ((actX:K->B->B) (group_mul G (group_inv G g)
                                    (group_mul G h g)) a) y =
                   (tensor_module_map (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) (group_mul G (group_inv G g)
                                     (group_mul G h g)))
                    ((actW:K->C->C) (group_mul G (group_inv G g)
                                     (group_mul G h g))))
                   (module_tensor k (X,W) a y)`) SUBST1_TAC THENL
    [(FIRST_X_ASSUM(MP_TAC o SPECL
                    [`group_mul (G:K group) (group_inv G g)
                      (group_mul G h g)`; `a:B`] o
    check (fun th -> is_forall(concl th) &&
           length(fst(strip_forall(concl th))) = 2 &&
      has_const "module_tensor" th && not(has_const "group_mul" th))) THEN
  ASM_REWRITE_TAC[]);
     (FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      has_const "tensor_module_map" th &&
        length(fst(strip_forall(concl th))) = 2 &&
      not(has_const "module_tensor" th) && has_const "group_inv" th)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`]
      MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_SIMP_TAC[]) THEN
  (DISCH_THEN(K ALL_TAC) THEN UNDISCH_TAC
   (`(h:K) IN group_carrier(subgroup_generated (G:K group) (U:K->bool))`) THEN
   ASM_REWRITE_TAC[])]]];
  (MP_TAC((ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                   `subtopology (top:K topology) (U:K->bool)`;
                   `subgroup_generated (G:K group) (U:K->bool)`;
                   `subtopology (top:K topology) (U:K->bool)`;
                   `X:B group#(A->B->B)`; `actX:K->B->B`;
          `tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C))`;
          `(\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C))
            (X,W) ((actX:K->B->B) y) ((actW:K->C->C) y))`;
          `(\x. group_mul (G:K group) (group_inv G g) (group_mul G x g))`;
          `(\x. group_mul (G:K group) (group_inv G g) (group_mul G x g)) o
           (\x:K. x)`; `((tensor_module_map (k:A ring)
                          (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                          ((actX:K->B->B) g) ((actW:K->C->C) g)) o
                         (\a. module_tensor (k:A ring)
                          (X:B group#(A->B->B),W:C group#(A->C->C)) a y))`;
          `((\a. module_tensor (k:A ring)
             (X:B group#(A->B->B),W:C group#(A->C->C)) a ((actW:K->C->C) g y)) o
            (actX:K->B->B) g)`; `n:num`; `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_EQ)) THEN
  MP_TAC((ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                  `subtopology (top:K topology) (U:K->bool)`;
                  `subgroup_generated (G:K group) (U:K->bool)`;
                  `subtopology (top:K topology) (U:K->bool)`;
                  `X:B group#(A->B->B)`; `actX:K->B->B`;
          `tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C))`;
          `(\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C))
            (X,W) ((actX:K->B->B) y) ((actW:K->C->C) y))`;
          `(\x. group_mul (G:K group) (group_inv G g) (group_mul G x g))`;
          `(\x:K. x) o (\x. group_mul (G:K group) (group_inv G g)
                        (group_mul G x g))`;
          `((tensor_module_map (k:A ring)
             (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W) ((actX:K->B->B) g)
             ((actW:K->C->C) g)) o
            (\a. module_tensor (k:A ring)
             (X:B group#(A->B->B),W:C group#(A->C->C)) a y))`;
          `((tensor_module_map (k:A ring)
             (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W) ((actX:K->B->B) g)
             ((actW:K->C->C) g)) o
            (\a. module_tensor (k:A ring)
             (X:B group#(A->B->B),W:C group#(A->C->C)) a y))`; `n:num`;
          `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_EQ)) THEN
  ASM_REWRITE_TAC[o_THM]) THEN (DISCH_THEN SUBST1_TAC THEN ANTS_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MODULE_TENSOR_MODULE_MAP_PURE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC])]])]));
   ((SUBGOAL_THEN (`!i. i IN b ==> module_homomorphism (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)))
                     (\y. tensor_module_map k
                      (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                      ((actX:K->B->B) y) ((actW:K->C->C) y)) n,
                     group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n)
                    (group_continuous_cohomology_map
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n
                     (tensor_lift (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)) X
                      (\a w. SND X ((cw:C->C->A) w i) a)))`) ASSUME_TAC
  THENL
   [X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                   `subtopology (top:K topology) (U:K->bool)`;
                   `tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C))`;
                   `(\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                   `X:B group#(A->B->B)`;
                   `actX:K->B->B`; `tensor_lift (k:A ring)
                                    (X:B group#(A->B->B),W:C group#(A->C->C)) X
                                    (\a w. SND X ((cw:C->C->A) w i) a)`;
                   `n:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (`module_homomorphism (k:A ring)
                  (group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)))
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)) n,tensor_module
                   (k:A ring) (group_continuous_cohomology
                               (subgroup_generated (G:K group) (U:K->bool))
                               (subtopology (top:K topology) (U:K->bool))
                               (X:B group#(A->B->B)) (actX:K->B->B) n,
                               W:C group#(A->C->C)))
                  (\y. group_sum (FST(tensor_module (k:A ring)
                                      (group_continuous_cohomology
                                       (subgroup_generated (G:K group)
                                        (U:K->bool)) (subtopology
                                                      (top:K topology)
                                                      (U:K->bool))
                                       (X:B group#(A->B->B)) (actX:K->B->B) n,
                                       W:C group#(A->C->C)))) (b:C->bool)
                   (\i. module_tensor (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                    (group_continuous_cohomology_map
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n
                     (tensor_lift (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)) X
                      (\a w. SND X ((cw:C->C->A) w i) a)) y) i))`) ASSUME_TAC
  THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_SUM_POINTWISE THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN X_GEN_TAC `i:C` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n`;
                   `group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n`;
                   `tensor_module (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,
                     W:C group#(A->C->C))`;
                   `group_continuous_cohomology_map
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n
                    (tensor_lift (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) X
                     (\a w. SND X ((cw:C->C->A) w i) a))`;
                   `\x. module_tensor (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                    x i`] MODULE_HOMOMORPHISM_COMPOSE |>
           REWRITE_RULE[o_DEF] |> BETA_RULE) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n`;
                   `W:C group#(A->C->C)`]
           MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:C` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`;
                  `tensor_module (k:A ring)
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n,
                    W:C group#(A->C->C))`;
                  `group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)))
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)) n`;
                  `tensor_lift (k:A ring)
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
                   (\x w. group_continuous_cohomology_map
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                    (\a. module_tensor (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`;
                  `(\y. group_sum (FST(tensor_module (k:A ring)
                                       (group_continuous_cohomology
                                        (subgroup_generated (G:K group)
                                         (U:K->bool)) (subtopology
                                                       (top:K topology)
                                                       (U:K->bool))
                                        (X:B group#(A->B->B)) (actX:K->B->B) n,
                                        W:C group#(A->C->C)))) (b:C->bool)
                    (\i. module_tensor (k:A ring)
                     (group_continuous_cohomology
                      (subgroup_generated (G:K group) (U:K->bool))
                      (subtopology (top:K topology) (U:K->bool))
                      (X:B group#(A->B->B)) (actX:K->B->B) n,
                      W:C group#(A->C->C))
                     (group_continuous_cohomology_map
                      (subgroup_generated (G:K group) (U:K->bool))
                      (subtopology (top:K topology) (U:K->bool))
                      (X:B group#(A->B->B)) (actX:K->B->B) n
                      (tensor_lift (k:A ring)
                       (X:B group#(A->B->B),W:C group#(A->C->C)) X
                       (\a w. SND X ((cw:C->C->A) w i) a)) y) i))`]
          MODULE_ISOMORPHISM_FROM_INVERSE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN CONJ_TAC THENL
  [((X_GEN_TAC (`y:((num->K)->(B#C->A)->bool)->bool`) THEN DISCH_TAC THEN
     CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
                MATCH_MP_TAC(BETA_RULE(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
                                       th)) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC);
    ALL_TAC]) THEN
  (SUBGOAL_THEN (`!i. i IN b ==> group_continuous_cohomology_map
                  (subgroup_generated (G:K group) (U:K->bool))
                  (subtopology (top:K topology) (U:K->bool))
                  (X:B group#(A->B->B)) (actX:K->B->B) n
                  (tensor_lift (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) X
                   (\a w. SND X ((cw:C->C->A) w i) a)) y IN
                  group_carrier(FST(group_continuous_cohomology
                                    (subgroup_generated (G:K group) (U:K->bool))
                                    (subtopology (top:K topology) (U:K->bool))
                                    (X:B group#(A->B->B)) (actX:K->B->B) n)) /\
                  (i:C) IN group_carrier(FST(W:C group#(A->C->C)))`) ASSUME_TAC
  THENL
   [X_GEN_TAC `i:C` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:C) IN b`) o SPEC `i:C` o
                  check (fun th ->
        is_forall(concl th) && has_const "group_continuous_cohomology_map" th &&
        has_const "tensor_lift" th &&
          not(has_const "group_module_homomorphism" th) &&
        not(has_const "module_tensor" th))) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ASM SET_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`FST(tensor_module (k:A ring)
                       (group_continuous_cohomology
                        (subgroup_generated (G:K group) (U:K->bool))
                        (subtopology (top:K topology) (U:K->bool))
                        (X:B group#(A->B->B)) (actX:K->B->B) n,
                        W:C group#(A->C->C)))`;
                  `FST(group_continuous_cohomology
                       (subgroup_generated (G:K group) (U:K->bool))
                       (subtopology (top:K topology) (U:K->bool))
                       (tensor_module (k:A ring)
                        (X:B group#(A->B->B),W:C group#(A->C->C)))
                       (\y. tensor_module_map k
                        (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                        ((actX:K->B->B) y) ((actW:K->C->C) y)) n)`;
                  `tensor_lift (k:A ring)
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                   (group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
                   (\x w. group_continuous_cohomology_map
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                    (\a. module_tensor (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`;
                  `b:C->bool`;
                 `\i. module_tensor (k:A ring)
                  (group_continuous_cohomology
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                  (group_continuous_cohomology_map
                   (subgroup_generated (G:K group) (U:K->bool))
                   (subtopology (top:K topology) (U:K->bool))
                   (X:B group#(A->B->B)) (actX:K->B->B) n
                   (tensor_lift (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) X
                    (\a w. SND X ((cw:C->C->A) w i) a)) y) i`]
                   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN; MODULE_TENSOR_MODULE];
      ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP_GEN];
      FIRST_ASSUM(ACCEPT_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
                  check (fun th ->
        not(is_forall(concl th)) && has_const "tensor_lift" th &&
        has_const "module_homomorphism" th && not(has_const "group_sum" th) &&
        is_comb(rand(concl th)) && rand(concl th) =
          `tensor_lift (k:A ring)
           (group_continuous_cohomology
            (subgroup_generated (G:K group) (U:K->bool))
            (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
            (actX:K->B->B) n,W:C group#(A->C->C))
           (group_continuous_cohomology
            (subgroup_generated (G:K group) (U:K->bool))
            (subtopology (top:K topology) (U:K->bool))
            (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
            (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C))
             (X,W) ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
           (\x w. group_continuous_cohomology_map
            (subgroup_generated (G:K group) (U:K->bool))
            (subtopology (top:K topology) (U:K->bool))
            (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
            (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C))
             (X,W) ((actX:K->B->B) y) ((actW:K->C->C) y)) n
            (\a. module_tensor (k:A ring)
             (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`));
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `b:C->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `i:C` THEN DISCH_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
                     `group_continuous_cohomology
                      (subgroup_generated (G:K group) (U:K->bool))
                      (subtopology (top:K topology) (U:K->bool))
                      (X:B group#(A->B->B)) (actX:K->B->B) n`;
                     `W:C group#(A->C->C)`] MODULE_TENSOR_BILINEAR_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC]) THEN
  (SUBGOAL_THEN (`!i. i IN b ==> group_module_homomorphism (k:A ring)
                  (subgroup_generated (G:K group) (U:K->bool))
                  (tensor_module (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)),tensor_module
                   (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
                  ((\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)),
                   (\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y)))
                  ((\a. module_tensor (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) a i) o tensor_lift
                   (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) X
                   (\a w. SND X ((cw:C->C->A) w i) a))`) ASSUME_TAC
  THENL
   [X_GEN_TAC `i:C` THEN DISCH_TAC THEN MATCH_MP_TAC
    GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`X:B group#(A->B->B)`; `actX:K->B->B`] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:C) IN b`) o SPEC `i:C` o
                  check (fun th ->
        is_forall(concl th) && has_const "group_module_homomorphism" th &&
        has_const "tensor_lift" th)) THEN REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        has_const "group_module_homomorphism" th && has_const
          "module_tensor" th &&
        not(has_const "tensor_lift" th))) THEN
      ASM SET_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (`!z. z IN
                  group_carrier(FST(tensor_module (k:A ring)
                                    (X:B group#(A->B->B),
                                     W:C group#(A->C->C)))) ==> group_sum
                  (FST(tensor_module (k:A ring)
                       (X:B group#(A->B->B),W:C group#(A->C->C)))) (b:C->bool)
                  (\i. ((\a. module_tensor (k:A ring)
                         (X:B group#(A->B->B),W:C group#(A->C->C)) a i) o
                        tensor_lift (k:A ring)
                        (X:B group#(A->B->B),W:C group#(A->C->C)) X
                        (\a w. SND X ((cw:C->C->A) w i) a)) z) = z`) ASSUME_TAC
  THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
      [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`;
       `tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C))`;
       `(\z. group_sum (FST(tensor_module (k:A ring)
                            (X:B group#(A->B->B),W:C group#(A->C->C))))
         (b:C->bool) (\i. ((\a. module_tensor (k:A ring)
                            (X:B group#(A->B->B),W:C group#(A->C->C)) a i) o
                           tensor_lift (k:A ring)
                           (X:B group#(A->B->B),W:C group#(A->C->C)) X
                           (\a w. SND X ((cw:C->C->A) w i) a)) z))`;
       `\z:(B#C->A)->bool. z`] MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_SUM_POINTWISE THEN
      ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN X_GEN_TAC `i:C` THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:C) IN b`) o SPEC `i:C` o
                  check (fun th ->
        is_forall(concl th) && has_const "group_module_homomorphism" th &&
        has_const "tensor_lift" th && has_const "module_tensor" th)) THEN
      SIMP_TAC[group_module_homomorphism] THEN
      REWRITE_TAC[ETA_AX] THEN SIMP_TAC[];
      (MAP_EVERY X_GEN_TAC [`a:B`; `w:C`] THEN STRIP_TAC THEN
       REWRITE_TAC[o_THM] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `X:B group#(A->B->B)`; `W:C group#(A->C->C)`;
                 `b:C->bool`;
                 `(cw:C->C->A) w`; `a:B`; `w:C`]
                   MODULE_TENSOR_BASIS_EXPANSION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];
                  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th])] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:C) IN b`) o SPEC `i:C` o
              check (fun th ->
    is_forall(concl th) && has_const "module_tensor" th && has_const
      "tensor_lift" th &&
    not(has_const "group_module_homomorphism" th) &&
      not(has_const "group_sum" th))) THEN
  DISCH_THEN(fun th ->
             REWRITE_TAC[MATCH_MP (CONJUNCT2 th)
                         (CONJ (ASSUME `(a:B) IN
                                        group_carrier(
                                          FST(X:B group#(A->B->B)))`)
                                          (ASSUME `(w:C) IN group_carrier(
                                          FST(W:C group#(A->C->C)))`)
                                            )]))];
    ALL_TAC]) THEN
  (TRANS_TAC EQ_TRANS
   (`group_sum (FST(group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n)) (b:C->bool)
     (\i. group_continuous_cohomology_map
      (subgroup_generated (G:K group) (U:K->bool))
      (subtopology (top:K topology) (U:K->bool))
      (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
      (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
       ((actX:K->B->B) y) ((actW:K->C->C) y)) n
      ((\a. module_tensor (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) a
        i) o tensor_lift (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) X
       (\a w. SND X ((cw:C->C->A) w i) a)) y)`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(i:C) IN b`) o SPEC `i:C` o
                  check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      has_const "group_continuous_cohomology_map" th &&
        not(has_const "module_homomorphism" th) &&
      not(has_const "group_module_homomorphism" th))) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                   `subtopology (top:K topology) (U:K->bool)`;
                   `tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C))`;
                   `(\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                   `X:B group#(A->B->B)`; `actX:K->B->B`;
                   `tensor_module (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C))`;
                   `(\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                   `tensor_lift (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) X
                    (\a w. SND X ((cw:C->C->A) w i) a)`;
                   `(\a. module_tensor (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)) a i)`; `n:num`;
                   `y:((num->K)->(B#C->A)->bool)->bool`]
                     GROUP_CONTINUOUS_COHOMOLOGY_MAP_COMPOSE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                  `subtopology (top:K topology) (U:K->bool)`;
                  `tensor_module (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C))`;
                  `(\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                  `tensor_module (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C))`;
                  `(\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                  `(\i:C. (\a. module_tensor (k:A ring)
                           (X:B group#(A->B->B),W:C group#(A->C->C)) a i) o
                    tensor_lift (k:A ring)
                    (X:B group#(A->B->B),W:C group#(A->C->C)) X
                    (\a w. SND X ((cw:C->C->A) w i) a))`; `n:num`;
                 `y:((num->K)->(B#C->A)->bool)->bool`; `b:C->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_GROUP_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM)) THEN
  (MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                  `subtopology (top:K topology) (U:K->bool)`;
                  `tensor_module (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C))`;
                  `(\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                  `tensor_module (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C))`;
                  `(\y. tensor_module_map k
                    (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                    ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `\z:(B#C->A)->bool. z`;
                 `\y:(B#C->A)->bool. group_sum
                  (FST(tensor_module (k:A ring)
                       (X:B group#(A->B->B),W:C group#(A->C->C)))) (b:C->bool)
                  (\i. ((\a. module_tensor (k:A ring)
                         (X:B group#(A->B->B),W:C group#(A->C->C)) a i) o
                        tensor_lift (k:A ring)
                        (X:B group#(A->B->B),W:C group#(A->C->C)) X
                        (\a w. SND X ((cw:C->C->A) w i) a)) y)`;
                 `n:num`; `y:((num->K)->(B#C->A)->bool)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_EQ) THEN
  ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_ID THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]));
   (MATCH_MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `group_continuous_cohomology
                 (subgroup_generated (G:K group) (U:K->bool))
                 (subtopology (top:K topology) (U:K->bool))
                 (X:B group#(A->B->B)) (actX:K->B->B) n`; `W:C group#(A->C->C)`;
    `tensor_module (k:A ring)
     (group_continuous_cohomology (subgroup_generated (G:K group) (U:K->bool))
      (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
      (actX:K->B->B) n,W:C group#(A->C->C))`;
    `\z:((((num->K)->B)->bool)#C->A)->bool. group_sum
     (FST(tensor_module (k:A ring)
          (group_continuous_cohomology
           (subgroup_generated (G:K group) (U:K->bool))
           (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
           (actX:K->B->B) n,W:C group#(A->C->C)))) (b:C->bool)
     (\i. module_tensor (k:A ring)
      (group_continuous_cohomology (subgroup_generated (G:K group) (U:K->bool))
       (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
       (actX:K->B->B) n,W:C group#(A->C->C))
      (group_continuous_cohomology_map
       (subgroup_generated (G:K group) (U:K->bool))
       (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
       (actX:K->B->B) n
       (tensor_lift (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)) X
        (\a w. SND X ((cw:C->C->A) w i) a))
       (tensor_lift (k:A ring)
        (group_continuous_cohomology
         (subgroup_generated (G:K group) (U:K->bool))
         (subtopology (top:K topology) (U:K->bool)) (X:B group#(A->B->B))
         (actX:K->B->B) n,W:C group#(A->C->C))
        (group_continuous_cohomology
         (subgroup_generated (G:K group) (U:K->bool))
         (subtopology (top:K topology) (U:K->bool))
         (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
         (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C))
          (X,W) ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
        (\x w. group_continuous_cohomology_map
         (subgroup_generated (G:K group) (U:K->bool))
         (subtopology (top:K topology) (U:K->bool))
         (tensor_module (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C)))
         (\y. tensor_module_map k (X:B group#(A->B->B),W:C group#(A->C->C))
          (X,W) ((actX:K->B->B) y) ((actW:K->C->C) y)) n
         (\a. module_tensor (k:A ring) (X:B group#(A->B->B),W:C group#(A->C->C))
          a w) x) z)) i)`; `\z:((((num->K)->B)->bool)#C->A)->bool. z`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
  REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `tensor_module (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,
                     W:C group#(A->C->C))`;
                   `group_continuous_cohomology
                    (subgroup_generated (G:K group) (U:K->bool))
                    (subtopology (top:K topology) (U:K->bool))
                    (tensor_module (k:A ring)
                     (X:B group#(A->B->B),W:C group#(A->C->C)))
                    (\y. tensor_module_map k
                     (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                     ((actX:K->B->B) y) ((actW:K->C->C) y)) n`;
                   `tensor_module (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,
                     W:C group#(A->C->C))`;
                   `tensor_lift (k:A ring)
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (X:B group#(A->B->B)) (actX:K->B->B) n,W:C group#(A->C->C))
                    (group_continuous_cohomology
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)))
                     (\y. tensor_module_map k
                      (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                      ((actX:K->B->B) y) ((actW:K->C->C) y)) n)
                    (\x w. group_continuous_cohomology_map
                     (subgroup_generated (G:K group) (U:K->bool))
                     (subtopology (top:K topology) (U:K->bool))
                     (tensor_module (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)))
                     (\y. tensor_module_map k
                      (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                      ((actX:K->B->B) y) ((actW:K->C->C) y)) n
                     (\a. module_tensor (k:A ring)
                      (X:B group#(A->B->B),W:C group#(A->C->C)) a w) x)`;
                   `(\y. group_sum (FST(tensor_module (k:A ring)
                                        (group_continuous_cohomology
                                         (subgroup_generated (G:K group)
                                          (U:K->bool)) (subtopology
                                                        (top:K topology)
                                                        (U:K->bool))
                                         (X:B group#(A->B->B)) (actX:K->B->B) n,
                                         W:C group#(A->C->C)))) (b:C->bool)
                     (\i. module_tensor (k:A ring)
                      (group_continuous_cohomology
                       (subgroup_generated (G:K group) (U:K->bool))
                       (subtopology (top:K topology) (U:K->bool))
                       (X:B group#(A->B->B)) (actX:K->B->B) n,
                       W:C group#(A->C->C))
                      (group_continuous_cohomology_map
                       (subgroup_generated (G:K group) (U:K->bool))
                       (subtopology (top:K topology) (U:K->bool))
                       (X:B group#(A->B->B)) (actX:K->B->B) n
                       (tensor_lift (k:A ring)
                        (X:B group#(A->B->B),W:C group#(A->C->C)) X
                        (\a w. SND X ((cw:C->C->A) w i) a)) y) i))`]
           MODULE_HOMOMORPHISM_COMPOSE |>
           REWRITE_RULE[o_DEF] |> BETA_RULE) THEN
    ASM_REWRITE_TAC[];((MAP_EVERY X_GEN_TAC
                        [`x:((num->K)->B)->bool`; `w:C`] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `group_continuous_cohomology
                  (subgroup_generated (G:K group) (U:K->bool))
                  (subtopology (top:K topology) (U:K->bool))
                  (X:B group#(A->B->B)) (actX:K->B->B) n`;
                 `W:C group#(A->C->C)`; `b:C->bool`;
                 `(cw:C->C->A) w`; `x:((num->K)->B)->bool`; `w:C`]
                   MODULE_TENSOR_BASIS_EXPANSION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];
                  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th])] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
  BETA_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
              REWRITE_TAC[BETA_RULE(MATCH_MP th
                                    (CONJ (ASSUME `(x:((num->K)->B)->bool) IN
                                                   group_carrier(
                                          FST(group_continuous_cohomology
                                          (subgroup_generated (G:K group)
                                          (U:K->bool))
                                          (subtopology (top:K topology) U)
                                          (X:B group#(A->B->B))
                                          (actX:K->B->B) n))`) (ASSUME
                                          `(w:C) IN group_carrier(
                                          FST(W:C group#(A->C->C)))`)))]))
                                                     THEN
  (CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                 `subtopology (top:K topology) (U:K->bool)`;
                 `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `tensor_module (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C))`;
                 `(\y. tensor_module_map k
                   (X:B group#(A->B->B),W:C group#(A->C->C)) (X,W)
                   ((actX:K->B->B) y) ((actW:K->C->C) y))`;
                 `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `(\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a w)`;
                 `tensor_lift (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C)) X
                  (\a w. SND X ((cw:C->C->A) w i) a)`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[];
                  DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  (SUBGOAL_THEN (`group_module_homomorphism (k:A ring)
                  (subgroup_generated (G:K group) (U:K->bool))
                  (X:B group#(A->B->B),X) (actX:K->B->B,actX)
                  (SND X ((cw:C->C->A) w i))`) ASSUME_TAC
  THENL
   [REWRITE_TAC[group_module_homomorphism] THEN
    SUBGOAL_THEN `(cw:C->C->A) w i IN ring_carrier k` ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN] THEN
    MAP_EVERY X_GEN_TAC [`u:K`; `a:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `module_homomorphism (k:A ring) (X:B group#(A->B->B),X)
                  ((actX:K->B->B) u)` MP_TAC THENL
     [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:K group) (U:K->bool)`;
                 `subtopology (top:K topology) (U:K->bool)`;
                 `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `X:B group#(A->B->B)`; `actX:K->B->B`;
                 `SND (X:B group#(A->B->B)) ((cw:C->C->A) w i)`;
                 `tensor_lift (k:A ring)
                  (X:B group#(A->B->B),W:C group#(A->C->C)) X
                  (\a w. SND X ((cw:C->C->A) w i) a) o
                  (\a. module_tensor (k:A ring)
                   (X:B group#(A->B->B),W:C group#(A->C->C)) a w)`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:C) IN b`) o SPEC `i:C` o
                check (fun th ->
      is_forall(concl th) && has_const "module_tensor" th && has_const
        "tensor_lift" th &&
      not(has_const "group_module_homomorphism" th) &&
        not(has_const "group_sum" th) &&
      not(has_const "group_continuous_cohomology_map" th))) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_MAP_SMUL THEN
  EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[]))])]))]);;

(* ------------------------------------------------------------------------- *)
(* Group modules along epimorphisms, twists and counts. A module on which    *)
(* the kernel of an epimorphism p from G onto D acts trivially descends to   *)
(* D, d acting as any preimage of d (GROUP_MODULE_EPIMORPHISM_DESCENT), with *)
(* the same invariants, also on tensor products                              *)
(* (GROUP_INVARIANTS_EPIMORPHISM, TENSOR_MODULE_MAP_EQ,                      *)
(* GROUP_INVARIANTS_TENSOR_EPIMORPHISM). A character chi into the units      *)
(* twists an action (GROUP_MODULE_CHARACTER_TWIST); multiplication is an     *)
(* isomorphism from k(chi) (x) M(chi^-1) onto M                              *)
(* (GROUP_MODULE_TENSOR_RING_MODULE_TWIST); and the invariants of            *)
(* Hom(M,k(chi)) are those of Hom(M(chi^-1),k)                               *)
(* (GROUP_INVARIANTS_DUAL_MODULE_CHARACTER_TWIST). Homomorphisms of modules  *)
(* pull back along group homomorphisms (GROUP_MODULE_HOMOMORPHISM_PULLBACK). *)
(* A module coinduced from a subgroup with n cosets has n times the          *)
(* dimension (GROUP_COINDUCED_DIMENSION_LEFT_COSETS:                         *)
(* GROUP_COINDUCED_DIMENSION with a right transversal chosen from the right  *)
(* cosets), and a finite module over a field with q elements has f times the *)
(* dimension over a field with q^f elements, when the two structures share   *)
(* the group (MODULE_DIMENSION_FINITE_CARRIER_EXP, by counting).             *)
(* ------------------------------------------------------------------------- *)

let GROUP_INVARIANTS_TENSOR_EPIMORPHISM = prove
 (`!k G (D:L group) (X:B group#(A->B->B)) (W:C group#(A->C->C))
    (actX:K->B->B) (actW:K->C->C) actXD actWD (p:K->L).
        group_epimorphism (G,D) p /\
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST X)
               ==> actXD (p g) x = actX g x) /\
        (!g w. g IN group_carrier G /\ w IN group_carrier(FST W)
               ==> actWD (p g) w = actW g w)
        ==> group_invariants D (tensor_module k (X,W))
              (\d. tensor_module_map k (X,W) (X,W) (actXD d) (actWD d)) =
            group_invariants G (tensor_module k (X,W))
              (\g. tensor_module_map k (X,W) (X,W) (actX g) (actW g))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_INVARIANTS_EPIMORPHISM THEN
  EXISTS_TAC `p:K->L` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN AP_THM_TAC THEN
  MATCH_MP_TAC TENSOR_MODULE_MAP_EQ THEN ASM_SIMP_TAC[]);;

let GROUP_MODULE_TENSOR_RING_MODULE_TWIST = prove
 (`!k G (M:B group#(A->B->B)) (act:K->B->B) chi.
    field k /\ group_module k G M act /\
    (!g. g IN group_carrier G ==> ring_unit k (chi g))
    ==> group_module_homomorphism k G
          (tensor_module k ((ring_additive_group k,ring_mul k),M),M)
          ((\g. tensor_module_map k ((ring_additive_group k,ring_mul k),M)
                  ((ring_additive_group k,ring_mul k),M)
                  (\a. ring_mul k (chi g) a)
                  (\x. SND M (ring_inv k (chi g)) (act g x))),
           act)
          (tensor_lift k ((ring_additive_group k,ring_mul k),M) M (SND M)) /\
        module_isomorphism k
          (tensor_module k ((ring_additive_group k,ring_mul k),M),M)
          (tensor_lift k ((ring_additive_group k,ring_mul k),M) M (SND M))`,
  let has_const s th =
    can (find_term (fun t -> is_const t && name_of t = s)) (concl th) in
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ETA_AX; GSYM ring_module] THEN
  SUBGOAL_THEN `module (k:A ring) (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(M:B group#(A->B->B))`;
               `SND(M:B group#(A->B->B))`]
    MODULE_ISOMORPHISM_TENSOR_RING_MODULE) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  CONJ_TAC THENL
    [ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
  (MAP_EVERY X_GEN_TAC [`g:K`; `z:(A#B->A)->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(chi:K->A) g IN ring_carrier k /\ ring_inv k (chi g) IN
    ring_carrier k /\
                ring_mul k (ring_inv k (chi g)) (chi g) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check
          (fun th -> is_forall(concl th) && has_const "ring_unit" th))
    THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism (k:A ring) (M,M) ((act:K->B->B) g) /\
                module_homomorphism k (M,M)
                  (SND M (ring_inv k ((chi:K->A) g))) /\
                module_homomorphism k (ring_module k,ring_module k)
                  (ring_mul k (chi g)) /\
                module k (ring_module k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g:K` o CONJUNCT2 o CONJUNCT2 o
            GEN_REWRITE_RULE I [group_module] o
        check (fun th -> concl th = `group_module (k:A ring) (G:K group)
               (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `ring_module (k:A ring)`; `(chi:K->A) g`]
             MODULE_HOMOMORPHISM_SCALAR_GEN) THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REWRITE_TAC[ring_module]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism (k:A ring) (M,M)
    (\x. SND M (ring_inv k ((chi:K->A) g)) ((act:K->B->B) g x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `M:B
                group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `(act:K->B->B) g`; `SND (M:B group#(A->B->B))
                     (ring_inv k ((chi:K->A) g))`]
                     MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `ring_module (k:A ring)`; `M:B
               group#(A->B->B)`; `ring_module (k:A ring)`;
                 `M:B group#(A->B->B)`; `ring_mul (k:A ring) ((chi:K->A) g)`;
                 `\x. SND (M:B group#(A->B->B))
                   (ring_inv k ((chi:K->A) g)) ((act:K->B->B) g x)`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_module (k:A ring)`; `M:B
               group#(A->B->B)`; `M:B group#(A->B->B)`;
                 `SND(M:B group#(A->B->B))`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `FST(M:B group#(A->B->B))`;
                `SND(M:B group#(A->B->B))`]
      MODULE_BILINEAR_RING_MODULE) THEN REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_module (k:A ring)`; `M:B
               group#(A->B->B)`; `M:B group#(A->B->B)`;
    `\z. tensor_lift (k:A ring) (ring_module k,M) M (SND(M:B group#(A->B->B)))
          (tensor_module_map k (ring_module k,M) (ring_module k,M)
           (ring_mul k ((chi:K->A) g))
             (\x. SND M (ring_inv k (chi g)) ((act:K->B->B) g x)) z)`;
    `\z. (act:K->B->B) g (tensor_lift (k:A ring) (ring_module k,M) M
            (SND(M:B group#(A->B->B))) z)`]
    MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(MODULE_HOMOMORPHISM_COMPOSE |> ISPECL
        [`k:A ring`; `tensor_module (k:A ring)
         (ring_module k,M:B group#(A->B->B))`;
         `tensor_module (k:A ring) (ring_module k,M:B group#(A->B->B))`;
           `M:B group#(A->B->B)`]) THEN
      DISCH_THEN(MP_TAC o SPECL
        [`tensor_module_map (k:A ring) (ring_module k,M) (ring_module k,M)
         (ring_mul k ((chi:K->A) g))
             (\x. SND (M:B group#(A->B->B)) (ring_inv k (chi g))
              ((act:K->B->B) g x))`;
         `tensor_lift (k:A ring) (ring_module k,M) M
           (SND(M:B group#(A->B->B)))`]) THEN
      ASM_REWRITE_TAC[o_DEF];
      MP_TAC(MODULE_HOMOMORPHISM_COMPOSE |> ISPECL
        [`k:A ring`; `tensor_module (k:A ring)
         (ring_module k,M:B group#(A->B->B))`;
         `M:B group#(A->B->B)`; `M:B group#(A->B->B)`]) THEN
      DISCH_THEN(MP_TAC o SPECL
        [`tensor_lift (k:A ring) (ring_module k,M) M
         (SND(M:B group#(A->B->B)))`;
         `(act:K->B->B) g`]) THEN
      ASM_REWRITE_TAC[o_DEF];
      MAP_EVERY X_GEN_TAC [`a:A`; `m:B`] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      (SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:A) IN group_carrier(FST(ring_module (k:A ring)))` THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(act:K->B->B) g m IN
    group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th ->
      concl th = `module_homomorphism (k:A ring) (M:B group#(A->B->B),M)
        ((act:K->B->B) g)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`] MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`] MODULE_MUL_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ring_mul (k:A ring) ((chi:K->A) g) a`;
                              `SND (M:B group#(A->B->B))
                                (ring_inv k ((chi:K->A) g))
                                ((act:K->B->B) g m)`] o
    check (fun th -> is_forall(concl th) && has_const "tensor_lift" th &&
           has_const "module_tensor" th)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
          [MODULE_HOMOMORPHISM_GEN] o check (fun th ->
      concl th = `module_homomorphism (k:A ring) (M:B group#(A->B->B),M)
        ((act:K->B->B) g)`)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th])) THEN
      (SUBGOAL_THEN `ring_mul (k:A ring) ((chi:K->A) g)
       (ring_mul k a (ring_inv k (chi g))) = a`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_mul (k:A ring) a
    (ring_mul k (ring_inv k ((chi:K->A) g)) (chi g))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM; RING_MUL_ASSOC; RING_MUL; RING_INV];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RID]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(AP_THM
                      (AP_TERM `SND (M:B group#(A->B->B))` th)
                      `(act:K->B->B) g m`)]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV])];
    (DISCH_THEN(MP_TAC o SPEC `z:(A#B->A)->bool`) THEN ASM_REWRITE_TAC[])]));;

let MODULE_DIMENSION_FINITE_CARRIER_EXP = prove
 (`!r s (M:B group#(A->B->B)) (N:B group#(C->B->B)) q f.
        field r /\ field s /\
        FINITE(ring_carrier r) /\ FINITE(ring_carrier s) /\
        module r M /\ module s N /\ FST N = FST M /\
        FINITE(group_carrier(FST M)) /\
        CARD(ring_carrier r) = q /\ CARD(ring_carrier s) = q EXP f /\ 2 <= q
        ==> module_dimension r M = f * module_dimension s N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] CARD_MODULE_DIMENSION) THEN
  MP_TAC(ISPECL [`s:C ring`; `N:B group#(C->B->B)`] CARD_MODULE_DIMENSION) THEN
  ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE] THEN
  REWRITE_TAC[EXP_EXP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EQ_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= q ==> ~(q = 0) /\ ~(q = 1)`] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Discrete modules and continuous cohomology. The twist of a discrete       *)
(* module by a character with open kernel is discrete                        *)
(* (DISCRETE_GROUP_MODULE_CHARACTER_TWIST), and so is the pullback of any    *)
(* module along a continuous homomorphism onto a group with the discrete     *)
(* topology (DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE). For N open normal in  *)
(* G of index invertible in the field, H^1(G,M) is the G-invariants of       *)
(* H^1(N,M) (CARD_GROUP_CONTINUOUS_COHOMOLOGY_1_RESTRICTION_COPRIME, from    *)
(* the inflation-restriction sequence, and                                   *)
(* MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_RESTRICTION_COPRIME). The  *)
(* cohomology maps of G-module homomorphisms are equivariant for the         *)
(* conjugation actions                                                       *)
(* (GROUP_MODULE_HOMOMORPHISM_CONTINUOUS_COHOMOLOGY_CONJUGATION), so by      *)
(* GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_TENSOR the invariants of H^n(N,M),    *)
(* for M a twist of X (x) W with N trivial on W, have the dimension of the   *)
(* invariants of Y (x) W for Y isomorphic to H^n(N,X)                        *)
(* (GROUP_INVARIANTS_CONTINUOUS_COHOMOLOGY_TENSOR_DIMENSION).                *)
(* Isomorphic discrete modules have cohomology of the same dimension         *)
(* (MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHIC).                *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE = prove
 (`!r G (top:K topology) D (rho:K->L) (M:B group#(A->B->B)) (act:L->B->B).
        topological_group G top /\ group_homomorphism(G,D) rho /\
        continuous_map (top,discrete_topology(group_carrier D)) rho /\
        group_module r D M act
        ==> discrete_group_module r G top M (\g. act (rho g))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
  MAP_EVERY EXISTS_TAC
   [`D:L group`; `discrete_topology(group_carrier(D:L group))`] THEN
  ASM_REWRITE_TAC[discrete_group_module; OPEN_IN_DISCRETE_TOPOLOGY;
                  GROUP_STABILIZER_SUBSET_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness of H^0, H^1 and H^2. H^0 is a set of invariants                *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0). For H^1, Mazur's lemma            *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT of FLT/pfiniteness.ml)     *)
(* applies with p the characteristic of r, because G_K satisfies the         *)
(* p-finiteness condition (PADIC_GALOIS_P_FINITENESS_CONDITION): for S open, *)
(* the subgroup S' of S fixing 1 in F_p(1) is open, H^1(S',F_p(1)) is finite *)
(* (PADIC_GALOIS_H1_TWIST_FINITE_OPEN), and S' acts trivially on F_p(1), so  *)
(* its continuous crossed homomorphisms are its continuous homomorphisms to  *)
(* Z/p (CONTINUOUS_CROSSED_HOMOMORPHISMS_TRIVIAL_EQ,                         *)
(* RING_ADDITIVE_GROUP_INTEGER_MOD_RING); and a continuous homomorphism on S *)
(* is determined by its restrictions to S' and to representatives of the     *)
(* finitely many cosets of S'                                                *)
(* (FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_FINITE_INDEX). H^2 is isomorphic   *)
(* to the dual of H^0 of the twisted dual module (CFT_LOCAL_DUALITY, with    *)
(* the isomorphism of CFT_LOCAL_H2_TWIST and the discrete twist              *)
(* PADIC_GALOIS_DISCRETE_CYCLOTOMIC_TWIST), which is finite                  *)
(* (CARD_DUAL_MODULE, MODULE_ISOMORPHISM_FINITE).                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_FINITE_INDEX = prove
 (`!G (top:K topology) (A:B group) U.
        U subgroup_of G /\
        FINITE {left_coset G x U | x | x IN group_carrier G} /\
        FINITE(group_carrier A) /\
        FINITE(continuous_group_homomorphisms
                 (subgroup_generated G U,subtopology top U) A)
        ==> FINITE(continuous_group_homomorphisms (G,top) A)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC `R = IMAGE (\C:K->bool. @x:K. x IN C)
                    {left_coset G x U | x | x IN group_carrier G}` THEN
  SUBGOAL_THEN `FINITE(R:K->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!g:K. g IN group_carrier G
          ==> (@x:K. x IN left_coset G g U) IN R /\
              (@x:K. x IN left_coset G g U) IN group_carrier G /\
              group_mul G (group_inv G (@x:K. x IN left_coset G g U)) g IN U`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@x:K. x IN left_coset G g U) IN left_coset G g U`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:K` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(@x:K. x IN left_coset G g U) IN group_carrier G`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[LEFT_COSET; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `left_coset G g (U:K->bool)` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `g:K` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `(@x:K. x IN left_coset G g U)`;
                     `g:K`] IN_LEFT_COSET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G (@x:K. x IN left_coset G g U)) g =
        group_inv G (group_mul G (group_inv G g) (@x:K. x IN left_coset G g U))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV]; ALL_TAC] THEN
      ASM_SMT_TAC[subgroup_of]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(R:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\f:K->B. (RESTRICTION U f,RESTRICTION R f)`;
                 `continuous_group_homomorphisms (G,top:K topology)
                  (A:B group)`]
    FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`f1:K->B`; `f2:K->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:K` THEN
    ASM_CASES_TAC `(g:K) IN group_carrier G` THENL
     [ALL_TAC;
      MAP_EVERY UNDISCH_TAC [`(f1:K->B) IN EXTENSIONAL (group_carrier G)`;
                             `(f2:K->B) IN EXTENSIONAL (group_carrier G)`] THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
      is_forall(concl th) && can (find_term is_select) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `x = @x:K. x IN left_coset G g U` THEN STRIP_TAC THEN
    SUBGOAL_THEN `g = group_mul G x (group_mul G (group_inv G x) (g:K))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G x) (g:K) IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `A:B group`; `f1:K->B`]
           GROUP_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`G:K group`; `A:B group`; `f2:K->B`]
           GROUP_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    BINOP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o C AP_THM `x:K` o check (fun th ->
        is_eq(concl th) && rand(rator(lhs(concl th))) = `R:K->bool`)) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      FIRST_X_ASSUM(MP_TAC o C AP_THM `group_mul G (group_inv G x) (g:K)` o
        check (fun th -> is_eq(concl th) &&
                         rand(rator(lhs(concl th))) = `U:K->bool`)) THEN
      ASM_REWRITE_TAC[RESTRICTION]];
    DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  (MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `continuous_group_homomorphisms
      (subgroup_generated (G:K group) U,subtopology (top:K topology) U)
      (A:B group) CROSS
    {f:K->B | (!x. x IN R ==> f x IN group_carrier A) /\
              (!x. ~(x IN R) ==> f x = ARB)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_CROSS THEN ASM_SIMP_TAC[FINITE_FUNSPACE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS; IN_ELIM_THM] THEN
  X_GEN_TAC `f:K->B` THEN REWRITE_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS] THEN
  STRIP_TAC THEN REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN EXISTS_TAC `f:K->B` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICTION];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `f:K->B` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; TOPSPACE_SUBTOPOLOGY;
                 IN_INTER; RESTRICTION];
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM SET_TAC[]]));;

let CONTINUOUS_CROSSED_HOMOMORPHISMS_TRIVIAL_EQ = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = x)
        ==> continuous_crossed_homomorphisms G top M act =
            continuous_group_homomorphisms (G,top) (FST M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[CONTINUOUS_CROSSED_HOMOMORPHISMS_TRIVIAL] THEN
  REWRITE_TAC[SUBSET; continuous_crossed_homomorphisms;
              crossed_homomorphisms; IN_CONTINUOUS_GROUP_HOMOMORPHISMS;
              IN_ELIM_THM; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `f:K->B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier(FST M))
        ==> FINITE(group_carrier
                    (FST(group_continuous_cohomology G top M act 0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
    `group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_REWRITE_TAC[group_invariants] THEN SET_TAC[]);;

let PADIC_GALOIS_DISCRETE_CYCLOTOMIC_TWIST = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p (r:A ring).
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    prime p /\ field r /\ ring_char r = p
    ==> discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
          (ring_additive_group r,ring_mul r)
          (\g y. ring_mul r (ring_of_int r (cyclotomic_character c p g)) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `j:B->C` THEN
    UNDISCH_TAC `field_extension(k:B ring,c:C ring) j` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `z:C`; `p:num`;
                 `r:A ring`;
                 `(ring_additive_group r,ring_mul r):A group#(A->A->A)`]
    DISCRETE_GROUP_MODULE_CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
               REWRITE_RULE[ring_module] MODULE_RING_MODULE]);;

let PADIC_GALOIS_P_FINITENESS_CONDITION = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p.
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\ prime p
    ==> p_finiteness_condition p (galois_group(k,c) j)
                                 (krull_topology(k,c) j)`,
  let has_const s th =
    can (find_term (fun t -> is_const t && name_of t = s)) (concl th) in
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(integer_mod_ring p) /\ FINITE(ring_carrier(integer_mod_ring p)) /\
    ring_char(integer_mod_ring p) = p`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                    INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `p:num`; `integer_mod_ring p`]
    PADIC_GALOIS_DISCRETE_CYCLOTOMIC_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,c) (j:B->C)) (krull_topology(k,c) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC]) THEN
  (REWRITE_TAC[p_finiteness_condition] THEN X_GEN_TAC `S:(C->C)->bool` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `V = group_stabilizer (galois_group(k:B ring,c:C ring) j)
          (\g y. ring_mul (integer_mod_ring p)
                  (ring_of_int (integer_mod_ring p)
                   (cyclotomic_character c p g))
                  y)
          (ring_1(integer_mod_ring p))` THEN
  SUBGOAL_THEN
   `(V:(C->C)->bool) subgroup_of galois_group(k:B ring,c:C ring) j /\
    open_in (krull_topology(k,c) j) V`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> has_const "discrete_group_module" th &&
                       has_const "cyclotomic_character" th)) THEN
    EXPAND_TAC "V" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
      EXISTS_TAC `ring_carrier(integer_mod_ring p)` THEN
      REWRITE_TAC[RING_1] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_module]) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP];
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(S INTER V:(C->C)->bool) subgroup_of galois_group(k:B ring,c:C ring) j /\
    open_in (krull_topology(k,c) j) (S INTER V)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; OPEN_IN_INTER]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `p:num`; `integer_mod_ring p`; `S INTER V:(C->C)->bool`]
    PADIC_GALOIS_H1_TWIST_FINITE_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`;
    `subgroup_generated (galois_group(k:B ring,c:C ring) j) (S INTER V)`;
    `subtopology (krull_topology(k:B ring,c:C ring) j) (S INTER V)`;
    `(ring_additive_group(integer_mod_ring p),
      ring_mul(integer_mod_ring p)):int group#(int->int->int)`;
    `\g y. ring_mul (integer_mod_ring p)
            (ring_of_int (integer_mod_ring p)
             (cyclotomic_character (c:C ring) p g))
            y`] CARD_GROUP_CONTINUOUS_COHOMOLOGY_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
                 RING_ADDITIVE_GROUP];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC]) THEN
  (MP_TAC(ISPECL
   [`subgroup_generated (galois_group(k:B ring,c:C ring) j) (S INTER V)`;
    `subtopology (krull_topology(k:B ring,c:C ring) j) (S INTER V)`;
    `(ring_additive_group(integer_mod_ring p),
      ring_mul(integer_mod_ring p)):int group#(int->int->int)`;
    `\g y. ring_mul (integer_mod_ring p)
            (ring_of_int (integer_mod_ring p)
             (cyclotomic_character (c:C ring) p g))
            y`] CONTINUOUS_CROSSED_HOMOMORPHISMS_TRIVIAL_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RING_ADDITIVE_GROUP] THEN
    MAP_EVERY X_GEN_TAC [`g:C->C`; `y:int`] THEN
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    UNDISCH_TAC `(g:C->C) IN V` THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
    SIMP_TAC[RING_MUL_RID; RING_OF_INT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_ADDITIVE_GROUP_INTEGER_MOD_RING]) THEN
  MATCH_MP_TAC FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_FINITE_INDEX THEN
  EXISTS_TAC `S INTER V:(C->C)->bool` THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET;
               SUBTOPOLOGY_SUBTOPOLOGY;
               SET_RULE `(S:A->bool) INTER (S INTER V) = S INTER V`;
               FINITE_INTEGER_MOD_GROUP] THEN
  SUBGOAL_THEN
   `(S INTER V:(C->C)->bool) subgroup_of
    subgroup_generated (galois_group(k:B ring,c:C ring) j) S`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; INTER_SUBSET];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
  EXISTS_TAC `subtopology (krull_topology(k:B ring,c:C ring) j) S` THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; OPEN_IN_OPEN_SUBTOPOLOGY;
               INTER_SUBSET]));;

let PADIC_GALOIS_COHOMOLOGY_FINITE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) (r:A ring)
    (M:D group#(A->D->D)) (act:(C->C)->D->D).
    prime q /\ finite_extension(padic_number_field q,k) h /\
    algebraic_extension(k,c) j /\ algebraically_closed_field c /\
    galois_extension(k,c) j /\
    field r /\ FINITE(ring_carrier r) /\
    discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
      M act /\
    FINITE(group_carrier(FST M))
    ==> !i. i <= 2
            ==> FINITE(group_carrier(FST(group_continuous_cohomology
                         (galois_group(k,c) j) (krull_topology(k,c) j)
                         M act i)))`,
  let has_const s th =
    can (find_term (fun t -> is_const t && name_of t = s)) (concl th) in
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(r:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k:B ring,c:C ring) j) (krull_topology(k,c) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  REWRITE_TAC[ARITH_RULE `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THENL
  [(MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);
   (MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_char(r:A ring)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PADIC_GALOIS_P_FINITENESS_CONDITION THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `h:((num->int->bool)#(num->int->bool)->bool)->B`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_GROUP_POW_RING_CHAR THEN
    ASM_REWRITE_TAC[]]);
   (MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `ring_char(r:A ring)`; `r:A ring`] CFT_LOCAL_H2_TWIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `invf:(((num->C->C)->A)->bool)->A`) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `ring_char(r:A ring)`; `r:A ring`; `M:D group#(A->D->D)`;
                 `act:(C->C)->D->D`; `invf:(((num->C->C)->A)->bool)->A`]
    CFT_LOCAL_DUALITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `2`) THEN
  REWRITE_TAC[LE_REFL; SUB_REFL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP MODULE_ISOMORPHISM_FINITE th]) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `ring_char(r:A ring)`; `r:A ring`]
    PADIC_GALOIS_DISCRETE_CYCLOTOMIC_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `discrete_group_module (r:A ring) (galois_group(k:B ring,c:C ring) j)
      (krull_topology(k,c) j) (dual_module r (M:D group#(A->D->D)))
      (hom_module_action (galois_group(k,c) j) M (act:(C->C)->D->D)
         (\g a. ring_mul r
                 (ring_of_int r (cyclotomic_character c (ring_char r) g)) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY; ring_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:D group#(A->D->D)`] CARD_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_continuous_cohomology (galois_group(k:B ring,c:C ring) j)
       (krull_topology(k,c) j) (dual_module (r:A ring) (M:D group#(A->D->D)))
       (hom_module_action (galois_group(k,c) j) M (act:(C->C)->D->D)
          (\g a. ring_mul r
                  (ring_of_int r (cyclotomic_character c (ring_char r) g)) a))
       0`] CARD_DUAL_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
    MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module] o check (fun th ->
        has_const "discrete_group_module" th && has_const "dual_module" th));
    SIMP_TAC[]])]);;

(* ------------------------------------------------------------------------- *)
(* Kummer theory at a finite level. For L containing mu_q, the Kummer        *)
(* sequence of c^x and Hilbert 90 give H^1(Gal(c/L),mu_q) as L^x/L^xq        *)
(* (GROUP_CONTINUOUS_KUMMER_CONNECTING_EPIMORPHISM at Gal(c/L), with L^x the *)
(* invariants by KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP), compatibly with the  *)
(* action of G_K on the unit group of L through restriction                  *)
(* (GROUP_MODULE_GALOIS_LEVEL_UNIT_GROUP, sunitgalois'                       *)
(* GROUP_MODULE_FIRST_ISOMORPHISM and MODULE_MAPS_INTEGER_MOD_RING); and     *)
(* mu_q is F_q(1) (KUMMER_ROOTS_CYCLOTOMIC_MODULE_ISOMORPHISM), so L^x/L^xq  *)
(* is H^1(Gal(c/L),F_q(1)) with the conjugation action                       *)
(* (PADIC_LEVEL_KUMMER_COHOMOLOGY_1). KUMMER_ROOTS_UNIT_GROUP_EQ and         *)
(* CYCLOTOMIC_CHARACTER_SUBFIELD describe the roots of unity of a subfield.  *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOTS_UNIT_GROUP_EQ = prove
 (`!(l:B ring) n.
        kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) n =
        (subgroup_generated (unit_group l)
           {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l},
         \j x. group_zpow (unit_group l) x j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kummer_roots; PAIR_EQ] THEN
  ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; group_kernel; UNIT_GROUP;
              UNIT_GROUP_POW] THEN
  MESON_TAC[RING_UNIT_IN_CARRIER]);;

let KUMMER_ROOTS_CYCLOTOMIC_MODULE_ISOMORPHISM = prove
 (`!(l:A ring) p (G:(A->A)group).
        field l /\ prime p /\ (?z. z IN ring_carrier l /\ ring_order l z = p) /\
        (!g. g IN group_carrier G ==> ring_automorphism l g)
        ==> ?u. group_module_homomorphism (integer_mod_ring p) G
                 (kummer_roots
                   (unit_group l,\j x. group_zpow (unit_group l) x j) p,
                  (ring_additive_group(integer_mod_ring p),
                   ring_mul(integer_mod_ring p)))
                 ((\f x. f x),
                  (\g a. ring_mul (integer_mod_ring p)
                          (ring_of_int (integer_mod_ring p)
                             (cyclotomic_character l p g)) a))
                 u /\
                module_isomorphism (integer_mod_ring p)
                 (kummer_roots
                   (unit_group l,\j x. group_zpow (unit_group l) x j) p,
                  (ring_additive_group(integer_mod_ring p),
                   ring_mul(integer_mod_ring p)))
                 u`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
     ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "snd"))) THEN
  SUBGOAL_THEN
   `?f. group_isomorphism
          (FST(kummer_roots
                (unit_group l,\j x. group_zpow (unit_group l) x j) p),
           ring_additive_group(integer_mod_ring p))
          (f:A->int)`
  (X_CHOOSE_TAC `f:A->int`) THENL
   [REWRITE_TAC[GSYM isomorphic_group] THEN
    MATCH_MP_TAC ISOMORPHIC_FINITE_CYCLIC_GROUPS THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING] THEN
    CONJ_TAC THEN MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; FINITE_INTEGER_MOD_RING;
                 CARD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  EXISTS_TAC `f:A->int` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM)) THEN
  (SUBGOAL_THEN
   `!x. x IN group_carrier(FST(kummer_roots
            (unit_group l,\j x. group_zpow (unit_group l) x j) p))
        ==> (f:A->int) x IN ring_carrier(integer_mod_ring p) /\
            !m. f (group_zpow (unit_group l) x m) =
                ring_mul (integer_mod_ring p)
                  (ring_of_int (integer_mod_ring p) m) (f x)`
  (LABEL_TAC "fz") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `f:A->int`)) (concl th) &&
      name_of(fst(strip_comb(concl th))) = "group_homomorphism")) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `x:A` (MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)) THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `m:int` THEN
    SUBGOAL_THEN
     `group_zpow (FST(kummer_roots
        (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)) =
      group_zpow (unit_group l)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[kummer_roots; GROUP_ZPOW_SUBGROUP_GENERATED]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(REWRITE_RULE[ring_module]
      (ISPEC `integer_mod_ring p` MODULE_RING_MODULE)) THEN
    DISCH_THEN(MP_TAC o SPECL [`m:int`; `(f:A->int) x`] o
      MATCH_MP MODULE_OF_INT_SMUL) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> cyclotomic_character (l:A ring) p g IN
            ring_carrier(integer_mod_ring p) /\
            !x. x IN group_carrier(FST(kummer_roots
                     (unit_group l,\j x. group_zpow (unit_group l) x j) p))
                ==> (g:A->A) x =
                    group_zpow (unit_group l) x
                      (cyclotomic_character (l:A ring) p g)`
  (LABEL_TAC "chi") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `p:num`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cyclotomic_character l p (g:A->A) IN ring_carrier(integer_mod_ring p)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN X_GEN_TAC `x:A` THEN
    USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= cyclotomic_character l p (g:A->A)` MP_TAC THENL
     [UNDISCH_TAC
       `cyclotomic_character l p (g:A->A) IN
        ring_carrier(integer_mod_ring p)` THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP INT_OF_NUM_OF_INT th)]) THEN
    REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW];
    ALL_TAC]) THEN
  (REWRITE_TAC[group_module_homomorphism; MODULE_ISOMORPHISM_GEN;
              MODULE_HOMOMORPHISM_GEN] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "snd" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(TAUT `a /\ b ==> (a /\ b) /\ a`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:int`; `x:A`] THEN STRIP_TAC THEN
    USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN MATCH_MP_TAC INT_REM_LT THEN
    UNDISCH_TAC `a IN ring_carrier(integer_mod_ring p)` THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN STRIP_TAC THEN
    USE_THEN "chi" (MP_TAC o C MP (ASSUME `(g:A->A) IN group_carrier G`) o
      SPEC `g:A->A`) THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "fz" (fun th -> ASM_SIMP_TAC[th])]));;

let CYCLOTOMIC_CHARACTER_SUBFIELD = prove
 (`!(c:C ring) s n.
        s subfield_of c /\
        {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c} SUBSET s
        ==> cyclotomic_character (subfield_generated c s) n =
            cyclotomic_character c n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; cyclotomic_character] THEN
  X_GEN_TAC `f:C->C` THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; RING_POW_SUBFIELD_GENERATED;
               SUBFIELD_GENERATED] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM SET_TAC[]);;
