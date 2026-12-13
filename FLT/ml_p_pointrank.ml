(* ========================================================================= *)
(* The rank of a module over a finite algebra with points in discrete        *)
(* valuation rings, from the multiplicities at the points.                   *)
(*                                                                           *)
(* O is a discrete valuation ring and Tr a finite free O-algebra with        *)
(* finitely many points chp i : Tr -> Ap i (i < n) into discrete valuation   *)
(* rings Ap i finite over O. The points are jointly injective, and there is  *)
(* a conductor: a nonzero a in O such that every tuple (hAp i a * y i) of    *)
(* values is the tuple of values of an element of Tr. sm is an O-submodule   *)
(* of the functions gm -> O, finite free over O, with an action ac of Tr     *)
(* that extends the scalars; Tr is generated as a ring by O and the          *)
(* elements tl l (l in ls). For every point i the functions with values in   *)
(* the field of fractions Fr i of Ap i spanned by sm carry maps thf i l      *)
(* that continue the action of the tl l, and the common eigenspace of the    *)
(* thf i l for the eigenvalues chp i (tl l) has dimension dm.                *)
(*                                                                           *)
(* Main statements.                                                          *)
(*   MODULE_DIMENSION_POINT_MULTIPLICITY: rank_O sm = dm * rank_O Tr, and    *)
(*     for every point pt : Tr -> O over O the part of sm killed by the      *)
(*     kernel of pt has rank dm.                                             *)
(*   MODULE_POINT_MULTIPLICITY_FAITHFUL: if dm is not 0 then Tr acts         *)
(*     faithfully on sm.                                                     *)
(*   MLPR_MODULE_DIMENSION_POINT_MULTIPLICITY_GEN: both, without             *)
(*     completeness and residue fields (hAp i injective is assumed).         *)
(*   MLPR_POINT_KERNEL_RANK: at one point i, the part of sm killed by the    *)
(*     kernel of chp i has rank rank_O (Ap i) * dm.                          *)
(*   MLPR_LATTICE_DIMENSION: over a principal ideal domain D with field of   *)
(*     fractions L, the elements of a finitely generated D-module that fall  *)
(*     into an m-dimensional L-subspace of the L-span of its image form a    *)
(*     free D-module of rank m.                                              *)
(*                                                                           *)
(* How the proofs go. Ranks over a principal ideal domain are compared by    *)
(* monomorphisms in both directions (section 1). The rank of Tr is the sum   *)
(* of the ranks of the Ap i, and the rank of a Tr-module that is finite free *)
(* over O is the sum of the ranks of its parts killed by the kernels of the  *)
(* points: the components of the conductor give monomorphisms to and from    *)
(* the product (section 4). At one point the classes with values in Ap i in  *)
(* the eigenspace are a lattice, free of rank dm over Ap i (section 2), of   *)
(* rank rank_O (Ap i) * dm over O by the tower law; the extraction map of    *)
(* the point and the first coordinate with respect to a basis of Ap i over   *)
(* O are monomorphisms between the lattice and the part of sm (section 5).   *)
(* A point with values in O factors through one chp i, and Ap i is then of   *)
(* rank 1 (section 6).                                                       *)
(*                                                                           *)
(* needs: Library/linear_algebra.ml (dimension of products, tower law);      *)
(* Algebra/completion.ml (adically_complete in the applied statement);       *)
(* FLT/artinlocal.ml (residue_map); FLT/ml_p_dvrpoints.ml (points            *)
(* of a finite algebra over a discrete valuation ring: extraction at a       *)
(* point, components of the conductor, divisibility).                        *)
(* ========================================================================= *)

let ml_p_pointrank_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := false;;
needs "FLT/ml_p_dvrpoints.ml";;

let ml_p_pointrank_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* EXPAND_TAC for a name introduced by ABBREV_TAC: the oldest assumption     *)
(* "term = name" is the abbreviation, also when later assumptions are        *)
(* equations with the same variable on the right.                            *)

let MLPR_EXPAND_TAC s : tactic =
  fun (asl,w) ->
    let th = snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && is_var(rand c) && fst(dest_var(rand c)) = s) (rev asl)) in
    (SUBST1_TAC(SYM th) THEN BETA_TAC) (asl,w);;

(* ========================================================================= *)
(* Section 1. Ranks of finite free modules over a principal ideal domain:    *)
(* monotone under monomorphisms, equal under monomorphisms both ways;        *)
(* submodules are finite free.                                               *)
(* ========================================================================= *)

let MLPR_MODULE_DIMENSION_MONO_LE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        PID r /\ module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N /\
        module_monomorphism r (M,N) f
        ==> module_dimension r M <= module_dimension r N`,
  REWRITE_TAC[FORALL_PAIR_THM; finite_free_module] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `d:A->C->C`;
    `f:B->C`] THEN
  REWRITE_TAC[module_monomorphism; module_homomorphism;
              group_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lin"))
         (LABEL_TAC "inj" o CONJUNCT2))))))) THEN
  SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_DIMENSION_FINITE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,d:A->C->C)`; `c:C->bool`]
    MODULE_DIMENSION_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `abelian_group (G:B group) /\ abelian_group (H:C group)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  UNDISCH_TAC `module_basis r (G:B group,e:A->B->B) b` THEN
  UNDISCH_TAC `module_basis r (H:C group,d:A->C->C) c` THEN
  REWRITE_TAC[module_basis] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN b ==> (f:B->C) x IN group_carrier H` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G:B group,H:C group) (f:B->C)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_independent r (H:C group,d:A->C->C) (IMAGE (f:B->C) b)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `cf:B->A` THEN STRIP_TAC THEN
    UNDISCH_TAC `module_independent r (G:B group,e:A->B->B) b` THEN
    REWRITE_TAC[module_independent] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:B->bool`; `cf:B->A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_SUM; GROUP_ID] THEN
    MP_TAC(ISPECL [`G:B group`; `H:C group`; `f:B->C`; `b:B->bool`;
                   `\x:B. (e:A->B->B) (cf x) x`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `b:B->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ASM_SMT_TAC[MODULE_SMUL; SUBSET]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(f:B->C) (group_id G) = group_id H` SUBST1_TAC THENL
     [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `group_id (H:C group)`)) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN USE_THEN "lin" MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `d:A->C->C`; `IMAGE (f:B->C) b`;
                 `c:C->bool`] PID_INDEPENDENT_CARD_LE_SPAN) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(ARITH_RULE `m = n ==> m <= k ==> n <= k`) THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[SUBSET]);;

let MLPR_MODULE_DIMENSION_MONO_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f1 f2.
        PID r /\ module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N /\
        module_monomorphism r (M,N) f1 /\ module_monomorphism r (N,M) f2
        ==> module_dimension r M = module_dimension r N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THEN
  MATCH_MP_TAC MLPR_MODULE_DIMENSION_MONO_LE THENL
   [EXISTS_TAC `f1:B->C`; EXISTS_TAC `f2:C->B`] THEN
  ASM_REWRITE_TAC[]);;

let MLPR_FINITE_FREE_SUBMODULE = prove
 (`!r G (e:A->B->B) s.
        PID r /\ module r (G,e) /\ finite_free_module r (G,e) /\
        submodule r (G,e) s
        ==> finite_free_module r (subgroup_generated G s,e) /\
            module_dimension r (subgroup_generated G s,e) <=
            module_dimension r (G,e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
                    ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `module_basis r (subgroup_generated G s,(e:A->B->B)) c`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                   `c:B->bool`] MODULE_BASIS_SUBMODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `module r (subgroup_generated G s,(e:A->B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_DIMENSION_FINITE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G s:B group,e:A->B->B)`;
                 `c:B->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[]);;

let MLPR_SUBMODULE_FINITE_FREE = prove
 (`!r G (e:A->B->B) s.
        PID r /\ module r (G,e) /\ finite_free_module r (G,e) /\
        submodule r (G,e) s
        ==> finite_free_module r (subgroup_generated G s,e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP MLPR_FINITE_FREE_SUBMODULE));;

(* A finite free module of nonzero dimension has a nonzero element.          *)

let MLPR_FINITE_FREE_NONZERO_ELEMENT = prove
 (`!r G (e:A->B->B).
        ~(ring_1 r = ring_0 r) /\ module r (G,e) /\
        finite_free_module r (G,e) /\ ~(module_dimension r (G,e) = 0)
        ==> ?x. x IN group_carrier G /\ ~(x = group_id G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
                    MP_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_DIMENSION_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
      MODULE_BASIS_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
      MODULE_INDEPENDENT_NONZERO) THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10; FST] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[module_basis]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

(* A module homomorphism with trivial kernel is a monomorphism.              *)

let MLPR_MODULE_MONOMORPHISM_KERNEL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
             ==> x = group_id(FST M))
        ==> module_monomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; module_monomorphism;
              GROUP_MONOMORPHISM_ALT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[module_homomorphism]);;

(* ========================================================================= *)
(* Section 2. Lattices in vector spaces over a field of fractions. D is an   *)
(* integral domain with field of fractions L through j; an L-space (G,e) is  *)
(* a D-module through j, and jm is a homomorphism of D-modules from (H,eH).  *)
(* ========================================================================= *)

let MLPR_RING_MUL_ROTATE = RING_RULE
 `!r (a:A) b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r (ring_mul r b c) a = ring_mul r (ring_mul r a b) c`;;

let MLPR_RING_SUB_ADD = RING_RULE
 `!r (x:A) y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r (ring_sub r x y) y = x`;;

(* ------------------------------------------------------------------------- *)
(* Every element of the L-span of the image of jm becomes an element of the  *)
(* image after multiplication by a nonzero element of D.                     *)
(* ------------------------------------------------------------------------- *)

let MLPR_FRACTION_SPAN_DENOMINATOR = prove
 (`!(D:P ring) (L:Q ring) (j:P->Q) (H:U group) (eH:P->U->U)
    (G:V group) (e:Q->V->V) (jm:U->V) z.
        field_of_fractions (D,L) j /\
        module D (H,eH) /\ module L (G,e) /\
        module_homomorphism D ((H,eH),(G,\u. e (j u))) jm /\
        z IN module_span L (G,e) (IMAGE jm (group_carrier H))
        ==> ?v u. v IN ring_carrier D /\ ~(v = ring_0 D) /\
                  u IN group_carrier H /\ e (j v) z = jm u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  GEN_REWRITE_TAC LAND_CONV [module_homomorphism] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lin")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frac"))) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  (* scaling: a denominator v for x gives the denominator w * v *)
  SUBGOAL_THEN
   `!w x v u. w IN ring_carrier (D:P ring) /\ x IN group_carrier (G:V group) /\
              v IN ring_carrier D /\ u IN group_carrier (H:U group) /\
              (e:Q->V->V) ((j:P->Q) v) x = (jm:U->V) u
              ==> e (j (ring_mul D w v)) x = jm ((eH:P->U->U) w u)`
  (LABEL_TAC "scale") THENL
   [REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* addition: one denominator q for x and y *)
  SUBGOAL_THEN
   `!q x y a b. q IN ring_carrier (L:Q ring) /\
                x IN group_carrier (G:V group) /\ y IN group_carrier G /\
                a IN group_carrier (H:U group) /\ b IN group_carrier H /\
                (e:Q->V->V) q x = (jm:U->V) a /\ e q y = jm b
                ==> e q (group_mul G x y) = jm (group_mul H a b)`
  (LABEL_TAC "addn") THENL
   [REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span L (G:V group,e:Q->V->V) (IMAGE (jm:U->V) (group_carrier H))
    SUBSET
    {z | z IN group_carrier G /\
         ?v u. v IN ring_carrier (D:P ring) /\ ~(v = ring_0 D) /\
               u IN group_carrier (H:U group) /\ e ((j:P->Q) v) z = jm u}`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `y:V` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:U` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 D:P`; `u:U`] THEN
    ASM_REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[integral_domain]; ASM_SMT_TAC[MODULE_1_SMUL]]] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    MAP_EVERY EXISTS_TAC [`ring_1 D:P`; `group_id H:U`] THEN
    ASM_REWRITE_TAC[RING_1; GROUP_ID] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[integral_domain];
      ASM_SMT_TAC[MODULE_1_SMUL; GROUP_ID]];
    X_GEN_TAC `x:V` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v:P`
     (X_CHOOSE_THEN `u:U` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`v:P`; `group_inv H u:U`] THEN
    MODULE_ASM_SIMP_TAC[GROUP_INV];
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v1:P`
       (X_CHOOSE_THEN `u1:U` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `v2:P`
       (X_CHOOSE_THEN `u2:U` STRIP_ASSUME_TAC)))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul D v1 v2:P`;
      `group_mul H ((eH:P->U->U) v2 u1) (eH v1 u2)`] THEN
    SUBGOAL_THEN
     `(eH:P->U->U) v2 u1 IN group_carrier H /\
      eH v1 u2 IN group_carrier H`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    USE_THEN "addn" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ring_mul D v1 v2:P = ring_mul D v2 v1` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "scale" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "scale" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`f:Q`; `x:V`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v:P` (X_CHOOSE_THEN `u:U` STRIP_ASSUME_TAC)))) THEN
    USE_THEN "frac" (MP_TAC o C MATCH_MP
      (ASSUME `(f:Q) IN ring_carrier L`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:P` (X_CHOOSE_THEN `q:P`
      STRIP_ASSUME_TAC)) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_mul D v q:P`; `(eH:P->U->U) p u`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      ASM_SMT_TAC[MODULE_SMUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(e:Q->V->V) (ring_mul L ((j:P->Q) p) (j v)) x` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mul L ((j:P->Q) p) (j v) =
        ring_mul L (j (ring_mul D v q)) f`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rand(concl th) = `(j:P->Q) p`)) THEN
        MATCH_MP_TAC MLPR_RING_MUL_ROTATE THEN ASM_SIMP_TAC[];
        ASM_SMT_TAC[MODULE_MUL_SMUL; RING_MUL]];
      MODULE_ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice lemma: D a principal ideal domain, (H,eH) a finitely          *)
(* generated D-module embedded by jm in an L-space, es a subspace with a     *)
(* basis of m elements inside the L-span of the image. Then the elements of  *)
(* H that jm sends into es form a free D-module of dimension m.              *)
(* ------------------------------------------------------------------------- *)

let MLPR_LATTICE_DIMENSION = prove
 (`!(D:P ring) (L:Q ring) (j:P->Q) (H:U group) (eH:P->U->U)
    (G:V group) (e:Q->V->V) (jm:U->V) es bf m.
        PID D /\ field_of_fractions (D,L) j /\
        module D (H,eH) /\ finitely_generated_module D (H,eH) /\
        module L (G,e) /\
        module_monomorphism D ((H,eH),(G,\u. e (j u))) jm /\
        submodule L (G,e) es /\
        es SUBSET module_span L (G,e) (IMAGE jm (group_carrier H)) /\
        module_basis L (subgroup_generated G es,e) bf /\ bf HAS_SIZE m
        ==> finite_free_module D
             (subgroup_generated H {u | u IN group_carrier H /\ jm u IN es},
              eH) /\
            module_dimension D
             (subgroup_generated H {u | u IN group_carrier H /\ jm u IN es},
              eH) = m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
        STRIP_ASSUME_TAC)))))) THEN
  GEN_REWRITE_TAC LAND_CONV [module_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN MP_TAC th) MP_TAC) THEN
  REWRITE_TAC[group_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
  GEN_REWRITE_TAC LAND_CONV [module_homomorphism] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  DISCH_THEN(LABEL_TAC "lin" o CONJUNCT2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN
   `!v:P. v IN ring_carrier D /\ ~(v = ring_0 D)
          ==> ~((j:P->Q) v = ring_0 L)`
  (LABEL_TAC "jnz") THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `~(ring_1 D:P = ring_0 D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[integral_domain]; ALL_TAC] THEN
  (* H is torsion free, hence has a finite basis *)
  SUBGOAL_THEN
   `?bh:U->bool. FINITE bh /\ module_basis D (H,(eH:P->U->U)) bh`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC PID_TORSION_FREE_FREE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:U` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:P` STRIP_ASSUME_TAC)) THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
      MATCH_MP_TAC(INST_TYPE [`:Q`,`:A`] FIELD_MODULE_SMUL_EQ_ID) THEN
      MAP_EVERY EXISTS_TAC [`L:Q ring`; `e:Q->V->V`; `(j:P->Q) a`] THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "lin" (MP_TAC o C MATCH_MP
       (CONJ (ASSUME `(a:P) IN ring_carrier D`)
             (ASSUME `(x:U) IN group_carrier H`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
      EXISTS_TAC `ring_1 D:P` THEN ASM_REWRITE_TAC[RING_1] THEN
      ASM_SMT_TAC[MODULE_SMUL_ID; RING_1]];
    ALL_TAC] THEN
  (* the lattice zs and its basis c *)
  ABBREV_TAC `zs = {u:U | u IN group_carrier H /\ (jm:U->V) u IN es}` THEN
  SUBGOAL_THEN `submodule D (H,(eH:P->U->U)) zs` ASSUME_TAC THENL
   [MLPR_EXPAND_TAC "zs" THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    ASM_SMT_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_INV; IN_SUBGROUP_MUL;
                  MODULE_SMUL];
    ALL_TAC] THEN
  MP_TAC(ASSUME `module_basis D (H:U group,(eH:P->U->U)) bh`) THEN
  REWRITE_TAC[module_basis] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`D:P ring`; `H:U group`; `eH:P->U->U`; `bh:U->bool`]
    PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `zs:U->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:U->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `module_basis D (subgroup_generated H zs,(eH:P->U->U)) c`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`D:P ring`; `H:U group`; `eH:P->U->U`; `zs:U->bool`;
                   `c:U->bool`] MODULE_BASIS_SUBMODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module D (subgroup_generated H zs,(eH:P->U->U))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[finite_free_module] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`D:P ring`; `(subgroup_generated H zs:U group,eH:P->U->U)`;
                 `c:U->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* facts on c and its image *)
  SUBGOAL_THEN
   `(!x:U. x IN c ==> x IN group_carrier H /\ (jm:U->V) x IN es /\
                      jm x IN group_carrier G) /\
    (!x y. x IN c /\ y IN c /\ (jm:U->V) x = jm y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x:U. x IN c
            ==> x IN {u | u IN group_carrier H /\ (jm:U->V) u IN es}`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ASSUME `(c:U->bool) SUBSET zs`) THEN REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "cz") THEN CONJ_TAC THENL
     [X_GEN_TAC `x:U` THEN DISCH_TAC THEN
      USE_THEN "cz" (MP_TAC o C MATCH_MP (ASSUME `(x:U) IN c`)) THEN
      MP_TAC(ASSUME `(es:V->bool) SUBSET group_carrier G`) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`x:U`; `y:U`] THEN STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (jm:U->V) c) = CARD(c:U->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `module L (subgroup_generated G es,(e:Q->V->V))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* it suffices that the image of c is a basis of es *)
  SUBGOAL_THEN
   `module_basis L (subgroup_generated G es,(e:Q->V->V))
                 (IMAGE (jm:U->V) c)`
  ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`L:Q ring`; `subgroup_generated G es:V group`;
                   `e:Q->V->V`; `IMAGE (jm:U->V) c`; `bf:V->bool`]
      MODULE_BASIS_FINITE_CARD) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FIELD_NONTRIVIAL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN `abelian_group (H:U group) /\ abelian_group (G:V group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:Q ring`; `G:V group`; `e:Q->V->V`; `es:V->bool`;
                 `IMAGE (jm:U->V) c`] MODULE_BASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    (* independence over L: clear the denominators *)
    MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN
    ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `cf:U->Q` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`D:P ring`; `L:Q ring`; `j:P->Q`; `cf:U->Q`;
                   `c:U->bool`] FRACTION_FIELD_COMMON_DENOMINATOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:P` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `af:U->P` THEN DISCH_THEN(LABEL_TAC "den") THEN
    SUBGOAL_THEN
     `group_sum H c (\x:U. (eH:P->U->U) (af x) x) = group_id H`
    ASSUME_TAC THENL
     [USE_THEN "inj" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_SUM; GROUP_ID] THEN
      MP_TAC(ISPECL [`H:U group`; `G:V group`; `jm:U->V`; `c:U->bool`;
                     `\x:U. (eH:P->U->U) (af x) x`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `c:U->bool` THEN
          ASM_REWRITE_TAC[] THEN SET_TAC[];
          ASM_SMT_TAC[MODULE_SMUL]];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `(e:Q->V->V) ((j:P->Q) d)
          (group_sum G c (\x:U. e ((cf:U->Q) x) ((jm:U->V) x)))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`G:V group`; `G:V group`; `(e:Q->V->V) ((j:P->Q) d)`;
                       `c:U->bool`;
                       `\x:U. (e:Q->V->V) ((cf:U->Q) x) ((jm:U->V) x)`]
          GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
            EXISTS_TAC `L:Q ring` THEN ASM_SIMP_TAC[];
            MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `c:U->bool` THEN
            ASM_REWRITE_TAC[] THEN SET_TAC[];
            ASM_SMT_TAC[MODULE_SMUL]];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:U` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN
        USE_THEN "den" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(x:U) IN c`)) THEN
        TRANS_TAC EQ_TRANS
         `(e:Q->V->V) (ring_mul L ((j:P->Q) d) ((cf:U->Q) x))
                      ((jm:U->V) x)` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "lin" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[];
          MP_TAC(ISPECL [`L:Q ring`; `G:V group`; `e:Q->V->V`]
            MODULE_MUL_SMUL) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[];
            DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]];
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MODULE_SMUL_ID]];
      ALL_TAC] THEN
    UNDISCH_TAC `module_independent D (H:U group,(eH:P->U->U)) c` THEN
    REWRITE_TAC[module_independent] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:U->bool`; `af:U->P`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
    X_GEN_TAC `x:U` THEN DISCH_TAC THEN
    REMOVE_THEN "den" (MP_TAC o C MATCH_MP (ASSUME `(x:U) IN c`)) THEN
    ASM_SIMP_TAC[RING_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  (* the span of the image of c is es *)
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `sp = module_span L (G:V group,(e:Q->V->V)) (IMAGE (jm:U->V) c)` THEN
  SUBGOAL_THEN `submodule L (G:V group,(e:Q->V->V)) sp` MP_TAC THENL
   [MLPR_EXPAND_TAC "sp" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC LAND_CONV [submodule] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "spsc"))] THEN
  SUBGOAL_THEN `!u:U. u IN zs ==> (jm:U->V) u IN sp` (LABEL_TAC "pre") THENL
   [SUBGOAL_THEN
     `module_span D (H:U group,(eH:P->U->U)) c SUBSET
      {u | u IN group_carrier H /\ (jm:U->V) u IN sp}`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
        ASM_SMT_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_INV; IN_SUBGROUP_MUL;
                      MODULE_SMUL];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `u:U` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MLPR_EXPAND_TAC "sp" THEN MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[FUN_IN_IMAGE]];
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:V) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`D:P ring`; `L:Q ring`; `j:P->Q`; `H:U group`; `eH:P->U->U`;
    `G:V group`; `e:Q->V->V`; `jm:U->V`; `z:V`]
   MLPR_FRACTION_SPAN_DENOMINATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:P` (X_CHOOSE_THEN `u:U`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u:U) IN zs` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(u:U) IN {u | u IN group_carrier H /\ (jm:U->V) u IN es}`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBST1_TAC(SYM(ASSUME
     `(e:Q->V->V) ((j:P->Q) v) z = (jm:U->V) u`)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv L ((j:P->Q) v) IN ring_carrier L /\
    ring_mul L (ring_inv L (j v)) (j v) = ring_1 L`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `z = (e:Q->V->V) (ring_inv L ((j:P->Q) v)) ((jm:U->V) u)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`L:Q ring`; `G:V group`; `e:Q->V->V`]
      MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_inv L ((j:P->Q) v)`; `(j:P->Q) v`; `z:V`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[MODULE_1_SMUL];
    USE_THEN "spsc" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Section 3. Modules of functions k -> r (product_module k (\i.             *)
(* ring_module r)) in elementary terms, and the map induced on them by a     *)
(* ring homomorphism f : r -> r' ("cast").                                   *)
(* ========================================================================= *)

let MLPR_FUNCTION_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        group_carrier(FST(product_module k (\i:K. ring_module r))) =
        cartesian_product k (\i. ring_carrier r) /\
        group_id(FST(product_module k (\i:K. ring_module r))) =
        RESTRICTION k (\i. ring_0 r) /\
        group_inv(FST(product_module k (\i:K. ring_module r))) =
        (\x. RESTRICTION k (\i. ring_neg r (x i))) /\
        group_mul(FST(product_module k (\i:K. ring_module r))) =
        (\x y. RESTRICTION k (\i. ring_add r (x i) (y i))) /\
        SND(product_module k (\i:K. ring_module r)) =
        (\a x. RESTRICTION k (\i. ring_mul r a (x i)))`,
  REWRITE_TAC[product_module; ring_module; PRODUCT_GROUP; FST; SND;
              RING_ADDITIVE_GROUP]);;

let MLPR_FUNCTION_MODULE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        module r (product_module k (\i:K. ring_module r))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
  REWRITE_TAC[MODULE_RING_MODULE]);;

let MLPR_EXTENSIONAL = prove
 (`!(k:K->bool) (x:K->A).
        EXTENSIONAL k x <=> !i. ~(i IN k) ==> x i = ARB`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN
  REWRITE_TAC[IN_EXTENSIONAL]);;

let MLPR_EXTENSIONAL_RESTRICTION = prove
 (`!(k:K->bool) (f:K->A). EXTENSIONAL k (RESTRICTION k f)`,
  SIMP_TAC[MLPR_EXTENSIONAL; RESTRICTION]);;

let MLPR_EXTENSIONAL_EQ = prove
 (`!(k:K->bool) (x:K->A) y.
        EXTENSIONAL k x /\ EXTENSIONAL k y /\ (!i. i IN k ==> x i = y i)
        ==> x = y`,
  REWRITE_TAC[MLPR_EXTENSIONAL; FUN_EQ_THM] THEN MESON_TAC[]);;

let MLPR_EXTENSIONAL_NONZERO = prove
 (`!(k:K->bool) (x:K->A) z.
        EXTENSIONAL k x /\ ~(x = RESTRICTION k (\i. z))
        ==> ?i. i IN k /\ ~(x i = z)`,
  REWRITE_TAC[MLPR_EXTENSIONAL; FUN_EQ_THM; RESTRICTION] THEN MESON_TAC[]);;

let MLPR_FUNCTION_SUBMODULE = prove
 (`!(r:A ring) (k:K->bool) s.
        submodule r (product_module k (\i:K. ring_module r)) s <=>
        (!x. x IN s
             ==> EXTENSIONAL k x /\ !i. i IN k ==> x i IN ring_carrier r) /\
        RESTRICTION k (\i. ring_0 r) IN s /\
        (!x. x IN s ==> RESTRICTION k (\i. ring_neg r (x i)) IN s) /\
        (!x y. x IN s /\ y IN s
               ==> RESTRICTION k (\i. ring_add r (x i) (y i)) IN s) /\
        (!a x. a IN ring_carrier r /\ x IN s
               ==> RESTRICTION k (\i. ring_mul r a (x i)) IN s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; MLPR_FUNCTION_MODULE;
              SUBSET; IN_CARTESIAN_PRODUCT; GSYM CONJ_ASSOC] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MLPR_CAST_HOMOMORPHISM = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (k:K->bool).
        ring_homomorphism (r,r') f
        ==> module_homomorphism r
             (product_module k (\i:K. ring_module r),
              (FST(product_module k (\i:K. ring_module r')),
               (\a. SND(product_module k (\i:K. ring_module r')) (f a))))
             (\y. RESTRICTION k (\i. f (y i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND; GROUP_HOMOMORPHISM;
              MLPR_FUNCTION_MODULE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[RESTRICTION]);;

let MLPR_CAST_MONOMORPHISM = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (k:K->bool).
        ring_monomorphism (r,r') f
        ==> module_monomorphism r
             (product_module k (\i:K. ring_module r),
              (FST(product_module k (\i:K. ring_module r')),
               (\a. SND(product_module k (\i:K. ring_module r')) (f a))))
             (\y. RESTRICTION k (\i. f (y i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MLPR_CAST_HOMOMORPHISM THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[FST; MLPR_FUNCTION_MODULE; IN_CARTESIAN_PRODUCT;
              RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLPR_EXTENSIONAL_EQ THEN
  EXISTS_TAC `k:K->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[ring_monomorphism]);;

(* ------------------------------------------------------------------------- *)
(* An L-linear map th on the L-span ws of the casts of sm that sends the     *)
(* cast of y to the cast of tg y sends the cast of a combination             *)
(* sum_k cf k * y k with coefficients cf k in D to the cast of the           *)
(* combination of the tg (y k); these casts lie in ws.                       *)
(* ------------------------------------------------------------------------- *)

let MLPR_CAST_SUM_HOMOMORPHISM = prove
 (`!(O:B ring) (D:P ring) (L:Q ring) (h:B->P) (j:P->Q) (gm:G->bool) sm
    (th:(G->Q)->(G->Q)) (tg:(G->B)->(G->B)).
        ring_homomorphism (O,D) h /\ ring_homomorphism (D,L) j /\
        submodule O (product_module gm (\x:G. ring_module O)) sm /\
        module_homomorphism L
         ((subgroup_generated
            (FST(product_module gm (\x:G. ring_module L)))
            (module_span L (product_module gm (\x:G. ring_module L))
              (IMAGE (\y. RESTRICTION gm (\x. j (h (y x)))) sm)),
           SND(product_module gm (\x:G. ring_module L))),
          (subgroup_generated
            (FST(product_module gm (\x:G. ring_module L)))
            (module_span L (product_module gm (\x:G. ring_module L))
              (IMAGE (\y. RESTRICTION gm (\x. j (h (y x)))) sm)),
           SND(product_module gm (\x:G. ring_module L)))) th /\
        (!y. y IN sm
             ==> tg y IN sm /\
                 th (RESTRICTION gm (\x. j (h (y x)))) =
                 RESTRICTION gm (\x. j (h (tg y x))))
        ==> !(cf:num->P) (y:num->G->B) n.
                (!k. k < n ==> cf k IN ring_carrier D /\ y k IN sm)
                ==> RESTRICTION gm
                      (\x. j (ring_sum D {k | k < n}
                               (\k. ring_mul D (cf k) (h (y k x))))) IN
                    module_span L (product_module gm (\x:G. ring_module L))
                      (IMAGE (\y. RESTRICTION gm (\x. j (h (y x)))) sm) /\
                    th (RESTRICTION gm
                         (\x. j (ring_sum D {k | k < n}
                                  (\k. ring_mul D (cf k) (h (y k x)))))) =
                    RESTRICTION gm
                      (\x. j (ring_sum D {k | k < n}
                               (\k. ring_mul D (cf k) (h (tg (y k) x)))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `ws = module_span L (product_module gm (\x:G. ring_module L))
           (IMAGE (\y:G->B. RESTRICTION gm (\x. (j:P->Q) ((h:B->P) (y x))))
                  sm)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "tgc"))))) THEN
  SUBGOAL_THEN
   `submodule L (product_module gm (\x:G. ring_module (L:Q ring))) ws`
  ASSUME_TAC THENL
   [MLPR_EXPAND_TAC "ws" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    REWRITE_TAC[MLPR_FUNCTION_MODULE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `submodule O (product_module gm (\x:G. ring_module (O:B ring))) sm`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(LABEL_TAC "smv" o CONJUNCT1) THEN
  MP_TAC(ASSUME
   `submodule L (product_module gm (\x:G. ring_module (L:Q ring))) ws`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ws0")
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "wsadd") (LABEL_TAC "wsmul"))))) THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module gm (\x:G. ring_module (L:Q ring)))) ws) =
    ws`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ASSUME
     `submodule L (product_module gm (\x:G. ring_module (L:Q ring))) ws`) THEN
    SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; MLPR_FUNCTION_MODULE;
                  SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "thin") (CONJUNCTS_THEN2 (LABEL_TAC "th0")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "thadd"))))
   (LABEL_TAC "thmul")) THEN
  MP_TAC(ASSUME `ring_homomorphism (D:P ring,L:Q ring) j`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  MP_TAC(ASSUME `ring_homomorphism (O:B ring,D:P ring) h`) THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  SUBGOAL_THEN
   `!(y:G->B) x. y IN sm /\ x IN gm ==> (h:B->P) (y x) IN ring_carrier D`
  (LABEL_TAC "hv") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:G->B. y IN sm
             ==> RESTRICTION gm (\x. (j:P->Q) ((h:B->P) (y x))) IN ws`
  (LABEL_TAC "cin") THENL
   [X_GEN_TAC `y0:G->B` THEN DISCH_TAC THEN MLPR_EXPAND_TAC "ws" THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; MLPR_FUNCTION_MODULE;
                  RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y0:G->B` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the step from n to SUC n, pointwise *)
  SUBGOAL_THEN
   `!(cf:num->P) (y:num->G->B) n.
        cf n IN ring_carrier D /\ y n IN sm
        ==> RESTRICTION gm
              (\x. (j:P->Q) (ring_sum D {k | k < SUC n}
                       (\k. ring_mul D (cf k) ((h:B->P) (y k x))))) =
            RESTRICTION gm
              (\x. ring_add L
                    (RESTRICTION gm
                      (\x. j (ring_sum D {k | k < n}
                               (\k. ring_mul D (cf k) (h (y k x))))) x)
                    (RESTRICTION gm
                      (\x. ring_mul L (j (cf n))
                             (RESTRICTION gm (\x. j (h (y n x))) x)) x))`
  (LABEL_TAC "stp") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:B->P) ((y:num->G->B) n x) IN ring_carrier D`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_SUM_CLAUSES_NUMSEG_LT; RING_MUL;
                 RING_SUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`cf:num->P`; `y:num->G->B`] THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; RING_SUM_CLAUSES_NUMSEG_LT] THEN ASM_REWRITE_TAC[];
    POP_ASSUM(LABEL_TAC "ih") THEN DISCH_THEN(LABEL_TAC "hyp")] THEN
  USE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_SMT_TAC[LT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  USE_THEN "hyp" (STRIP_ASSUME_TAC o
    C MATCH_MP (ARITH_RULE `n < SUC n`) o SPEC `n:num`) THEN
  USE_THEN "tgc" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(y:num->G->B) n IN sm`)) THEN
  REMOVE_THEN "stp" (fun stp ->
    MP_TAC(ISPECL [`cf:num->P`; `y:num->G->B`; `n:num`] stp) THEN
    MP_TAC(ISPECL [`cf:num->P`; `\k:num. (tg:(G->B)->(G->B)) (y k)`;
                   `n:num`] stp)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION gm
      (\x. ring_mul L ((j:P->Q) (cf (n:num)))
             (RESTRICTION gm (\x. j ((h:B->P) ((y:num->G->B) n x))) x)) IN
    ws /\
    (th:(G->Q)->(G->Q))
      (RESTRICTION gm
        (\x. ring_mul L (j (cf n))
               (RESTRICTION gm (\x. j (h (y n x))) x))) =
    RESTRICTION gm
      (\x. ring_mul L (j (cf n))
             (RESTRICTION gm
               (\x. j (h ((tg:(G->B)->(G->B)) (y n) x))) x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "wsmul" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[ETA_AX];
      USE_THEN "thmul" (MP_TAC o SPECL
       [`(j:P->Q) (cf (n:num))`;
        `RESTRICTION gm (\x:G. (j:P->Q) ((h:B->P) ((y:num->G->B) n x)))`])
      THEN ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "wsadd" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "thadd" (MP_TAC o SPECL
     [`RESTRICTION gm
        (\x:G. (j:P->Q) (ring_sum D {k | k < n}
           (\k. ring_mul D (cf k) ((h:B->P) ((y:num->G->B) k x)))))`;
      `RESTRICTION gm
        (\x:G. ring_mul L ((j:P->Q) (cf (n:num)))
           (RESTRICTION gm (\x. j ((h:B->P) ((y:num->G->B) n x))) x))`])
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A module structure ac of a second ring on a submodule s of functions, in  *)
(* elementary terms.                                                         *)
(* ------------------------------------------------------------------------- *)

let MLPR_FUNCTION_MODULE_ACTION = prove
 (`!(r:A ring) (k:K->bool) s (r':C ring) (ac:C->(K->A)->(K->A)).
        submodule r (product_module k (\i:K. ring_module r)) s /\
        module r'
         (subgroup_generated (FST(product_module k (\i:K. ring_module r))) s,
          ac)
        ==> (!t y. t IN ring_carrier r' /\ y IN s ==> ac t y IN s) /\
            (!t y z. t IN ring_carrier r' /\ y IN s /\ z IN s
                     ==> ac t (RESTRICTION k (\i. ring_add r (y i) (z i))) =
                         RESTRICTION k
                           (\i. ring_add r (ac t y i) (ac t z i))) /\
            (!t u y. t IN ring_carrier r' /\ u IN ring_carrier r' /\ y IN s
                     ==> ac (ring_add r' t u) y =
                         RESTRICTION k
                           (\i. ring_add r (ac t y i) (ac u y i))) /\
            (!t u y. t IN ring_carrier r' /\ u IN ring_carrier r' /\ y IN s
                     ==> ac (ring_mul r' t u) y = ac t (ac u y)) /\
            (!y. y IN s ==> ac (ring_1 r') y = y) /\
            (!y. y IN s ==> ac (ring_0 r') y = RESTRICTION k (\i. ring_0 r)) /\
            (!t y. t IN ring_carrier r' /\ y IN s
                   ==> ac (ring_neg r' t) y =
                       RESTRICTION k (\i. ring_neg r (ac t y i))) /\
            (!t. t IN ring_carrier r'
                 ==> ac t (RESTRICTION k (\i. ring_0 r)) =
                     RESTRICTION k (\i. ring_0 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s subgroup_of FST(product_module k (\i:K. ring_module (r:A ring)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (MP_TAC o C MATCH_MP th)
   [MODULE_NEG_SMUL; MODULE_SMUL_ID; MODULE_0_SMUL]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; MLPR_FUNCTION_MODULE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ETA_AX]);;

(* ========================================================================= *)
(* Section 4. A ring Tr with finitely many points chp i : Tr -> Ap i over a  *)
(* principal ideal domain O, jointly injective and with one conductor a:     *)
(* the ranks add over the points, for Tr and for its modules.                *)
(* ========================================================================= *)

let MLPR_DIMENSION_PRODUCT_MONO = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (N:K->C group#(A->C->C)) f1 f2.
        PID r /\ module r M /\ finite_free_module r M /\ FINITE k /\
        (!i. i IN k ==> module r (N i) /\ finite_free_module r (N i)) /\
        module_monomorphism r (M,product_module k N) f1 /\
        module_monomorphism r (product_module k N,M) f2
        ==> module_dimension r M = nsum k (\i. module_dimension r (N i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `N:K->C group#(A->C->C)`]
    MODULE_DIMENSION_PRODUCT_MODULE_FREE) THEN
  ASM_SIMP_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MLPR_MODULE_DIMENSION_MONO_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`f1:B->K->C`; `f2:(K->C)->B`] THEN
  ASM_SIMP_TAC[ETA_AX; MODULE_PRODUCT_MODULE;
               FINITE_FREE_MODULE_PRODUCT_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The components of the conductor: t i in Tr with the value hAp i a at the  *)
(* point i and 0 at the other points; their sum is hT a.                     *)
(* ------------------------------------------------------------------------- *)

let MLPR_POINTS_IDEMPOTENTS = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) n (Ap:num->P ring) hAp chp a.
        ring_homomorphism (O,Tr) hT /\
        (!i. i < n
             ==> ring_homomorphism (O,Ap i) (hAp i) /\
                 ring_homomorphism (Tr,Ap i) (chp i) /\
                 (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c)) /\
        (!x. x IN ring_carrier Tr /\
             (!i. i < n ==> chp i x = ring_0 (Ap i))
             ==> x = ring_0 Tr) /\
        a IN ring_carrier O /\
        (!y. (!i. i < n ==> y i IN ring_carrier (Ap i))
             ==> ?x. x IN ring_carrier Tr /\
                     !i. i < n
                         ==> chp i x = ring_mul (Ap i) (hAp i a) (y i))
        ==> ?t. (!i. i < n ==> t i IN ring_carrier Tr) /\
                (!i k. i < n /\ k < n
                       ==> chp k (t i) =
                           if i = k then hAp k a else ring_0 (Ap k)) /\
                ring_sum Tr {i | i < n} t = hT a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pts")
   (CONJUNCTS_THEN2 (LABEL_TAC "jinj") (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cond"))))) THEN
  SUBGOAL_THEN
   `!i. ?x. i < n
            ==> x IN ring_carrier Tr /\
                (chp:num->X->P) i x = hAp i (a:B) /\
                !k. k < n /\ ~(k = i) ==> chp k x = ring_0 (Ap k)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < n` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`O:B ring`; `Tr:X ring`; `n:num`; `Ap:num->P ring`; `hAp:num->B->P`;
      `chp:num->X->P`; `a:B`; `i:num`; `ring_1 (Ap (i:num)):P`]
     MLDP_POINTS_COMPONENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:X` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_RID THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t:num->X` THEN DISCH_THEN(LABEL_TAC "tt") THEN
  EXISTS_TAC `t:num->X` THEN
  SUBGOAL_THEN
   `(!i. i < n ==> (t:num->X) i IN ring_carrier Tr) /\
    (!i k. i < n /\ k < n
           ==> (chp:num->X->P) k (t i) =
               if i = k then hAp k (a:B) else ring_0 (Ap k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `k:num`] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLDP_POINTS_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`Tr:X ring`; `n:num`; `Ap:num->P ring`; `chp:num->X->P`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[RING_SUM];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (Tr,(Ap:num->P ring) k) (chp k) /\
    (chp:num->X->P) k (hT (a:B)) = hAp k a /\
    (hAp:num->B->P) k a IN ring_carrier (Ap k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:num->X`; `{i:num | i < n}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism (Tr:X ring,(Ap:num->P ring) k) (chp k)`))) THEN
  ASM_SIMP_TAC[ETA_AX; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (Ap k) {i:num | i < n}
      (\i. if i = k then (hAp:num->B->P) k a
           else ring_0 ((Ap:num->P ring) k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    ASM_SIMP_TAC[ETA_AX];
    ASM_REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The rank of Tr is the sum of the ranks of the point rings: x |-> the      *)
(* tuple of its values, and y |-> the element with the values hAp i a * y i, *)
(* are monomorphisms between Tr and the product of the Ap i.                 *)
(* ------------------------------------------------------------------------- *)

let MLPR_POINTS_RANK = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) n (Ap:num->P ring) hAp chp a.
        PID O /\ ring_homomorphism (O,Tr) hT /\
        finite_free_module O (algebra_module (O,Tr) hT) /\
        (!i. i < n
             ==> integral_domain (Ap i) /\
                 ring_homomorphism (O,Ap i) (hAp i) /\
                 finite_free_module O (algebra_module (O,Ap i) (hAp i)) /\
                 ring_homomorphism (Tr,Ap i) (chp i) /\
                 (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c) /\
                 (!c. c IN ring_carrier O /\ hAp i c = ring_0 (Ap i)
                      ==> c = ring_0 O)) /\
        (!x. x IN ring_carrier Tr /\
             (!i. i < n ==> chp i x = ring_0 (Ap i))
             ==> x = ring_0 Tr) /\
        a IN ring_carrier O /\ ~(a = ring_0 O) /\
        (!y. (!i. i < n ==> y i IN ring_carrier (Ap i))
             ==> ?x. x IN ring_carrier Tr /\
                     !i. i < n
                         ==> chp i x = ring_mul (Ap i) (hAp i a) (y i))
        ==> module_dimension O (algebra_module (O,Tr) hT) =
            nsum {i | i < n}
                 (\i. module_dimension O (algebra_module (O,Ap i) (hAp i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pts")
     (CONJUNCTS_THEN2 (LABEL_TAC "jinj") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cond")))))))) THEN
  SUBGOAL_THEN
   `(!i x y. i < n /\ x IN ring_carrier Tr /\ y IN ring_carrier Tr
             ==> (chp:num->X->P) i (ring_add Tr x y) =
                 ring_add (Ap i) (chp i x) (chp i y)) /\
    (!i x y. i < n /\ x IN ring_carrier Tr /\ y IN ring_carrier Tr
             ==> (chp:num->X->P) i (ring_mul Tr x y) =
                 ring_mul (Ap i) (chp i x) (chp i y)) /\
    (!i x. i < n /\ x IN ring_carrier Tr
           ==> (chp:num->X->P) i x IN ring_carrier (Ap i)) /\
    (!i c. i < n /\ c IN ring_carrier O
           ==> (hAp:num->B->P) i c IN ring_carrier (Ap i) /\
               (chp:num->X->P) i (hT c) = hAp i c) /\
    (!i. i < n ==> (chp:num->X->P) i (ring_0 Tr) = ring_0 (Ap i)) /\
    (!c. c IN ring_carrier O ==> (hT:B->X) c IN ring_carrier Tr)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
                  RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `ps = \y:num->P. @x:X. x IN ring_carrier Tr /\
                          !i. i < n
                              ==> (chp:num->X->P) i x =
                                  ring_mul (Ap i) (hAp i (a:B)) (y i)` THEN
  SUBGOAL_THEN
   `!y:num->P.
        (!i. i < n ==> y i IN ring_carrier (Ap i))
        ==> (ps y:X) IN ring_carrier Tr /\
            !i. i < n
                ==> (chp:num->X->P) i (ps y) =
                    ring_mul (Ap i) (hAp i (a:B)) (y i)`
  (LABEL_TAC "psp") THENL
   [GEN_TAC THEN DISCH_TAC THEN MLPR_EXPAND_TAC "ps" THEN BETA_TAC THEN
    CONV_TAC SELECT_CONV THEN USE_THEN "cond" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:num->P) (z:X).
        (!i. i < n ==> y i IN ring_carrier (Ap i)) /\
        z IN ring_carrier Tr /\
        (!i. i < n
             ==> (chp:num->X->P) i z = ring_mul (Ap i) (hAp i (a:B)) (y i))
        ==> ps y = z`
  (LABEL_TAC "psu") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLDP_POINTS_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`Tr:X ring`; `n:num`; `Ap:num->P ring`; `chp:num->X->P`] THEN
    ASM_SIMP_TAC[ETA_AX] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MLPR_DIMENSION_PRODUCT_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`\x:X. RESTRICTION {i:num | i < n} (\i. (chp:num->X->P) i x)`;
    `ps:(num->P)->X`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FINITE_NUMSEG_LT];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[MODULE_ALGEBRA_MODULE];
    (* the tuple of the values *)
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`O:B ring`; `algebra_module (O:B ring,Tr:X ring) hT`;
        `\i:num. algebra_module (O:B ring,(Ap:num->P ring) i) (hAp i)`;
        `chp:num->X->P`; `{i:num | i < n}`]
       MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
      REWRITE_TAC[algebra_module; module_homomorphism] THEN
      ASM_SIMP_TAC[ETA_AX; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
                   RING_ADDITIVE_GROUP];
      REWRITE_TAC[algebra_module; FST; RING_ADDITIVE_GROUP;
                  RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MLDP_POINTS_EQ THEN
      MAP_EVERY EXISTS_TAC
       [`Tr:X ring`; `n:num`; `Ap:num->P ring`; `chp:num->X->P`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    (* the element with given values *)
    REWRITE_TAC[product_module; algebra_module; module_monomorphism;
                module_homomorphism; GROUP_MONOMORPHISM_ALT;
                GROUP_HOMOMORPHISM; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    (let g1 = ASM_SMT_TAC[]
     and g2 =
       USE_THEN "psu" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
        [ASM_SIMP_TAC[ETA_AX; RESTRICTION; IN_ELIM_THM; RING_ADD];
         ASM_SMT_TAC[RING_ADD];
         ASM_SIMP_TAC[ETA_AX; RESTRICTION; IN_ELIM_THM; RING_ADD_LDISTRIB]]
     and g3 =
       USE_THEN "psu" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
        [ASM_SIMP_TAC[ETA_AX; RESTRICTION; IN_ELIM_THM; RING_MUL];
         ASM_SMT_TAC[RING_MUL];
         ASM_SIMP_TAC[ETA_AX; RESTRICTION; IN_ELIM_THM] THEN
         REPEAT STRIP_TAC THEN MATCH_MP_TAC MLDP_MUL_LCOMM THEN
         ASM_SIMP_TAC[ETA_AX]]
     and g4 =
       MATCH_MP_TAC MLPR_EXTENSIONAL_EQ THEN
       EXISTS_TAC `{i:num | i < n}` THEN
       ASM_REWRITE_TAC[MLPR_EXTENSIONAL_RESTRICTION; IN_ELIM_THM] THEN
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[ETA_AX; RESTRICTION; IN_ELIM_THM] THEN
       USE_THEN "psp" (MP_TAC o SPEC `x:num->P`) THEN
       ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
       ASM_REWRITE_TAC[] THEN
       USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
       ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0;
                     RING_HOMOMORPHISM_IN_CARRIER] in
     REPEAT STRIP_TAC THENL [g1; g2; g3; g1; g2; g4])]);;

(* ------------------------------------------------------------------------- *)
(* For an O-module (G,e) with a compatible action s of an O-algebra Tr, the  *)
(* part killed by a subset kset of Tr is an O-submodule.                     *)
(* ------------------------------------------------------------------------- *)

let MLPR_KERNEL_PART_SUBMODULE = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) (G:M group) (e:B->M->M) (s:X->M->M)
    kset.
        ring_homomorphism (O,Tr) hT /\ module O (G,e) /\ module Tr (G,s) /\
        (!c y. c IN ring_carrier O /\ y IN group_carrier G
               ==> s (hT c) y = e c y) /\
        kset SUBSET ring_carrier Tr
        ==> submodule O (G,e)
             {y | y IN group_carrier G /\
                  !t. t IN kset ==> s t y = group_id G}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cmp")
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN `!t:X. t IN kset ==> t IN ring_carrier Tr` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:B. c IN ring_carrier O ==> (hT:B->X) c IN ring_carrier Tr`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_INV_ID;
                        GROUP_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:B`; `y:M`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  X_GEN_TAC `u:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:B->M->M) c y = s ((hT:B->X) c) y` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:X ring`; `G:M group`; `s:X->M->M`]
    MODULE_SMUL_SMUL_SYM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:X`; `(hT:B->X) c`; `y:M`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(s:X->M->M) u y = group_id G` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[MODULE_SMUL_ID]);;

(* ------------------------------------------------------------------------- *)
(* The rank of a finite free O-module (G,e) with a compatible action s of Tr *)
(* is the sum over the points of the ranks of the parts killed by the        *)
(* kernels of the points: y |-> (s (ti i) y)_i and the sum map are           *)
(* monomorphisms between (G,e) and the product of the parts.                 *)
(* ------------------------------------------------------------------------- *)

let MLPR_POINTS_DECOMPOSITION = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) n (Ap:num->P ring) hAp chp a
    (G:M group) (e:B->M->M) (s:X->M->M).
        PID O /\ ring_homomorphism (O,Tr) hT /\
        (!i. i < n
             ==> ring_homomorphism (O,Ap i) (hAp i) /\
                 ring_homomorphism (Tr,Ap i) (chp i) /\
                 (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c)) /\
        (!x. x IN ring_carrier Tr /\
             (!i. i < n ==> chp i x = ring_0 (Ap i))
             ==> x = ring_0 Tr) /\
        a IN ring_carrier O /\ ~(a = ring_0 O) /\
        (!y. (!i. i < n ==> y i IN ring_carrier (Ap i))
             ==> ?x. x IN ring_carrier Tr /\
                     !i. i < n
                         ==> chp i x = ring_mul (Ap i) (hAp i a) (y i)) /\
        module O (G,e) /\ finite_free_module O (G,e) /\ module Tr (G,s) /\
        (!c y. c IN ring_carrier O /\ y IN group_carrier G
               ==> s (hT c) y = e c y)
        ==> module_dimension O (G,e) =
            nsum {i | i < n}
             (\i. module_dimension O
                   (subgroup_generated G
                     {y | y IN group_carrier G /\
                          !t. t IN ring_kernel (Tr,Ap i) (chp i)
                              ==> s t y = group_id G},
                    e))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pts")
   (CONJUNCTS_THEN2 (LABEL_TAC "jinj" o EQT_INTRO)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "cond") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "cmp"))))))))))) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
    `hAp:num->B->P`; `chp:num->X->P`; `a:B`] MLPR_POINTS_IDEMPOTENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ti:num->X` (CONJUNCTS_THEN2 (LABEL_TAC "tc")
   (CONJUNCTS_THEN2 (LABEL_TAC "tv") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!c y. c IN ring_carrier O /\ ~(c = ring_0 O) /\
          y IN group_carrier G /\ (e:B->M->M) c y = group_id G
          ==> y = group_id G`
  (LABEL_TAC "tf" o EQT_INTRO) THENL
   [UNDISCH_TAC `finite_free_module O (G:M group,e:B->M->M)` THEN
    REWRITE_TAC[finite_free_module] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:M->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`O:B ring`; `G:M group`; `e:B->M->M`; `b:M->bool`]
      MODULE_BASIS_TORSION_FREE) THEN
    ASM_SIMP_TAC[ETA_AX; PID_IMP_INTEGRAL_DOMAIN] THEN
    REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (G:M group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:B. c IN ring_carrier O ==> (hT:B->X) c IN ring_carrier Tr`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  (* the parts killed by the kernels are submodules *)
  SUBGOAL_THEN
   `!i. submodule O (G,(e:B->M->M))
          {y | y IN group_carrier G /\
               !t. t IN ring_kernel (Tr,(Ap:num->P ring) i) (chp i)
                   ==> (s:X->M->M) t y = group_id G}`
  (LABEL_TAC "ksub") THENL
   [X_GEN_TAC `i:num` THEN MATCH_MP_TAC MLPR_KERNEL_PART_SUBMODULE THEN
    MAP_EVERY EXISTS_TAC [`Tr:X ring`; `hT:B->X`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MLPR_DIMENSION_PRODUCT_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`\y:M. RESTRICTION {i:num | i < n} (\i. (s:X->M->M) (ti i) y)`;
    `\z:num->M. group_sum G {i:num | i < n} (\i. z i)`] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FINITE_NUMSEG_LT];
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLPR_SUBMODULE_FINITE_FREE THEN ASM_REWRITE_TAC[]];
    (* y |-> (s (ti i) y)_i *)
    MATCH_MP_TAC MLPR_MODULE_MONOMORPHISM_KERNEL THEN CONJ_TAC THENL
     [W(fun (asl,w) ->
        MP_TAC(ISPECL
         [`O:B ring`; `(G:M group,e:B->M->M)`; rand(rand(rand(rator w)));
          `\i:num. (s:X->M->M) (ti i)`; `{i:num | i < n}`]
         MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      W(fun (asl,w) ->
        MP_TAC(ISPECL
         [`O:B ring`; `(G:M group,e:B->M->M)`; `(G:M group,e:B->M->M)`;
          rand(rand(rator(rand(rand(rator w)))));
          `(s:X->M->M) (ti (i:num))`]
         MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN `(ti:num->X) i IN ring_carrier Tr` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
          EXISTS_TAC `Tr:X ring` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`c:B`; `y:M`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `(e:B->M->M) c y = s ((hT:B->X) c) y /\
          e c ((s:X->M->M) (ti (i:num)) y) = s (hT c) (s (ti i) y)`
        (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
         [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
        MP_TAC(ISPECL [`Tr:X ring`; `G:M group`; `s:X->M->M`]
          MODULE_SMUL_SMUL_SYM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX]];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; ring_kernel] THEN
      X_GEN_TAC `y:M` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
      X_GEN_TAC `u:X` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul Tr u ((ti:num->X) i) = ring_0 Tr`
      ASSUME_TAC THENL
       [USE_THEN "jinj" (MATCH_MP_TAC o EQT_ELIM) THEN
        CONJ_TAC THENL [ASM_MESON_TAC[RING_MUL]; ALL_TAC] THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `k < n`)) THEN
        USE_THEN "tv" (MP_TAC o C MATCH_MP
          (CONJ (ASSUME `i < n`) (ASSUME `k < n`))) THEN
        COND_CASES_TAC THEN DISCH_TAC THEN
        ASM_MESON_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER;
                      RING_MUL_LZERO; RING_MUL_RZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`Tr:X ring`; `G:M group`; `s:X->M->M`]
        MODULE_MUL_SMUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`u:X`; `(ti:num->X) i`; `y:M`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_MESON_TAC[MODULE_0_SMUL];
      ALL_TAC] THEN
    REWRITE_TAC[FST; product_module; PRODUCT_GROUP; RESTRICTION_EXTENSION;
                IN_ELIM_THM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    X_GEN_TAC `y:M` THEN STRIP_TAC THEN
    USE_THEN "tf" (MATCH_MP_TAC o EQT_ELIM) THEN EXISTS_TAC `a:B` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e:B->M->M) a y = s ((hT:B->X) a) y` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(hT:B->X) a`)) THEN
    MP_TAC(ISPECL
     [`Tr:X ring`; `\u:X. (s:X->M->M) u y = group_id G`; `ti:num->X`;
      `{i:num | i < n}`] RING_SUM_CLOSED) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_0_SMUL];
      ASM_MESON_TAC[MODULE_ADD_SMUL; GROUP_MUL_LID; GROUP_ID];
      ASM_REWRITE_TAC[]];
    (* the sum map *)
    MATCH_MP_TAC MLPR_MODULE_MONOMORPHISM_KERNEL THEN CONJ_TAC THENL
     [W(fun (asl,w) ->
        MP_TAC(ISPECL
         [`O:B ring`; `{i:num | i < n}`; rand(lhand(rand(rator w)));
          `G:M group`; `e:B->M->M`; `\(i:num) (x:M). x`]
         MODULE_HOMOMORPHISM_GROUP_SUM)) THEN
      SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
        W(fun (asl,w) ->
          MP_TAC(ISPECL
           [`O:B ring`; `(G:M group,e:B->M->M)`;
            rand(rand(rator(lhand(rand(rator w)))))]
           MODULE_MONOMORPHISM_SUBMODULE_INCLUSION)) THEN
        REWRITE_TAC[FST; SND; module_monomorphism] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    (* the kernel of the sum map: apply s (ti k) *)
    SUBGOAL_THEN
     `!i. {y | y IN group_carrier G /\
               !t. t IN ring_kernel (Tr,(Ap:num->P ring) i) (chp i)
                   ==> (s:X->M->M) t y = group_id G} subgroup_of G`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MATCH_MP_TAC(INST_TYPE [`:B`,`:A`; `:M`,`:B`]
        SUBMODULE_IMP_SUBGROUP) THEN
      MAP_EVERY EXISTS_TAC [`O:B ring`; `e:B->M->M`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FST; product_module; PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[ETA_AX; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_kernel] THEN
    X_GEN_TAC `z:num->M` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zk"))
      ASSUME_TAC) THEN
    MATCH_MP_TAC MLPR_EXTENSIONAL_EQ THEN EXISTS_TAC `{i:num | i < n}` THEN
    ASM_REWRITE_TAC[MLPR_EXTENSIONAL_RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(z:num->M) k IN group_carrier G /\
      (ti:num->X) k IN ring_carrier Tr /\
      (hT:B->X) a IN ring_carrier Tr /\
      !i. i < n ==> (z:num->M) i IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "tf" (MATCH_MP_TAC o EQT_ELIM) THEN EXISTS_TAC `a:B` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:M group`; `G:M group`; `(s:X->M->M) (ti (k:num))`;
      `{i:num | i < n}`; `z:num->M`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
        EXISTS_TAC `Tr:X ring` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(s:X->M->M) (ti (k:num)) (group_id G) = group_id G`
    SUBST1_TAC THENL [ASM_MESON_TAC[MODULE_SMUL_ID]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `group_sum G {i:num | i < n}
        (\i. if i = k then (e:B->M->M) a ((z:num->M) k)
             else group_id G)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_MESON_TAC[MODULE_SMUL]] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC;
      FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (is_neg o concl)) THEN
      USE_THEN "zk" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      USE_THEN "tv" (MP_TAC o C MATCH_MP
        (CONJ (ASSUME `k < n`) (ASSUME `i < n`))) THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `(s:X->M->M) (ring_sub Tr (ti (k:num)) ((hT:B->X) a)) ((z:num->M) k) =
      group_id G`
    MP_TAC THENL
     [USE_THEN "zk" (MP_TAC o C MATCH_MP (ASSUME `k < n`)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      USE_THEN "pts" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `k < n`)) THEN
      USE_THEN "tv" (MP_TAC o C MATCH_MP
        (CONJ (ASSUME `k < n`) (ASSUME `k < n`))) THEN
      REWRITE_TAC[] THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX; RING_SUB]; ALL_TAC] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME
         `ring_homomorphism (Tr:X ring,(Ap:num->P ring) k) (chp k)`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[ETA_AX; th]) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Tr:X ring`; `G:M group`; `s:X->M->M`]
      MODULE_SUB_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(ti:num->X) k`; `(hT:B->X) a`; `(z:num->M) k`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(s:X->M->M) ((hT:B->X) a) ((z:num->M) k) = e a (z k) /\
      s (ti (k:num)) (z k) IN group_carrier G /\
      (e:B->M->M) a (z k) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX; GROUP_DIV_EQ_ID]]);;

(* ========================================================================= *)
(* Section 5. One point: the part of the module killed by the kernel of the  *)
(* point has rank (rank of the point ring) * (multiplicity).                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The common eigenspace of a family of endomorphisms th l of a submodule ws *)
(* with eigenvalues cs l is a submodule.                                     *)
(* ------------------------------------------------------------------------- *)

let MLPR_EIGENSPACE_SUBMODULE = prove
 (`!r G (e:A->B->B) ws (ls:J->bool) (th:J->B->B) (cs:J->A).
        module r (G,e) /\ submodule r (G,e) ws /\
        (!l. l IN ls
             ==> cs l IN ring_carrier r /\
                 module_homomorphism r
                  ((subgroup_generated G ws,e),(subgroup_generated G ws,e))
                  (th l))
        ==> submodule r (G,e)
             {z | z IN ws /\ !l. l IN ls ==> th l z = e (cs l) z}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hom"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN `!x:B. x IN ws ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN ls
        ==> (cs:J->A) l IN ring_carrier r /\
            (!x. x IN ws ==> (th:J->B->B) l x IN ws) /\
            th l (group_id G) = group_id G /\
            (!x. x IN ws ==> th l (group_inv G x) = group_inv G (th l x)) /\
            (!x y. x IN ws /\ y IN ws
                   ==> th l (group_mul G x y) =
                       group_mul G (th l x) (th l y)) /\
            (!a x. a IN ring_carrier r /\ x IN ws
                   ==> th l ((e:A->B->B) a x) = e a (th l x))`
  (LABEL_TAC "tl") THENL
   [X_GEN_TAC `l:J` THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o C MATCH_MP (ASSUME `(l:J) IN ls`)) THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SUBSET;
                    FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  TRY(USE_THEN "tl" (fun th ->
    FIRST_ASSUM(fun la -> STRIP_ASSUME_TAC(MATCH_MP th la)))) THEN
  MODULE_ASM_SIMP_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_INV; IN_SUBGROUP_MUL] THEN
  ASM_SMT_TAC[MODULE_SMUL_SMUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* D free over O with basis w: every coordinate function of an element of    *)
(* the D-span of the casts of sm lies in sm.                                 *)
(* ------------------------------------------------------------------------- *)

let MLPR_SPAN_COORDINATES = prove
 (`!(O:B ring) (D:P ring) (h:B->P) m w (gm:G->bool) sm v k.
        ring_homomorphism (O,D) h /\ free_basis (O,D) h m w /\
        submodule O (product_module gm (\x:G. ring_module O)) sm /\
        v IN module_span D (product_module gm (\x:G. ring_module D))
               (IMAGE (\y. RESTRICTION gm (\x. h (y x))) sm)
        ==> RESTRICTION gm (\x. basis_coordinates (O,D) h m w (v x) k) IN sm`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ASSUME
   `submodule O (product_module gm (\x:G. ring_module (O:B ring))) sm`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "smv") (CONJUNCTS_THEN2
   (LABEL_TAC "sm0") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "smadd") (LABEL_TAC "smmul"))))) THEN
  MP_TAC(ASSUME `ring_homomorphism (O:B ring,D:P ring) h`) THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  SUBGOAL_THEN
   `!(y:G->B) x. y IN sm /\ x IN gm
                 ==> y x IN ring_carrier O /\ (h:B->P) (y x) IN ring_carrier D`
  (LABEL_TAC "hv") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(u:P) i. u IN ring_carrier D
              ==> basis_coordinates (O,D) (h:B->P) m w u i IN ring_carrier O`
  (LABEL_TAC "bcc") THENL
   [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span D (product_module gm (\x:G. ring_module D))
      (IMAGE (\y:G->B. RESTRICTION gm (\x. (h:B->P) (y x))) sm) SUBSET
    {v | v IN cartesian_product gm (\x. ring_carrier D) /\
         !u k. u IN ring_carrier D
               ==> ?y. y IN sm /\
                       !x. x IN gm
                           ==> y x = basis_coordinates (O,D) h m w
                                       (ring_mul D u (v x)) k}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (MP_TAC o SPECL [`ring_1 D:P`; `k:num`])) THEN
    REWRITE_TAC[RING_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:G->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `RESTRICTION gm
        (\x. basis_coordinates (O,D) (h:B->P) m w ((v:G->P) x) k) = y`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[ETA_AX;
                                                     RING_MUL_LID]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                MLPR_FUNCTION_MODULE] THEN
    X_GEN_TAC `v1:G->P` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y0:G->B`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`u:P`; `k1:num`] THEN DISCH_TAC THEN
    EXISTS_TAC
     `RESTRICTION gm
       (\i:G. ring_mul O (basis_coordinates (O,D) (h:B->P) m w u k1)
                         ((y0:G->B) i))` THEN
    CONJ_TAC THENL
     [USE_THEN "smmul" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[ETA_AX; RESTRICTION] THEN
    SUBGOAL_THEN
     `ring_mul D u ((h:B->P) ((y0:G->B) x)) = ring_mul D (h (y0 x)) u`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX; BASIS_COORDINATES_LMUL] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[ETA_AX]] THEN
  REWRITE_TAC[MLPR_FUNCTION_SUBMODULE; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0] THEN
    MAP_EVERY X_GEN_TAC [`u:P`; `k1:num`] THEN DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION gm (\i:G. ring_0 (O:B ring))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_MUL_RZERO; BASIS_COORDINATES_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v1:G->P` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "p1")) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX; RING_NEG]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:P`; `k1:num`] THEN DISCH_TAC THEN
    REMOVE_THEN "p1" (MP_TAC o SPECL [`ring_neg D u:P`; `k1:num`]) THEN
    ASM_SIMP_TAC[ETA_AX; RING_NEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:G->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:G->B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_MUL_LNEG; RING_MUL_RNEG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v1:G->P`; `v2:G->P`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "p1"))
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "p2"))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX; RING_ADD]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:P`; `k1:num`] THEN DISCH_TAC THEN
    REMOVE_THEN "p1" (MP_TAC o SPECL [`u:P`; `k1:num`]) THEN
    REMOVE_THEN "p2" (MP_TAC o SPECL [`u:P`; `k1:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y2:G->B` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:G->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `RESTRICTION gm (\i:G. ring_add O ((y1:G->B) i) (y2 i))` THEN
    CONJ_TAC THENL
     [USE_THEN "smadd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_ADD_LDISTRIB; BASIS_COORDINATES_ADD;
                 RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a1:P`; `v1:G->P`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "p1"))) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX; RING_MUL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:P`; `k1:num`] THEN DISCH_TAC THEN
  REMOVE_THEN "p1" (MP_TAC o SPECL [`ring_mul D u a1:P`; `k1:num`]) THEN
  ASM_SIMP_TAC[ETA_AX; RING_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:G->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:G->B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:G` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* A class with values in D given by a family y k in sm (sum_k w k * y k)    *)
(* whose cast lies in the eigenspace of the generators tl l: every t in Tr   *)
(* acts on it (through the family) as the scalar chi t.                      *)
(* ------------------------------------------------------------------------- *)

let MLPR_EIGENCLASS_ACTION = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) (D:P ring) (h:B->P) (chi:X->P)
    (Lf:Q ring) (j:P->Q) (gm:G->bool) sm (ac:X->(G->B)->(G->B))
    (ls:J->bool) (tl:J->X) (thf:J->(G->Q)->(G->Q)) m (w:num->P).
        ring_homomorphism (O,Tr) hT /\ ring_homomorphism (O,D) h /\
        ring_homomorphism (Tr,D) chi /\
        (!c. c IN ring_carrier O ==> chi (hT c) = h c) /\
        ring_monomorphism (D,Lf) j /\
        submodule O (product_module gm (\x:G. ring_module O)) sm /\
        module Tr
         (subgroup_generated
           (FST(product_module gm (\x:G. ring_module O))) sm,
          ac) /\
        (!c y. c IN ring_carrier O /\ y IN sm
               ==> ac (hT c) y =
                   SND(product_module gm (\x:G. ring_module O)) c y) /\
        (!l. l IN ls ==> tl l IN ring_carrier Tr) /\
        ring_carrier
         (subring_generated Tr
           (IMAGE hT (ring_carrier O) UNION IMAGE tl ls)) =
        ring_carrier Tr /\
        (!l y. l IN ls /\ y IN sm
               ==> thf l (RESTRICTION gm (\x. j (h (y x)))) =
                   RESTRICTION gm (\x. j (h (ac (tl l) y x)))) /\
        (!l. l IN ls
             ==> module_homomorphism Lf
                  ((subgroup_generated
                     (FST(product_module gm (\x:G. ring_module Lf)))
                     (module_span Lf
                       (product_module gm (\x:G. ring_module Lf))
                       (IMAGE (\y. RESTRICTION gm (\x. j (h (y x)))) sm)),
                    SND(product_module gm (\x:G. ring_module Lf))),
                   (subgroup_generated
                     (FST(product_module gm (\x:G. ring_module Lf)))
                     (module_span Lf
                       (product_module gm (\x:G. ring_module Lf))
                       (IMAGE (\y. RESTRICTION gm (\x. j (h (y x)))) sm)),
                    SND(product_module gm (\x:G. ring_module Lf))))
                  (thf l)) /\
        (!k. k < m ==> w k IN ring_carrier D)
        ==> !t. t IN ring_carrier Tr
                ==> !y. (!k. k < m ==> y k IN sm) /\
                        RESTRICTION gm
                         (\x. j (ring_sum D {k | k < m}
                                  (\k. ring_mul D (w k) (h (y k x))))) IN
                        {z | z IN module_span Lf
                                    (product_module gm
                                      (\x:G. ring_module Lf))
                                    (IMAGE (\y. RESTRICTION gm
                                                 (\x. j (h (y x)))) sm) /\
                             !l. l IN ls
                                 ==> thf l z =
                                     SND(product_module gm
                                          (\x:G. ring_module Lf))
                                        (j (chi (tl l))) z}
                        ==> !x. x IN gm
                                ==> ring_sum D {k | k < m}
                                     (\k. ring_mul D (w k)
                                            (h (ac t (y k) x))) =
                                    ring_mul D (chi t)
                                     (ring_sum D {k | k < m}
                                       (\k. ring_mul D (w k)
                                              (h (y k x))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `ws = module_span Lf (product_module gm (\x:G. ring_module Lf))
           (IMAGE (\y:G->B. RESTRICTION gm (\x. (j:P->Q) ((h:B->P) (y x))))
                  sm)` THEN
  ABBREV_TAC
   `es = {z | z IN ws /\
              !l. l IN ls
                  ==> (thf:J->(G->Q)->(G->Q)) l z =
                      SND(product_module gm (\x:G. ring_module Lf))
                         ((j:P->Q) ((chi:X->P) ((tl:J->X) l))) z}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "chc")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
         (LABEL_TAC "cmp" o REWRITE_RULE[MLPR_FUNCTION_MODULE])
         (CONJUNCTS_THEN2 (LABEL_TAC "tlc") (CONJUNCTS_THEN2
           (LABEL_TAC "gen") (CONJUNCTS_THEN2 (LABEL_TAC "thc")
             (CONJUNCTS_THEN2 (LABEL_TAC "thh")
               (LABEL_TAC "wc"))))))))))))) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`; `Tr:X ring`;
    `ac:X->(G->B)->(G->B)`] MLPR_FUNCTION_MODULE_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac1") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ac3") (CONJUNCTS_THEN2
     (LABEL_TAC "ac4") (CONJUNCTS_THEN2 (LABEL_TAC "ac5") (CONJUNCTS_THEN2
       (LABEL_TAC "ac6") (CONJUNCTS_THEN2 (LABEL_TAC "ac7")
         (K ALL_TAC)))))))) THEN
  MP_TAC(ASSUME
   `submodule O (product_module gm (\x:G. ring_module (O:B ring))) sm`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(LABEL_TAC "smv" o CONJUNCT1) THEN
  MP_TAC(ASSUME `ring_homomorphism (O:B ring,D:P ring) h`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_NEG;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  MP_TAC(ASSUME `ring_homomorphism (Tr:X ring,D:P ring) chi`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_ADD;
    RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_NEG;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
     [RING_HOMOMORPHISM_MUL;
      REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN
   `!c:B. c IN ring_carrier O ==> (hT:B->X) c IN ring_carrier Tr`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(y:G->B) x. y IN sm /\ x IN gm
                  ==> y x IN ring_carrier O /\
                      (h:B->P) (y x) IN ring_carrier D) /\
    (!(t:X) (y:G->B) x.
        t IN ring_carrier Tr /\ y IN sm /\ x IN gm
        ==> (ac:X->(G->B)->(G->B)) t y x IN ring_carrier O /\
            (h:B->P) (ac t y x) IN ring_carrier D)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hv") (LABEL_TAC "acv")) THENL
   [CONJ_TAC THENL
     [USE_THEN "smv" MP_TAC; USE_THEN "ac1" MP_TAC THEN
      USE_THEN "smv" MP_TAC] THEN
    MP_TAC(ASSUME
     `!x:B. x IN ring_carrier O ==> (h:B->P) x IN ring_carrier D`) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* the eigenspace: closed under scalars; its defining property *)
  SUBGOAL_THEN
   `submodule Lf (product_module gm (\x:G. ring_module (Lf:Q ring))) es`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`Lf:Q ring`; `FST(product_module gm (\x:G. ring_module (Lf:Q ring)))`;
      `SND(product_module gm (\x:G. ring_module (Lf:Q ring)))`;
      `ws:(G->Q)->bool`; `ls:J->bool`; `thf:J->(G->Q)->(G->Q)`;
      `\l:J. (j:P->Q) ((chi:X->P) ((tl:J->X) l))`]
     MLPR_EIGENSPACE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MLPR_EXPAND_TAC "ws" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
      REWRITE_TAC[MLPR_FUNCTION_MODULE_MODULE];
      X_GEN_TAC `l:J` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ETA_AX];
        USE_THEN "thh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
    DISCH_THEN(LABEL_TAC "essc" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
               CONJUNCT2)] THEN
  SUBGOAL_THEN
   `!z:G->Q. z IN es
             ==> !l. l IN ls
                     ==> (thf:J->(G->Q)->(G->Q)) l z =
                         RESTRICTION gm
                          (\i. ring_mul Lf ((j:P->Q) ((chi:X->P) (tl l)))
                                           (z i))`
  (LABEL_TAC "esd") THENL
   [MLPR_EXPAND_TAC "es" THEN
    REWRITE_TAC[IN_ELIM_THM; MLPR_FUNCTION_MODULE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "gen" (SUBST1_TAC o SYM) THEN
  W(fun (asl,w) ->
    let t,bod = dest_forall w in
    let q = rand bod in
    MP_TAC(ISPECL
     [`Tr:X ring`;
      mk_abs(t,mk_conj(mk_comb(mk_comb(`(IN):X->(X->bool)->bool`,t),
                               `ring_carrier (Tr:X ring)`),q));
      `IMAGE (hT:B->X) (ring_carrier O) UNION IMAGE (tl:J->X) ls`]
     SUBRING_GENERATED_INDUCT)) THEN
  BETA_TAC THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> X_GEN_TAC `t:X` THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o MATCH_MP th))] THEN
  CONJ_TAC THENL
   [(* generators *)
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `t:X` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `l:J` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    X_GEN_TAC `y:num->G->B` THEN STRIP_TAC THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THENL
     [USE_THEN "chc" (fun th -> ASM_SIMP_TAC[ETA_AX; th]) THEN
      MP_TAC(ISPECL
       [`D:P ring`;
        `\k:num. ring_mul D ((w:num->P) k)
                   ((h:B->P) ((y:num->G->B) k (x:G)))`;
        `(h:B->P) c`; `{k:num | k < m}`] RING_SUM_LMUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[ETA_AX; FINITE_NUMSEG_LT; IN_ELIM_THM;
                     RING_MUL]; ALL_TAC] THEN
      BETA_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "cmp" (fun th -> ASM_SIMP_TAC[ETA_AX; th; RESTRICTION]) THEN
      MATCH_MP_TAC MLDP_MUL_LCOMM THEN ASM_SIMP_TAC[ETA_AX];
      MP_TAC(ISPECL
       [`O:B ring`; `D:P ring`; `Lf:Q ring`; `h:B->P`; `j:P->Q`;
        `gm:G->bool`; `sm:(G->B)->bool`; `(thf:J->(G->Q)->(G->Q)) l`;
        `(ac:X->(G->B)->(G->B)) ((tl:J->X) l)`]
       MLPR_CAST_SUM_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "thh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `y0:G->B` THEN DISCH_TAC THEN CONJ_TAC THENL
         [USE_THEN "ac1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "thc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`w:num->P`; `y:num->G->B`; `m:num`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      USE_THEN "esd" (MP_TAC o SPEC
       `RESTRICTION gm
         (\x:G. (j:P->Q) (ring_sum D {k | k < m}
            (\k. ring_mul D ((w:num->P) k)
                   ((h:B->P) ((y:num->G->B) k x)))))`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(l:J) IN ls`)) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      DISCH_THEN(MP_TAC o SPEC `x:G`) THEN
      ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_SUM] THEN DISCH_TAC THEN
      MP_TAC(ASSUME `ring_monomorphism (D:P ring,Lf:Q ring) j`) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[ETA_AX; RING_SUM; RING_MUL]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* zero *)
    REWRITE_TAC[RING_0] THEN X_GEN_TAC `y:num->G->B` THEN STRIP_TAC THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RING_MUL_LZERO; RING_SUM] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_MUL_RZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* one *)
    REWRITE_TAC[RING_1] THEN X_GEN_TAC `y:num->G->B` THEN STRIP_TAC THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RING_MUL_LID; RING_SUM] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* negation *)
    X_GEN_TAC `t:X` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iht")) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX; RING_NEG]; ALL_TAC] THEN
    X_GEN_TAC `y:num->G->B` THEN STRIP_TAC THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    USE_THEN "iht" (MP_TAC o SPEC `y:num->G->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e1" o C MATCH_MP (ASSUME `(x:G) IN gm`)) THEN
    ASM_SIMP_TAC[ETA_AX; RING_MUL_LNEG; RING_SUM] THEN
    USE_THEN "e1" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`D:P ring`;
      `\k:num. ring_mul D ((w:num->P) k)
                 ((h:B->P) ((ac:X->(G->B)->(G->B)) t
                              ((y:num->G->B) k) (x:G)))`;
      `{k:num | k < m}`] RING_SUM_NEG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ETA_AX; FINITE_NUMSEG_LT; IN_ELIM_THM;
                   RING_MUL]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_MUL_RNEG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* addition *)
    MAP_EVERY X_GEN_TAC [`t:X`; `u:X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iht"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihu"))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX; RING_ADD]; ALL_TAC] THEN
    X_GEN_TAC `y:num->G->B` THEN STRIP_TAC THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    USE_THEN "iht" (MP_TAC o SPEC `y:num->G->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e1" o C MATCH_MP (ASSUME `(x:G) IN gm`)) THEN
    USE_THEN "ihu" (MP_TAC o SPEC `y:num->G->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e2" o C MATCH_MP (ASSUME `(x:G) IN gm`)) THEN
    ASM_SIMP_TAC[ETA_AX; RING_ADD_RDISTRIB; RING_SUM] THEN
    USE_THEN "e1" (SUBST1_TAC o SYM) THEN
    USE_THEN "e2" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`D:P ring`;
      `\k:num. ring_mul D ((w:num->P) k)
                 ((h:B->P) ((ac:X->(G->B)->(G->B)) t
                              ((y:num->G->B) k) (x:G)))`;
      `\k:num. ring_mul D ((w:num->P) k)
                 ((h:B->P) ((ac:X->(G->B)->(G->B)) u
                              ((y:num->G->B) k) (x:G)))`;
      `{k:num | k < m}`] RING_SUM_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ETA_AX; FINITE_NUMSEG_LT; IN_ELIM_THM;
                   RING_MUL]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_ADD_LDISTRIB];
    ALL_TAC] THEN
  (* multiplication *)
  MAP_EVERY X_GEN_TAC [`t:X`; `u:X`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iht"))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihu"))) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX; RING_MUL]; ALL_TAC] THEN
  X_GEN_TAC `y:num->G->B` THEN STRIP_TAC THEN
  X_GEN_TAC `x:G` THEN DISCH_TAC THEN
  USE_THEN "ihu" (MP_TAC o SPEC `y:num->G->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "eu") THEN
  SUBGOAL_THEN
   `RESTRICTION gm
     (\x:G. (j:P->Q) (ring_sum D {k | k < m}
        (\k. ring_mul D ((w:num->P) k)
               ((h:B->P) ((ac:X->(G->B)->(G->B)) u
                            ((y:num->G->B) k) x))))) IN es`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `RESTRICTION gm
       (\x:G. (j:P->Q) (ring_sum D {k | k < m}
          (\k. ring_mul D ((w:num->P) k)
                 ((h:B->P) ((ac:X->(G->B)->(G->B)) u
                              ((y:num->G->B) k) x))))) =
      RESTRICTION gm
       (\i:G. ring_mul Lf (j ((chi:X->P) u))
          (RESTRICTION gm
            (\x:G. j (ring_sum D {k | k < m}
               (\k. ring_mul D (w k) (h (y k x))))) i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x0:G` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_SUM];
      USE_THEN "essc" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  USE_THEN "iht" (MP_TAC o SPEC
   `\k:num. (ac:X->(G->B)->(G->B)) u ((y:num->G->B) k)`) THEN
  BETA_TAC THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(x:G) IN gm`)) THEN
  USE_THEN "eu" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(x:G) IN gm`)]) THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul D ((chi:X->P) t)
      (ring_mul D (chi u)
        (ring_sum D {k | k < m}
          (\k. ring_mul D ((w:num->P) k)
                 ((h:B->P) ((y:num->G->B) k (x:G))))))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[ETA_AX];
    ASM_SIMP_TAC[ETA_AX; RING_MUL_ASSOC; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* A finite algebra without torsion over a principal ideal domain is a       *)
(* finite free module.                                                       *)
(* ------------------------------------------------------------------------- *)

let MLPR_FINITE_ALGEBRA_FINITE_FREE = prove
 (`!(O:B ring) (R:X ring) (hR:B->X).
        PID O /\ finite_algebra (O,R) hR /\
        (!c x. c IN ring_carrier O /\ x IN ring_carrier R /\
               ring_mul R (hR c) x = ring_0 R
               ==> c = ring_0 O \/ x = ring_0 R)
        ==> finite_free_module O (algebra_module (O,R) hR)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tf"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [finite_algebra]) THEN
  REWRITE_TAC[finite_free_module] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `FST(algebra_module (O:B ring,R:X ring) hR)`;
    `SND(algebra_module (O:B ring,R:X ring) hR)`] PID_TORSION_FREE_FREE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ETA_AX; MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[algebra_module; module_torsion; FST; RING_ADDITIVE_GROUP;
              EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:X` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "tf" (MP_TAC o SPECL [`c:B`; `x:X`]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
    EXISTS_TAC `ring_1 (O:B ring)` THEN REWRITE_TAC[RING_1] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain];
      MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_1]]]);;

(* ------------------------------------------------------------------------- *)
(* The D-span of the casts of sm is the D-span of the casts of a basis of    *)
(* sm (the cast is O-linear).                                                *)
(* ------------------------------------------------------------------------- *)

let MLPR_CAST_SPAN_BASIS = prove
 (`!(O:B ring) (D:P ring) (h:B->P) (gm:G->bool) sm b.
        ring_homomorphism (O,D) h /\
        submodule O (product_module gm (\x:G. ring_module O)) sm /\
        module_basis O
         (subgroup_generated
           (FST(product_module gm (\x:G. ring_module O))) sm,
          SND(product_module gm (\x:G. ring_module O))) b
        ==> module_span D (product_module gm (\x:G. ring_module D))
              (IMAGE (\y. RESTRICTION gm (\x. h (y x))) sm) =
            module_span D (product_module gm (\x:G. ring_module D))
              (IMAGE (\y. RESTRICTION gm (\x. h (y x))) b)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `cst = \y:G->B. RESTRICTION gm (\x:G. (h:B->P) (y x))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `(sm:(G->B)->bool) subgroup_of
    FST(product_module gm (\x:G. ring_module (O:B ring)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  ASM_SIMP_TAC[ETA_AX; module_basis; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:(G->B)->bool) SUBSET sm` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module O
     (subgroup_generated
       (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm,
      SND(product_module gm (\x:G. ring_module (O:B ring)))) /\
    module O
     (FST(product_module gm (\x:G. ring_module (D:P ring))),
      (\a:B. SND(product_module gm (\x:G. ring_module (D:P ring)))
               ((h:B->P) a))) /\
    module_homomorphism O
     ((subgroup_generated
        (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm,
       SND(product_module gm (\x:G. ring_module (O:B ring)))),
      (FST(product_module gm (\x:G. ring_module (D:P ring))),
       (\a:B. SND(product_module gm (\x:G. ring_module (D:P ring)))
                ((h:B->P) a))))
     (cst:(G->B)->(G->P))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`O:B ring`; `FST(product_module gm (\x:G. ring_module (O:B ring)))`;
        `SND(product_module gm (\x:G. ring_module (O:B ring)))`;
        `sm:(G->B)->bool`] MODULE_SUBMODULE) THEN
      ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE];
      MP_TAC(ISPECL
       [`O:B ring`; `D:P ring`; `h:B->P`;
        `FST(product_module gm (\x:G. ring_module (D:P ring)))`;
        `SND(product_module gm (\x:G. ring_module (D:P ring)))`]
       MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MLPR_EXPAND_TAC "cst" THEN MATCH_MP_TAC MLPR_CAST_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`;
    `(subgroup_generated
       (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm,
      SND(product_module gm (\x:G. ring_module (O:B ring))))`;
    `(FST(product_module gm (\x:G. ring_module (D:P ring))),
      (\a:B. SND(product_module gm (\x:G. ring_module (D:P ring)))
               ((h:B->P) a)))`;
    `cst:(G->B)->(G->P)`; `b:(G->B)->bool`]
   MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
    SIMP_TAC[SUBMODULE_MODULE_SPAN; MLPR_FUNCTION_MODULE_MODULE] THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> u INTER s SUBSET t`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`O:B ring`; `D:P ring`; `h:B->P`;
        `FST(product_module gm (\x:G. ring_module (D:P ring)))`;
        `SND(product_module gm (\x:G. ring_module (D:P ring)))`;
        `module_span D (product_module gm (\x:G. ring_module (D:P ring)))
           (IMAGE (cst:(G->B)->(G->P)) b)`]
       SUBMODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
      REWRITE_TAC[MLPR_FUNCTION_MODULE_MODULE];
      MP_TAC(ISPECL
       [`D:P ring`; `FST(product_module gm (\x:G. ring_module (D:P ring)))`;
        `SND(product_module gm (\x:G. ring_module (D:P ring)))`;
        `IMAGE (cst:(G->B)->(G->P)) b`] MODULE_SPAN_SUPERSET_GEN) THEN
      REWRITE_TAC[PAIR]];
    MATCH_MP_TAC MODULE_SPAN_MONO THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice of classes with values in D inside an eigenspace over the     *)
(* field of fractions: the elements v of the D-span ld of the casts of sm    *)
(* whose cast to Lf lies in the common eigenspace es of the th l (with       *)
(* eigenvalues cs l) form a D-submodule, free of dimension dim es.           *)
(* ------------------------------------------------------------------------- *)

let MLPR_POINT_LATTICE = prove
 (`!(O:B ring) (D:P ring) (h:B->P) (Lf:Q ring) (j:P->Q) (gm:G->bool) sm
    (ls:J->bool) (thf:J->(G->Q)->(G->Q)) (cs:J->Q) dm.
        PID D /\ ring_homomorphism (O,D) h /\ field_of_fractions (D,Lf) j /\
        submodule O (product_module gm (\x:G. ring_module O)) sm /\
        (?b. FINITE b /\
             module_basis O
              (subgroup_generated
                (FST(product_module gm (\x:G. ring_module O))) sm,
               SND(product_module gm (\x:G. ring_module O))) b) /\
        (!l. l IN ls
             ==> cs l IN ring_carrier Lf /\
                 module_homomorphism Lf
                  ((subgroup_generated
                     (FST(product_module gm (\x:G. ring_module Lf)))
                     (module_span Lf
                       (product_module gm (\x:G. ring_module Lf))
                       (IMAGE (\y. RESTRICTION gm (\x. j (h (y x)))) sm)),
                    SND(product_module gm (\x:G. ring_module Lf))),
                   (subgroup_generated
                     (FST(product_module gm (\x:G. ring_module Lf)))
                     (module_span Lf
                       (product_module gm (\x:G. ring_module Lf))
                       (IMAGE (\y. RESTRICTION gm (\x. j (h (y x)))) sm)),
                    SND(product_module gm (\x:G. ring_module Lf))))
                  (thf l)) /\
        (?bf. module_basis Lf
               (subgroup_generated
                 (FST(product_module gm (\x:G. ring_module Lf)))
                 {z | z IN module_span Lf
                            (product_module gm (\x:G. ring_module Lf))
                            (IMAGE (\y. RESTRICTION gm (\x. j (h (y x))))
                                   sm) /\
                      !l. l IN ls
                          ==> thf l z =
                              SND(product_module gm (\x:G. ring_module Lf))
                                 (cs l) z},
                SND(product_module gm (\x:G. ring_module Lf))) bf /\
              bf HAS_SIZE dm)
        ==> submodule D (product_module gm (\x:G. ring_module D))
             {v | v IN module_span D
                        (product_module gm (\x:G. ring_module D))
                        (IMAGE (\y. RESTRICTION gm (\x. h (y x))) sm) /\
                  RESTRICTION gm (\x. j (v x)) IN
                  {z | z IN module_span Lf
                             (product_module gm (\x:G. ring_module Lf))
                             (IMAGE (\y. RESTRICTION gm (\x. j (h (y x))))
                                    sm) /\
                       !l. l IN ls
                           ==> thf l z =
                               SND(product_module gm (\x:G. ring_module Lf))
                                  (cs l) z}} /\
            finite_free_module D
             (subgroup_generated
               (FST(product_module gm (\x:G. ring_module D)))
               {v | v IN module_span D
                          (product_module gm (\x:G. ring_module D))
                          (IMAGE (\y. RESTRICTION gm (\x. h (y x))) sm) /\
                    RESTRICTION gm (\x. j (v x)) IN
                    {z | z IN module_span Lf
                               (product_module gm (\x:G. ring_module Lf))
                               (IMAGE (\y. RESTRICTION gm (\x. j (h (y x))))
                                      sm) /\
                         !l. l IN ls
                             ==> thf l z =
                                 SND(product_module gm
                                      (\x:G. ring_module Lf))
                                    (cs l) z}},
              SND(product_module gm (\x:G. ring_module D))) /\
            module_dimension D
             (subgroup_generated
               (FST(product_module gm (\x:G. ring_module D)))
               {v | v IN module_span D
                          (product_module gm (\x:G. ring_module D))
                          (IMAGE (\y. RESTRICTION gm (\x. h (y x))) sm) /\
                    RESTRICTION gm (\x. j (v x)) IN
                    {z | z IN module_span Lf
                               (product_module gm (\x:G. ring_module Lf))
                               (IMAGE (\y. RESTRICTION gm (\x. j (h (y x))))
                                      sm) /\
                         !l. l IN ls
                             ==> thf l z =
                                 SND(product_module gm
                                      (\x:G. ring_module Lf))
                                    (cs l) z}},
              SND(product_module gm (\x:G. ring_module D))) = dm`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `ws = module_span Lf (product_module gm (\x:G. ring_module Lf))
           (IMAGE (\y:G->B. RESTRICTION gm (\x. (j:P->Q) ((h:B->P) (y x))))
                  sm)` THEN
  ABBREV_TAC
   `es = {z | z IN ws /\
              !l. l IN ls
                  ==> (thf:J->(G->Q)->(G->Q)) l z =
                      SND(product_module gm (\x:G. ring_module Lf))
                         ((cs:J->Q) l) z}` THEN
  ABBREV_TAC
   `ld = module_span D (product_module gm (\x:G. ring_module D))
           (IMAGE (\y:G->B. RESTRICTION gm (\x. (h:B->P) (y x))) sm)` THEN
  ABBREV_TAC
   `zs = {v:G->P | v IN ld /\ RESTRICTION gm (\x. (j:P->Q) (v x)) IN es}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:(G->B)->bool` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "thh")
         (X_CHOOSE_THEN `bf:(G->Q)->bool` STRIP_ASSUME_TAC))))))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!u:P. u IN ring_carrier D ==> (j:P->Q) u IN ring_carrier Lf) /\
    (!(y:G->B) x. y IN sm /\ x IN gm ==> (h:B->P) (y x) IN ring_carrier D) /\
    (b:(G->B)->bool) SUBSET sm`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ASSUME
      `submodule O (product_module gm (\x:G. ring_module (O:B ring))) sm`) THEN
      GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MP_TAC(ASSUME `ring_homomorphism (O:B ring,D:P ring) h`) THEN
      SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[MODULE_BASIS_SUBSET; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                    SUBMODULE_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule D (product_module gm (\x:G. ring_module (D:P ring))) ld`
  ASSUME_TAC THENL
   [MLPR_EXPAND_TAC "ld" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    REWRITE_TAC[MLPR_FUNCTION_MODULE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `submodule D (product_module gm (\x:G. ring_module (D:P ring))) ld`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ldv") (CONJUNCTS_THEN2
   (LABEL_TAC "ld0") (CONJUNCTS_THEN2 (LABEL_TAC "ldneg")
     (CONJUNCTS_THEN2 (LABEL_TAC "ldadd") (LABEL_TAC "ldmul"))))) THEN
  SUBGOAL_THEN
   `(ld:(G->P)->bool) subgroup_of
    FST(product_module gm (\x:G. ring_module (D:P ring)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN
   `!v:G->P. v IN ld
             ==> v IN cartesian_product gm (\i. ring_carrier (D:P ring))`
  (LABEL_TAC "ldc") THENL
   [REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule Lf (product_module gm (\x:G. ring_module (Lf:Q ring))) ws`
  ASSUME_TAC THENL
   [MLPR_EXPAND_TAC "ws" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    REWRITE_TAC[MLPR_FUNCTION_MODULE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule Lf (product_module gm (\x:G. ring_module (Lf:Q ring))) es`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`Lf:Q ring`; `FST(product_module gm (\x:G. ring_module (Lf:Q ring)))`;
      `SND(product_module gm (\x:G. ring_module (Lf:Q ring)))`;
      `ws:(G->Q)->bool`; `ls:J->bool`; `thf:J->(G->Q)->(G->Q)`; `cs:J->Q`]
     MLPR_EIGENSPACE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `submodule Lf (product_module gm (\x:G. ring_module (Lf:Q ring))) es`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "es0") (CONJUNCTS_THEN2 (LABEL_TAC "esneg")
     (CONJUNCTS_THEN2 (LABEL_TAC "esadd") (LABEL_TAC "esmul"))))) THEN
  MP_TAC(ISPECL [`D:P ring`; `Lf:Q ring`; `j:P->Q`; `gm:G->bool`]
    MLPR_CAST_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC(REWRITE_RULE
   [MODULE_HOMOMORPHISM_GEN; FST; SND; group_homomorphism;
    MLPR_FUNCTION_MODULE; SUBSET; FORALL_IN_IMAGE] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "jm0")
     (CONJUNCTS_THEN2 (LABEL_TAC "jmneg") (LABEL_TAC "jmadd"))))
   (LABEL_TAC "jmmul")) THEN
  SUBGOAL_THEN
   `submodule D (product_module gm (\x:G. ring_module (D:P ring))) zs`
  ASSUME_TAC THENL
   [REWRITE_TAC[MLPR_FUNCTION_SUBMODULE] THEN MLPR_EXPAND_TAC "zs" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(zs:(G->P)->bool) SUBSET ld` ASSUME_TAC THENL
   [MLPR_EXPAND_TAC "zs" THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`D:P ring`; `Lf:Q ring`; `j:P->Q`;
    `subgroup_generated
      (FST(product_module gm (\x:G. ring_module (D:P ring)))) ld`;
    `SND(product_module gm (\x:G. ring_module (D:P ring)))`;
    `FST(product_module gm (\x:G. ring_module (Lf:Q ring)))`;
    `SND(product_module gm (\x:G. ring_module (Lf:Q ring)))`;
    `\v:G->P. RESTRICTION gm (\i:G. (j:P->Q) (v i))`;
    `es:(G->Q)->bool`; `bf:(G->Q)->bool`; `dm:num`]
   MLPR_LATTICE_DIMENSION) THEN
  ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE] THEN
  ANTS_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[ETA_AX; SUBGROUP_GENERATED_IDEMPOT]] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`D:P ring`; `FST(product_module gm (\x:G. ring_module (D:P ring)))`;
      `SND(product_module gm (\x:G. ring_module (D:P ring)))`;
      `ld:(G->P)->bool`] MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE];
    (* finitely generated: the casts of the basis b *)
    REWRITE_TAC[finitely_generated_module] THEN
    EXISTS_TAC `IMAGE (\y:G->B. RESTRICTION gm (\x:G. (h:B->P) (y x))) b` THEN
    ASM_SIMP_TAC[ETA_AX; FINITE_IMAGE] THEN
    MP_TAC(ISPECL
     [`O:B ring`; `D:P ring`; `h:B->P`; `gm:G->bool`; `sm:(G->B)->bool`;
      `b:(G->B)->bool`] MLPR_CAST_SPAN_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `IMAGE (\y:G->B. RESTRICTION gm (\x:G. (h:B->P) (y x))) b SUBSET ld`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:G->B` THEN
      DISCH_TAC THEN MLPR_EXPAND_TAC "ld" THEN
      MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; MLPR_FUNCTION_MODULE;
                    RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        ASM_SIMP_TAC[ETA_AX];
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:G->B` THEN
        REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`D:P ring`; `FST(product_module gm (\x:G. ring_module (D:P ring)))`;
      `SND(product_module gm (\x:G. ring_module (D:P ring)))`;
      `ld:(G->P)->bool`;
      `IMAGE (\y:G->B. RESTRICTION gm (\x:G. (h:B->P) (y x))) b`]
     MODULE_SPAN_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE];
    (* the cast to Lf is a monomorphism on ld *)
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN; FST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`D:P ring`; `Lf:Q ring`; `j:P->Q`; `gm:G->bool`]
      MLPR_CAST_MONOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MLPR_FUNCTION_MODULE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(fun th ->
      MAP_EVERY X_GEN_TAC [`v1:G->P`; `v2:G->P`] THEN STRIP_TAC THEN
      MATCH_MP_TAC th THEN ASM_SIMP_TAC[ETA_AX]);
    (* es lies in the Lf-span of the image of ld *)
    TRANS_TAC SUBSET_TRANS `ws:(G->Q)->bool` THEN CONJ_TAC THENL
     [MLPR_EXPAND_TAC "es" THEN SET_TAC[]; ALL_TAC] THEN
    MLPR_EXPAND_TAC "ws" THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `y:G->B` THEN DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION gm (\x:G. (h:B->P) ((y:G->B) x))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MLPR_EXPAND_TAC "ld" THEN MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; MLPR_FUNCTION_MODULE;
                  RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      ASM_SIMP_TAC[ETA_AX];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:G->B` THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Two O-linear maps: the k-th coordinate of a function with values in D,    *)
(* and the combination y |-> sum_k c k * (cast of ac (te k) y).              *)
(* ------------------------------------------------------------------------- *)

let MLPR_COORD_HOMOMORPHISM = prove
 (`!(O:B ring) (D:P ring) (h:B->P) m w (gm:G->bool) k.
        ring_homomorphism (O,D) h /\ free_basis (O,D) h m w
        ==> module_homomorphism O
             ((FST(product_module gm (\x:G. ring_module D)),
               (\a. SND(product_module gm (\x:G. ring_module D)) (h a))),
              product_module gm (\x:G. ring_module O))
             (\v. RESTRICTION gm
                   (\x. basis_coordinates (O,D) h m w (v x) k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND; GROUP_HOMOMORPHISM;
              MLPR_FUNCTION_MODULE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ETA_AX; RESTRICTION; BASIS_COORDINATES_IN_CARRIER;
               BASIS_COORDINATES_ADD; BASIS_COORDINATES_LMUL]);;

let MLPR_EXTRACT_HOMOMORPHISM = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) (D:P ring) (h:B->P) (gm:G->bool) sm
    (ac:X->(G->B)->(G->B)) m (c:num->P) (te:num->X).
        ring_homomorphism (O,Tr) hT /\ ring_homomorphism (O,D) h /\
        submodule O (product_module gm (\x:G. ring_module O)) sm /\
        module Tr
         (subgroup_generated
           (FST(product_module gm (\x:G. ring_module O))) sm,
          ac) /\
        (!a y. a IN ring_carrier O /\ y IN sm
               ==> ac (hT a) y =
                   SND(product_module gm (\x:G. ring_module O)) a y) /\
        (!k. k < m ==> c k IN ring_carrier D /\ te k IN ring_carrier Tr)
        ==> module_homomorphism O
             ((subgroup_generated
                (FST(product_module gm (\x:G. ring_module O))) sm,
               SND(product_module gm (\x:G. ring_module O))),
              (FST(product_module gm (\x:G. ring_module D)),
               (\a. SND(product_module gm (\x:G. ring_module D)) (h a))))
             (\y. RESTRICTION gm
                   (\x. ring_sum D {k | k < m}
                          (\k. ring_mul D (c k) (h (ac (te k) y x)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "cmp" o REWRITE_RULE[MLPR_FUNCTION_MODULE])
       (LABEL_TAC "cte")))))) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`; `Tr:X ring`;
    `ac:X->(G->B)->(G->B)`] MLPR_FUNCTION_MODULE_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac1") (CONJUNCTS_THEN2
   (LABEL_TAC "ac2") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "ac4") (K ALL_TAC))))) THEN
  MP_TAC(ASSUME
   `submodule O (product_module gm (\x:G. ring_module (O:B ring))) sm`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(LABEL_TAC "smv" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(sm:(G->B)->bool) subgroup_of
    FST(product_module gm (\x:G. ring_module (O:B ring)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  MP_TAC(ASSUME `ring_homomorphism (O:B ring,D:P ring) h`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN
   `!a:B. a IN ring_carrier O ==> (hT:B->X) a IN ring_carrier Tr`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:X) (y:G->B) x.
        t IN ring_carrier Tr /\ y IN sm /\ x IN gm
        ==> (ac:X->(G->B)->(G->B)) t y x IN ring_carrier O /\
            (h:B->P) (ac t y x) IN ring_carrier D`
  (LABEL_TAC "acv") THENL
   [USE_THEN "ac1" MP_TAC THEN USE_THEN "smv" MP_TAC THEN
    MP_TAC(ASSUME
     `!x:B. x IN ring_carrier O ==> (h:B->P) x IN ring_carrier D`) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:X) (a:B) (y:G->B).
        t IN ring_carrier Tr /\ a IN ring_carrier O /\ y IN sm
        ==> (ac:X->(G->B)->(G->B)) t
              (RESTRICTION gm (\i. ring_mul O a (y i))) =
            RESTRICTION gm (\i. ring_mul O a (ac t y i))`
  (LABEL_TAC "lin") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION gm (\i:G. ring_mul O a ((y:G->B) i)) =
      (ac:X->(G->B)->(G->B)) ((hT:B->X) a) y`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "cmp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(ac:X->(G->B)->(G->B)) (ring_mul Tr t ((hT:B->X) a)) y` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "ac4" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul Tr t ((hT:B->X) a) = ring_mul Tr (hT a) t`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(ac:X->(G->B)->(G->B)) ((hT:B->X) a) (ac t (y:G->B))` THEN
    CONJ_TAC THENL
     [USE_THEN "ac4" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX];
      USE_THEN "cmp" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[ETA_AX; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; MLPR_FUNCTION_MODULE; SUBSET;
              FORALL_IN_IMAGE; RESTRICTION_IN_CARTESIAN_PRODUCT;
              RESTRICTION_EXTENSION; RING_SUM] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y1:G->B`; `y2:G->B`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[ETA_AX; RESTRICTION] THEN
    MP_TAC(ISPECL
     [`D:P ring`;
      `\k:num. ring_mul D ((c:num->P) k)
                 ((h:B->P) ((ac:X->(G->B)->(G->B)) (te k) y1 (x:G)))`;
      `\k:num. ring_mul D ((c:num->P) k)
                 ((h:B->P) ((ac:X->(G->B)->(G->B)) (te k) y2 (x:G)))`;
      `{k:num | k < m}`] RING_SUM_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ETA_AX; FINITE_NUMSEG_LT; IN_ELIM_THM;
                   RING_MUL]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "ac2" (fun th -> ASM_SIMP_TAC[ETA_AX; th; RESTRICTION;
                                           RING_ADD_LDISTRIB]);
    MAP_EVERY X_GEN_TAC [`a1:B`; `y1:G->B`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[ETA_AX; RESTRICTION] THEN
    MP_TAC(ISPECL
     [`D:P ring`;
      `\k:num. ring_mul D ((c:num->P) k)
                 ((h:B->P) ((ac:X->(G->B)->(G->B)) (te k) y1 (x:G)))`;
      `(h:B->P) a1`; `{k:num | k < m}`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ETA_AX; FINITE_NUMSEG_LT; IN_ELIM_THM;
                   RING_MUL]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "lin" (fun th -> ASM_SIMP_TAC[ETA_AX; th; RESTRICTION]) THEN
    MATCH_MP_TAC MLDP_MUL_LCOMM THEN ASM_SIMP_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The rank at one point i whose ring Ap i is a discrete valuation ring,     *)
(* finite over O: if the eigenspace of the point in the span of the casts    *)
(* of sm over the field of fractions Lf of Ap i has dimension dm, then the   *)
(* part of sm killed by the kernel of the point has O-rank                   *)
(* rank (Ap i) * dm. The classes with values in Ap i in the eigenspace form  *)
(* a free Ap i-module of rank dm (MLPR_POINT_LATTICE), of O-rank             *)
(* rank (Ap i) * dm (tower law); the extraction map and the coordinate 0     *)
(* are monomorphisms between it and the part of sm. If dm is not 0 the      *)
(* lattice has a nonzero element, so an element of Tr that acts as 0 on sm   *)
(* is killed by the point.                                                   *)
(* ------------------------------------------------------------------------- *)

let MLPR_POINT_KERNEL_RANK = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) (gm:G->bool) sm
    (ac:X->(G->B)->(G->B)) (ls:J->bool) (tl:J->X) dm
    n (Ap:num->P ring) hAp chp a i (Lf:Q ring) (j:P->Q)
    (thf:J->(G->Q)->(G->Q)).
        DVR O /\ ring_homomorphism (O,Tr) hT /\
        (!k. k < n
             ==> ring_homomorphism (O,Ap k) (hAp k) /\
                 ring_homomorphism (Tr,Ap k) (chp k) /\
                 (!c. c IN ring_carrier O ==> chp k (hT c) = hAp k c)) /\
        (!x. x IN ring_carrier Tr /\
             (!k. k < n ==> chp k x = ring_0 (Ap k))
             ==> x = ring_0 Tr) /\
        a IN ring_carrier O /\ ~(a = ring_0 O) /\
        (!y. (!k. k < n ==> y k IN ring_carrier (Ap k))
             ==> ?x. x IN ring_carrier Tr /\
                     !k. k < n
                         ==> chp k x = ring_mul (Ap k) (hAp k a) (y k)) /\
        i < n /\ DVR (Ap i) /\ finite_algebra (O,Ap i) (hAp i) /\
        (!c. c IN ring_carrier O /\ hAp i c = ring_0 (Ap i)
             ==> c = ring_0 O) /\
        (!c. c IN ring_carrier O /\ ring_unit (Ap i) (hAp i c)
             ==> ring_unit O c) /\
        submodule O (product_module gm (\x:G. ring_module O)) sm /\
        (?b. FINITE b /\
             module_basis O
              (subgroup_generated
                (FST(product_module gm (\x:G. ring_module O))) sm,
               SND(product_module gm (\x:G. ring_module O))) b) /\
        module Tr
         (subgroup_generated
           (FST(product_module gm (\x:G. ring_module O))) sm,
          ac) /\
        (!c y. c IN ring_carrier O /\ y IN sm
               ==> ac (hT c) y =
                   SND(product_module gm (\x:G. ring_module O)) c y) /\
        (!l. l IN ls ==> tl l IN ring_carrier Tr) /\
        ring_carrier
         (subring_generated Tr
           (IMAGE hT (ring_carrier O) UNION IMAGE tl ls)) =
        ring_carrier Tr /\
        field_of_fractions (Ap i,Lf) j /\
        (!l y. l IN ls /\ y IN sm
               ==> thf l (RESTRICTION gm (\x. j (hAp i (y x)))) =
                   RESTRICTION gm (\x. j (hAp i (ac (tl l) y x)))) /\
        (!l. l IN ls
             ==> module_homomorphism Lf
                  ((subgroup_generated
                     (FST(product_module gm (\x:G. ring_module Lf)))
                     (module_span Lf
                       (product_module gm (\x:G. ring_module Lf))
                       (IMAGE (\y. RESTRICTION gm
                                    (\x. j (hAp i (y x)))) sm)),
                    SND(product_module gm (\x:G. ring_module Lf))),
                   (subgroup_generated
                     (FST(product_module gm (\x:G. ring_module Lf)))
                     (module_span Lf
                       (product_module gm (\x:G. ring_module Lf))
                       (IMAGE (\y. RESTRICTION gm
                                    (\x. j (hAp i (y x)))) sm)),
                    SND(product_module gm (\x:G. ring_module Lf))))
                  (thf l)) /\
        (?bf. module_basis Lf
               (subgroup_generated
                 (FST(product_module gm (\x:G. ring_module Lf)))
                 {z | z IN module_span Lf
                            (product_module gm (\x:G. ring_module Lf))
                            (IMAGE (\y. RESTRICTION gm
                                         (\x. j (hAp i (y x)))) sm) /\
                      !l. l IN ls
                          ==> thf l z =
                              SND(product_module gm (\x:G. ring_module Lf))
                                 (j (chp i (tl l))) z},
                SND(product_module gm (\x:G. ring_module Lf))) bf /\
              bf HAS_SIZE dm)
        ==> module_dimension O
             (subgroup_generated
               (FST(product_module gm (\x:G. ring_module O)))
               {y | y IN sm /\
                    !t. t IN ring_kernel (Tr,Ap i) (chp i)
                        ==> ac t y =
                            group_id
                             (FST(product_module gm (\x:G. ring_module O)))},
              SND(product_module gm (\x:G. ring_module O))) =
            module_dimension O (algebra_module (O,Ap i) (hAp i)) * dm /\
            (~(dm = 0)
             ==> !t. t IN ring_carrier Tr /\
                     (!y. y IN sm
                          ==> ac t y =
                              group_id
                               (FST(product_module gm
                                     (\x:G. ring_module O))))
                     ==> chp i t = ring_0 (Ap i))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `D = (Ap:num->P ring) i` THEN
  ABBREV_TAC `h = (hAp:num->B->P) i` THEN
  ABBREV_TAC `chi = (chp:num->X->P) i` THEN
  ABBREV_TAC
   `ws = module_span Lf (product_module gm (\x:G. ring_module Lf))
           (IMAGE (\y:G->B. RESTRICTION gm (\x. (j:P->Q) ((h:B->P) (y x))))
                  sm)` THEN
  ABBREV_TAC
   `es = {z | z IN ws /\
              !l. l IN ls
                  ==> (thf:J->(G->Q)->(G->Q)) l z =
                      SND(product_module gm (\x:G. ring_module Lf))
                         ((j:P->Q) ((chi:X->P) ((tl:J->X) l))) z}` THEN
  ABBREV_TAC
   `ld = module_span D (product_module gm (\x:G. ring_module D))
           (IMAGE (\y:G->B. RESTRICTION gm (\x. (h:B->P) (y x))) sm)` THEN
  ABBREV_TAC
   `zs = {v:G->P | v IN ld /\ RESTRICTION gm (\x. (j:P->Q) (v x)) IN es}` THEN
  ABBREV_TAC
   `nk = {y:G->B | y IN sm /\
                   !t. t IN ring_kernel (Tr,D) (chi:X->P)
                       ==> (ac:X->(G->B)->(G->B)) t y =
                           group_id
                            (FST(product_module gm
                                  (\x:G. ring_module (O:B ring))))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pts")
   (CONJUNCTS_THEN2 (LABEL_TAC "jinj" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cond") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hinj" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "hun")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cmp")
   (CONJUNCTS_THEN2 (LABEL_TAC "tlc") (CONJUNCTS_THEN2 (LABEL_TAC "gen")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "thc")
   (CONJUNCTS_THEN2 (LABEL_TAC "thh")
      ASSUME_TAC))))))))))))))))))))) THEN
  SUBGOAL_THEN
   `PID (O:B ring) /\ integral_domain O /\ PID (D:P ring) /\
    integral_domain D`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN MP_TAC(ASSUME `DVR (D:P ring)`) THEN
    MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chc"))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  (* the data of the extraction at the point i *)
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
    `hAp:num->B->P`; `chp:num->X->P`; `a:B`; `i:num`]
   MLDP_POINT_EXTRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `w:num->P`
   (X_CHOOSE_THEN `te:num->X` (X_CHOOSE_THEN `c:num->P`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "tek")
         (CONJUNCTS_THEN2 (LABEL_TAC "ex1")
         (LABEL_TAC "ex2" o EQT_INTRO))))))))) THEN
  MP_TAC(ISPECL [`O:B ring`; `D:P ring`; `h:B->P`]
    MLDP_DVR_DIVIDES_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "div") THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `n:num`; `Ap:num->P ring`; `hAp:num->B->P`;
    `chp:num->X->P`; `a:B`; `i:num`; `ring_1 (D:P ring)`]
   MLDP_POINTS_COMPONENT) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `k < n`)) THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:X` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r0s")))) THEN
  (* elementary facts *)
  MP_TAC(ISPECL
   [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`; `Tr:X ring`;
    `ac:X->(G->B)->(G->B)`] MLPR_FUNCTION_MODULE_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac1") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ac3") (CONJUNCTS_THEN2
     (LABEL_TAC "ac4") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
       (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ac8")))))))) THEN
  USE_THEN "cmp" (LABEL_TAC "cmpe" o REWRITE_RULE[MLPR_FUNCTION_MODULE]) THEN
  MP_TAC(ASSUME
   `submodule O (product_module gm (\x:G. ring_module (O:B ring))) sm`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(LABEL_TAC "smv" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(sm:(G->B)->bool) subgroup_of
    FST(product_module gm (\x:G. ring_module (O:B ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `submodule O (product_module gm (\x:G. ring_module (O:B ring))) sm`) THEN
    SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  MP_TAC(ASSUME `ring_homomorphism (O:B ring,D:P ring) h`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  MP_TAC(ASSUME `ring_homomorphism (Tr:X ring,D:P ring) chi`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_SUB;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
     [RING_HOMOMORPHISM_MUL;
      REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN
   `(!a:B. a IN ring_carrier O ==> (hT:B->X) a IN ring_carrier Tr) /\
    (!k. k < m ==> (w:num->P) k IN ring_carrier D) /\
    (!k. k < m ==> (c:num->P) k IN ring_carrier D /\
                   (te:num->X) k IN ring_carrier Tr)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism (O:B ring,Tr:X ring) hT`) THEN
      MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ASSUME `free_basis (O:B ring,D:P ring) h m w`) THEN
      MESON_TAC[FREE_BASIS_IN_CARRIER];
      USE_THEN "tek" MP_TAC THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(y:G->B) x. y IN sm /\ x IN gm
                  ==> y x IN ring_carrier O /\
                      (h:B->P) (y x) IN ring_carrier D) /\
    (!(t:X) (y:G->B) x.
        t IN ring_carrier Tr /\ y IN sm /\ x IN gm
        ==> (ac:X->(G->B)->(G->B)) t y x IN ring_carrier O /\
            (h:B->P) (ac t y x) IN ring_carrier D)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hv") (LABEL_TAC "acv")) THENL
   [CONJ_TAC THENL
     [USE_THEN "smv" MP_TAC; USE_THEN "ac1" MP_TAC THEN
      USE_THEN "smv" MP_TAC] THEN
    MP_TAC(ASSUME
     `!x:B. x IN ring_carrier O ==> (h:B->P) x IN ring_carrier D`) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* the lattice of classes with values in D *)
  MP_TAC(ISPECL
   [`O:B ring`; `D:P ring`; `h:B->P`; `Lf:Q ring`; `j:P->Q`; `gm:G->bool`;
    `sm:(G->B)->bool`; `ls:J->bool`; `thf:J->(G->Q)->(G->Q)`;
    `\l:J. (j:P->Q) ((chi:X->P) ((tl:J->X) l))`; `dm:num`]
   MLPR_POINT_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `l:J` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ETA_AX];
      USE_THEN "thh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `finite_free_module O (algebra_module (O:B ring,D:P ring) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLPR_FINITE_ALGEBRA_FINITE_FREE THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c1:B`; `x:P`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:P = ring_0 D` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hinj" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`D:P ring`; `(h:B->P) c1`; `x:P`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 (D:P ring) = ring_0 D) /\
    module D
     (subgroup_generated
       (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs,
      SND(product_module gm (\x:G. ring_module (D:P ring)))) /\
    module O
     (subgroup_generated
       (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm,
      SND(product_module gm (\x:G. ring_module (O:B ring)))) /\
    finite_free_module O
     (subgroup_generated
       (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm,
      SND(product_module gm (\x:G. ring_module (O:B ring))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `integral_domain (D:P ring)`) THEN
      SIMP_TAC[integral_domain];
      MP_TAC(ISPECL
       [`D:P ring`; `FST(product_module gm (\x:G. ring_module (D:P ring)))`;
        `SND(product_module gm (\x:G. ring_module (D:P ring)))`;
        `zs:(G->P)->bool`] MODULE_SUBMODULE) THEN
      ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE];
      MP_TAC(ISPECL
       [`O:B ring`; `FST(product_module gm (\x:G. ring_module (O:B ring)))`;
        `SND(product_module gm (\x:G. ring_module (O:B ring)))`;
        `sm:(G->B)->bool`] MODULE_SUBMODULE) THEN
      ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE];
      REWRITE_TAC[finite_free_module] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* the O-module of the lattice: the tower law *)
  MP_TAC(ISPECL
   [`O:B ring`; `D:P ring`; `h:B->P`;
    `(subgroup_generated
       (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs,
      SND(product_module gm (\x:G. ring_module (D:P ring))))`]
   MODULE_DIMENSION_RESTRICT_SCALARS) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `D:P ring`; `h:B->P`;
    `(subgroup_generated
       (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs,
      SND(product_module gm (\x:G. ring_module (D:P ring))))`]
   FINITE_FREE_MODULE_RESTRICT_SCALARS) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `D:P ring`; `h:B->P`;
    `(subgroup_generated
       (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs,
      SND(product_module gm (\x:G. ring_module (D:P ring))))`]
   MODULE_RESTRICT_SCALARS_GEN) THEN
  ASM_REWRITE_TAC[RESTRICT_SCALARS_PAIR] THEN REPEAT DISCH_TAC THEN
  (* the part nk of sm killed by the kernel of the point *)
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`;
    `subgroup_generated
      (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm`;
    `SND(product_module gm (\x:G. ring_module (O:B ring)))`;
    `ac:X->(G->B)->(G->B)`; `ring_kernel (Tr:X ring,D:P ring) chi`]
   MLPR_KERNEL_PART_SUBMODULE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `(nk:(G->B)->bool) SUBSET sm` ASSUME_TAC THENL
   [MLPR_EXPAND_TAC "nk" THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`;
    `subgroup_generated
      (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm`;
    `SND(product_module gm (\x:G. ring_module (O:B ring)))`;
    `nk:(G->B)->bool`] MODULE_SUBMODULE) THEN
  MP_TAC(ISPECL
   [`O:B ring`;
    `subgroup_generated
      (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm`;
    `SND(product_module gm (\x:G. ring_module (O:B ring)))`;
    `nk:(G->B)->bool`] MLPR_SUBMODULE_FINITE_FREE) THEN
  ASM_SIMP_TAC[ETA_AX; SUBGROUP_GENERATED_IDEMPOT] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(nk:(G->B)->bool) subgroup_of
    FST(product_module gm (\x:G. ring_module (O:B ring))) /\
    (zs:(G->P)->bool) subgroup_of
    FST(product_module gm (\x:G. ring_module (D:P ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
      EXISTS_TAC `sm:(G->B)->bool` THEN
      MATCH_MP_TAC(INST_TYPE [`:B`,`:A`; `:G->B`,`:B`]
        SUBMODULE_IMP_SUBGROUP) THEN
      MAP_EVERY EXISTS_TAC
       [`O:B ring`;
        `SND(product_module gm (\x:G. ring_module (O:B ring)))`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ASSUME
      `submodule D (product_module gm (\x:G. ring_module (D:P ring))) zs`) THEN
      SIMP_TAC[SUBMODULE_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module gm (\x:G. ring_module (O:B ring)))) nk) = nk /\
    group_carrier
     (subgroup_generated
       (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs) = zs`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ETA_AX; CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ASSUME
   `submodule D (product_module gm (\x:G. ring_module (D:P ring))) zs`) THEN
  GEN_REWRITE_TAC LAND_CONV [MLPR_FUNCTION_SUBMODULE] THEN
  DISCH_THEN(LABEL_TAC "zsv" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(!v:G->P. v IN zs
              ==> v IN ld /\ RESTRICTION gm (\x. (j:P->Q) (v x)) IN es) /\
    (!y:G->B. y IN nk
              ==> y IN sm /\
                  !t. t IN ring_carrier Tr /\ (chi:X->P) t = ring_0 D
                      ==> (ac:X->(G->B)->(G->B)) t y =
                          RESTRICTION gm (\i. ring_0 (O:B ring)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "zsd") (LABEL_TAC "nkd")) THENL
   [CONJ_TAC THENL
     [MLPR_EXPAND_TAC "zs" THEN REWRITE_TAC[IN_ELIM_THM];
      MLPR_EXPAND_TAC "nk" THEN
      REWRITE_TAC[IN_ELIM_THM; ring_kernel; MLPR_FUNCTION_MODULE]];
    ALL_TAC] THEN
  (* combinations of casts lie in ld and in ws *)
  MP_TAC(ISPECL
   [`O:B ring`; `D:P ring`; `D:P ring`; `h:B->P`; `\x:P. x`; `gm:G->bool`;
    `sm:(G->B)->bool`; `\z:G->P. z`; `\y:G->B. y`]
   MLPR_CAST_SUM_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_ID; MODULE_HOMOMORPHISM_ID] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tdsum") THEN
  MP_TAC(ISPECL
   [`O:B ring`; `D:P ring`; `Lf:Q ring`; `h:B->P`; `j:P->Q`; `gm:G->bool`;
    `sm:(G->B)->bool`; `\z:G->Q. z`; `\y:G->B. y`]
   MLPR_CAST_SUM_HOMOMORPHISM) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "twsum") THEN
  (* the functionals t |-> (ac t y) x *)
  SUBGOAL_THEN
   `!(y:G->B) (x:G).
        y IN sm /\ x IN gm
        ==> (!t. t IN ring_carrier Tr
                 ==> (ac:X->(G->B)->(G->B)) t y x IN ring_carrier O) /\
            (!t u. t IN ring_carrier Tr /\ u IN ring_carrier Tr
                   ==> ac (ring_add Tr t u) y x =
                       ring_add O (ac t y x) (ac u y x)) /\
            (!a1 t. a1 IN ring_carrier O /\ t IN ring_carrier Tr
                    ==> ac (ring_mul Tr ((hT:B->X) a1) t) y x =
                        ring_mul O a1 (ac t y x))`
  (LABEL_TAC "evf") THENL
   [REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[ETA_AX];
      USE_THEN "ac3" (fun th -> ASM_SIMP_TAC[ETA_AX; th; RESTRICTION]);
      USE_THEN "ac4" (fun th -> ASM_SIMP_TAC[ETA_AX; th]) THEN
      USE_THEN "cmpe" (fun th ->
        ASM_SIMP_TAC[ETA_AX; th; MLPR_FUNCTION_MODULE; RESTRICTION])];
    ALL_TAC] THEN
  (* coordinates with respect to w, coefficients on the right *)
  SUBGOAL_THEN
   `!cf:num->B.
        (!k. k < m ==> cf k IN ring_carrier O)
        ==> ring_sum D {k | k < m}
              (\k. ring_mul D ((w:num->P) k) ((h:B->P) (cf k))) =
            ring_sum D {k | k < m} (\k. ring_mul D (h (cf k)) (w k))`
  (LABEL_TAC "wsw") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u:P. u IN ring_carrier D
           ==> ring_sum D {k | k < m}
                 (\k. ring_mul D ((w:num->P) k)
                        ((h:B->P) (basis_coordinates (O,D) h m w u k))) =
               u) /\
    (!cf:num->B.
        (!k. k < m ==> cf k IN ring_carrier O)
        ==> !k. k < m
                ==> basis_coordinates (O,D) (h:B->P) m w
                      (ring_sum D {k | k < m}
                        (\k. ring_mul D ((w:num->P) k) (h (cf k)))) k =
                    cf k) /\
    (!cf:num->B.
        (!k. k < m ==> cf k IN ring_carrier O) /\
        ring_sum D {k | k < m}
          (\k. ring_mul D ((w:num->P) k) ((h:B->P) (cf k))) = ring_0 D
        ==> !k. k < m ==> cf k = ring_0 O)`
  (CONJUNCTS_THEN2 (LABEL_TAC "bexp")
    (CONJUNCTS_THEN2 (LABEL_TAC "bco") (LABEL_TAC "bind" o EQT_INTRO))) THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `u:P` THEN DISCH_TAC THEN
      USE_THEN "wsw" (MP_TAC o SPEC
       `\k:num. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w u k`) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC BASIS_COORDINATES_EXPAND THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `cf:num->B` THEN DISCH_TAC THEN
      USE_THEN "wsw" (fun th -> ASM_SIMP_TAC[ETA_AX; th]) THEN
      MATCH_MP_TAC BASIS_COORDINATES_UNIQUE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `cf:num->B` THEN STRIP_TAC THEN
      MATCH_MP_TAC(INST_TYPE [`:B`,`:A`; `:P`,`:B`]
        FREE_BASIS_INDEPENDENT) THEN
      MAP_EVERY EXISTS_TAC [`h:B->P`; `D:P ring`; `w:num->P`] THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "wsw" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "wsw" (K ALL_TAC) THEN
  (* every t in Tr acts on a class of the eigenspace as chi t *)
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `D:P ring`; `h:B->P`; `chi:X->P`;
    `Lf:Q ring`; `j:P->Q`; `gm:G->bool`; `sm:(G->B)->bool`;
    `ac:X->(G->B)->(G->B)`; `ls:J->bool`; `tl:J->X`;
    `thf:J->(G->Q)->(G->Q)`; `m:num`; `w:num->P`]
   MLPR_EIGENCLASS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "act") THEN
  (* the two maps *)
  ABBREV_TAC
   `ph = \y:G->B. RESTRICTION gm
           (\x:G. ring_sum D {k | k < m}
              (\k. ring_mul D ((c:num->P) k)
                     ((h:B->P) ((ac:X->(G->B)->(G->B)) (te k) y x))))` THEN
  ABBREV_TAC
   `cr = \v:G->P. RESTRICTION gm
           (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                    (v x) 0)` THEN
  (* ph maps sm into zs *)
  SUBGOAL_THEN `!y0:G->B. y0 IN sm ==> (ph y0:G->P) IN zs`
  (LABEL_TAC "phz") THENL
   [X_GEN_TAC `y0:G->B` THEN DISCH_TAC THEN MLPR_EXPAND_TAC "ph" THEN
    BETA_TAC THEN MLPR_EXPAND_TAC "zs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!k. k < m ==> (c:num->P) k IN ring_carrier D /\
                    (ac:X->(G->B)->(G->B)) (te k) y0 IN sm`
    ASSUME_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "tdsum" (MP_TAC o SPECL
       [`c:num->P`; `\k:num. (ac:X->(G->B)->(G->B)) (te k) y0`;
        `m:num`]) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION gm
       (\x:G. (j:P->Q)
          (RESTRICTION gm
            (\x:G. ring_sum D {k | k < m}
               (\k. ring_mul D ((c:num->P) k)
                      ((h:B->P)
                        ((ac:X->(G->B)->(G->B)) (te k) y0 x)))) x)) =
      RESTRICTION gm
       (\x:G. j (ring_sum D {k | k < m}
           (\k. ring_mul D (c k) (h (ac (te k) y0 x)))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MLPR_EXPAND_TAC "es" THEN
    REWRITE_TAC[IN_ELIM_THM; MLPR_FUNCTION_MODULE] THEN
    CONJ_TAC THENL
     [USE_THEN "twsum" (MP_TAC o SPECL
       [`c:num->P`; `\k:num. (ac:X->(G->B)->(G->B)) (te k) y0`;
        `m:num`]) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `l:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`O:B ring`; `D:P ring`; `Lf:Q ring`; `h:B->P`; `j:P->Q`;
      `gm:G->bool`; `sm:(G->B)->bool`; `(thf:J->(G->Q)->(G->Q)) l`;
      `(ac:X->(G->B)->(G->B)) ((tl:J->X) l)`]
     MLPR_CAST_SUM_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "thh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `y1:G->B` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "ac1" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX];
        USE_THEN "thc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`c:num->P`; `\k:num. (ac:X->(G->B)->(G->B)) (te k) y0`; `m:num`]) THEN
    BETA_TAC THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:G` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `ring_sum D {k | k < m}
        (\k. ring_mul D ((c:num->P) k)
               ((h:B->P)
                 ((ac:X->(G->B)->(G->B)) ((tl:J->X) l) (ac (te k) y0) x))) =
      ring_mul D ((chi:X->P) (tl l))
        (ring_sum D {k | k < m}
           (\k. ring_mul D (c k) (h (ac (te k) y0 x))))`
    SUBST1_TAC THENL
     [USE_THEN "ex1" (MP_TAC o SPECL
       [`\t:X. (ac:X->(G->B)->(G->B)) t y0 x`; `(tl:J->X) l`]) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [USE_THEN "evf" (MP_TAC o SPECL [`y0:G->B`; `x:G`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "tlc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "ac4" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX; RING_SUM];
    ALL_TAC] THEN
  (* the kernel of ph on nk is trivial *)
  SUBGOAL_THEN
   `!y0:G->B. y0 IN nk /\ (ph y0:G->P) = RESTRICTION gm (\i. ring_0 D)
              ==> y0 = RESTRICTION gm (\i. ring_0 O)`
  (LABEL_TAC "phk") THENL
   [X_GEN_TAC `y0:G->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "nkd" (MP_TAC o C MATCH_MP (ASSUME `(y0:G->B) IN nk`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "y0k")) THEN
    MLPR_EXPAND_TAC "ph" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    DISCH_THEN(LABEL_TAC "ph0") THEN
    MATCH_MP_TAC MLPR_EXTENSIONAL_EQ THEN EXISTS_TAC `gm:G->bool` THEN
    REWRITE_TAC[MLPR_EXTENSIONAL_RESTRICTION] THEN CONJ_TAC THENL
     [USE_THEN "smv" (MP_TAC o C MATCH_MP (ASSUME `(y0:G->B) IN sm`)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(y0:G->B) x IN ring_carrier O` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `a:B`; `(y0:G->B) x`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "evf" (MP_TAC o SPECL [`y0:G->B`; `x:G`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_sub Tr r0 ((hT:B->X) a)`; `(hT:B->X) a`] o
     CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX; RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add Tr (ring_sub Tr r0 ((hT:B->X) a)) (hT a) = r0 /\
      (ac:X->(G->B)->(G->B)) (ring_sub Tr r0 (hT a)) y0 =
      RESTRICTION gm (\i. ring_0 O) /\
      ac (hT a) y0 = RESTRICTION gm (\i. ring_mul O a (y0 i)) /\
      ac r0 y0 x = ring_0 O`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MLPR_RING_SUB_ADD THEN ASM_SIMP_TAC[ETA_AX];
        USE_THEN "y0k" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[ETA_AX; RING_SUB; RING_MUL_RID; RING_SUB_REFL];
        USE_THEN "cmpe" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ex2" (MP_TAC o SPECL
         [`\t:X. (ac:X->(G->B)->(G->B)) t y0 x`; `r0:X`] o EQT_ELIM) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
        USE_THEN "evf" (MP_TAC o SPECL [`y0:G->B`; `x:G`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "ph0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[ETA_AX; RING_ADD_LZERO; RING_MUL] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism O
     ((subgroup_generated
        (FST(product_module gm (\x:G. ring_module (O:B ring)))) nk,
       SND(product_module gm (\x:G. ring_module (O:B ring)))),
      (subgroup_generated
        (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs,
       (\a. SND(product_module gm (\x:G. ring_module (D:P ring)))
              ((h:B->P) a))))
     (ph:(G->B)->(G->P))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLPR_MODULE_MONOMORPHISM_KERNEL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`O:B ring`; `Tr:X ring`; `hT:B->X`; `D:P ring`; `h:B->P`;
        `gm:G->bool`; `sm:(G->B)->bool`; `ac:X->(G->B)->(G->B)`; `m:num`;
        `c:num->P`; `te:num->X`] MLPR_EXTRACT_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `nk:(G->B)->bool` o
        MATCH_MP MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_SIMP_TAC[ETA_AX; FST; SND;
                   SUBGROUP_GENERATED_IDEMPOT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`O:B ring`;
        `(subgroup_generated
           (FST(product_module gm (\x:G. ring_module (O:B ring)))) nk,
          SND(product_module gm (\x:G. ring_module (O:B ring))))`;
        `(FST(product_module gm (\x:G. ring_module (D:P ring))),
          (\a. SND(product_module gm (\x:G. ring_module (D:P ring)))
                 ((h:B->P) a)))`;
        `zs:(G->P)->bool`; `ph:(G->B)->(G->P)`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y0:G->B` THEN
      DISCH_TAC THEN USE_THEN "phz" MATCH_MP_TAC THEN
      USE_THEN "nkd" (MP_TAC o C MATCH_MP (ASSUME `(y0:G->B) IN nk`)) THEN
      SIMP_TAC[];
      ASM_REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED;
                      MLPR_FUNCTION_MODULE]];
    ALL_TAC] THEN
  REMOVE_THEN "phk" (K ALL_TAC) THEN
  (* the coordinate functions of an element of zs *)
  SUBGOAL_THEN
   `!(v:G->P) k.
        v IN zs
        ==> RESTRICTION gm
              (\x. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                     (v x) k) IN sm`
  (LABEL_TAC "ycs") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLPR_SPAN_COORDINATES THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "zsd" (MP_TAC o C MATCH_MP (ASSUME `(v:G->P) IN zs`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* t acts on the coordinate family of v in zs as chi t on v *)
  SUBGOAL_THEN
   `!(v:G->P) t x.
        v IN zs /\ t IN ring_carrier Tr /\ x IN gm
        ==> ring_sum D {k | k < m}
              (\k. ring_mul D ((w:num->P) k)
                     ((h:B->P)
                       ((ac:X->(G->B)->(G->B)) t
                         (RESTRICTION gm
                           (\x. basis_coordinates (O,D) h m w (v x) k))
                         x))) =
            ring_mul D ((chi:X->P) t) (v x)`
  (LABEL_TAC "vact") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "zsd" (MP_TAC o C MATCH_MP (ASSUME `(v:G->P) IN zs`)) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    USE_THEN "zsv" (MP_TAC o C MATCH_MP (ASSUME `(v:G->P) IN zs`)) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!x1:G. x1 IN gm
             ==> ring_sum D {k | k < m}
                   (\k. ring_mul D ((w:num->P) k)
                          ((h:B->P)
                            (RESTRICTION gm
                              (\x. basis_coordinates (O,D) h m w
                                     ((v:G->P) x) k) x1))) =
                 v x1`
    (LABEL_TAC "vexp") THENL
     [X_GEN_TAC `x1:G` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "bexp" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    USE_THEN "act" (MP_TAC o SPEC
     `\k:num. RESTRICTION gm
        (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                 ((v:G->P) x) k)` o
     C MATCH_MP (ASSUME `(t:X) IN ring_carrier Tr`)) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        USE_THEN "ycs" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `RESTRICTION gm
         (\x:G. (j:P->Q) (ring_sum D {k | k < m}
            (\k. ring_mul D ((w:num->P) k)
                   ((h:B->P)
                     (RESTRICTION gm
                       (\x. basis_coordinates (O,D) h m w
                              ((v:G->P) x) k) x))))) =
        RESTRICTION gm (\x. j (v x))`
      SUBST1_TAC THENL
       [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x1:G` THEN
        DISCH_TAC THEN AP_TERM_TAC THEN USE_THEN "vexp" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(x:G) IN gm`)) THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    USE_THEN "vexp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* cr maps zs into nk *)
  SUBGOAL_THEN `!v:G->P. v IN zs ==> (cr v:G->B) IN nk`
  (LABEL_TAC "crn") THENL
   [X_GEN_TAC `v:G->P` THEN DISCH_TAC THEN
    USE_THEN "ycs" (ASSUME_TAC o GEN `k:num` o
      C MATCH_MP (ASSUME `(v:G->P) IN zs`) o SPECL [`v:G->P`; `k:num`]) THEN
    USE_THEN "zsv" (MP_TAC o C MATCH_MP (ASSUME `(v:G->P) IN zs`)) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MLPR_EXPAND_TAC "nk" THEN
    REWRITE_TAC[IN_ELIM_THM; ring_kernel; MLPR_FUNCTION_MODULE] THEN
    MLPR_EXPAND_TAC "cr" THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:X` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ac:X->(G->B)->(G->B)) t
        (RESTRICTION gm
          (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                   ((v:G->P) x) 0)) IN sm`
    ASSUME_TAC THENL
     [USE_THEN "ac1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MLPR_EXTENSIONAL_EQ THEN EXISTS_TAC `gm:G->bool` THEN
    REWRITE_TAC[MLPR_EXTENSIONAL_RESTRICTION] THEN CONJ_TAC THENL
     [USE_THEN "smv" (MP_TAC o C MATCH_MP (ASSUME
       `(ac:X->(G->B)->(G->B)) t
          (RESTRICTION gm
            (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                     ((v:G->P) x) 0)) IN sm`)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "bind" (MP_TAC o SPEC
     `\k:num. (ac:X->(G->B)->(G->B)) t
        (RESTRICTION gm
          (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                   ((v:G->P) x) k)) x` o EQT_ELIM) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        USE_THEN "acv" (MP_TAC o SPECL
         [`t:X`;
          `RESTRICTION gm
            (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                     ((v:G->P) x) k)`; `x:G`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        USE_THEN "vact" (MP_TAC o SPECL [`v:G->P`; `t:X`; `x:G`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[LT_NZ];
    ALL_TAC] THEN
  (* the kernel of cr on zs is trivial *)
  SUBGOAL_THEN
   `!v:G->P. v IN zs /\ (cr v:G->B) = RESTRICTION gm (\i. ring_0 O)
             ==> v = RESTRICTION gm (\i. ring_0 D)`
  (LABEL_TAC "crk") THENL
   [X_GEN_TAC `v:G->P` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MLPR_EXPAND_TAC "cr" THEN DISCH_THEN(LABEL_TAC "cr0") THEN
    USE_THEN "ycs" (ASSUME_TAC o GEN `k:num` o
      C MATCH_MP (ASSUME `(v:G->P) IN zs`) o SPECL [`v:G->P`; `k:num`]) THEN
    USE_THEN "zsv" (MP_TAC o C MATCH_MP (ASSUME `(v:G->P) IN zs`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC MLPR_EXTENSIONAL_EQ THEN EXISTS_TAC `gm:G->bool` THEN
    ASM_REWRITE_TAC[MLPR_EXTENSIONAL_RESTRICTION] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(v:G->P) x IN ring_carrier D` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`; `:P`,`:B`]
      MLDP_FORM_NONDEGENERATE) THEN
    MAP_EVERY EXISTS_TAC [`O:B ring`; `h:B->P`; `m:num`; `w:num->P`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
        (ring_mul D (w l) ((v:G->P) x)) 0 IN ring_carrier O`
    ASSUME_TAC THENL
     [MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN
      ASM_SIMP_TAC[ETA_AX; RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`O:B ring`; `a:B`;
      `basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
         (ring_mul D (w l) ((v:G->P) x)) 0`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_mul O a
        (basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
          (ring_mul D (w l) ((v:G->P) x)) 0) =
      basis_coordinates (O,D) h m w
        (ring_mul D ((chi:X->P) (te l)) (v x)) 0`
    SUBST1_TAC THENL
     [USE_THEN "tek" (MP_TAC o C MATCH_MP (ASSUME `l < m`)) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      ASM_SIMP_TAC[ETA_AX; GSYM RING_MUL_ASSOC; BASIS_COORDINATES_LMUL;
                   RING_MUL];
      ALL_TAC] THEN
    USE_THEN "vact" (MP_TAC o SPECL [`v:G->P`; `(te:num->X) l`; `x:G`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "bco" (MP_TAC o SPEC
     `\k:num. (ac:X->(G->B)->(G->B)) ((te:num->X) l)
        (RESTRICTION gm
          (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                   ((v:G->P) x) k)) x`) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "acv" (MP_TAC o SPECL
       [`(te:num->X) l`;
        `RESTRICTION gm
          (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                   ((v:G->P) x) k)`; `x:G`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "cr0" SUBST1_TAC THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism O
     ((subgroup_generated
        (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs,
       (\a. SND(product_module gm (\x:G. ring_module (D:P ring)))
              ((h:B->P) a))),
      (subgroup_generated
        (FST(product_module gm (\x:G. ring_module (O:B ring)))) nk,
       SND(product_module gm (\x:G. ring_module (O:B ring)))))
     (cr:(G->P)->(G->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLPR_MODULE_MONOMORPHISM_KERNEL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`O:B ring`; `D:P ring`; `h:B->P`; `m:num`; `w:num->P`;
        `gm:G->bool`; `0`] MLPR_COORD_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `zs:(G->P)->bool` o
        MATCH_MP MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`O:B ring`;
        `(subgroup_generated
           (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs,
          (\a. SND(product_module gm (\x:G. ring_module (D:P ring)))
                 ((h:B->P) a)))`;
        `product_module gm (\x:G. ring_module (O:B ring))`;
        `nk:(G->B)->bool`; `cr:(G->P)->(G->B)`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "crn" MATCH_ACCEPT_TAC;
      ASM_REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED;
                      MLPR_FUNCTION_MODULE]];
    ALL_TAC] THEN
  REMOVE_THEN "crk" (K ALL_TAC) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`O:B ring`;
      `(subgroup_generated
         (FST(product_module gm (\x:G. ring_module (O:B ring)))) nk,
        SND(product_module gm (\x:G. ring_module (O:B ring))))`;
      `(subgroup_generated
         (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs,
        (\a. SND(product_module gm (\x:G. ring_module (D:P ring)))
               ((h:B->P) a)))`;
      `ph:(G->B)->(G->P)`; `cr:(G->P)->(G->B)`]
     MLPR_MODULE_DIMENSION_MONO_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* dm nonzero: an element acting as 0 on sm is killed by the point *)
  DISCH_TAC THEN X_GEN_TAC `t:X` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "t0" o REWRITE_RULE[MLPR_FUNCTION_MODULE])) THEN
  MP_TAC(ISPECL
   [`D:P ring`;
    `subgroup_generated
      (FST(product_module gm (\x:G. ring_module (D:P ring)))) zs`;
    `SND(product_module gm (\x:G. ring_module (D:P ring)))`]
   MLPR_FINITE_FREE_NONZERO_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; MLPR_FUNCTION_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:G->P` STRIP_ASSUME_TAC) THEN
  USE_THEN "zsv" (MP_TAC o C MATCH_MP (ASSUME `(v:G->P) IN zs`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`gm:G->bool`; `v:G->P`; `ring_0 (D:P ring)`]
    MLPR_EXTENSIONAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:G` STRIP_ASSUME_TAC) THEN
  USE_THEN "vact" (MP_TAC o SPECL [`v:G->P`; `t:X`; `x:G`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum D {k | k < m}
      (\k. ring_mul D ((w:num->P) k)
             ((h:B->P)
               ((ac:X->(G->B)->(G->B)) t
                 (RESTRICTION gm
                   (\x. basis_coordinates (O,D) h m w ((v:G->P) x) k))
                 x))) = ring_0 D`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `(ac:X->(G->B)->(G->B)) t
        (RESTRICTION gm
          (\x:G. basis_coordinates (O:B ring,D:P ring) (h:B->P) m w
                   ((v:G->P) x) k)) =
      RESTRICTION gm (\i. ring_0 O)`
    SUBST1_TAC THENL
     [USE_THEN "t0" MATCH_MP_TAC THEN USE_THEN "ycs" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX; RESTRICTION; RING_MUL_RZERO];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[ETA_AX; INTEGRAL_DOMAIN_MUL_EQ_0]);;

(* ========================================================================= *)
(* Section 6. The multiplicity theorem: the rank of sm, the rank of the part *)
(* of sm at a point with values in O, and the faithfulness of the action.    *)
(* ========================================================================= *)

(* An algebra structure by a bijective homomorphism has rank 1.              *)

let MLPR_ALGEBRA_MODULE_DIMENSION_ONE = prove
 (`!(O:B ring) (D:P ring) h.
        ~(ring_1 O = ring_0 O) /\ ring_homomorphism (O,D) h /\
        (!c. c IN ring_carrier O /\ h c = ring_0 D ==> c = ring_0 O) /\
        (!y. y IN ring_carrier D ==> ?q. q IN ring_carrier O /\ h q = y)
        ==> module_dimension O (algebra_module (O,D) h) = 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "sur")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `algebra_module (O:B ring,D:P ring) h`;
    `{ring_1 (D:P ring)}`] MODULE_DIMENSION_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ASSUME `module O (algebra_module (O:B ring,D:P ring) h)`) THEN
  REWRITE_TAC[algebra_module; module_basis] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[module_independent; RING_ADDITIVE_GROUP; SING_SUBSET;
                RING_1] THEN
    MAP_EVERY X_GEN_TAC [`t:P->bool`; `cf:P->B`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    SUBGOAL_THEN `t = {ring_1 (D:P ring)} /\ x = ring_1 D`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THENL
     [MP_TAC(ASSUME `(x:P) IN t`) THEN
      MP_TAC(ASSUME `(t:P->bool) SUBSET {ring_1 (D:P ring)}`) THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(cf:P->B) (ring_1 D) IN ring_carrier O` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GROUP_SUM_SING]) THEN
    ASM_SIMP_TAC[ETA_AX; RING_ADDITIVE_GROUP; RING_MUL_RID];
    MP_TAC(ISPECL
     [`O:B ring`; `ring_additive_group (D:P ring)`;
      `\(a:B) (x:P). ring_mul D ((h:B->P) a) x`; `ring_1 (D:P ring)`]
     MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:P` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `q:B`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[ETA_AX; RING_MUL; RING_1];
      DISCH_TAC THEN
      USE_THEN "sur" (MP_TAC o C MATCH_MP
        (ASSUME `(y:P) IN ring_carrier D`)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ETA_AX; RING_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* Two products in Tr whose second factors vanish at all points but i are    *)
(* equal as soon as their values at the point i are.                         *)
(* ------------------------------------------------------------------------- *)

let MLPR_POINTS_SUPPORT_MUL_EQ = prove
 (`!(Tr:X ring) n (Ap:num->P ring) chp i u v u' v'.
        (!j. j < n ==> ring_homomorphism (Tr,Ap j) (chp j)) /\
        (!x. x IN ring_carrier Tr /\
             (!j. j < n ==> chp j x = ring_0 (Ap j))
             ==> x = ring_0 Tr) /\
        u IN ring_carrier Tr /\ v IN ring_carrier Tr /\
        u' IN ring_carrier Tr /\ v' IN ring_carrier Tr /\
        (!j. j < n /\ ~(j = i) ==> chp j v = ring_0 (Ap j)) /\
        (!j. j < n /\ ~(j = i) ==> chp j v' = ring_0 (Ap j)) /\
        (i < n
         ==> ring_mul (Ap i) (chp i u) (chp i v) =
             ring_mul (Ap i) (chp i u') (chp i v'))
        ==> ring_mul Tr u v = ring_mul Tr u' v'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2
   (LABEL_TAC "jinj") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "vs") (CONJUNCTS_THEN2 (LABEL_TAC "vs'")
         (LABEL_TAC "eqi"))))))))) THEN
  MATCH_MP_TAC MLDP_POINTS_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`Tr:X ring`; `n:num`; `Ap:num->P ring`; `chp:num->X->P`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  USE_THEN "hom" (ASSUME_TAC o C MATCH_MP (ASSUME `k < n`)) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[ETA_AX; MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  ASM_CASES_TAC `k:num = i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REMOVE_THEN "eqi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REMOVE_THEN "vs" (fun th -> ASM_SIMP_TAC[ETA_AX; th]) THEN
    REMOVE_THEN "vs'" (fun th -> ASM_SIMP_TAC[ETA_AX; th]) THEN
    ASM_SIMP_TAC[ETA_AX; RING_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* A point pt : Tr -> O that is the identity on O factors through exactly    *)
(* one of the points chp i, and hAp i is then onto: there is i with          *)
(* pt (t i) nonzero for the component t i of the conductor; an x in the      *)
(* kernel of pt with chp i x nonzero would give c * pt (t i) = 0 with c      *)
(* nonzero in O.                                                             *)
(* ------------------------------------------------------------------------- *)

let MLPR_POINT_KERNEL_UNIQUE = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) n (Ap:num->P ring) hAp chp a pt.
        DVR O /\ ring_homomorphism (O,Tr) hT /\
        (!i. i < n
             ==> DVR (Ap i) /\
                 ring_homomorphism (O,Ap i) (hAp i) /\
                 (!c. c IN ring_carrier O /\ hAp i c = ring_0 (Ap i)
                      ==> c = ring_0 O) /\
                 (!c. c IN ring_carrier O /\ ring_unit (Ap i) (hAp i c)
                      ==> ring_unit O c) /\
                 ring_homomorphism (Tr,Ap i) (chp i) /\
                 (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c)) /\
        (!x. x IN ring_carrier Tr /\
             (!i. i < n ==> chp i x = ring_0 (Ap i))
             ==> x = ring_0 Tr) /\
        a IN ring_carrier O /\ ~(a = ring_0 O) /\
        (!y. (!i. i < n ==> y i IN ring_carrier (Ap i))
             ==> ?x. x IN ring_carrier Tr /\
                     !i. i < n
                         ==> chp i x = ring_mul (Ap i) (hAp i a) (y i)) /\
        ring_homomorphism (Tr,O) pt /\
        (!c. c IN ring_carrier O ==> pt (hT c) = c)
        ==> ?i. i < n /\
                (!x. x IN ring_carrier Tr ==> chp i x = hAp i (pt x)) /\
                (!y. y IN ring_carrier (Ap i)
                     ==> ?q. q IN ring_carrier O /\ hAp i q = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pts" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "jinj" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cond") (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sec"))))))))) THEN
  SUBGOAL_THEN `integral_domain (O:B ring)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN
    MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_homomorphism (O,(Ap:num->P ring) i) (hAp i) /\
            ring_homomorphism (Tr:X ring,Ap i) (chp i) /\
            (!c:B. c IN ring_carrier O ==> chp i ((hT:B->X) c) = hAp i c)`
  (LABEL_TAC "pts3") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < n`) o EQT_ELIM) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
    `hAp:num->B->P`; `chp:num->X->P`; `a:B`] MLPR_POINTS_IDEMPOTENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ti:num->X` (CONJUNCTS_THEN2 (LABEL_TAC "tc")
   (CONJUNCTS_THEN2 (LABEL_TAC "tv") ASSUME_TAC))) THEN
  MP_TAC(ASSUME `ring_homomorphism (Tr:X ring,O:B ring) pt`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  MP_TAC(ASSUME `ring_homomorphism (O:B ring,Tr:X ring) hT`) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  (* an index i with pt (ti i) nonzero: the pt (ti i) add up to a *)
  SUBGOAL_THEN `?i. i < n /\ ~((pt:X->B) ((ti:num->X) i) = ring_0 O)`
  (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> (~p ==> F)`] THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> (p ==> q)`]) THEN
    SUBGOAL_THEN `(a:B) = ring_0 O` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    TRANS_TAC EQ_TRANS `(pt:X->B) ((hT:B->X) a)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "sec" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBST1_TAC(SYM(ASSUME
     `ring_sum Tr {i | i < n} (ti:num->X) = (hT:B->X) a`)) THEN
    MP_TAC(ISPECL [`ti:num->X`; `{i:num | i < n}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism (Tr:X ring,O:B ring) pt`))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ETA_AX; FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `D = (Ap:num->P ring) i` THEN
  ABBREV_TAC `h = (hAp:num->B->P) i` THEN
  ABBREV_TAC `chi = (chp:num->X->P) i` THEN
  USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < n`) o EQT_ELIM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hinj" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "hun")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chc")))))) THEN
  SUBGOAL_THEN `integral_domain (D:P ring)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (D:P ring)`) THEN
    MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `D:P ring`; `h:B->P`]
    MLDP_DVR_DIVIDES_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "div") THEN
  MP_TAC(ASSUME `ring_homomorphism (O:B ring,D:P ring) h`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  MP_TAC(ASSUME `ring_homomorphism (Tr:X ring,D:P ring) chi`) THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_SUB;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN
   `(ti:num->X) i IN ring_carrier Tr /\ (chi:X->P) (ti i) = h (a:B) /\
    (!j. j < n /\ ~(j = i) ==> (chp:num->X->P) j (ti i) = ring_0 (Ap j))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "tc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tv" (MP_TAC o SPECL [`i:num`; `i:num`]) THEN
      ANTS_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      USE_THEN "tv" (MP_TAC o SPECL [`i:num`; `k:num`]) THEN
      ANTS_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->P) a IN ring_carrier D /\ ~(h a = ring_0 D)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(a:B = ring_0 O)` THEN REWRITE_TAC[] THEN
    USE_THEN "hinj" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the kernel of pt lies in the kernel of chi *)
  SUBGOAL_THEN
   `!x:X. x IN ring_carrier Tr /\ (pt:X->B) x = ring_0 O
          ==> (chi:X->P) x = ring_0 D`
  (LABEL_TAC "ker") THENL
   [X_GEN_TAC `x:X` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "div" (MP_TAC o SPEC `(chi:X->P) x`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:P` (X_CHOOSE_THEN `c:B`
      STRIP_ASSUME_TAC)) THEN
    ASSUM_LIST(fun ths -> MP_TAC(REWRITE_RULE ths (ISPECL
     [`O:B ring`; `Tr:X ring`; `n:num`; `Ap:num->P ring`; `hAp:num->B->P`;
      `chp:num->X->P`; `a:B`; `i:num`; `y:P`] MLDP_POINTS_COMPONENT))) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "pts3" (MP_TAC o C MATCH_MP (ASSUME `k < n`)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:X` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x1s")))) THEN
    ASSUM_LIST(fun ths -> MP_TAC(REWRITE_RULE ths (ISPECL
     [`Tr:X ring`; `n:num`; `Ap:num->P ring`; `chp:num->X->P`; `i:num`;
      `x:X`; `x1:X`; `(hT:B->X) c`; `(ti:num->X) i`]
     MLPR_POINTS_SUPPORT_MUL_EQ))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        USE_THEN "pts3" (MP_TAC o C MATCH_MP (ASSUME `k < n`)) THEN
        SIMP_TAC[];
        ASM_SIMP_TAC[ETA_AX];
        MP_TAC(ISPECL [`D:P ring`; `(chi:X->P) x`; `(h:B->P) a`; `y:P`]
          MLDP_MUL_LCOMM) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[ETA_AX] THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM o AP_TERM `pt:X->B`) THEN
    ASM_SIMP_TAC[ETA_AX; RING_MUL_LZERO; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  (* chi is h after pt *)
  SUBGOAL_THEN
   `!x:X. x IN ring_carrier Tr ==> (chi:X->P) x = h ((pt:X->B) x)`
  (LABEL_TAC "fac") THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(pt:X->B) x IN ring_carrier O` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    REMOVE_THEN "ker" (MP_TAC o SPEC
      `ring_sub Tr x ((hT:B->X) ((pt:X->B) x))`) THEN
    ASM_SIMP_TAC[ETA_AX; RING_SUB; RING_SUB_REFL; RING_SUB_EQ_0];
    ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  (* h is onto: h (pt x1) = h a * y gives a divides pt x1 in O *)
  X_GEN_TAC `y:P` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `n:num`; `Ap:num->P ring`; `hAp:num->B->P`;
    `chp:num->X->P`; `a:B`; `i:num`; `y:P`] MLDP_POINTS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "pts3" (MP_TAC o C MATCH_MP (ASSUME `k < n`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:X` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN `(pt:X->B) x1 IN ring_carrier O` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `D:P ring`; `h:B->P`; `(pt:X->B) x1`; `a:B`; `y:P`]
   MLDP_DVR_DIVIDES_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "fac" (MP_TAC o C MATCH_MP
      (ASSUME `(x1:X) IN ring_carrier Tr`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `q:B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`D:P ring`; `(h:B->P) a`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(chi:X->P) x1` THEN CONJ_TAC THENL
   [USE_THEN "fac" (SUBST1_TAC o C MATCH_MP
      (ASSUME `(x1:X) IN ring_carrier Tr`)) THEN
    SUBST1_TAC(ASSUME `(pt:X->B) x1 = ring_mul O a q`) THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[ETA_AX];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The multiplicity theorem in general form. O a discrete valuation ring,    *)
(* Tr a finite free O-algebra with points chp i : Tr -> Ap i (i < n) into    *)
(* discrete valuation rings finite over O, jointly injective, with a         *)
(* conductor a; sm an O-finite free module of functions gm -> O with an      *)
(* action ac of Tr, generated as a ring by O and the tl l (l in ls); for     *)
(* every point the eigenspace of the thf i l with the eigenvalues            *)
(* chp i (tl l) in the span of the casts of sm over the field of fractions   *)
(* Fr i of Ap i has dimension dm. Then rank sm = dm * rank Tr; the part of   *)
(* sm killed by the kernel of a point pt : Tr -> O over O has rank dm; and   *)
(* Tr acts faithfully on sm if dm is not 0.                                  *)
(* ------------------------------------------------------------------------- *)

let MLPR_MODULE_DIMENSION_POINT_MULTIPLICITY_GEN = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) (gm:G->bool) sm
    (ac:X->(G->B)->(G->B)) (ls:J->bool) (tl:J->X) dm
    n (Ap:num->P ring) hAp chp a (Fr:num->Q ring) (jf:num->P->Q)
    (thf:num->J->(G->Q)->(G->Q)).
        DVR O /\ ring_homomorphism (O,Tr) hT /\
        finite_free_module O (algebra_module (O,Tr) hT) /\
        (!i. i < n
             ==> DVR (Ap i) /\
                 ring_homomorphism (O,Ap i) (hAp i) /\
                 finite_algebra (O,Ap i) (hAp i) /\
                 (!c. c IN ring_carrier O /\ hAp i c = ring_0 (Ap i)
                      ==> c = ring_0 O) /\
                 (!c. c IN ring_carrier O /\ ring_unit (Ap i) (hAp i c)
                      ==> ring_unit O c) /\
                 ring_homomorphism (Tr,Ap i) (chp i) /\
                 (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c)) /\
        (!x. x IN ring_carrier Tr /\
             (!i. i < n ==> chp i x = ring_0 (Ap i))
             ==> x = ring_0 Tr) /\
        a IN ring_carrier O /\ ~(a = ring_0 O) /\
        (!y. (!i. i < n ==> y i IN ring_carrier (Ap i))
             ==> ?x. x IN ring_carrier Tr /\
                     !i. i < n
                         ==> chp i x = ring_mul (Ap i) (hAp i a) (y i)) /\
        submodule O (product_module gm (\x:G. ring_module O)) sm /\
        (?b. FINITE b /\
             module_basis O
              (subgroup_generated
                (FST(product_module gm (\x:G. ring_module O))) sm,
               SND(product_module gm (\x:G. ring_module O))) b) /\
        module Tr
         (subgroup_generated
           (FST(product_module gm (\x:G. ring_module O))) sm,
          ac) /\
        (!c y. c IN ring_carrier O /\ y IN sm
               ==> ac (hT c) y =
                   SND(product_module gm (\x:G. ring_module O)) c y) /\
        (!l. l IN ls ==> tl l IN ring_carrier Tr) /\
        ring_carrier
         (subring_generated Tr
           (IMAGE hT (ring_carrier O) UNION IMAGE tl ls)) =
        ring_carrier Tr /\
        (!i. i < n
             ==> field_of_fractions (Ap i,Fr i) (jf i) /\
                 (!l y. l IN ls /\ y IN sm
                        ==> thf i l
                             (RESTRICTION gm (\x. jf i (hAp i (y x)))) =
                            RESTRICTION gm
                             (\x. jf i (hAp i (ac (tl l) y x)))) /\
                 (!l. l IN ls
                      ==> module_homomorphism (Fr i)
                           ((subgroup_generated
                              (FST(product_module gm
                                    (\x:G. ring_module (Fr i))))
                              (module_span (Fr i)
                                (product_module gm
                                  (\x:G. ring_module (Fr i)))
                                (IMAGE (\y. RESTRICTION gm
                                             (\x. jf i (hAp i (y x)))) sm)),
                             SND(product_module gm
                                  (\x:G. ring_module (Fr i)))),
                            (subgroup_generated
                              (FST(product_module gm
                                    (\x:G. ring_module (Fr i))))
                              (module_span (Fr i)
                                (product_module gm
                                  (\x:G. ring_module (Fr i)))
                                (IMAGE (\y. RESTRICTION gm
                                             (\x. jf i (hAp i (y x)))) sm)),
                             SND(product_module gm
                                  (\x:G. ring_module (Fr i)))))
                           (thf i l)) /\
                 (?bf. module_basis (Fr i)
                        (subgroup_generated
                          (FST(product_module gm
                                (\x:G. ring_module (Fr i))))
                          {z | z IN module_span (Fr i)
                                     (product_module gm
                                       (\x:G. ring_module (Fr i)))
                                     (IMAGE (\y. RESTRICTION gm
                                                  (\x. jf i (hAp i (y x))))
                                            sm) /\
                               !l. l IN ls
                                   ==> thf i l z =
                                       SND(product_module gm
                                            (\x:G. ring_module (Fr i)))
                                          (jf i (chp i (tl l))) z},
                         SND(product_module gm
                              (\x:G. ring_module (Fr i)))) bf /\
                       bf HAS_SIZE dm))
        ==> module_dimension O
             (subgroup_generated
               (FST(product_module gm (\x:G. ring_module O))) sm,
              SND(product_module gm (\x:G. ring_module O))) =
            dm * module_dimension O (algebra_module (O,Tr) hT) /\
            (!pt. ring_homomorphism (Tr,O) pt /\
                  (!c. c IN ring_carrier O ==> pt (hT c) = c)
                  ==> module_dimension O
                       (subgroup_generated
                         (FST(product_module gm (\x:G. ring_module O)))
                         {y | y IN sm /\
                              !t. t IN ring_kernel (Tr,O) pt
                                  ==> ac t y =
                                      group_id
                                       (FST(product_module gm
                                             (\x:G. ring_module O)))},
                        SND(product_module gm (\x:G. ring_module O))) =
                      dm) /\
            (~(dm = 0)
             ==> !t. t IN ring_carrier Tr /\
                     (!y. y IN sm
                          ==> ac t y =
                              group_id
                               (FST(product_module gm
                                     (\x:G. ring_module O))))
                     ==> t = ring_0 Tr)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pts")
   (CONJUNCTS_THEN2 (LABEL_TAC "jinj") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cond")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cmp")
   (CONJUNCTS_THEN2 (LABEL_TAC "tlc") (CONJUNCTS_THEN2 (LABEL_TAC "gen")
     (LABEL_TAC "eig"))))))))))))))) THEN
  SUBGOAL_THEN
   `PID (O:B ring) /\ integral_domain O /\ ~(ring_1 O = ring_0 O)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN
    MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; integral_domain];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sm:(G->B)->bool) subgroup_of
    FST(product_module gm (\x:G. ring_module (O:B ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `submodule O (product_module gm (\x:G. ring_module (O:B ring))) sm`) THEN
    SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN
   `module O
     (subgroup_generated
       (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm,
      SND(product_module gm (\x:G. ring_module (O:B ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`O:B ring`; `FST(product_module gm (\x:G. ring_module (O:B ring)))`;
      `SND(product_module gm (\x:G. ring_module (O:B ring)))`;
      `sm:(G->B)->bool`] MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR; MLPR_FUNCTION_MODULE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_homomorphism (O,(Ap:num->P ring) i) (hAp i) /\
            ring_homomorphism (Tr:X ring,Ap i) (chp i) /\
            (!c:B. c IN ring_carrier O ==> chp i ((hT:B->X) c) = hAp i c)`
  (LABEL_TAC "pts3") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the one-point theorem at every point *)
  SUBGOAL_THEN
   `!i. i < n
        ==> module_dimension O
             (subgroup_generated
               (FST(product_module gm (\x:G. ring_module (O:B ring))))
               {y | y IN sm /\
                    !t. t IN ring_kernel (Tr:X ring,(Ap:num->P ring) i)
                                         (chp i)
                        ==> (ac:X->(G->B)->(G->B)) t y =
                            group_id
                             (FST(product_module gm
                                   (\x:G. ring_module O)))},
              SND(product_module gm (\x:G. ring_module O))) =
            module_dimension O (algebra_module (O,Ap i) (hAp i)) * dm /\
            (~(dm = 0)
             ==> !t. t IN ring_carrier Tr /\
                     (!y. y IN sm
                          ==> ac t y =
                              group_id
                               (FST(product_module gm
                                     (\x:G. ring_module O))))
                     ==> chp i t = ring_0 (Ap i))`
  (LABEL_TAC "onept") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (fun th ->
      MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP th (ASSUME `i < n`)))) THEN
    USE_THEN "eig" (fun th ->
      MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP th (ASSUME `i < n`)))) THEN
    MP_TAC(ISPECL
     [`O:B ring`; `Tr:X ring`; `hT:B->X`; `gm:G->bool`; `sm:(G->B)->bool`;
      `ac:X->(G->B)->(G->B)`; `ls:J->bool`; `tl:J->X`; `dm:num`; `n:num`;
      `Ap:num->P ring`; `hAp:num->B->P`; `chp:num->X->P`; `a:B`; `i:num`;
      `(Fr:num->Q ring) i`; `(jf:num->P->Q) i`;
      `(thf:num->J->(G->Q)->(G->Q)) i`] MLPR_POINT_KERNEL_RANK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the point rings are domains, finite free over O *)
  SUBGOAL_THEN
   `!i. i < n
        ==> integral_domain ((Ap:num->P ring) i) /\
            finite_free_module O (algebra_module (O:B ring,Ap i) (hAp i))`
  (LABEL_TAC "ffa") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hinj")
       (K ALL_TAC))))) THEN
    SUBGOAL_THEN `integral_domain ((Ap:num->P ring) i)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `DVR ((Ap:num->P ring) i)`) THEN
      MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ASSUME
     `ring_homomorphism (O:B ring,(Ap:num->P ring) i) (hAp i)`) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLPR_FINITE_ALGEBRA_FINITE_FREE THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c1:B`; `x:P`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:P = ring_0 (Ap (i:num))` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "hinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(Ap:num->P ring) i`; `(hAp:num->B->P) i c1`; `x:P`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  (* the rank of Tr is the sum of the ranks of the point rings *)
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
    `hAp:num->B->P`; `chp:num->X->P`; `a:B`] MLPR_POINTS_RANK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
    USE_THEN "ffa" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
    SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "rkt")] THEN
  CONJ_TAC THENL
   [(* the rank of sm *)
    MP_TAC(ISPECL
     [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
      `hAp:num->B->P`; `chp:num->X->P`; `a:B`;
      `subgroup_generated
        (FST(product_module gm (\x:G. ring_module (O:B ring)))) sm`;
      `SND(product_module gm (\x:G. ring_module (O:B ring)))`;
      `ac:X->(G->B)->(G->B)`] MLPR_POINTS_DECOMPOSITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[finite_free_module]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rkt" SUBST1_TAC THEN
    REWRITE_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL
     [`FST(product_module gm (\x:G. ring_module (O:B ring)))`;
      `{y | y IN sm /\
            !t. t IN ring_kernel (Tr:X ring,(Ap:num->P ring) i) (chp i)
                ==> (ac:X->(G->B)->(G->B)) t y =
                    group_id
                     (FST(product_module gm (\x:G. ring_module (O:B ring))))}`;
      `sm:(G->B)->bool`] SUBGROUP_GENERATED_IDEMPOT) THEN
    ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "onept" (SUBST1_TAC o CONJUNCT1 o
      C MATCH_MP (ASSUME `i < n`)) THEN
    MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* the part of sm at a point with values in O *)
    X_GEN_TAC `pt:X->B` THEN STRIP_TAC THEN
    MP_TAC(ASSUME `ring_homomorphism (Tr:X ring,O:B ring) pt`) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    MP_TAC(ISPECL
     [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
      `hAp:num->B->P`; `chp:num->X->P`; `a:B`; `pt:X->B`]
     MLPR_POINT_KERNEL_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "fac") (LABEL_TAC "sur")))) THEN
    USE_THEN "pts" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "hinj")
       (K ALL_TAC))))) THEN
    SUBGOAL_THEN
     `ring_kernel (Tr:X ring,O:B ring) pt =
      ring_kernel (Tr,(Ap:num->P ring) i) (chp i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `x:X` THEN
      ASM_CASES_TAC `(x:X) IN ring_carrier Tr` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "fac" (SUBST1_TAC o C MATCH_MP
        (ASSUME `(x:X) IN ring_carrier Tr`)) THEN
      EQ_TAC THENL
       [DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN REMOVE_THEN "hinj" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    USE_THEN "onept" (SUBST1_TAC o CONJUNCT1 o
      C MATCH_MP (ASSUME `i < n`)) THEN
    SUBGOAL_THEN
     `module_dimension O
       (algebra_module (O:B ring,(Ap:num->P ring) i) (hAp i)) = 1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLPR_ALGEBRA_MODULE_DIMENSION_ONE THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[MULT_CLAUSES]];
    ALL_TAC] THEN
  (* faithfulness *)
  DISCH_TAC THEN X_GEN_TAC `t:X` THEN STRIP_TAC THEN
  USE_THEN "jinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "onept" (MP_TAC o CONJUNCT2 o C MATCH_MP (ASSUME `i < n`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism f of a discrete valuation ring O into a ring of            *)
(* characteristic 0 is injective as soon as some nonzero natural number      *)
(* lies in the maximal ideal of O (a nonzero c divides a power of it), in    *)
(* particular when the residue field of O is finite.                         *)
(* ------------------------------------------------------------------------- *)

let MLPR_DVR_CHAR_ZERO_INJECTIVE = prove
 (`!(O:B ring) (a:P ring) m p f c.
        DVR O /\ maximal_ideal O m /\ ring_of_num O p IN m /\ ~(p = 0) /\
        ring_homomorphism (O,a) f /\ ring_char a = 0 /\
        c IN ring_carrier O /\ f c = ring_0 a
        ==> c = ring_0 O`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `?e. ideal_generated (O:B ring) {c} = ideal_pow O m e`
  (X_CHOOSE_TAC `e:num`) THENL
   [MATCH_MP_TAC DVR_IDEAL_MAXIMAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
     `s = {a} ==> !x:B. x IN s ==> x = a`)) THEN
    DISCH_THEN(MP_TAC o SPEC `c:B`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `m:B->bool`; `ring_of_num (O:B ring) p`;
                 `e:num`] RING_POW_IN_IDEAL_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`O:B ring`; `c:B`] IDEAL_GENERATED_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `(f:B->P) y IN ring_carrier a` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `f:B->P` o
    check (is_eq o concl) o check (fun th ->
      can (find_term (fun t -> t = `y:B`)) (concl th))) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [GSYM RING_OF_NUM_EXP; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
    MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL_LZERO]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th; EXP_EQ_0]) THEN
  ASM_REWRITE_TAC[]);;

let MLPR_RESIDUE_CHAR_ZERO_INJECTIVE = prove
 (`!(O:B ring) (kf:K ring) pl (D:P ring) (h:B->P) c.
        DVR O /\ residue_map (O,kf) pl /\ FINITE(ring_carrier kf) /\
        ring_homomorphism (O,D) h /\ ring_char D = 0 /\
        c IN ring_carrier O /\ h c = ring_0 D
        ==> c = ring_0 O`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLPR_DVR_CHAR_ZERO_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`D:P ring`; `ring_kernel (O:B ring,kf:K ring) pl`;
    `ring_char (kf:K ring)`; `h:B->P`] THEN
  ASM_SIMP_TAC[ETA_AX; RESIDUE_MAP_MAXIMAL_IDEAL; RING_CHAR_FINITE] THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
  MP_TAC(ASSUME `residue_map (O:B ring,kf:K ring) pl`) THEN
  REWRITE_TAC[residue_map; ring_epimorphism] THEN
  DISCH_THEN(MP_TAC o el 0 o CONJUNCTS) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[RING_OF_NUM_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* The statements for a complete discrete valuation ring O with finite       *)
(* residue field kf and points into complete discrete valuation rings of     *)
(* characteristic 0. The tactic reduces their common hypotheses to those of  *)
(* the general theorem (hAp i is injective since Ap i has characteristic 0;  *)
(* Tr is finite free since it is finite without torsion) and passes the      *)
(* three conclusions on.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLPR_EXACT_TAC ttac =
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tf")
   (CONJUNCTS_THEN2 (LABEL_TAC "pts9") (CONJUNCTS_THEN2 (LABEL_TAC "jinj")
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cond"))))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cmp")
   (CONJUNCTS_THEN2 (LABEL_TAC "tlc") (CONJUNCTS_THEN2 (LABEL_TAC "gen")
     (LABEL_TAC "eig")))))))))))))))))) THEN
  SUBGOAL_THEN `PID (O:B ring)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `gm:G->bool`; `sm:(G->B)->bool`;
    `ac:X->(G->B)->(G->B)`; `ls:L->bool`; `tl:L->X`; `dm:num`; `n:num`;
    `Ap:num->P ring`; `hAp:num->B->P`; `chp:num->X->P`; `a:B`;
    `Fr:num->Q ring`; `jf:num->P->Q`; `thf:num->L->(G->Q)->(G->Q)`]
   MLPR_MODULE_DIMENSION_POINT_MULTIPLICITY_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLPR_FINITE_ALGEBRA_FINITE_FREE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pts9" (fun th ->
      MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP th (ASSUME `i < n`)))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:B` THEN STRIP_TAC THEN
    MATCH_MP_TAC MLPR_RESIDUE_CHAR_ZERO_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`kf:K ring`; `pl:B->K`; `(Ap:num->P ring) i`;
      `(hAp:num->B->P) i`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ttac];;

(* ------------------------------------------------------------------------- *)
(* The multiplicity theorem in the form in which it is applied.              *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_POINT_MULTIPLICITY = prove
 (`!(O:B ring) (kf:K ring) (pl:B->K) (Tr:X ring) (hT:B->X)
    (gm:G->bool) (sm:(G->B)->bool) (ac:X->(G->B)->(G->B))
    (ls:L->bool) (tl:L->X) dm
    n (Ap:num->P ring) hAp chp (Fr:num->Q ring) jf
    (thf:num->L->(G->Q)->(G->Q)).
      residue_map (O,kf) pl /\ DVR O /\
      adically_complete O (ring_kernel (O,kf) pl) /\
      FINITE(ring_carrier kf) /\ ring_char O = 0 /\
      ring_homomorphism(O,Tr) hT /\ finite_algebra (O,Tr) hT /\
      (!c x. c IN ring_carrier O /\ x IN ring_carrier Tr /\
             ring_mul Tr (hT c) x = ring_0 Tr
             ==> c = ring_0 O \/ x = ring_0 Tr) /\
      (!i. i < n
           ==> DVR(Ap i) /\
               (?mp. maximal_ideal (Ap i) mp /\
                     adically_complete (Ap i) mp /\
                     FINITE(ring_carrier(quotient_ring (Ap i) mp))) /\
               ring_char(Ap i) = 0 /\
               ring_homomorphism(O,Ap i) (hAp i) /\
               finite_algebra (O,Ap i) (hAp i) /\
               (!c. c IN ring_carrier O /\ ring_unit (Ap i) (hAp i c)
                    ==> ring_unit O c) /\
               ring_homomorphism(Tr,Ap i) (chp i) /\
               (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c) /\
               (!x. x IN ring_carrier Tr /\ ring_unit (Ap i) (chp i x)
                    ==> ring_unit Tr x)) /\
      (!x. x IN ring_carrier Tr /\
           (!i. i < n ==> chp i x = ring_0 (Ap i))
           ==> x = ring_0 Tr) /\
      (?a. a IN ring_carrier O /\ ~(a = ring_0 O) /\
           !y. (!i. i < n ==> y i IN ring_carrier (Ap i))
               ==> ?x. x IN ring_carrier Tr /\
                       !i. i < n
                           ==> chp i x =
                               ring_mul (Ap i) (hAp i a) (y i)) /\
      submodule O (product_module gm (\i:G. ring_module O)) sm /\
      (?b. FINITE b /\
           module_basis O
            (subgroup_generated
              (FST(product_module gm (\i:G. ring_module O))) sm,
             SND(product_module gm (\i:G. ring_module O))) b) /\
      module Tr
       (subgroup_generated (FST(product_module gm (\i:G. ring_module O))) sm,
        ac) /\
      (!c y. c IN ring_carrier O /\ y IN sm
             ==> ac (hT c) y =
                 SND(product_module gm (\i:G. ring_module O)) c y) /\
      (!l. l IN ls ==> tl l IN ring_carrier Tr) /\
      ring_carrier
       (subring_generated Tr
         (IMAGE hT (ring_carrier O) UNION IMAGE tl ls)) =
      ring_carrier Tr /\
      (!i. i < n
           ==> field_of_fractions (Ap i,Fr i) (jf i) /\
               (!l y. l IN ls /\ y IN sm
                      ==> thf i l
                           (RESTRICTION gm (\x. jf i (hAp i (y x)))) =
                          RESTRICTION gm
                           (\x. jf i (hAp i (ac (tl l) y x)))) /\
               (!l. l IN ls
                    ==> module_homomorphism (Fr i)
                         ((subgroup_generated
                            (FST(product_module gm (\x:G. ring_module (Fr i))))
                            (module_span (Fr i)
                              (product_module gm (\x:G. ring_module (Fr i)))
                              (IMAGE (\y. RESTRICTION gm
                                           (\x. jf i (hAp i (y x)))) sm)),
                           SND(product_module gm (\x:G. ring_module (Fr i)))),
                          (subgroup_generated
                            (FST(product_module gm (\x:G. ring_module (Fr i))))
                            (module_span (Fr i)
                              (product_module gm (\x:G. ring_module (Fr i)))
                              (IMAGE (\y. RESTRICTION gm
                                           (\x. jf i (hAp i (y x)))) sm)),
                           SND(product_module gm (\x:G. ring_module (Fr i)))))
                         (thf i l)) /\
               ?bf. module_basis (Fr i)
                     (subgroup_generated
                       (FST(product_module gm (\x:G. ring_module (Fr i))))
                       {z | z IN module_span (Fr i)
                                  (product_module gm
                                    (\x:G. ring_module (Fr i)))
                                  (IMAGE (\y. RESTRICTION gm
                                               (\x. jf i (hAp i (y x)))) sm) /\
                            !l. l IN ls
                                ==> thf i l z =
                                    SND(product_module gm
                                         (\x:G. ring_module (Fr i)))
                                       (jf i (chp i (tl l))) z},
                      SND(product_module gm (\x:G. ring_module (Fr i)))) bf /\
                    bf HAS_SIZE dm)
      ==> module_dimension O
           (subgroup_generated
             (FST(product_module gm (\i:G. ring_module O))) sm,
            SND(product_module gm (\i:G. ring_module O))) =
          dm * module_dimension O (algebra_module (O,Tr) hT) /\
          (!pt. ring_homomorphism(Tr,O) pt /\
                (!c. c IN ring_carrier O ==> pt(hT c) = c)
                ==> module_dimension O
                     (subgroup_generated
                       (FST(product_module gm (\i:G. ring_module O)))
                       {y | y IN sm /\
                            !a. a IN ring_kernel (Tr,O) pt
                                ==> ac a y =
                                    group_id
                                     (FST(product_module gm
                                           (\i:G. ring_module O)))},
                      SND(product_module gm (\i:G. ring_module O))) = dm)`,
  REPEAT GEN_TAC THEN
  MLPR_EXACT_TAC(fun th ->
    ACCEPT_TAC(CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))));;

(* If the multiplicity dm is not 0 then Tr acts faithfully on sm.            *)

let MODULE_POINT_MULTIPLICITY_FAITHFUL = prove
 (`!(O:B ring) (kf:K ring) (pl:B->K) (Tr:X ring) (hT:B->X)
    (gm:G->bool) (sm:(G->B)->bool) (ac:X->(G->B)->(G->B))
    (ls:L->bool) (tl:L->X) dm
    n (Ap:num->P ring) hAp chp (Fr:num->Q ring) jf
    (thf:num->L->(G->Q)->(G->Q)).
     (residue_map (O,kf) pl /\ DVR O /\
      adically_complete O (ring_kernel (O,kf) pl) /\
      FINITE(ring_carrier kf) /\ ring_char O = 0 /\
      ring_homomorphism(O,Tr) hT /\ finite_algebra (O,Tr) hT /\
      (!c x. c IN ring_carrier O /\ x IN ring_carrier Tr /\
             ring_mul Tr (hT c) x = ring_0 Tr
             ==> c = ring_0 O \/ x = ring_0 Tr) /\
      (!i. i < n
           ==> DVR(Ap i) /\
               (?mp. maximal_ideal (Ap i) mp /\
                     adically_complete (Ap i) mp /\
                     FINITE(ring_carrier(quotient_ring (Ap i) mp))) /\
               ring_char(Ap i) = 0 /\
               ring_homomorphism(O,Ap i) (hAp i) /\
               finite_algebra (O,Ap i) (hAp i) /\
               (!c. c IN ring_carrier O /\ ring_unit (Ap i) (hAp i c)
                    ==> ring_unit O c) /\
               ring_homomorphism(Tr,Ap i) (chp i) /\
               (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c) /\
               (!x. x IN ring_carrier Tr /\ ring_unit (Ap i) (chp i x)
                    ==> ring_unit Tr x)) /\
      (!x. x IN ring_carrier Tr /\
           (!i. i < n ==> chp i x = ring_0 (Ap i))
           ==> x = ring_0 Tr) /\
      (?a. a IN ring_carrier O /\ ~(a = ring_0 O) /\
           !y. (!i. i < n ==> y i IN ring_carrier (Ap i))
               ==> ?x. x IN ring_carrier Tr /\
                       !i. i < n
                           ==> chp i x =
                               ring_mul (Ap i) (hAp i a) (y i)) /\
      submodule O (product_module gm (\i:G. ring_module O)) sm /\
      (?b. FINITE b /\
           module_basis O
            (subgroup_generated
              (FST(product_module gm (\i:G. ring_module O))) sm,
             SND(product_module gm (\i:G. ring_module O))) b) /\
      module Tr
       (subgroup_generated (FST(product_module gm (\i:G. ring_module O))) sm,
        ac) /\
      (!c y. c IN ring_carrier O /\ y IN sm
             ==> ac (hT c) y =
                 SND(product_module gm (\i:G. ring_module O)) c y) /\
      (!l. l IN ls ==> tl l IN ring_carrier Tr) /\
      ring_carrier
       (subring_generated Tr
         (IMAGE hT (ring_carrier O) UNION IMAGE tl ls)) =
      ring_carrier Tr /\
      (!i. i < n
           ==> field_of_fractions (Ap i,Fr i) (jf i) /\
               (!l y. l IN ls /\ y IN sm
                      ==> thf i l
                           (RESTRICTION gm (\x. jf i (hAp i (y x)))) =
                          RESTRICTION gm
                           (\x. jf i (hAp i (ac (tl l) y x)))) /\
               (!l. l IN ls
                    ==> module_homomorphism (Fr i)
                         ((subgroup_generated
                            (FST(product_module gm (\x:G. ring_module (Fr i))))
                            (module_span (Fr i)
                              (product_module gm (\x:G. ring_module (Fr i)))
                              (IMAGE (\y. RESTRICTION gm
                                           (\x. jf i (hAp i (y x)))) sm)),
                           SND(product_module gm (\x:G. ring_module (Fr i)))),
                          (subgroup_generated
                            (FST(product_module gm (\x:G. ring_module (Fr i))))
                            (module_span (Fr i)
                              (product_module gm (\x:G. ring_module (Fr i)))
                              (IMAGE (\y. RESTRICTION gm
                                           (\x. jf i (hAp i (y x)))) sm)),
                           SND(product_module gm (\x:G. ring_module (Fr i)))))
                         (thf i l)) /\
               ?bf. module_basis (Fr i)
                     (subgroup_generated
                       (FST(product_module gm (\x:G. ring_module (Fr i))))
                       {z | z IN module_span (Fr i)
                                  (product_module gm
                                    (\x:G. ring_module (Fr i)))
                                  (IMAGE (\y. RESTRICTION gm
                                               (\x. jf i (hAp i (y x)))) sm) /\
                            !l. l IN ls
                                ==> thf i l z =
                                    SND(product_module gm
                                         (\x:G. ring_module (Fr i)))
                                       (jf i (chp i (tl l))) z},
                      SND(product_module gm (\x:G. ring_module (Fr i)))) bf /\
                    bf HAS_SIZE dm)) /\
      ~(dm = 0)
      ==> !a. a IN ring_carrier Tr /\
              (!y. y IN sm
                   ==> ac a y =
                       group_id
                        (FST(product_module gm (\i:G. ring_module O))))
              ==> a = ring_0 Tr`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MLPR_EXACT_TAC(fun th ->
    ACCEPT_TAC(MP (CONJUNCT2(CONJUNCT2 th)) (ASSUME `~(dm = 0)`))));;

the_interface := ml_p_pointrank_saved_interface;;
type_invention_error := ml_p_pointrank_saved_tie;;
