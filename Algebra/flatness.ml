(* ========================================================================= *)
(* Flatness: faithful flatness, descent, finite presentation and the local   *)
(* flatness criterion.                                                       *)
(*                                                                           *)
(* Faithfully flat modules and algebras (Waterhouse, chapter 13; Matsumura,  *)
(* section 7): the standard equivalences, N (x) M = 0 forces N = 0           *)
(* (FAITHFULLY_FLAT_MODULE_EQ_TENSOR_TRIVIAL), tensoring with M reflects     *)
(* injectivity (FAITHFULLY_FLAT_MODULE_EQ_REFLECTS_MONOMORPHISM) and pM != M *)
(* for every prime p (FAITHFULLY_FLAT_MODULE_PRIME). Descent: for a          *)
(* faithfully flat algebra, 0 -> M -> S (x) M => S (x) S (x) M is exact      *)
(* (Waterhouse 13.1, FAITHFULLY_FLAT_ALGEBRA_EQUALIZER).                     *)
(*                                                                           *)
(* Finitely presented and projective modules: the kernel of every finite     *)
(* presentation is finitely generated (FINITELY_PRESENTED_MODULE_KERNEL,     *)
(* Stacks 0517), finitely generated modules over a Noetherian ring are       *)
(* finitely presented (NOETHERIAN_FINITELY_PRESENTED_MODULE), with base      *)
(* change and localization; projective modules are flat, and finitely        *)
(* generated ones over a local ring are free. Finitely presented algebras    *)
(* (FINITELY_PRESENTED_IMP_FINITE_TYPE_ALGEBRA,                              *)
(* NOETHERIAN_FINITELY_PRESENTED_ALGEBRA,                                    *)
(* FINITELY_PRESENTED_ALGEBRA_POLY_QUOTIENT).                                *)
(*                                                                           *)
(* The local flatness criterion, nilpotent case (Matsumura, Theorem 22.3):   *)
(* for a nilpotent ideal i, M is flat iff i (x) M -> M is injective and M/iM *)
(* is flat over r/i (FLAT_MODULE_NILPOTENT_CRITERION), with no Noetherian    *)
(* hypothesis; the equational criterion of flatness                          *)
(* (FLAT_MODULE_EQUATIONAL_CRITERION, Matsumura 7.6), and finitely generated *)
(* flat modules over a local ring are free                                   *)
(* (FLAT_FINITELY_GENERATED_MODULE_LOCAL_FREE, Matsumura 7.10).              *)
(* ========================================================================= *)

needs "Algebra/algebras.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/artinian.ml";;

(* ------------------------------------------------------------------------- *)
(* Faithfully flat modules and algebras (Waterhouse, chapter 13; Matsumura,  *)
(* section 7). M is faithfully flat over r when it is flat and mM != M for   *)
(* every maximal ideal m (faithfully_flat_module); h: r -> s is faithfully   *)
(* flat when algebra_module (r,s) h is (faithfully_flat_algebra). The        *)
(* standard equivalences: N (x) M = 0 forces N = 0, tensoring with M         *)
(* reflects injectivity, and pM != M for every prime ideal p.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Faithfully flat modules and algebras (Waterhouse 13.1, Matsumura 7.2).    *)
(* Definition: flat, and mM != M for every maximal ideal m. Then             *)
(* (r/j) (x) M != 0 for every proper ideal j                                 *)
(* (FAITHFULLY_FLAT_MODULE_QUOTIENT_RING), so N (x) M = 0 forces N = 0, for  *)
(* modules N of any type, through a cyclic submodule r/ann(x) of N           *)
(* (FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL); and tensoring with M reflects    *)
(* injectivity, through the kernel                                           *)
(* (FAITHFULLY_FLAT_MODULE_REFLECTS_MONOMORPHISM). The converses, for        *)
(* modules of the type of r/m, give the equivalences                         *)
(* FAITHFULLY_FLAT_MODULE_EQ_TENSOR_TRIVIAL and                              *)
(* FAITHFULLY_FLAT_MODULE_EQ_REFLECTS_MONOMORPHISM;                          *)
(* FAITHFULLY_FLAT_MODULE_PRIME has prime ideals in place of maximal ones.   *)
(* ------------------------------------------------------------------------- *)

let faithfully_flat_module = new_definition
 `faithfully_flat_module (r:A ring) (M:B group#(A->B->B)) <=>
        flat_module r M /\
        !m. maximal_ideal r m
            ==> ~(module_ideal_product r M m (group_carrier(FST M)) =
                  group_carrier(FST M))`;;

let faithfully_flat_algebra = new_definition
 `faithfully_flat_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism(r,s) h /\
        faithfully_flat_module r (algebra_module (r,s) h)`;;

let FAITHFULLY_FLAT_MODULE_QUOTIENT_RING = prove
 (`!r (M:B group#(A->B->B)) i.
        faithfully_flat_module r M /\ module r M /\ proper_ideal r i
        ==> ~trivial_group(FST(tensor_module r
                (quotient_module (ring_module r) i,M)))`,
  REWRITE_TAC[FORALL_PAIR_THM; faithfully_flat_module; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `i:A->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC o
    MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `i:A->bool`]
    ISOMORPHIC_TENSOR_QUOTIENT_RING_MODULE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[proper_ideal]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  REWRITE_TAC[quotient_module; FST] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (G:B group,e:A->B->B) i (group_carrier G)
    normal_subgroup_of G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ASM_SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ]] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `i:A->bool`;
                 `m:A->bool`] MODULE_IDEAL_PRODUCT_PROPER) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[maximal_ideal; proper_ideal]);;

let FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        faithfully_flat_module r M /\ module r M /\ module r N /\
        trivial_group(FST(tensor_module r (N,M)))
        ==> trivial_group(FST N)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  ONCE_REWRITE_TAC[TAUT
                   `p /\ q /\ r /\ s ==> t <=> p /\ q /\ r /\ ~t ==> ~s`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [faithfully_flat_module]) THEN
  SUBGOAL_THEN `?x:C. x IN group_carrier H /\ ~(x = group_id H)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~trivial_group(H:C group)` THEN REWRITE_TAC[trivial_group] THEN
    MP_TAC(ISPEC `H:C group` GROUP_ID) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r {c | c IN ring_carrier r /\ (f:A->C->C) c x = group_id H}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`; `x:C`]
      RING_IDEAL_ELEMENT_ANNIHILATOR) THEN
    ASM_REWRITE_TAC[element_annihilator; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `proper_ideal r {c | c IN ring_carrier r /\ (f:A->C->C) c x = group_id H}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[proper_ideal; PSUBSET] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
    MODULE_ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `{c | c IN ring_carrier r /\ (f:A->C->C) c x = group_id H}`]
    FAITHFULLY_FLAT_MODULE_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `trivial_group(FST(tensor_module (r:A ring)
      ((subgroup_generated (H:C group) (module_span r (H,f:A->C->C) {x:C}),f),
       (G:B group,e:A->B->B))))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `(H:C group,f:A->C->C)`;
                   `module_span r (H:C group,f:A->C->C) {x}`]
      FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_MONOMORPHISM_GEN; FST; SND] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `trivial_group(FST(tensor_module r
                   ((H:C group,f:A->C->C),(G:B group,e:A->B->B))))` THEN
    REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(!x y:Z. x IN s /\ y IN s ==> x = y) /\ (a:Z) IN s ==> s = {a}`) THEN
    REWRITE_TAC[GROUP_ID] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_TRIVIALITY THEN EXISTS_TAC `r:A ring` THEN
  MATCH_MP_TAC ISOMORPHIC_TENSOR_MODULE THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_SUBMODULE; SUBMODULE_MODULE_SPAN;
               MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
               ISOMORPHIC_MODULE_REFL] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_CYCLIC; MODULE_QUOTIENT_MODULE;
               MODULE_SUBMODULE; SUBMODULE_MODULE_SPAN; MODULE_RING_MODULE;
               SUBMODULE_RING_MODULE]);;

let FAITHFULLY_FLAT_MODULE_EQ_TENSOR_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (faithfully_flat_module r M <=>
             flat_module r M /\
             !N:(A->bool)group#(A->(A->bool)->(A->bool)).
                module r N /\ trivial_group(FST(tensor_module r (N,M)))
                ==> trivial_group(FST N))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[faithfully_flat_module];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `(G:B group,e:A->B->B)`] THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[faithfully_flat_module; FST] THEN
    X_GEN_TAC `m:A->bool` THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
                  `quotient_module (ring_module r) (m:A->bool)`) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_RING_MODULE;
                 SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`]
      ISOMORPHIC_TENSOR_QUOTIENT_RING_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
    ASM_REWRITE_TAC[quotient_module; FST; TRIVIAL_QUOTIENT_GROUP_SELF] THEN
    SUBGOAL_THEN `(m:A->bool) normal_subgroup_of ring_additive_group r`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                     `ring_mul r:A->A->A`] MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
      SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_mul r:A->A->A`] THEN
      ASM_REWRITE_TAC[GSYM ring_module; SUBMODULE_RING_MODULE];
      ALL_TAC] THEN
    REWRITE_TAC[ring_module; quotient_module; FST] THEN
    ASM_SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ; RING_ADDITIVE_GROUP] THEN
    ASM_MESON_TAC[maximal_ideal; proper_ideal; PSUBSET]]);;

let FAITHFULLY_FLAT_MODULE_PRIME = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (faithfully_flat_module r M <=>
             flat_module r M /\
             !p. prime_ideal r p
                 ==> ~(module_ideal_product r M p (group_carrier(FST M)) =
                       group_carrier(FST M)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[faithfully_flat_module] THEN
  AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC o
      MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS o CONJUNCT1 o
      GEN_REWRITE_RULE I [prime_ideal]) THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_PROPER THEN
    EXISTS_TAC `m:A->bool` THEN
    ASM_MESON_TAC[maximal_ideal; proper_ideal];
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let FAITHFULLY_FLAT_MODULE_REFLECTS_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        faithfully_flat_module r M /\ module r M /\ module r N' /\
        module r N /\ module_homomorphism r (N',N) u /\
        module_monomorphism r (tensor_module r (N',M),tensor_module r (N,M))
          (tensor_module_map r (N',M) (N,M) u (\x. x))
        ==> module_monomorphism r (N',N) u`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H':C group`; `f':A->C->C`;
    `H:D group`; `f:A->D->D`; `u:C->D`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [faithfully_flat_module]) THEN
  SUBGOAL_THEN
   `submodule r (H':C group,f':A->C->C) (group_kernel (H',H) (u:C->D))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN EXISTS_TAC `f:A->D->D` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `trivial_group(FST(tensor_module (r:A ring)
      ((subgroup_generated (H':C group) (group_kernel (H',H) (u:C->D)),
        f':A->C->C),
       (G:B group,e:A->B->B))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `(H':C group,f':A->C->C)`;
                   `group_kernel (H',H) (u:C->D)`]
      FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE) THEN
    ASM_SIMP_TAC[MODULE_MONOMORPHISM_GEN; FST; SND] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `subgroup_generated (H':C group)
                    (group_kernel (H',H) (u:C->D))`;
                   `f':A->C->C`; `H':C group`; `f':A->C->C`; `H:D group`;
                   `f:A->D->D`; `G:B group`; `e:A->B->B`; `\x:C. x`; `u:C->D`]
      TENSOR_MODULE_MAP_COMPOSE_ZERO) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_SUBMODULE] THEN CONJ_TAC THENL
       [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION];
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN SIMP_TAC[]];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "module_monomorphism")) THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[trivial_group] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:Z. x IN s ==> x = a) /\ a IN s ==> s = {a}`) THEN
    REWRITE_TAC[GROUP_ID] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      let c = concl th in
      is_forall c && is_forall(snd(dest_forall c)) &&
      can (find_term ((=) `subgroup_generated (H':C group)
                             (group_kernel (H',H) (u:C->D))`)) c)) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(subgroup_generated (H':C group)
                     (group_kernel (H',H) (u:C->D)),f':A->C->C)`]
    FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; FST] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[trivial_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[module_monomorphism; GROUP_MONOMORPHISM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
  ASM_REWRITE_TAC[]);;

let FAITHFULLY_FLAT_MODULE_EQ_REFLECTS_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (faithfully_flat_module r M <=>
             flat_module r M /\
             !(N':(A->bool)group#(A->(A->bool)->(A->bool)))
              (N:(A->bool)group#(A->(A->bool)->(A->bool))) u.
                module r N' /\ module r N /\
                module_homomorphism r (N',N) u /\
                module_monomorphism r
                  (tensor_module r (N',M),tensor_module r (N,M))
                  (tensor_module_map r (N',M) (N,M) u (\x. x))
                ==> module_monomorphism r (N',N) u)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[faithfully_flat_module];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FAITHFULLY_FLAT_MODULE_REFLECTS_MONOMORPHISM THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN ASM_SIMP_TAC[FAITHFULLY_FLAT_MODULE_EQ_TENSOR_TRIVIAL] THEN
    X_GEN_TAC `N:(A->bool)group#(A->(A->bool)->(A->bool))` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`N:(A->bool)group#(A->(A->bool)->(A->bool))`;
      `N:(A->bool)group#(A->(A->bool)->(A->bool))`;
      `\x:A->bool.
         group_id(FST(N:(A->bool)group#(A->(A->bool)->(A->bool))))`]) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ZERO; MODULE_MONOMORPHISM_GEN] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`r:A ring`; `N:(A->bool)group#(A->(A->bool)->(A->bool))`;
          `M:B group#(A->B->B)`;
          `N:(A->bool)group#(A->(A->bool)->(A->bool))`; `M:B group#(A->B->B)`;
          `\x:A->bool.
             group_id(FST(N:(A->bool)group#(A->(A->bool)->(A->bool))))`;
          `\x:B. x`] TENSOR_MODULE_MAP_GEN) THEN
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ZERO; MODULE_HOMOMORPHISM_ID];
        UNDISCH_TAC `trivial_group(FST(tensor_module r
          (N:(A->bool)group#(A->(A->bool)->(A->bool)),
           M:B group#(A->B->B))))` THEN
        REWRITE_TAC[trivial_group] THEN SET_TAC[]];
      REWRITE_TAC[trivial_group] THEN STRIP_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:Z. x IN s ==> x = a) /\ a IN s ==> s = {a}`) THEN
      ASM_MESON_TAC[GROUP_ID]]]);;

(* ------------------------------------------------------------------------- *)
(* Faithfully flat algebras (Waterhouse 13.1). FAITHFULLY_FLAT_ALGEBRA       *)
(* unfolds the definition: h is flat and mS != S for every maximal ideal m   *)
(* of r, where mS, the ideal of s generated by h(m), lies in any ideal       *)
(* containing h(m) and contains h(m) (MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET    *)
(* and MODULE_IDEAL_PRODUCT_ALGEBRA_INC of modules.ml). The identity is      *)
(* faithfully flat, and so is a composite of faithfully flat maps            *)
(* (FAITHFULLY_FLAT_ALGEBRA_TRANS); a flat local homomorphism of local rings *)
(* is faithfully flat (FAITHFULLY_FLAT_ALGEBRA_LOCAL); and a faithfully flat *)
(* r -> s is injective (FAITHFULLY_FLAT_ALGEBRA_INJECTIVE): its kernel I has *)
(* I (x) s = 0, since the flat map I (x) s -> s is injective and zero.       *)
(* ------------------------------------------------------------------------- *)

let FAITHFULLY_FLAT_ALGEBRA = prove
 (`!r s (h:A->B).
        faithfully_flat_algebra (r,s) h <=>
        flat_algebra (r,s) h /\
        !m. maximal_ideal r m
            ==> ~(module_ideal_product r (algebra_module (r,s) h) m
                    (ring_carrier s) = ring_carrier s)`,
  REWRITE_TAC[faithfully_flat_algebra; faithfully_flat_module; flat_algebra;
              ALGEBRA_MODULE; RING_ADDITIVE_GROUP; CONJ_ASSOC]);;

let FAITHFULLY_FLAT_ALGEBRA_ID = prove
 (`!r:A ring. faithfully_flat_algebra (r,r) (\x. x)`,
  GEN_TAC THEN REWRITE_TAC[FAITHFULLY_FLAT_ALGEBRA; FLAT_ALGEBRA_ID] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `\x:A. x`; `m:A->bool`; `m:A->bool`]
    MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [maximal_ideal]) THEN
  REWRITE_TAC[proper_ideal; PSUBSET; RING_HOMOMORPHISM_ID] THEN
  SET_TAC[]);;

let FAITHFULLY_FLAT_ALGEBRA_TRANS = prove
 (`!r s t (h:A->B) (k:B->C).
        faithfully_flat_algebra (r,s) h /\ faithfully_flat_algebra (s,t) k
        ==> faithfully_flat_algebra (r,t) (k o h)`,
  REWRITE_TAC[FAITHFULLY_FLAT_ALGEBRA] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[FLAT_ALGEBRA_TRANS]; ALL_TAC] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[flat_algebra]) THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN
   `proper_ideal s (module_ideal_product r (algebra_module (r,s) (h:A->B)) m
                     (ring_carrier s))`
  MP_TAC THENL
   [ASM_SIMP_TAC[proper_ideal; PSUBSET; RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA;
                 RING_IDEAL_IMP_SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `n:B->bool` STRIP_ASSUME_TAC o
      MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `a SUBSET b /\ b SUBSET c ==> ~(b = c) ==> ~(a:C->bool = c)`) THEN
  SUBGOAL_THEN `ring_ideal s (n:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET THEN
    ASM_SIMP_TAC[RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_INC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> can (term_match [] `s SUBSET (n:B->bool)`)
             (concl th))) THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_INC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET;
                 RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA]]);;

let FAITHFULLY_FLAT_ALGEBRA_LOCAL = prove
 (`!r s (h:A->B).
        local_ring r /\ local_ring s /\ flat_algebra (r,s) h /\
        (!x. x IN ring_carrier r /\ ring_unit s (h x) ==> ring_unit r x)
        ==> faithfully_flat_algebra (r,s) h`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FAITHFULLY_FLAT_ALGEBRA] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [flat_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`;
                 `{y | y IN ring_carrier s /\ ~ring_unit s (y:B)}`]
    MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ~ring_unit r a`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                    [maximal_ideal]) THEN
      REWRITE_TAC[PROPER_IDEAL] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
                      DISCH_TAC] THEN
      UNDISCH_TAC `~(ring_1 r IN (m:A->bool))` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_1 r = ring_mul r (ring_inv r a) (a:A)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LINV];
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]];
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    MATCH_MP_TAC(GEN_ALL(SET_RULE
     `x IN c /\ ~(x IN b) ==> s SUBSET b ==> ~(s:B->bool = c)`)) THEN
    EXISTS_TAC `ring_1 s:B` THEN
    REWRITE_TAC[IN_ELIM_THM; RING_1; RING_UNIT_1]]);;

let FAITHFULLY_FLAT_ALGEBRA_INJECTIVE = prove
 (`!r s (h:A->B).
        faithfully_flat_algebra (r,s) h
        ==> !x y. x IN ring_carrier r /\ y IN ring_carrier r /\ h x = h y
                  ==> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[faithfully_flat_algebra] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [faithfully_flat_module]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_module]) THEN
  SUBGOAL_THEN
   `ring_ideal r {a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
           RING_IDEAL_RING_KERNEL) THEN
    ASM_REWRITE_TAC[ring_kernel];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s} subgroup_of
    ring_additive_group r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `{a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s}`]
      SUBMODULE_RING_MODULE) THEN
    ASM_REWRITE_TAC[ring_module; submodule] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (subgroup_generated (ring_additive_group r)
                {a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s},
              ring_mul r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    ASM_REWRITE_TAC[SUBMODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `trivial_group(FST(tensor_module r
      ((subgroup_generated (ring_additive_group r)
          {a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s},
        ring_mul r),
       (ring_additive_group s,(\a x. ring_mul s (h a) x)))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC
      `{a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s}` o
      GEN_REWRITE_RULE I [flat_module]) THEN
    ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; SND] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `subgroup_generated (ring_additive_group r)
         {a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s}`;
      `ring_mul r:A->A->A`; `ring_additive_group s:B group`;
      `\a x. ring_mul s ((h:A->B) a) x`; `ring_additive_group s:B group`;
      `\a x. ring_mul s ((h:A->B) a) x`; `\a x. ring_mul s ((h:A->B) a) x`]
     TENSOR_LIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`;
                     `{a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s}`;
                     `(ring_additive_group s,
                       (\a x. ring_mul s ((h:A->B) a) x))`]
        MODULE_BILINEAR_RING_IDEAL) THEN
      ASM_REWRITE_TAC[SND];
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `subgroup_generated (ring_additive_group r)
         {a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s}`;
      `ring_mul r:A->A->A`; `ring_additive_group s:B group`;
      `\a x. ring_mul s ((h:A->B) a) x`; `ring_additive_group s:B group`;
      `\a x. ring_mul s ((h:A->B) a) x`;
      `tensor_lift r
        ((subgroup_generated (ring_additive_group r)
           {a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s},ring_mul r),
         ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))
        (ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))
        (\a x. ring_mul s ((h:A->B) a) x)`;
      `\z:(A#B->A)->bool. ring_0 s:B`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`r:A ring`;
          `tensor_module r
            ((subgroup_generated (ring_additive_group r)
               {a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s},ring_mul r),
             ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))`;
          `(ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))`]
         MODULE_HOMOMORPHISM_ZERO) THEN
        ASM_REWRITE_TAC[FST; RING_ADDITIVE_GROUP];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        REWRITE_TAC[IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
        SIMP_TAC[RING_MUL_LZERO]];
      DISCH_TAC] THEN
    REWRITE_TAC[trivial_group] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:Z. x IN s ==> x = a) /\ a IN s ==> s = {a}`) THEN
    REWRITE_TAC[GROUP_ID] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN;
                                group_homomorphism]) THEN
    ASM_SIMP_TAC[GROUP_ID; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))`;
    `(subgroup_generated (ring_additive_group r)
        {a | a IN ring_carrier r /\ (h:A->B) a = ring_0 s},ring_mul r)`]
    FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL) THEN
  ASM_REWRITE_TAC[GSYM algebra_module; FST] THEN
  ASM_SIMP_TAC[trivial_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub r x y:A`) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  MATCH_MP_TAC RING_SUB_REFL THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Free modules. r is faithfully flat over itself                            *)
(* (FAITHFULLY_FLAT_RING_MODULE), and so is any nonzero free module          *)
(* (FAITHFULLY_FLAT_FREE_MODULE): for i IN k and a maximal ideal m, mF lies  *)
(* in the submodule of elements whose i-th coordinate is in m, which misses  *)
(* the i-th basis vector.                                                    *)
(* ------------------------------------------------------------------------- *)

let FAITHFULLY_FLAT_RING_MODULE = prove
 (`!r:A ring. faithfully_flat_module r (ring_module r)`,
  GEN_TAC THEN MP_TAC(ISPEC `r:A ring` FAITHFULLY_FLAT_ALGEBRA_ID) THEN
  REWRITE_TAC[faithfully_flat_algebra; algebra_module; ring_module; ETA_AX] THEN
  SIMP_TAC[]);;

let FAITHFULLY_FLAT_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        ~(k = {}) ==> faithfully_flat_module r (free_module r k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN DISCH_THEN(X_CHOOSE_TAC `i:K`) THEN
  REWRITE_TAC[faithfully_flat_module; FLAT_MODULE_FREE_MODULE] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool) /\ ~(ring_1 r IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; PROPER_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  REWRITE_TAC[FREE_MODULE; FST] THEN DISCH_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `!s t x c. s SUBSET t /\ x IN c /\ ~(x IN t) ==> ~(s:Z->bool = c)`) THEN
  MAP_EVERY EXISTS_TAC
   [`{x | x IN group_carrier(sum_group k (\i:K. ring_additive_group r)) /\
          (x:K->A) i IN m}`;
    `RESTRICTION k (\j:K. if j = i then ring_1 r else ring_0 (r:A ring))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
        ASM_SIMP_TAC[RESTRICTION; IN_RING_IDEAL_0; IN_RING_IDEAL_NEG;
                     IN_RING_IDEAL_ADD];
        REPEAT STRIP_TAC THENL
         [MODULE_ASM_SIMP_TAC[];
          ASM_SIMP_TAC[RESTRICTION] THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
          ASM_REWRITE_TAC[]]];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
       [SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          MODULE_ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[RESTRICTION] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(x:K->A) IN
          group_carrier(sum_group k
                        (\i:K. ring_additive_group (r:A ring)))` THEN
        REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                    RING_ADDITIVE_GROUP] THEN
        STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_ADDITIVE_GROUP; RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:K}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `j:K` THEN ASM_CASES_TAC `j:K = i` THEN
      ASM_CASES_TAC `(j:K) IN k` THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Descent (Waterhouse 13.1). If M is faithfully flat, x IN N and            *)
(* x (x) y = 0 for every y in M, then x = 0                                  *)
(* (FAITHFULLY_FLAT_MODULE_TENSOR_ZERO): the flat map (r x) (x) M -> N (x) M *)
(* is injective and zero on the pure tensors (c x) (x) y, so the cyclic      *)
(* submodule r x is 0. Hence jS INTER r = j for a faithfully flat h: r -> s  *)
(* and an ideal j (FAITHFULLY_FLAT_ALGEBRA_CONTRACTION): with u = 1 + j in   *)
(* r/j, (a + j) (x) y = u (x) h(a)y, and u (x) t = 0 for t IN jS, since jS   *)
(* lies in the kernel of t |-> u (x) t.                                      *)
(* ------------------------------------------------------------------------- *)

let FAITHFULLY_FLAT_MODULE_TENSOR_ZERO = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) x.
        faithfully_flat_module r M /\ module r M /\ module r N /\
        x IN group_carrier(FST N) /\
        (!y. y IN group_carrier(FST M)
             ==> module_tensor r (N,M) x y =
                 group_id(FST(tensor_module r (N,M))))
        ==> x = group_id(FST N)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`; `x:C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [faithfully_flat_module]) THEN
  SUBGOAL_THEN `submodule r (H:C group,f:A->C->C) (module_span r (H,f) {x})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [submodule]) THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((subgroup_generated (H:C group) (module_span r (H,f:A->C->C) {x:C}),f),
      (H,f)) (\x:C. x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`;
                   `module_span r (H:C group,f:A->C->C) {x}`]
      MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
    SIMP_TAC[module_monomorphism; FST; SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (H:C group) (module_span r (H,f:A->C->C) {x:C}),f)`;
    `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
    `(G:B group,e:A->B->B)`; `\x:C. x`; `\z:B. z`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; MODULE_HOMOMORPHISM_ID; FST] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module (r:A ring)
          ((subgroup_generated (H:C group) (module_span r (H,f:A->C->C) {x:C}),
            f),
           (G:B group,e:A->B->B))))
        ==> tensor_module_map r
             ((subgroup_generated H (module_span r (H,f) {x}),f),(G,e))
             ((H,f),(G,e)) (\x:C. x) (\z:B. z) w =
            group_id(FST(tensor_module r ((H,f),(G,e))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `(subgroup_generated (H:C group) (module_span r (H,f:A->C->C) {x:C}),f)`;
      `(G:B group,e:A->B->B)`;
      `tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B))`;
      `tensor_module_map r
        ((subgroup_generated (H:C group) (module_span r (H,f:A->C->C) {x:C}),
          f),
         (G:B group,e:A->B->B))
        ((H,f),(G,e)) (\x:C. x) (\z:B. z)`;
      `\w:(C#B->A)->bool.
         group_id(FST(tensor_module r ((H:C group,f:A->C->C),
                                      (G:B group,e:A->B->B))))`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; FST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_ZERO THEN
      REWRITE_TAC[MODULE_TENSOR_MODULE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:C`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `(z:C) IN group_carrier
        (subgroup_generated H (module_span r (H,f:A->C->C) {x:C}))` THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; MODULE_SPAN_SING] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`;
                   `(G:B group,e:A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `FST(tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B)))`;
      `SND(tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B)))`]
     MODULE_SMUL_ID) THEN
    ASM_SIMP_TAC[PAIR; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `trivial_group(FST(tensor_module (r:A ring)
      ((subgroup_generated (H:C group) (module_span r (H,f:A->C->C) {x:C}),f),
       (G:B group,e:A->B->B))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `(H:C group,f:A->C->C)`;
                   `module_span r (H:C group,f:A->C->C) {x}`]
      FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE) THEN
    ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; FST; SND] THEN STRIP_TAC THEN
    REWRITE_TAC[trivial_group] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:Z. x IN s ==> x = a) /\ a IN s ==> s = {a}`) THEN
    REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(subgroup_generated (H:C group)
                    (module_span r (H,f:A->C->C) {x:C}),f)`]
    FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; FST] THEN
  ASM_SIMP_TAC[trivial_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `{x:C}`]
    MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN SET_TAC[]);;

let FAITHFULLY_FLAT_ALGEBRA_CONTRACTION = prove
 (`!r s (h:A->B) j.
        faithfully_flat_algebra (r,s) h /\ ring_ideal r j
        ==> {a | a IN ring_carrier r /\
                 h a IN module_ideal_product r (algebra_module (r,s) h) j
                                              (ring_carrier s)} = j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[faithfully_flat_algebra] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `j:A->bool`]
    RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_INC THEN ASM_REWRITE_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_module]) THEN
  REWRITE_TAC[algebra_module] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:A->bool) subgroup_of ring_additive_group r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_mul r:A->A->A`] THEN
    ASM_REWRITE_TAC[GSYM ring_module; SUBMODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:A->bool) normal_subgroup_of ring_additive_group r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier r
        ==> right_coset (ring_additive_group r) j b IN
            group_carrier(FST(quotient_module (ring_module r) (j:A->bool)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(FST(quotient_module (ring_module r) (j:A->bool))) = j`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b y. b IN ring_carrier r /\ y IN ring_carrier s
          ==> module_tensor r (quotient_module (ring_module r) j,
                               (ring_additive_group s,
                                (\a x. ring_mul s ((h:A->B) a) x)))
                (right_coset (ring_additive_group r) j b) y =
              module_tensor r (quotient_module (ring_module r) j,
                               (ring_additive_group s,
                                (\a x. ring_mul s (h a) x)))
                (right_coset (ring_additive_group r) j (ring_1 r))
                (ring_mul s (h b) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `right_coset (ring_additive_group r) j (b:A) =
      SND(quotient_module (ring_module r) j) b
         (right_coset (ring_additive_group r) j (ring_1 r))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_module; quotient_module; SND] THEN
      MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                     `ring_mul r:A->A->A`; `j:A->bool`]
        QUOTIENT_MODULE_SMUL) THEN
      REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
      ASM_REWRITE_TAC[SUBMODULE_RING_MODULE] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_1; RING_MUL_RID;
                                       RING_ADDITIVE_GROUP]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_module (ring_module r) (j:A->bool)`;
                   `(ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))`]
      MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_RING_MODULE;
                 SUBMODULE_RING_MODULE; FST; SND; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_1]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r
      (ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x)) j
      (ring_carrier s) SUBSET
    group_kernel
     (ring_additive_group s,
      FST(tensor_module r (quotient_module (ring_module r) j,
                           (ring_additive_group s,(\a x. ring_mul s (h a) x)))))
     (\t. module_tensor r (quotient_module (ring_module r) j,
                           (ring_additive_group s,(\a x. ring_mul s (h a) x)))
            (right_coset (ring_additive_group r) j (ring_1 r)) t)`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `ring_additive_group s:B group`;
        `\a x. ring_mul s ((h:A->B) a) x`;
        `FST(tensor_module r (quotient_module (ring_module r) (j:A->bool),
              (ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))))`;
        `SND(tensor_module r (quotient_module (ring_module r) (j:A->bool),
              (ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))))`;
        `\t. module_tensor r (quotient_module (ring_module r) (j:A->bool),
              (ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x)))
              (right_coset (ring_additive_group r) j (ring_1 r)) t`]
       SUBMODULE_GROUP_KERNEL) THEN
      REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `quotient_module (ring_module r) (j:A->bool)`;
                     `(ring_additive_group s,
                       (\a x. ring_mul s ((h:A->B) a) x))`]
        MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
      ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_RING_MODULE;
                   SUBMODULE_RING_MODULE] THEN
      REWRITE_TAC[ETA_AX] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_1];
      REWRITE_TAC[group_kernel; IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
      MAP_EVERY X_GEN_TAC [`i:A`; `t:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`i:A`; `t:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL [`ring_additive_group r:A group`; `j:A->bool`; `i:A`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `quotient_module (ring_module r) (j:A->bool)`;
                     `(ring_additive_group s,
                       (\a x. ring_mul s ((h:A->B) a) x))`]
        MODULE_TENSOR_ZERO_GEN) THEN
      ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_RING_MODULE;
                   SUBMODULE_RING_MODULE; FST; RING_ADDITIVE_GROUP]];
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))`;
    `quotient_module (ring_module r) (j:A->bool)`;
    `right_coset (ring_additive_group r) j (a:A)`]
   FAITHFULLY_FLAT_MODULE_TENSOR_ZERO) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_RING_MODULE;
               SUBMODULE_RING_MODULE; RIGHT_COSET_EQ_SUBGROUP;
               RING_ADDITIVE_GROUP; FST] THEN
  ANTS_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; RING_ADDITIVE_GROUP]] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul s ((h:A->B) a) y IN
    module_ideal_product r
      (ring_additive_group s,(\a x. ring_mul s (h a) x)) j (ring_carrier s)`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_RING_IDEAL_RMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Base change (Waterhouse 13.3). For an s-module P and a faithfully flat    *)
(* r-module M, P (x)_s (s (x)_r M) = 0 forces P = 0                          *)
(* (FAITHFULLY_FLAT_MODULE_BASE_CHANGE_TENSOR_TRIVIAL), since it is          *)
(* P (x)_r M by TENSOR_MODULE_BASE_CHANGE_CANCEL. With                       *)
(* FLAT_ALGEBRA_BASE_CHANGE and its right-hand form this gives: if r -> t is *)
(* faithfully flat then so is s -> s (x)_r t for every h: r -> s             *)
(* (FAITHFULLY_FLAT_ALGEBRA_BASE_CHANGE), and if r -> s is faithfully flat   *)
(* then so is w -> s (x)_r w (FAITHFULLY_FLAT_ALGEBRA_BASE_CHANGE_RIGHT).    *)
(* ------------------------------------------------------------------------- *)

let FAITHFULLY_FLAT_MODULE_BASE_CHANGE_TENSOR_TRIVIAL = prove
 (`!r s (h:A->B) (M:C group#(A->C->C)) (P:D group#(B->D->D)).
        ring_homomorphism(r,s) h /\ faithfully_flat_module r M /\
        module r M /\ module s P /\
        trivial_group(FST(tensor_module s (P,base_change_module (r,s) h M)))
        ==> trivial_group(FST P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:D group#(B->D->D)`;
                 `M:C group#(A->C->C)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `isomorphic_module s
     (tensor_module s (P:D group#(B->D->D),
                       base_change_module (r,s) (h:A->B) (M:C group#(A->C->C))),
      left_tensor_module (r,s) h (P,M))`
  MP_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY)] THEN
  ASM_REWRITE_TAC[left_tensor_module; FST] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:C group#(A->C->C)`;
                 `(FST P,\a. SND (P:D group#(B->D->D)) ((h:A->B) a))`]
    FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `FST(P:D group#(B->D->D))`;
                 `SND(P:D group#(B->D->D))`] MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[PAIR]);;

let FAITHFULLY_FLAT_ALGEBRA_BASE_CHANGE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ faithfully_flat_algebra (r,t) k
        ==> faithfully_flat_algebra (s,tensor_ring (r,s,t) (h,k))
                                    (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[faithfully_flat_algebra] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [faithfully_flat_module]) THEN
  SUBGOAL_THEN
   `flat_algebra (s,tensor_ring (r,s,t) (h,k))
                 (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))`
  MP_TAC THENL
   [MATCH_MP_TAC FLAT_ALGEBRA_BASE_CHANGE THEN ASM_REWRITE_TAC[flat_algebra];
    REWRITE_TAC[flat_algebra] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`s:B ring`;
    `algebra_module (s,tensor_ring (r,s,t) (h,k))
       (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))`]
   FAITHFULLY_FLAT_MODULE_EQ_TENSOR_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `N:(B->bool)group#(B->(B->bool)->(B->bool))` THEN STRIP_TAC THEN
  MATCH_MP_TAC FAITHFULLY_FLAT_MODULE_BASE_CHANGE_TENSOR_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`;
    `algebra_module (r:A ring,t:C ring) (k:A->C)`] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  UNDISCH_TAC
   `trivial_group(FST(tensor_module s
      (N:(B->bool)group#(B->(B->bool)->(B->bool)),
       algebra_module (s,tensor_ring (r,s,t) (h,k))
         (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)))))` THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_TRIVIALITY THEN EXISTS_TAC `s:B ring` THEN
  MATCH_MP_TAC ISOMORPHIC_TENSOR_MODULE THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_REFL; MODULE_ALGEBRA_MODULE;
               MODULE_BASE_CHANGE_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  EXISTS_TAC `\z:(B#C->A)->bool. z` THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING]);;

let FAITHFULLY_FLAT_ALGEBRA_BASE_CHANGE_RIGHT = prove
 (`!r s w (h:A->B) (u:A->D).
        faithfully_flat_algebra (r,s) h /\ ring_homomorphism(r,w) u
        ==> faithfully_flat_algebra (w,tensor_ring (r,s,w) (h,u))
                                    (tensor_ring_inr (r,s,w) (h,u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[faithfully_flat_algebra] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [faithfully_flat_module]) THEN
  SUBGOAL_THEN
   `flat_algebra (w,tensor_ring (r,s,w) (h,u))
                 (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D))`
  MP_TAC THENL
   [MATCH_MP_TAC FLAT_ALGEBRA_BASE_CHANGE_RIGHT THEN
    ASM_REWRITE_TAC[flat_algebra];
    REWRITE_TAC[flat_algebra] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`w:D ring`;
    `algebra_module (w,tensor_ring (r,s,w) (h,u))
       (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D))`]
   FAITHFULLY_FLAT_MODULE_EQ_TENSOR_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `N:(D->bool)group#(D->(D->bool)->(D->bool))` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `algebra_module (r:A ring,s:B ring) (h:A->B)`;
    `N:(D->bool)group#(D->(D->bool)->(D->bool))`]
   FAITHFULLY_FLAT_MODULE_BASE_CHANGE_TENSOR_TRIVIAL) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  UNDISCH_TAC
   `trivial_group(FST(tensor_module w
      (N:(D->bool)group#(D->(D->bool)->(D->bool)),
       algebra_module (w,tensor_ring (r,s,w) (h,u))
         (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h:A->B,u:A->D)))))` THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_TRIVIALITY THEN EXISTS_TAC `w:D ring` THEN
  MATCH_MP_TAC ISOMORPHIC_TENSOR_MODULE THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_REFL; MODULE_ALGEBRA_MODULE;
               MODULE_BASE_CHANGE_MODULE;
               ISOMORPHIC_MODULE_BASE_CHANGE_TENSOR_RING_RIGHT]);;

(* ------------------------------------------------------------------------- *)
(* Cancellation, a converse to the transitivity in Waterhouse 13.3. For      *)
(* h: r -> s and g: s -> t with g faithfully flat: if g o h is flat then so  *)
(* is h (FLAT_ALGEBRA_FAITHFULLY_FLAT_CANCEL), and if g o h is faithfully    *)
(* flat then so is h (FAITHFULLY_FLAT_ALGEBRA_CANCEL). For an injection      *)
(* u: N' -> N of r-modules, t (x)_s (s (x)_r u) is t (x)_r u under           *)
(* TENSOR_MODULE_BASE_CHANGE_CANCEL, which is injective as t is flat over r; *)
(* so s (x)_r u is injective, since t reflects injectivity over s. If mS = s *)
(* for a maximal ideal m of r, then 1 = g(1) lies in mT.                     *)
(* ------------------------------------------------------------------------- *)

let FLAT_ALGEBRA_FAITHFULLY_FLAT_CANCEL = prove
 (`!r s t (h:A->B) (g:B->C).
        ring_homomorphism(r,s) h /\ faithfully_flat_algebra (s,t) g /\
        flat_algebra (r,t) (g o h)
        ==> flat_algebra (r,s) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[faithfully_flat_algebra; flat_algebra] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,s:B ring) (h:A->B)) /\
                module s (algebra_module (s:B ring,t:C ring) (g:B->C))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `flat_module r (FST(algebra_module (s:B ring,t:C ring) (g:B->C)),
                   \a. SND(algebra_module (s,t) g) ((h:A->B) a)) /\
    module r (FST(algebra_module (s:B ring,t:C ring) (g:B->C)),
              \a. SND(algebra_module (s,t) g) ((h:A->B) a))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(FST(algebra_module (s:B ring,t:C ring) (g:B->C)),
       \a. SND(algebra_module (s,t) g) ((h:A->B) a)) =
      algebra_module (r:A ring,t) (g o h)`
    SUBST1_TAC THENL
     [REWRITE_TAC[algebra_module; o_THM; FST; SND];
      ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]];
    ALL_TAC] THEN
  ABBREV_TAC `P = algebra_module (s:B ring,t:C ring) (g:B->C)` THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) (h:A->B)`]
    FLAT_MODULE_EQ_TENSOR_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `u:A->A`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `N:A group#(A->A->A)`;
                 `algebra_module (r:A ring,s:B ring) (h:A->B)`; `u:A->A`]
    MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `FST(N':A group#(A->A->A))`; `SND(N':A group#(A->A->A))`;
                 `FST(N:A group#(A->A->A))`; `SND(N:A group#(A->A->A))`;
                 `u:A->A`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[PAIR; base_change_map] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!p. p IN group_carrier(FST N')
         ==> (u:A->A) p IN group_carrier(FST(N:A group#(A->A->A)))) /\
    (!n. n IN group_carrier(FST N')
         ==> module_tensor r (algebra_module (r,s) h,N') (ring_1 s) n IN
             group_carrier(FST(tensor_module r
              (algebra_module (r:A ring,s:B ring) (h:A->B),
               N':A group#(A->A->A))))) /\
    (!n. n IN group_carrier(FST N)
         ==> module_tensor r (algebra_module (r,s) h,N) (ring_1 s) n IN
             group_carrier(FST(tensor_module r
              (algebra_module (r:A ring,s:B ring) (h:A->B),
               N:A group#(A->A->A)))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> concl th =
         `module_homomorphism r (N':A group#(A->A->A),N) (u:A->A)`)) THEN
      SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) (h:A->B)`;
                     `N':A group#(A->A->A)`] MODULE_TENSOR_BILINEAR_GEN) THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_1];
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) (h:A->B)`;
                     `N:A group#(A->A->A)`] MODULE_TENSOR_BILINEAR_GEN) THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_1]];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = tensor_module_map r
         (algebra_module (r:A ring,s:B ring) (h:A->B),N':A group#(A->A->A))
         (algebra_module (r,s) h,N:A group#(A->A->A)) (\c:B. c) (u:A->A)` THEN
  SUBGOAL_THEN
   `module_monomorphism s
     (base_change_module (r,s) (h:A->B) (N':A group#(A->A->A)),
      base_change_module (r,s) h (N:A group#(A->A->A)))
     (w:((B#A->A)->bool)->((B#A->A)->bool))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN; BASE_CHANGE_MODULE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) (h:A->B)`;
                   `N':A group#(A->A->A)`;
                   `algebra_module (r:A ring,s:B ring) (h:A->B)`;
                   `N:A group#(A->A->A)`; `\c:B. c`; `u:A->A`]
      TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID]] THEN
  MATCH_MP_TAC(ISPECL
   [`s:B ring`; `P:C group#(B->C->C)`;
    `base_change_module (r,s) (h:A->B) (N':A group#(A->A->A))`;
    `base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))`;
    `w:((B#A->A)->bool)->((B#A->A)->bool)`]
   FAITHFULLY_FLAT_MODULE_REFLECTS_MONOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `base_change_module (r,s) (h:A->B) (N':A group#(A->A->A))`;
    `base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))`;
    `P:C group#(B->C->C)`; `w:((B#A->A)->bool)->((B#A->A)->bool)`]
   MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:C group#(B->C->C)`;
                 `N':A group#(A->A->A)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`
   (X_CHOOSE_THEN `g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:C group#(B->C->C)`;
                 `N:A group#(A->A->A)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f2:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`
   (X_CHOOSE_THEN `g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`s:B ring`; `P:C group#(B->C->C)`;
    `base_change_module (r,s) (h:A->B) (N':A group#(A->A->A))`;
    `P:C group#(B->C->C)`;
    `base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))`;
    `\z:C. z`; `w:((B#A->A)->bool)->((B#A->A)->bool)`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a))`;
                 `N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`]
    FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a))`;
                 `N':A group#(A->A->A)`;
                 `(FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a))`;
                 `N:A group#(A->A->A)`; `\z:C. z`; `u:A->A`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN REWRITE_TAC[FST] THEN STRIP_TAC THEN
  ABBREV_TAC
   `W = tensor_module_map s
         (P:C group#(B->C->C),base_change_module (r,s) (h:A->B) N')
         (P,base_change_module (r,s) h (N:A group#(A->A->A))) (\z:C. z)
         (w:((B#A->A)->bool)->((B#A->A)->bool))` THEN
  ABBREV_TAC
   `V = tensor_module_map r
         ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
          N':A group#(A->A->A))
         ((FST P,\a. SND P (h a)),N:A group#(A->A->A)) (\z:C. z) (u:A->A)` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
                       N':A group#(A->A->A)),
      (FST(tensor_module s (P,base_change_module (r,s) h N')),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N')) (h a)))
     (g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) /\
    module_homomorphism r
     ((FST(tensor_module s (P,base_change_module (r,s) h N')),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N')) (h a)),
      (FST(tensor_module s (P,base_change_module (r,s) h
                              (N:A group#(A->A->A)))),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N)) (h a)))
     (W:((C#((B#A->A)->bool)->B)->bool)->((C#((B#A->A)->bool)->B)->bool)) /\
    module_homomorphism r
     (tensor_module r ((FST P,\a. SND P (h a)),N),
      (FST(tensor_module s (P,base_change_module (r,s) h N)),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N)) (h a)))
     (g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `s:B ring` THEN REWRITE_TAC[ETA_AX; PAIR] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(tensor_module r
              ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
               N':A group#(A->A->A))))
        ==> (W:((C#((B#A->A)->bool)->B)->bool)->((C#((B#A->A)->bool)->B)->bool))
             ((g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) x) =
            (g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool))
             ((V:((C#A->A)->bool)->((C#A->A)->bool)) x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC
     `(FST(tensor_module s (P:C group#(B->C->C),
            base_change_module (r,s) (h:A->B) (N:A group#(A->A->A)))),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N)) (h a))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `h:A->B`;
        `FST(tensor_module s (P:C group#(B->C->C),
              base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))))`;
        `SND(tensor_module s (P:C group#(B->C->C),
              base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))))`]
       MODULE_RESTRICT_SCALARS) THEN
      ASM_SIMP_TAC[PAIR; MODULE_TENSOR_MODULE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `(FST(tensor_module s (P:C group#(B->C->C),
              base_change_module (r,s) (h:A->B) (N':A group#(A->A->A)))),
         \a. SND(tensor_module s (P,base_change_module (r,s) h N')) (h a))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
                         N:A group#(A->A->A))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["W"; "V"] THEN ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(tensor_module r
              ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
               N':A group#(A->A->A))))
        ==> (V:((C#A->A)->bool)->((C#A->A)->bool)) y IN
            group_carrier(FST(tensor_module r
              ((FST P,\a. SND P (h a)),N:A group#(A->A->A))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) =
                       `V:((C#A->A)->bool)->((C#A->A)->bool)`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s
              (P:C group#(B->C->C),
               base_change_module (r,s) (h:A->B) (N':A group#(A->A->A)))))
        ==> (f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)) z IN
            group_carrier(FST(tensor_module r ((FST P,\a. SND P (h a)),N'))) /\
            (W:((C#((B#A->A)->bool)->B)->bool)->((C#((B#A->A)->bool)->B)->bool))
             z =
            (g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool))
             ((V:((C#A->A)->bool)->((C#A->A)->bool)) (f1 z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(C#((B#A->A)->bool)->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
        check (fun th -> rand(concl th) =
          `f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`)) THEN
      REWRITE_TAC[left_tensor_module; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `(f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)) z` o
        check (fun th -> is_forall(concl th) &&
          free_in `g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`
                  (concl th) &&
          free_in `g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`
                  (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`z1:(C#((B#A->A)->bool)->B)->bool`; `z2:(C#((B#A->A)->bool)->B)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)) z1 IN
    group_carrier(FST(tensor_module r
     ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
      N':A group#(A->A->A)))) /\
    f1 z2 IN group_carrier(FST(tensor_module r ((FST P,\a. SND P (h a)),N'))) /\
    (W:((C#((B#A->A)->bool)->B)->bool)->((C#((B#A->A)->bool)->B)->bool)) z1 =
    (g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool))
     ((V:((C#A->A)->bool)->((C#A->A)->bool)) (f1 z1)) /\
    W z2 = g2(V(f1 z2))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `(W:((C#((B#A->A)->bool)->B)->bool)->((C#((B#A->A)->bool)->B)->bool)) z1 =
    W z2` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    AP_TERM `f2:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)) z1 = f1 z2`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
      check (fun th -> rand(concl th) =
                       `V:((C#A->A)->bool)->((C#A->A)->bool)`)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o
      AP_TERM `g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`) THEN
    ASM_SIMP_TAC[]]);;

let FAITHFULLY_FLAT_ALGEBRA_CANCEL = prove
 (`!r s t (h:A->B) (g:B->C).
        ring_homomorphism(r,s) h /\ faithfully_flat_algebra (s,t) g /\
        faithfully_flat_algebra (r,t) (g o h)
        ==> faithfully_flat_algebra (r,s) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,t) (g:B->C) /\
    ring_homomorphism(r,t) ((g:B->C) o (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[faithfully_flat_algebra]; ALL_TAC] THEN
  REWRITE_TAC[FAITHFULLY_FLAT_ALGEBRA] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FLAT_ALGEBRA_FAITHFULLY_FLAT_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`t:C ring`; `g:B->C`] THEN
    ASM_REWRITE_TAC[flat_algebra] THEN
    UNDISCH_TAC `faithfully_flat_algebra (r,t) ((g:B->C) o (h:A->B))` THEN
    SIMP_TAC[faithfully_flat_algebra; faithfully_flat_module];
    ALL_TAC] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `m:A->bool` o CONJUNCT2 o
    GEN_REWRITE_RULE I [FAITHFULLY_FLAT_ALGEBRA] o
    check (fun th -> concl th =
      `faithfully_flat_algebra (r,t) ((g:B->C) o (h:A->B))`)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`; `m:A->bool`]
    RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_IDEAL_EQ_CARRIER] THEN
  SUBGOAL_THEN
   `module_ideal_product r (algebra_module (r,s) (h:A->B)) m (ring_carrier s)
    SUBSET {x | x IN ring_carrier s /\
                (g:B->C) x IN
                module_ideal_product r (algebra_module (r,t) (g o h)) m
                                     (ring_carrier t)}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `t:C ring` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
        MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (h:A->B)`;
                       `m:A->bool`; `a:A`]
          MODULE_IDEAL_PRODUCT_ALGEBRA_INC) THEN
        ASM_REWRITE_TAC[o_THM]]];
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 s:B`) THEN ASM_SIMP_TAC[RING_1] THEN
    MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Localization properties (Waterhouse 13.2): if f_1, ..., f_n generate the  *)
(* unit ideal, then the product of the localizations r_{f_i} is a faithfully *)
(* flat r-algebra (FAITHFULLY_FLAT_ALGEBRA_PRODUCT_LOCALIZATION). The        *)
(* algebra module of a product_ring is the product of the algebra modules    *)
(* (ALGEBRA_MODULE_PRODUCT_RING, modules.ml), so flatness comes from         *)
(* FLAT_MODULE_LOCALIZATION and FLAT_MODULE_PRODUCT_MODULE                   *)
(* (localization.ml). For a maximal ideal m some f_i lies outside m, so m    *)
(* misses the powers of f_i and m r_{f_i} is proper                          *)
(* (MODULE_IDEAL_PRODUCT_LOCALIZATION_PROPER, localization.ml); then         *)
(* mP != P, since the projection onto r_{f_i} would carry 1 into m r_{f_i}.  *)
(* ------------------------------------------------------------------------- *)

let FAITHFULLY_FLAT_ALGEBRA_PRODUCT_LOCALIZATION = prove
 (`!r k (f:K->A).
        FINITE k /\ (!i. i IN k ==> f i IN ring_carrier r) /\
        ideal_generated r (IMAGE f k) = ring_carrier r
        ==> faithfully_flat_algebra
             (r,product_ring k
                 (\i. ring_localization r {ring_pow r (f i) n | n IN (:num)}))
             (\x. RESTRICTION k
                   (\i. ring_fractionate r {ring_pow r (f i) n | n IN (:num)}
                                          x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k ==> ring_multsys r {ring_pow r ((f:K->A) i) n | n IN (:num)}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MULTSYS_POWERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (r,product_ring k
         (\i. ring_localization r {ring_pow r ((f:K->A) i) n | n IN (:num)}))
     (\x. RESTRICTION k
           (\i. ring_fractionate r {ring_pow r (f i) n | n IN (:num)} x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; ETA_AX; RING_HOMOMORPHISM_FRACTIONATE]];
    ALL_TAC] THEN
  REWRITE_TAC[FAITHFULLY_FLAT_ALGEBRA] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[flat_algebra] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:K->bool`;
      `\i. ring_localization r {ring_pow r ((f:K->A) i) n | n IN (:num)}`;
      `\i. ring_fractionate r {ring_pow r ((f:K->A) i) n | n IN (:num)}`]
     ALGEBRA_MODULE_PRODUCT_RING) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FLAT_MODULE_PRODUCT_MODULE THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_FRACTIONATE;
                 FLAT_MODULE_LOCALIZATION];
    ALL_TAC] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?i. i IN k /\ ~((f:K->A) i IN m)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `IMAGE (f:K->A) k`]
      IDEAL_GENERATED_MINIMAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[proper_ideal; PSUBSET] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{ring_pow r ((f:K->A) i) n | n IN (:num)}`;
                 `m:A->bool`] MODULE_IDEAL_PRODUCT_LOCALIZATION_PROPER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    REWRITE_TAC[SET_RULE
     `(s:A->bool) INTER t = {} <=> !x. x IN t ==> ~(x IN s)`] THEN
    REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN
    ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL; MAXIMAL_IMP_PRIME_IDEAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r {ring_pow r ((f:K->A) i) n | n IN (:num)}`;
    `ring_fractionate r {ring_pow r ((f:K->A) i) n | n IN (:num)}`;
    `m:A->bool`] RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RING_IDEAL_EQ_CARRIER] THEN
  SUBGOAL_THEN
   `module_ideal_product r
     (algebra_module
       (r,product_ring k
           (\i. ring_localization r {ring_pow r ((f:K->A) i) n | n IN (:num)}))
       (\x. RESTRICTION k
             (\i. ring_fractionate r {ring_pow r (f i) n | n IN (:num)} x)))
     m (ring_carrier(product_ring k
           (\i. ring_localization r {ring_pow r (f i) n | n IN (:num)}))) SUBSET
    {x | x IN ring_carrier(product_ring k
                (\i. ring_localization r {ring_pow r (f i) n | n IN (:num)})) /\
         x i IN
         module_ideal_product r
          (algebra_module
            (r,ring_localization r {ring_pow r (f i) n | n IN (:num)})
            (ring_fractionate r {ring_pow r (f i) n | n IN (:num)}))
          m (ring_carrier
              (ring_localization r {ring_pow r (f i) n | n IN (:num)}))}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC
       `ring_localization r {ring_pow r ((f:K->A) i) n | n IN (:num)}` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`\i. ring_localization r {ring_pow r ((f:K->A) i) n | n IN (:num)}`;
        `k:K->bool`; `i:K`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        X_GEN_TAC `j:K` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN
        ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        ASM_REWRITE_TAC[RESTRICTION] THEN
        MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_INC THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; MAXIMAL_IMP_RING_IDEAL]]];
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_1(product_ring k
       (\i. ring_localization r
              {ring_pow r ((f:K->A) i) n | n IN (:num)}))`) THEN
    REWRITE_TAC[RING_1] THEN REWRITE_TAC[PRODUCT_RING] THEN
    ASM_REWRITE_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Descent along faithfully flat algebras. For a faithfully flat h: r -> s,  *)
(* S = algebra_module (r,s) h                                                *)
(* and an r-module M, the map M -> S (x) M, m |-> 1 (x) m, is injective and  *)
(* its image is the equalizer of the two maps S (x) M -> S (x) (S (x) M)     *)
(* sending t to 1 (x) t and c (x) m to c (x) (1 (x) m) (Waterhouse 13.1):    *)
(* the sequence 0 -> M -> S (x) M => S (x) S (x) M is exact, which is the    *)
(* first step of faithfully flat descent.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The equalizer (Waterhouse 13.1, second theorem, p. 104). The equalizer of *)
(* two module homomorphisms is a submodule (SUBMODULE_EQUALIZER). For an     *)
(* r-module N, multiplication is an s-linear map from the base change of S   *)
(* (x) N to the base change of N, c (x) z |-> c z                            *)
(* (BASE_CHANGE_MODULE_COUNIT), Waterhouse's "map back". Let T = S (x) M,    *)
(* let d1 and d2 be the two maps T -> S (x) T, d1 t = 1 (x) t and d2 = S (x) *)
(* (m |-> 1 (x) m), and let E be their equalizer, which contains the image   *)
(* of M. Since S is flat, S (x) E is the equalizer of S (x) d1 and S (x) d2  *)
(* inside S (x) T. The map back sends (S (x) d1)(u) to u and (S (x) d2)(u)   *)
(* to d2(c(u)), where c: S (x) T -> T is multiplication; so every element of *)
(* S (x) E comes from S (x) M, hence S (x) (E/M) = 0, so E/M = 0 by faithful *)
(* flatness (FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL), and E is the image of M *)
(* (FAITHFULLY_FLAT_ALGEBRA_EQUALIZER).                                      *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MODULE_COUNIT = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M
        ==> ?mu. module_homomorphism s
                  (base_change_module (r,s) h
                    (tensor_module r (algebra_module (r,s) h,M)),
                   base_change_module (r,s) h M) mu /\
                 !c z. c IN ring_carrier s /\
                       z IN group_carrier
                              (FST(tensor_module r (algebra_module (r,s) h,M)))
                       ==> mu(module_tensor r
                                (algebra_module (r,s) h,
                                 tensor_module r (algebra_module (r,s) h,M))
                                c z) =
                           SND(base_change_module (r,s) h M) c z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(tensor_module r (algebra_module (r,s) (h:A->C),
                          M:B group#(A->B->B)))`;
    `SND(tensor_module r (algebra_module (r,s) (h:A->C),
                          M:B group#(A->B->B)))`;
    `FST(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`;
    `SND(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`;
    `\x:((C#B)->A)->bool. x`] BASE_CHANGE_LIFT)) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_BASE_CHANGE_MODULE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; BASE_CHANGE_MODULE] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC BASE_CHANGE_MODULE_RESTRICT THEN
    ASM_REWRITE_TAC[BASE_CHANGE_MODULE];
    STRIP_TAC THEN EXISTS_TAC
     `tensor_lift r (algebra_module (r,s) (h:A->C),
                     tensor_module r (algebra_module (r,s) h,
                                      M:B group#(A->B->B)))
        (FST(base_change_module (r,s) h M),
         \a. SND(base_change_module (r,s) h M) (h a))
        (\c x. SND(base_change_module (r,s) h M) c x)` THEN
    ASM_SIMP_TAC[]]);;

let FAITHFULLY_FLAT_ALGEBRA_EQUALIZER = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        faithfully_flat_algebra (r,s) h /\ module r M
        ==> IMAGE (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                  (group_carrier(FST M)) =
            {t | t IN group_carrier(FST(tensor_module r
                        (algebra_module (r,s) h,M))) /\
                 module_tensor r (algebra_module (r,s) h,
                                  tensor_module r (algebra_module (r,s) h,M))
                   (ring_1 s) t =
                 tensor_module_map r (algebra_module (r,s) h,M)
                   (algebra_module (r,s) h,
                    tensor_module r (algebra_module (r,s) h,M))
                   (\c. c)
                   (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                   t}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[faithfully_flat_algebra] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [faithfully_flat_module]) THEN
  SUBGOAL_THEN `ring_1 s IN group_carrier(FST(algebra_module (r,s) (h:A->C)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `M:B group#(A->B->B)`] MODULE_BILINEAR_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[MODULE_BILINEAR_ALT] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 s:C` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `tensor_module r (algebra_module (r,s) (h:A->C),
                                   M:B group#(A->B->B))`]
    MODULE_BILINEAR_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[MODULE_BILINEAR_ALT; MODULE_TENSOR_MODULE] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 s:C` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `M:B group#(A->B->B)`; `algebra_module (r,s) (h:A->C)`;
                 `tensor_module r (algebra_module (r,s) (h:A->C),
                                   M:B group#(A->B->B))`;
                 `\c:C. c`;
                 `module_tensor r (algebra_module (r,s) (h:A->C),
                                   M:B group#(A->B->B)) (ring_1 s)`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  STRIP_TAC THEN
  ABBREV_TAC `S = algebra_module (r,s) (h:A->C)` THEN
  ABBREV_TAC
   `T' = tensor_module r (S:C group#(A->C->C),M:B group#(A->B->B))` THEN
  ABBREV_TAC `io = module_tensor r (S:C group#(A->C->C),M:B group#(A->B->B))
                     (ring_1 s)` THEN
  ABBREV_TAC
   `d1 = module_tensor r (S:C group#(A->C->C),
                          T':(((C#B)->A)->bool)group#
                             (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
                       (ring_1 s)` THEN
  ABBREV_TAC
   `d2 = tensor_module_map r (S:C group#(A->C->C),M:B group#(A->B->B))
           (S,T':(((C#B)->A)->bool)group#
                 (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
           (\c:C. c) (io:B->(((C#B)->A)->bool))` THEN
  SUBGOAL_THEN `module r (T':(((C#B)->A)->bool)group#
                             (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`
  ASSUME_TAC THENL [EXPAND_TAC "T'" THEN REWRITE_TAC[MODULE_TENSOR_MODULE];
                    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `io:B->(((C#B)->A)->bool)`)) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "io" THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`]
    BASE_CHANGE_MODULE_COUNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `muT:(((C#(((C#B)->A)->bool))->A)->bool)->(((C#B)->A)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "muT"))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `T':(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`]
    BASE_CHANGE_MODULE_COUNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `muU:(((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool)->
        (((C#(((C#B)->A)->bool))->A)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "muU"))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `T':(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`]
    MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `FST(T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `SND(T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `io:B->(((C#B)->A)->bool)`] BASE_CHANGE_MAP)) THEN
  ASM_REWRITE_TAC[base_change_map] THEN STRIP_TAC THEN
  ABBREV_TAC
   `U = tensor_module r (S:C group#(A->C->C),
                         T':(((C#B)->A)->bool)group#
                            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))` THEN
  SUBGOAL_THEN
   `module r (U:(((C#(((C#B)->A)->bool))->A)->bool)group#
               (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                   (((C#(((C#B)->A)->bool))->A)->bool)))`
  ASSUME_TAC THENL [EXPAND_TAC "U" THEN REWRITE_TAC[MODULE_TENSOR_MODULE];
                    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `SND(T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `FST(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
           (A->(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool)))`;
    `SND(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
           (A->(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool)))`;
    `d1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)`]
   BASE_CHANGE_MAP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `SND(T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `FST(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
           (A->(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool)))`;
    `SND(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
           (A->(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool)))`;
    `d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)`]
   BASE_CHANGE_MAP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `e1 = base_change_map (r,s) (h:A->C)
          (T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)),
           U:(((C#(((C#B)->A)->bool))->A)->bool)group#
             (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                 (((C#(((C#B)->A)->bool))->A)->bool))) d1` THEN
  ABBREV_TAC
   `e2 = base_change_map (r,s) (h:A->C)
          (T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)),
           U:(((C#(((C#B)->A)->bool))->A)->bool)group#
             (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                 (((C#(((C#B)->A)->bool))->A)->bool))) d2` THEN
  SUBGOAL_THEN
   `FST(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))) =
    FST(T':(((C#B)->A)->bool)group#
           (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))) /\
    FST(base_change_module (r,s) (h:A->C) T') =
    FST(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
          (A->(((C#(((C#B)->A)->bool))->A)->bool)->
              (((C#(((C#B)->A)->bool))->A)->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BASE_CHANGE_MODULE]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`s:C ring`;
    `FST(base_change_module (r,s) (h:A->C)
          (T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`;
    `SND(base_change_module (r,s) (h:A->C)
          (T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`]
   MODULE_1_SMUL)) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`s:C ring`;
    `FST(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`;
    `SND(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`]
   MODULE_1_SMUL)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(FST(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
                                  (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                                      (((C#(((C#B)->A)->bool))->A)->bool))))
        ==> muU((e1:(((C#(((C#B)->A)->bool))->A)->bool)->
                    (((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool)) u) =
            u`
  (LABEL_TAC "A") THENL
   [MP_TAC(BETA_RULE(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`;
      `FST(T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
      `SND(T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
      `FST(base_change_module (r,s) (h:A->C)
            (T':(((C#B)->A)->bool)group#
                (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`;
      `SND(base_change_module (r,s) (h:A->C)
            (T':(((C#B)->A)->bool)group#
                (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`;
      `\u. (muU:(((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool))
             ((e1:(((C#(((C#B)->A)->bool))->A)->bool)->
                  (((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool)) u)`;
      `\u:((C#(((C#B)->A)->bool))->A)->bool. u`]
     BASE_CHANGE_MODULE_HOMOMORPHISM_EQ))) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
        EXISTS_TAC
         `base_change_module (r,s) (h:A->C)
           (U:(((C#(((C#B)->A)->bool))->A)->bool)group#
              (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                  (((C#(((C#B)->A)->bool))->A)->bool)))` THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `x:((C#B)->A)->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(d1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) x IN
          group_carrier(FST(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
             (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                 (((C#(((C#B)->A)->bool))->A)->bool))))`
        ASSUME_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
            check (fun th -> rand(concl th) =
              `d1:(((C#B)->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool)`)) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC
         `module_tensor r (S:C group#(A->C->C),
                           T':(((C#B)->A)->bool)group#
                              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
            (ring_1 s) = d1` THEN
        DISCH_THEN(fun th -> SUBST_ALL_TAC(SYM th)) THEN
        ASM_SIMP_TAC[RING_1]];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(FST(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
                                  (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                                      (((C#(((C#B)->A)->bool))->A)->bool))))
        ==> muU((e2:(((C#(((C#B)->A)->bool))->A)->bool)->
                    (((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool)) u) =
            (d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool))
              (muT u)`
  (LABEL_TAC "B") THENL
   [MP_TAC(BETA_RULE(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`;
      `FST(T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
      `SND(T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
      `FST(base_change_module (r,s) (h:A->C)
            (T':(((C#B)->A)->bool)group#
                (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`;
      `SND(base_change_module (r,s) (h:A->C)
            (T':(((C#B)->A)->bool)group#
                (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`;
      `\u. (muU:(((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool))
             ((e2:(((C#(((C#B)->A)->bool))->A)->bool)->
                  (((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool)) u)`;
      `\u. (d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool))
             ((muT:(((C#(((C#B)->A)->bool))->A)->bool)->(((C#B)->A)->bool))
              u)`]
     BASE_CHANGE_MODULE_HOMOMORPHISM_EQ))) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
        EXISTS_TAC
         `base_change_module (r,s) (h:A->C)
           (U:(((C#(((C#B)->A)->bool))->A)->bool)group#
              (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                  (((C#(((C#B)->A)->bool))->A)->bool)))` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
        EXISTS_TAC
         `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))` THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `x:((C#B)->A)->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) x IN
          group_carrier(FST(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
             (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                 (((C#(((C#B)->A)->bool))->A)->bool))))`
        ASSUME_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
            check (fun th -> rand(concl th) =
              `d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)` &&
              is_comb(rator(rator(concl th))) &&
              rand(rator(rator(concl th))) = `r:A ring`)) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC
         `module_tensor r (S:C group#(A->C->C),
                           T':(((C#B)->A)->bool)group#
                              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
            (ring_1 s) = d1` THEN
        DISCH_THEN(fun th -> SUBST_ALL_TAC(SYM th)) THEN
        ASM_SIMP_TAC[RING_1]];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tensor_module_map r
      (S:C group#(A->C->C),
       T':(((C#B)->A)->bool)group#
          (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
      (S,U:(((C#(((C#B)->A)->bool))->A)->bool)group#
           (A->(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool)))
      (\c:C. c) d1 = e1 /\
    tensor_module_map r (S,T') (S,U) (\c:C. c) d2 = e2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1"; "e2"] THEN
    REWRITE_TAC[base_change_map] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `S:C group#(A->C->C)`;
                 `T':(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `S:C group#(A->C->C)`;
                 `U:(((C#(((C#B)->A)->bool))->A)->bool)group#
                    (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                        (((C#(((C#B)->A)->bool))->A)->bool))`;
                 `\c:C. c`;
                 `d1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `S:C group#(A->C->C)`;
                 `T':(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `S:C group#(A->C->C)`;
                 `U:(((C#(((C#B)->A)->bool))->A)->bool)group#
                    (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                        (((C#(((C#B)->A)->bool))->A)->bool))`;
                 `\c:C. c`;
                 `d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ABBREV_TAC
   `E = {t | t IN group_carrier(FST(T':(((C#B)->A)->bool)group#
                                     (A->(((C#B)->A)->bool)->
                                         (((C#B)->A)->bool)))) /\
             (d1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) t =
             d2 t}` THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `T':(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `U:(((C#(((C#B)->A)->bool))->A)->bool)group#
                    (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                        (((C#(((C#B)->A)->bool))->A)->bool))`;
                 `d1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)`;
                 `d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)`]
    SUBMODULE_EQUALIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `SND(T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `E:(((C#B)->A)->bool)->bool`] MODULE_SUBMODULE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (FST(T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))) E) = E`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`;
      `SND(T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ABBREV_TAC
   `Em = (subgroup_generated (FST(T':(((C#B)->A)->bool)group#
                                    (A->(((C#B)->A)->bool)->
                                        (((C#B)->A)->bool)))) E,SND T')` THEN
  SUBGOAL_THEN
   `group_carrier(FST(Em:(((C#B)->A)->bool)group#
                        (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))) = E /\
    module r Em /\
    module_monomorphism r
     (Em,T':(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))) (\x. x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Em" THEN
    ASM_REWRITE_TAC[FST; MODULE_MONOMORPHISM_SUBMODULE_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(E:(((C#B)->A)->bool)->bool) SUBSET
    group_carrier(FST(T':(((C#B)->A)->bool)group#
                         (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`;
      `FST(T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
      `SND(T':(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
      `E:(((C#B)->A)->bool)->bool`] SUBMODULE_IMP_SUBSET)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `S:C group#(A->C->C)`;
                 `Em:(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `T':(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `\x:((C#B)->A)->bool. x`]
    FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "epsinj")) THEN
  MP_TAC(ISPECL [`r:A ring`; `S:C group#(A->C->C)`;
                 `Em:(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `S:C group#(A->C->C)`;
                 `T':(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `\c:C. c`; `\x:((C#B)->A)->bool. x`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
      check (fun th -> concl th =
        `module_monomorphism r
          (Em:(((C#B)->A)->bool)group#
              (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)),T')
          (\x. x)`)) THEN
    SIMP_TAC[];
    STRIP_TAC] THEN
  ABBREV_TAC
   `eps = tensor_module_map r
           (S:C group#(A->C->C),
            Em:(((C#B)->A)->bool)group#
               (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
           (S,T') (\c:C. c) (\x:((C#B)->A)->bool. x)` THEN
  SUBGOAL_THEN
   `!y. y IN (E:(((C#B)->A)->bool)->bool)
        ==> y IN group_carrier(FST(T':(((C#B)->A)->bool)group#
                                    (A->(((C#B)->A)->bool)->
                                        (((C#B)->A)->bool)))) /\
            (d1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) y =
            d2 y`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `{t | t IN group_carrier(FST(T':(((C#B)->A)->bool)group#
                                     (A->(((C#B)->A)->bool)->
                                         (((C#B)->A)->bool)))) /\
           (d1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) t =
           d2 t} = E` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module r
              (S:C group#(A->C->C),
               Em:(((C#B)->A)->bool)group#
                  (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))))
        ==> (e1:(((C#(((C#B)->A)->bool))->A)->bool)->
                (((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool))
              ((eps:(((C#(((C#B)->A)->bool))->A)->bool)->
                    (((C#(((C#B)->A)->bool))->A)->bool)) w) =
            (e2:(((C#(((C#B)->A)->bool))->A)->bool)->
                (((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool)) (eps w)`
  (LABEL_TAC "Eq") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `S:C group#(A->C->C)`;
      `Em:(((C#B)->A)->bool)group#
          (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
      `tensor_module r
        (S:C group#(A->C->C),
         U:(((C#(((C#B)->A)->bool))->A)->bool)group#
           (A->(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool)))`;
      `\w. (e1:(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool))
             ((eps:(((C#(((C#B)->A)->bool))->A)->bool)->
                   (((C#(((C#B)->A)->bool))->A)->bool)) w)`;
      `\w. (e2:(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#(((C#B)->A)->bool))->A)->bool))->A)->bool))
             ((eps:(((C#(((C#B)->A)->bool))->A)->bool)->
                   (((C#(((C#B)->A)->bool))->A)->bool)) w)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `U:(((C#(((C#B)->A)->bool))->A)->bool)group#
          (A->(((C#(((C#B)->A)->bool))->A)->bool)->
              (((C#(((C#B)->A)->bool))->A)->bool))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `U:(((C#(((C#B)->A)->bool))->A)->bool)group#
          (A->(((C#(((C#B)->A)->bool))->A)->bool)->
              (((C#(((C#B)->A)->bool))->A)->bool))` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (io:B->(((C#B)->A)->bool)) (group_carrier(FST(M:B group#(A->B->B))))
    SUBSET E`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `m:B` THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `{t | t IN group_carrier(FST(T':(((C#B)->A)->bool)group#
                                     (A->(((C#B)->A)->bool)->
                                         (((C#B)->A)->bool)))) /\
           (d1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) t =
           d2 t} = E` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `io:B->(((C#B)->A)->bool)`)) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `module_tensor r (S:C group#(A->C->C),
                         T':(((C#B)->A)->bool)group#
                            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
          (ring_1 s) = d1` THEN
      DISCH_THEN(fun th -> SUBST_ALL_TAC(SYM th)) THEN
      UNDISCH_TAC
       `module_tensor r (S:C group#(A->C->C),M:B group#(A->B->B))
          (ring_1 s) = io` THEN
      DISCH_THEN(fun th -> SUBST_ALL_TAC(SYM th)) THEN
      CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `T':(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `E:(((C#B)->A)->bool)->bool`;
                 `io:B->(((C#B)->A)->bool)`]
    MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `n0 = IMAGE (io:B->(((C#B)->A)->bool))
               (group_carrier(FST(M:B group#(A->B->B))))` THEN
  SUBGOAL_THEN
   `submodule r (Em:(((C#B)->A)->bool)group#
                    (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))) n0`
  ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
     SUBMODULE_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(Em:(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `SND(Em:(((C#B)->A)->bool)group#
            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`;
    `n0:(((C#B)->A)->bool)->bool`] MODULE_EPIMORPHISM_RIGHT_COSET)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_kernel
     (FST(Em:(((C#B)->A)->bool)group#
             (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))),
      FST(quotient_module Em n0))
     (right_coset (FST Em) n0) = n0`
  ASSUME_TAC THENL
   [REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
    MATCH_MP_TAC GROUP_KERNEL_RIGHT_COSET THEN
    SUBGOAL_THEN
     `abelian_group(FST(Em:(((C#B)->A)->bool)group#
                           (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`;
        `SND(Em:(((C#B)->A)->bool)group#
                (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`] THEN
      ASM_REWRITE_TAC[PAIR];
      ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`;
        `SND(Em:(((C#B)->A)->bool)group#
                (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`] THEN
      ASM_REWRITE_TAC[PAIR]];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = quotient_module (Em:(((C#B)->A)->bool)group#
                            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
                            n0` THEN
  ABBREV_TAC
   `p = right_coset (FST(Em:(((C#B)->A)->bool)group#
                             (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))
                             n0` THEN
  SUBGOAL_THEN `module r (Q:((((C#B)->A)->bool)->bool)group#
                            (A->((((C#B)->A)->bool)->bool)->
                                ((((C#B)->A)->bool)->bool)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `Em:(((C#B)->A)->bool)group#
          (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
      `n0:(((C#B)->A)->bool)->bool`] MODULE_QUOTIENT_MODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `Em:(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `Q:((((C#B)->A)->bool)->bool)group#
                    (A->((((C#B)->A)->bool)->bool)->
                        ((((C#B)->A)->bool)->bool))`;
                 `S:C group#(A->C->C)`;
                 `io:B->(((C#B)->A)->bool)`;
                 `p:(((C#B)->A)->bool)->((((C#B)->A)->bool)->bool)`]
    TENSOR_MODULE_RIGHT_EXACT_RIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
      check (fun th -> rand(concl th) =
        `p:(((C#B)->A)->bool)->((((C#B)->A)->bool)->bool)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `tio = tensor_module_map r (S:C group#(A->C->C),M:B group#(A->B->B))
            (S,Em:(((C#B)->A)->bool)group#
                  (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
            (\z:C. z) (io:B->(((C#B)->A)->bool))` THEN
  ABBREV_TAC
   `tpi = tensor_module_map r
            (S:C group#(A->C->C),
             Em:(((C#B)->A)->bool)group#
                (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
            (S,Q:((((C#B)->A)->bool)->bool)group#
                 (A->((((C#B)->A)->bool)->bool)->
                     ((((C#B)->A)->bool)->bool)))
            (\z:C. z) (p:(((C#B)->A)->bool)->((((C#B)->A)->bool)->bool))` THEN
  MP_TAC(ISPECL [`r:A ring`; `S:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `S:C group#(A->C->C)`;
                 `Em:(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `\z:C. z`; `io:B->(((C#B)->A)->bool)`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(tensor_module r
              (S:C group#(A->C->C),M:B group#(A->B->B))))
        ==> (eps:(((C#(((C#B)->A)->bool))->A)->bool)->
                 (((C#(((C#B)->A)->bool))->A)->bool))
              ((tio:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool))
               x) =
            (d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) x`
  (LABEL_TAC "nat") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `S:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `U:(((C#(((C#B)->A)->bool))->A)->bool)group#
         (A->(((C#(((C#B)->A)->bool))->A)->bool)->
             (((C#(((C#B)->A)->bool))->A)->bool))`;
      `\x. (eps:(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool))
             ((tio:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool))
              x)`;
      `d2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (S:C group#(A->C->C),
                         Em:(((C#B)->A)->bool)group#
                            (A->(((C#B)->A)->bool)->(((C#B)->A)->bool)))` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`c:C`; `m:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(io:B->(((C#B)->A)->bool)) m IN E` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `trivial_group(FST(tensor_module r
      (S:C group#(A->C->C),
       Q:((((C#B)->A)->bool)->bool)group#
         (A->((((C#B)->A)->bool)->bool)->((((C#B)->A)->bool)->bool)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[trivial_group] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[SUBSET; IN_SING] THEN SIMP_TAC[GROUP_ID]] THEN
    REWRITE_TAC[SUBSET; IN_SING] THEN
    X_GEN_TAC `q:((C#((((C#B)->A)->bool)->bool))->A)->bool` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:((C#((((C#B)->A)->bool)->bool))->A)->bool` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
      check (fun th -> rand(concl th) =
        `tpi:(((C#(((C#B)->A)->bool))->A)->bool)->
             (((C#((((C#B)->A)->bool)->bool))->A)->bool)`)) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:((C#(((C#B)->A)->bool))->A)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(eps:(((C#(((C#B)->A)->bool))->A)->bool)->
           (((C#(((C#B)->A)->bool))->A)->bool)) w IN
      group_carrier(FST(U:(((C#(((C#B)->A)->bool))->A)->bool)group#
                           (A->(((C#(((C#B)->A)->bool))->A)->bool)->
                               (((C#(((C#B)->A)->bool))->A)->bool))))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) =
          `eps:(((C#(((C#B)->A)->bool))->A)->bool)->
               (((C#(((C#B)->A)->bool))->A)->bool)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `x = (muT:(((C#(((C#B)->A)->bool))->A)->bool)->(((C#B)->A)->bool))
            ((eps:(((C#(((C#B)->A)->bool))->A)->bool)->
                  (((C#(((C#B)->A)->bool))->A)->bool)) w)` THEN
    SUBGOAL_THEN
     `(x:((C#B)->A)->bool) IN group_carrier(FST(T':(((C#B)->A)->bool)group#
                                  (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))))`
    ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) =
          `muT:(((C#(((C#B)->A)->bool))->A)->bool)->(((C#B)->A)->bool)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `w = (tio:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) x`
    SUBST1_TAC THENL
     [USE_THEN "epsinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> rand(concl th) =
            `tio:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)`)) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "nat" (fun th -> ASM_SIMP_TAC[th]) THEN
        EXPAND_TAC "x" THEN
        USE_THEN "B" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
          (ASSUME `(eps:(((C#(((C#B)->A)->bool))->A)->bool)->
                        (((C#(((C#B)->A)->bool))->A)->bool)) w IN
                   group_carrier(FST(U:(((C#(((C#B)->A)->bool))->A)->bool)
                     group#(A->(((C#(((C#B)->A)->bool))->A)->bool)->
                            (((C#(((C#B)->A)->bool))->A)->bool))))`))]) THEN
        USE_THEN "Eq" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
          (ASSUME `(w:((C#(((C#B)->A)->bool))->A)->bool) IN
                   group_carrier(FST(tensor_module r
                     (S:C group#(A->C->C),
                      Em:(((C#B)->A)->bool)group#
                         (A->(((C#B)->A)->bool)->
                             (((C#B)->A)->bool)))))`))]) THEN
        USE_THEN "A" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(eps:(((C#(((C#B)->A)->bool))->A)->bool)->
                        (((C#(((C#B)->A)->bool))->A)->bool)) w IN
                   group_carrier(FST(U:(((C#(((C#B)->A)->bool))->A)->bool)
                     group#(A->(((C#(((C#B)->A)->bool))->A)->bool)->
                            (((C#(((C#B)->A)->bool))->A)->bool))))`)])];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(tio:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->A)->bool)) x IN
      IMAGE tio (group_carrier(FST(tensor_module r
        (S:C group#(A->C->C),M:B group#(A->B->B)))))`
    MP_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `S:C group#(A->C->C)`;
                 `Q:((((C#B)->A)->bool)->bool)group#
                    (A->((((C#B)->A)->bool)->bool)->
                        ((((C#B)->A)->bool)->bool))`]
    ISOMORPHIC_TENSOR_MODULE_SYM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `S:C group#(A->C->C)`;
                 `Q:((((C#B)->A)->bool)->bool)group#
                    (A->((((C#B)->A)->bool)->bool)->
                        ((((C#B)->A)->bool)->bool))`]
    FAITHFULLY_FLAT_MODULE_TENSOR_TRIVIAL) THEN
  ASM_REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `Em:(((C#B)->A)->bool)group#
                     (A->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
                 `n0:(((C#B)->A)->bool)->bool`] QUOTIENT_MODULE_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Two corollaries. For h faithfully flat, the map m |-> 1 (x) m from M to S *)
(* (x) M is injective (FAITHFULLY_FLAT_ALGEBRA_MODULE_TENSOR_MONOMORPHISM;   *)
(* Waterhouse 13.1, first theorem, (1), p. 103; Matsumura, Theorem 7.5 (i)). *)
(* If 1 (x) z = 0 then c (x) z = c (1 (x) z) = 0 for every c in s, so z (x)  *)
(* c = 0 in M (x) S, and z = 0 by FAITHFULLY_FLAT_MODULE_TENSOR_ZERO. For M  *)
(* = r the equalizer says that h(r) is the set of b in s with b (x) 1 = 1    *)
(* (x) b in S (x) S (FAITHFULLY_FLAT_ALGEBRA_EQUALIZER_RING). Indeed b (x) 1 *)
(* in S (x) r then lies in the equalizer, so it is 1 (x) a for some a in r,  *)
(* and the multiplication S (x) r -> S sends these two elements to b and     *)
(* h(a).                                                                     *)
(* ------------------------------------------------------------------------- *)

let FAITHFULLY_FLAT_ALGEBRA_MODULE_TENSOR_MONOMORPHISM = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        faithfully_flat_algebra (r,s) h /\ module r M
        ==> module_monomorphism r
             (M,tensor_module r (algebra_module (r,s) h,M))
             (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[faithfully_flat_algebra] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SUBGOAL_THEN
   `group_carrier(FST(algebra_module (r,s) (h:A->C))) = ring_carrier s`
  ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `(G:B group,e:A->B->B)`]
    MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 s:C` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; FST] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G /\
        module_tensor r (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B))
          (ring_1 s) z =
        group_id(FST(tensor_module r (algebra_module (r,s) h,(G,e))))
        ==> z = group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                   `(G:B group,e:A->B->B)`; `z:B`]
      FAITHFULLY_FLAT_MODULE_TENSOR_ZERO) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:C) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `algebra_module (r,s) (h:A->C)`]
      MODULE_BILINEAR_MODULE_TENSOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_BILINEAR_SWAP) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `(G:B group,e:A->B->B)`;
      `tensor_module r ((G:B group,e:A->B->B),algebra_module (r,s) (h:A->C))`;
      `\x:C y:B. module_tensor r ((G,e),algebra_module (r,s) (h:A->C)) y x`]
     TENSOR_LIFT_GEN) THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; FST] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:C`; `z:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `c:C`] BASE_CHANGE_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_1 s:C`; `z:B`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
      MODULE_BASE_CHANGE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    DISCH_THEN(MP_TAC o SPEC `c:C` o MATCH_MP MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[BASE_CHANGE_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `x:B`; `y:B`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
  ASM_SIMP_TAC[]);;

let FAITHFULLY_FLAT_ALGEBRA_EQUALIZER_RING = prove
 (`!r s (h:A->C).
        faithfully_flat_algebra (r,s) h
        ==> IMAGE h (ring_carrier r) =
            {b | b IN ring_carrier s /\
                 module_tensor r
                  (algebra_module (r,s) h,algebra_module (r,s) h) b (ring_1 s) =
                 module_tensor r
                  (algebra_module (r,s) h,algebra_module (r,s) h)
                  (ring_1 s) b}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [faithfully_flat_algebra]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SUBGOAL_THEN
   `group_carrier(FST(algebra_module (r,s) (h:A->C))) = ring_carrier s`
  ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(ring_module(r:A ring))) = ring_carrier r`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `algebra_module (r,s) (h:A->C)`]
    MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->C) a IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `(h:A->C) a = SND(algebra_module (r,s) h) a (ring_1 s)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ALGEBRA_MODULE; RING_MUL_RID]; ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `b:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `ring_module(r:A ring)`]
    FAITHFULLY_FLAT_ALGEBRA_EQUALIZER) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `module_tensor r (algebra_module (r,s) (h:A->C),ring_module r) b
                  (ring_1 r)` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                   `ring_module(r:A ring)`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                   `ring_module(r:A ring)`]
      MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `ring_1 r:A`)
                                (MP_TAC o SPEC `ring_1 s:C`)) THEN
    ASM_REWRITE_TAC[RING_1] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `ring_module(r:A ring)`;
      `algebra_module (r,s) (h:A->C)`;
      `tensor_module r (algebra_module (r,s) (h:A->C),ring_module r)`;
      `\c:C. c`;
      `module_tensor r (algebra_module (r,s) (h:A->C),ring_module r)
                     (ring_1 s)`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_TENSOR_MODULE;
                    MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:C`; `ring_1 r:A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
      `algebra_module (r,s) (h:A->C)`; `algebra_module (r,s) (h:A->C)`;
      `tensor_module r (algebra_module (r,s) (h:A->C),ring_module r)`;
      `\c:C. c`;
      `\c. module_tensor r (algebra_module (r,s) (h:A->C),ring_module r) c
                         (ring_1 r)`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_TENSOR_MODULE;
                    MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN(fun th ->
      MP_TAC(SPECL [`b:C`; `ring_1 s:C`] th) THEN
      MP_TAC(SPECL [`ring_1 s:C`; `b:C`] th)) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:A` THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(algebra_module (r,s) (h:A->C))`;
                   `SND(algebra_module (r,s) (h:A->C))`]
      MODULE_BILINEAR_RING_MODULE) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_BILINEAR_SWAP) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `ring_module(r:A ring)`;
      `algebra_module (r,s) (h:A->C)`;
      `\y:C x:A. SND(algebra_module (r,s) (h:A->C)) x y`]
     TENSOR_LIFT_GEN) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN(fun th ->
      MP_TAC(SPECL [`b:C`; `ring_1 r:A`] th) THEN
      MP_TAC(SPECL [`ring_1 s:C`; `a:A`] th)) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(h:A->C) a IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[ALGEBRA_MODULE; RING_MUL_RID; RING_MUL_LID;
      MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism(r:A ring,s:C ring) h`)] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely presented and projective modules. M is finitely presented when a *)
(* free module on a                                                          *)
(* finite set maps onto M with a finitely generated kernel. The definition   *)
(* takes the finite set inside the type of M. The theorems show that every   *)
(* map of a finite free module onto M then has a finitely generated kernel,  *)
(* at any index type (Stacks 0517), and that over a Noetherian ring every    *)
(* finitely generated module is finitely presented. Finite presentation is   *)
(* preserved by base change and localization. M is projective when the       *)
(* canonical map onto M from the free module on its carrier splits;          *)
(* projective modules are flat, and finitely generated ones over a local     *)
(* ring are free.                                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finitely presented modules. A free module lifts maps along epimorphisms   *)
(* (FREE_MODULE_LIFT). If free_module r k maps onto M with a finitely        *)
(* generated kernel, so does every map g of a finite free module onto M      *)
(* (FINITELY_PRESENTED_KERNEL_TRANSFER): lifting each cover through the      *)
(* other, as alpha and beta, the kernel of g is spanned by the images under  *)
(* beta of the kernel generators of f and by e - beta(alpha(e)) for the      *)
(* basis vectors e. Hence the definition is independent of the presentation  *)
(* (FINITELY_PRESENTED_MODULE_KERNEL,                                        *)
(* FINITELY_PRESENTED_MODULE_PRESENTATION). Finite free modules are finitely *)
(* presented, and over a Noetherian ring so are all finitely generated       *)
(* modules.                                                                  *)
(* ------------------------------------------------------------------------- *)

let finitely_presented_module = new_definition
 `finitely_presented_module (r:A ring) (M:B group#(A->B->B)) <=>
        ?s f c. FINITE s /\ module_epimorphism r (free_module r s,M) f /\
                FINITE c /\ c SUBSET group_carrier(FST(free_module r s)) /\
                module_span r (free_module r s) c =
                group_kernel (FST(free_module r s),FST M) (f:(B->A)->B)`;;

let FINITELY_PRESENTED_KERNEL_TRANSFER = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (l:L->bool) f g c.
        module r M /\ FINITE l /\
        module_epimorphism r (free_module r k,M) f /\
        module_epimorphism r (free_module r l,M) g /\
        FINITE c /\ c SUBSET group_carrier(FST(free_module r k)) /\
        module_span r (free_module r k) c =
        group_kernel (FST(free_module r k),FST M) f
        ==> ?d. FINITE d /\ d SUBSET group_carrier(FST(free_module r l)) /\
                module_span r (free_module r l) d =
                group_kernel (FST(free_module r l),FST M) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:L->bool`] MODULE_FREE_MODULE) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r (free_module (r:A ring) (k:K->bool),M:B
       group#(A->B->B)) f /\
    IMAGE f (group_carrier(FST(free_module r k))) = group_carrier(FST M) /\
    module_homomorphism r (free_module (r:A ring) (l:L->bool),M) g /\
    IMAGE g (group_carrier(FST(free_module r l))) = group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_EPIMORPHISM_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:L->bool`; `free_module (r:A ring) (k:K->bool)`;
                 `M:B group#(A->B->B)`; `f:(K->A)->B`; `g:(L->A)->B`]
    FREE_MODULE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:(L->A)->(K->A)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `free_module (r:A ring) (l:L->bool)`;
                 `M:B group#(A->B->B)`; `g:(L->A)->B`; `f:(K->A)->B`]
    FREE_MODULE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `be:(K->A)->(L->A)` STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = t)))
   [`f:(K->A)->B`; `g:(L->A)->B`; `be:(K->A)->(L->A)`] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (r:A ring) (l:L->bool)))
        ==> (g:(L->A)->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (g:(L->A)->B) (group_carrier(FST(free_module (r:A ring)
       (l:L->bool)))) =
                 group_carrier(FST(M:B group#(A->B->B)))` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (r:A ring) (k:K->bool)))
        ==> (f:(K->A)->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (f:(K->A)->B) (group_carrier(FST(free_module (r:A ring)
       (k:K->bool)))) =
                 group_carrier(FST(M:B group#(A->B->B)))` THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d2 = IMAGE (\j. group_div (FST(free_module (r:A ring) (l:L->bool)))
                     (free_module_basis (r:A ring) l j)
                     ((be:(K->A)->(L->A)) ((al:(L->A)->(K->A))
                        (free_module_basis (r:A ring) l j)))) l` THEN
  SUBGOAL_THEN
   `d2 SUBSET group_kernel (FST(free_module (r:A ring) (l:L->bool)),
                           FST(M:B group#(A->B->B))) g /\
    IMAGE (be:(K->A)->(L->A)) c SUBSET
    group_kernel (FST(free_module r l),FST M) g`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d2" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      SUBGOAL_THEN `free_module_basis (r:A ring) (l:L->bool) j IN
                    group_carrier(FST(free_module r l))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_DIV] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `g:(L->A)->B` &&
                                   is_comb(rator(concl th)) &&
                                   fst(dest_const(rator(rator(concl th)))) =
                              "group_homomorphism")) THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC(MATCH_MP
          GROUP_HOMOMORPHISM_DIV th)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL];
      X_GEN_TAC `y:K->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:K->A) IN group_carrier(FST(free_module (r:A ring)
          (k:K->bool)))`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(y:K->A) IN c` THEN
        UNDISCH_TAC `(c:(K->A)->bool) SUBSET group_carrier(FST(free_module (r:A
            ring) (k:K->bool)))` THEN
        SET_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(y:K->A) IN group_kernel (FST(free_module (r:A ring)
          (k:K->bool)),
                                             FST(M:B group#(A->B->B))) f`
      MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `module_span r (free_module (r:A
              ring) (k:K->bool)) c`)) THEN
        MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
                       `SND(free_module (r:A ring) (k:K->bool))`;
                           `c:(K->A)->bool`]
          MODULE_SPAN_SUPERSET) THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(y:K->A) IN c` THEN SET_TAC[];
        SIMP_TAC[group_kernel; IN_ELIM_THM]]];
    ALL_TAC] THEN
  EXISTS_TAC `d2 UNION IMAGE (be:(K->A)->(L->A)) c` THEN
  SUBGOAL_THEN
   `d2 UNION IMAGE (be:(K->A)->(L->A)) c SUBSET
    group_carrier(FST(free_module (r:A ring) (l:L->bool)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `group_kernel (FST(free_module (r:A ring) (l:L->bool)),
                              FST(M:B group#(A->B->B))) g` THEN
    ASM_REWRITE_TAC[group_kernel] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  CONJ_TAC THENL [EXPAND_TAC "d2" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (l:L->bool))`;
                 `SND(free_module (r:A ring) (l:L->bool))`; `FST(M:B
                     group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `g:(L->A)->B`]
    SUBMODULE_GROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A
       ring) (l:L->bool))`; `SND(free_module (r:A ring) (l:L->bool))`]
       MODULE_SPAN_MINIMAL)) THEN ASM_REWRITE_TAC[UNION_SUBSET] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:(L->A)->bool) SUBSET k /\ t SUBSET k ==> c INTER (s UNION t) SUBSET
         k`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(free_module (r:A ring) (l:L->bool))) SUBSET
    group_setmul (FST(free_module r l))
     (module_span r (free_module r l) d2)
     (group_image (FST(free_module (r:A ring) (k:K->bool)),FST(free_module r l))
                  (be:(K->A)->(L->A)))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_FREE_MODULE_BASIS] THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A
        ring) (l:L->bool))`; `SND(free_module (r:A ring) (l:L->bool))`]
        MODULE_SPAN_MINIMAL)) THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module
         (r:A ring) (l:L->bool))`; `SND(free_module (r:A ring) (l:L->bool))`]
        SUBMODULE_GROUP_SETMUL)) THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A
          ring) (k:K->bool))`; `SND(free_module (r:A ring) (k:K->bool))`;
          `FST(free_module (r:A ring) (l:L->bool))`; `SND(free_module (r:A
          ring) (l:L->bool))`;
        `be:(K->A)->(L->A)`] SUBMODULE_GROUP_IMAGE)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `(s:(L->A)->bool) SUBSET t ==> c INTER s SUBSET t`)
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `j:L` THEN DISCH_TAC
        THEN
    SUBGOAL_THEN
     `free_module_basis (r:A ring) (l:L->bool) j IN
      group_carrier(FST(free_module r l)) /\
      (be:(K->A)->(L->A)) ((al:(L->A)->(K->A)) (free_module_basis r l j)) IN
      group_carrier(FST(free_module r l))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]; ALL_TAC] THEN
    REWRITE_TAC[group_setmul; IN_ELIM_THM; group_image; IN_IMAGE] THEN
    EXISTS_TAC `group_div (FST(free_module (r:A ring) (l:L->bool)))
                 (free_module_basis (r:A ring) l j)
                 ((be:(K->A)->(L->A)) ((al:(L->A)->(K->A))
                    (free_module_basis (r:A ring) l j)))` THEN
    EXISTS_TAC `(be:(K->A)->(L->A)) ((al:(L->A)->(K->A))
                    (free_module_basis (r:A ring) (l:L->bool) j))` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (l:L->bool))`;
                     `SND(free_module (r:A ring) (l:L->bool))`;
                         `d2:(L->A)->bool`]
        MODULE_SPAN_SUPERSET) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `d2 UNION IMAGE (be:(K->A)->(L->A)) c SUBSET
                     group_carrier(FST(free_module (r:A ring) (l:L->bool)))`
                         THEN SET_TAC[];
        REWRITE_TAC[]] THEN
      EXPAND_TAC "d2" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `(al:(L->A)->(K->A)) (free_module_basis (r:A ring) (l:L->bool)
          j)` THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; group_div;
                   GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_RID]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:L->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:L->A) IN group_carrier(FST(free_module (r:A ring)
      (l:L->bool)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x:L->A) IN group_kernel (FST(free_module (r:A ring)
       (l:L->bool)),FST(M:B group#(A->B->B))) g` THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:L->A` o REWRITE_RULE[SUBSET] o check (fun th ->
    is_binary "SUBSET" (concl th) &&
    lhand(concl th) = `group_carrier(FST(free_module (r:A ring)
        (l:L->bool)))`)) THEN
  ASM_REWRITE_TAC[group_setmul; IN_ELIM_THM; group_image; IN_IMAGE] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM]
      THEN
  MAP_EVERY X_GEN_TAC [`n:L->A`; `z:L->A`; `y:K->A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (l:L->bool))`;
                 `SND(free_module (r:A ring) (l:L->bool))`; `d2:(L->A)->bool`;
                 `IMAGE (be:(K->A)->(L->A)) c`] MODULE_SPAN_UNION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
                 `SND(free_module (r:A ring) (k:K->bool))`; `FST(free_module
                     (r:A ring) (l:L->bool))`;
                 `SND(free_module (r:A ring) (l:L->bool))`;
                     `be:(K->A)->(L->A)`; `c:(K->A)->bool`]
    MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
  MAP_EVERY EXISTS_TAC [`n:L->A`; `z:L->A`] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `y:K->A` THEN ASM_REWRITE_TAC[] THEN
  (* y lies in the kernel of f, i.e. the span of c *)
  SUBGOAL_THEN `module_span r (free_module (r:A ring) (l:L->bool)) d2 SUBSET
                group_kernel (FST(free_module r l),FST(M:B group#(A->B->B))) g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A
       ring) (l:L->bool))`; `SND(free_module (r:A ring) (l:L->bool))`]
       MODULE_SPAN_MINIMAL)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(s:(L->A)->bool) SUBSET k ==> c INTER s SUBSET k`)
        THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:L->A) IN group_kernel (FST(free_module (r:A ring)
      (l:L->bool)),
                                         FST(M:B group#(A->B->B))) g`
  MP_TAC THENL
   [UNDISCH_TAC `(n:L->A) IN module_span r (free_module (r:A ring) (l:L->bool))
       d2` THEN
    UNDISCH_TAC `module_span r (free_module (r:A ring) (l:L->bool)) d2 SUBSET
                 group_kernel (FST(free_module (r:A ring) (l:L->bool)),FST(M:B
                     group#(A->B->B))) g` THEN
    SET_TAC[];
    REWRITE_TAC[group_kernel; IN_ELIM_THM]] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(x:L->A) IN group_kernel (FST(free_module (r:A ring)
      (l:L->bool)),FST(M:B group#(A->B->B))) g` THEN
  ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
   `group_homomorphism (FST(free_module (r:A ring) (l:L->bool)),FST(M:B
       group#(A->B->B))) (g:(L->A)->B)`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`n:L->A`; `(be:(K->A)->(L->A)) y`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `module_span r (free_module (r:A ring)
        (k:K->bool)) c`)) THEN
  ASM_SIMP_TAC[group_kernel; IN_ELIM_THM]);;

let FINITELY_PRESENTED_MODULE_KERNEL = prove
 (`!r (M:B group#(A->B->B)) (l:L->bool) g.
        module r M /\ finitely_presented_module r M /\ FINITE l /\
        module_epimorphism r (free_module r l,M) g
        ==> ?d. FINITE d /\ d SUBSET group_carrier(FST(free_module r l)) /\
                module_span r (free_module r l) d =
                group_kernel (FST(free_module r l),FST M) g`,
  REWRITE_TAC[finitely_presented_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `s:B->bool`; `l:L->bool`;
                 `f:(B->A)->B`; `g:(L->A)->B`; `c:(B->A)->bool`]
    FINITELY_PRESENTED_KERNEL_TRANSFER) THEN
  ASM_REWRITE_TAC[]);;

let FINITELY_PRESENTED_MODULE_PRESENTATION = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) f c.
        module r M /\ FINITE k /\
        module_epimorphism r (free_module r k,M) f /\
        FINITE c /\ c SUBSET group_carrier(FST(free_module r k)) /\
        module_span r (free_module r k) c =
        group_kernel (FST(free_module r k),FST M) f
        ==> finitely_presented_module r M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `M:B group#(A->B->B)`; `f:(K->A)->B`]
    FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE] THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `g:(B->A)->B`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[finitely_presented_module] THEN
  MAP_EVERY EXISTS_TAC [`s:B->bool`; `g:(B->A)->B`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `k:K->bool`; `s:B->bool`;
                 `f:(K->A)->B`; `g:(B->A)->B`; `c:(K->A)->bool`]
    FINITELY_PRESENTED_KERNEL_TRANSFER) THEN
  ASM_REWRITE_TAC[]);;

let FINITELY_PRESENTED_IMP_FINITELY_GENERATED_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finitely_presented_module r M
        ==> finitely_generated_module r M`,
  REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[finitely_presented_module]) THEN
      ASM_MESON_TAC[]);;

let FINITELY_PRESENTED_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k ==> finitely_presented_module r (free_module r k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITELY_PRESENTED_MODULE_PRESENTATION THEN
  MAP_EVERY EXISTS_TAC [`k:K->bool`; `\x:K->A. x`; `{}:(K->A)->bool`] THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; FINITE_EMPTY; EMPTY_SUBSET] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN; MODULE_HOMOMORPHISM_ID; IMAGE_ID] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A
       ring) (k:K->bool))`; `SND(free_module (r:A ring) (k:K->bool))`]
      MODULE_SPAN_MINIMAL)) THEN
    REWRITE_TAC[INTER_EMPTY; EMPTY_SUBSET] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A ring)
        (k:K->bool))`; `SND(free_module (r:A ring) (k:K->bool))`;
        `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`; `\x:K->A. x`]
          SUBMODULE_GROUP_KERNEL)) THEN
    REWRITE_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID];
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A ring)
        (k:K->bool))`; `SND(free_module (r:A ring) (k:K->bool))`;
      `{}:(K->A)->bool`] MODULE_SPAN_0)) THEN
    REWRITE_TAC[MODULE_FREE_MODULE]]);;

let NOETHERIAN_FINITELY_PRESENTED_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M /\ finitely_generated_module r M
        ==> finitely_presented_module r M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `f:(B->A)->B`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[finitely_presented_module] THEN
  MAP_EVERY EXISTS_TAC [`s:B->bool`; `f:(B->A)->B`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `noetherian_module r (free_module (r:A ring) (s:B->bool))`
  MP_TAC THENL
   [REWRITE_TAC[free_module] THEN MATCH_MP_TAC NOETHERIAN_SUM_MODULE THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; NOETHERIAN_RING_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A
      ring) (s:B->bool))`; `SND(free_module (r:A ring) (s:B->bool))`]
    noetherian_module)] THEN
  DISCH_THEN(MP_TAC o SPEC `group_kernel (FST(free_module (r:A ring)
      (s:B->bool)),FST(M:B group#(A->B->B)))
                              (f:(B->A)->B)`) THEN
  ANTS_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST(free_module (r:A ring)
       (s:B->bool))`; `SND(free_module (r:A ring) (s:B->bool))`;
      `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `f:(B->A)->B`]
      SUBMODULE_GROUP_KERNEL)) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[MODULE_EPIMORPHISM_GEN];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(B->A)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(c:(B->A)->bool) SUBSET group_kernel (FST(free_module (r:A
        ring) (s:B->bool)),FST(M:B group#(A->B->B)))
                   (f:(B->A)->B)` THEN
    REWRITE_TAC[group_kernel] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Invariance under isomorphism. A module isomorphic to a finitely presented *)
(* module is finitely presented (FINITELY_PRESENTED_MODULE_ISOMORPHIC):      *)
(* composing a presentation with the isomorphism gives a presentation of the *)
(* image, with the same kernel.                                              *)
(* ------------------------------------------------------------------------- *)

let FINITELY_PRESENTED_MODULE_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ isomorphic_module r (M,N) /\
        finitely_presented_module r M
        ==> finitely_presented_module r N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `p:B->C` o
    GEN_REWRITE_RULE I [ISOMORPHIC_MODULE_GEN]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finitely_presented_module]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:B->bool`; `f:(B->A)->B`; `c:(B->A)->bool`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `s:B->bool`;
                       `\x. (p:B->C)((f:(B->A)->B) x)`; `c:(B->A)->bool`]
               FINITELY_PRESENTED_MODULE_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:(B->A)->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `p:B->C`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    check (fun th -> rand(concl th) = `p:B->C`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> rand(concl th) = `p:B->C`)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[SET_RULE
       `IMAGE (\x. (g:B->C)((f:D->B) x)) s = IMAGE g (IMAGE f s)`]];
    REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B->A` THEN
    ASM_CASES_TAC
     `(x:B->A) IN group_carrier(FST(free_module (r:A ring) (s:B->bool)))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:(B->A)->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Exact sequences, base change and localization. If C -> F -> M -> 0 is     *)
(* exact, with C finitely generated and F isomorphic to a finite free        *)
(* module, then M is finitely presented (FINITELY_PRESENTED_MODULE_EXACT, as *)
(* in Matsumura, Exercise 2.5(b)): the kernel of the cover is the image of   *)
(* the finitely generated C, transported through the isomorphism             *)
(* (MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN). For a presentation                   *)
(* free_module r c -> free_module r k -> M -> 0 of M, tensoring with s is    *)
(* right exact (TENSOR_MODULE_RIGHT_EXACT_RIGHT), and s (x) free_module r k  *)
(* is free on k (ISOMORPHIC_BASE_CHANGE_FREE_MODULE), so base change         *)
(* preserves finite presentation (FINITELY_PRESENTED_MODULE_BASE_CHANGE); so *)
(* does localization, which is a base change                                 *)
(* (FINITELY_PRESENTED_MODULE_LOCALIZATION).                                 *)
(* ------------------------------------------------------------------------- *)

let FINITELY_PRESENTED_MODULE_EXACT = prove
 (`!r (C:D group#(A->D->D)) (P:E group#(A->E->E)) (M:B group#(A->B->B))
     (k:K->bool) u f.
        module r C /\ module r P /\ module r M /\
        finitely_generated_module r C /\ FINITE k /\
        isomorphic_module r (free_module r k,P) /\
        module_exactness r (C,P,M) (u,f) /\ module_epimorphism r (P,M) f
        ==> finitely_presented_module r M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `p:(K->A)->E` o
    GEN_REWRITE_RULE I [ISOMORPHIC_MODULE_GEN]) THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `P:E group#(A->E->E)`; `p:(K->A)->E`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:E->(K->A)` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_EXACTNESS_GEN] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "module_exactness")) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `SND(C:D group#(A->D->D))`;
                                 `FST(C:D group#(A->D->D))`]
                          finitely_generated_module)] o
    check (fun th -> rand(concl th) = `C:D group#(A->D->D)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:D->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism r (P:E group#(A->E->E),free_module r (k:K->bool))
                        (q:E->(K->A)) /\
    module_homomorphism r (free_module r k,P) (p:(K->A)->E) /\
    IMAGE p (group_carrier(FST(free_module r k))) = group_carrier(FST P)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                     `P:E group#(A->E->E)`; `p:(K->A)->E`]
        MODULE_ISOMORPHISM_IMP_EPIMORPHISM) THEN
      ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:E->B`)) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `k:K->bool`;
    `\x. (f:E->B)((p:(K->A)->E) x)`;
    `IMAGE (\y. (q:E->(K->A))((u:D->E) y)) g`]
   FINITELY_PRESENTED_MODULE_PRESENTATION) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `P:E group#(A->E->E)` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[SET_RULE
       `IMAGE (\x. (f:E->B)((p:G->E) x)) s = IMAGE f (IMAGE p s)`]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `q:E->(K->A)`)) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `u:D->E`)) THEN
    UNDISCH_TAC
     `(g:D->bool) SUBSET group_carrier(FST(C:D group#(A->D->D)))` THEN
    UNDISCH_TAC `(y:D) IN g` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (u:D->E) g SUBSET group_carrier(FST(P:E group#(A->E->E)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `u:D->E`)) THEN
    UNDISCH_TAC
     `(g:D->bool) SUBSET group_carrier(FST(C:D group#(A->D->D)))` THEN
    UNDISCH_TAC `(y:D) IN g` THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SET_RULE
   `IMAGE (\y. (q:E->G)((u:D->E) y)) g = IMAGE q (IMAGE u g)`] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:E group#(A->E->E)`;
                 `free_module (r:A ring) (k:K->bool)`; `q:E->(K->A)`;
                 `IMAGE (u:D->E) g`] MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `C:D group#(A->D->D)`; `P:E group#(A->E->E)`;
                 `u:D->E`; `g:D->bool`] MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_image]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_kernel; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:K->A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:E` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:E group#(A->E->E)`;
                   `free_module (r:A ring) (k:K->bool)`; `q:E->(K->A)`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC THEN EXISTS_TAC `(p:(K->A)->E) x` THEN
    SUBGOAL_THEN `(p:(K->A)->E) x IN group_carrier(FST(P:E group#(A->E->E)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `p:(K->A)->E`)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let FINITELY_PRESENTED_MODULE_BASE_CHANGE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M /\ finitely_presented_module r M
        ==> finitely_presented_module s (base_change_module (r,s) h M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finitely_presented_module]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `f:(B->A)->B`; `c:(B->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:(B->A)->B`)) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `c:(B->A)->bool`; `FST(free_module (r:A ring) (t:B->bool))`;
    `SND(free_module (r:A ring) (t:B->bool))`; `\i:B->A. i`]
   MODULE_HOMOMORPHISM_FREE_MODULE)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_FREE_MODULE] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `u = \x:(B->A)->A. group_sum (FST(free_module (r:A ring) (t:B->bool))) c
                        (\i. SND(free_module r t) (x i) i)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `module_exactness r
     (free_module r (c:(B->A)->bool),free_module r (t:B->bool),
      M:B group#(A->B->B)) ((u:((B->A)->A)->(B->A)),(f:(B->A)->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image] THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `module_span r (free_module r (t:B->bool))
                                    (c:(B->A)->bool)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (t:B->bool))`;
      `SND(free_module (r:A ring) (t:B->bool))`; `c:(B->A)->bool`]
     MODULE_SPAN_FREE_MODULE_IMAGE)) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (c:(B->A)->bool)`;
    `free_module (r:A ring) (t:B->bool)`; `M:B group#(A->B->B)`;
    `algebra_module (r,s) (h:A->C)`; `u:((B->A)->A)->(B->A)`; `f:(B->A)->B`]
   TENSOR_MODULE_RIGHT_EXACT_RIGHT) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ALGEBRA_MODULE] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`s:C ring`;
    `base_change_module (r,s) (h:A->C) (free_module r (c:(B->A)->bool))`;
    `base_change_module (r,s) (h:A->C) (free_module r (t:B->bool))`;
    `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `t:B->bool`;
    `base_change_map (r,s) (h:A->C)
      (free_module r (c:(B->A)->bool),free_module r (t:B->bool))
      (u:((B->A)->A)->(B->A))`;
    `base_change_map (r,s) (h:A->C)
      (free_module r (t:B->bool),M:B group#(A->B->B)) (f:(B->A)->B)`]
   FINITELY_PRESENTED_MODULE_EXACT) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_FREE_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITELY_GENERATED_BASE_CHANGE_MODULE THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE];
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_FREE_MODULE;
                 ISOMORPHIC_BASE_CHANGE_FREE_MODULE];
    REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_EXACTNESS_GEN]) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `s:C ring`; `h:A->C`;
        `FST(free_module (r:A ring) (c:(B->A)->bool))`;
        `SND(free_module (r:A ring) (c:(B->A)->bool))`;
        `FST(free_module (r:A ring) (t:B->bool))`;
        `SND(free_module (r:A ring) (t:B->bool))`; `u:((B->A)->A)->(B->A)`]
       BASE_CHANGE_MAP)) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE];
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `s:C ring`; `h:A->C`;
        `FST(free_module (r:A ring) (t:B->bool))`;
        `SND(free_module (r:A ring) (t:B->bool))`;
        `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
        `f:(B->A)->B`] BASE_CHANGE_MAP)) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE];
      ASM_REWRITE_TAC[BASE_CHANGE_MODULE; base_change_map]];
    REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `s:C ring`; `h:A->C`;
        `FST(free_module (r:A ring) (t:B->bool))`;
        `SND(free_module (r:A ring) (t:B->bool))`;
        `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
        `f:(B->A)->B`] BASE_CHANGE_MAP)) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE];
      MATCH_MP_TAC BASE_CHANGE_MAP_EPIMORPHISM THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE]]]);;

let FINITELY_PRESENTED_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finitely_presented_module r M
        ==> finitely_presented_module (ring_localization r s)
                                      (module_localization r s M)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (M:B group#(A->B->B))`;
    `module_localization r (s:A->bool) (M:B group#(A->B->B))`]
   FINITELY_PRESENTED_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_BASE_CHANGE_MODULE;
               RING_HOMOMORPHISM_FRACTIONATE;
               FINITELY_PRESENTED_MODULE_BASE_CHANGE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_BASE_CHANGE_MODULE;
               RING_HOMOMORPHISM_FRACTIONATE;
               ISOMORPHIC_LOCALIZATION_BASE_CHANGE]);;

(* ------------------------------------------------------------------------- *)
(* Projective modules. The definition is at the type of M: the canonical map *)
(* free_module r (carrier M) -> M, c |-> sum of c(x) x, splits by a          *)
(* homomorphism (Matsumura, Appendix B, p. 277; Stacks 05CE and 05CF). Hence *)
(* lifting along any epimorphism (PROJECTIVE_MODULE_LIFT), splitting of      *)
(* epimorphisms onto M, and the retract forms at any types                   *)
(* (PROJECTIVE_MODULE_RETRACT, PROJECTIVE_MODULE_RETRACT_FREE); free modules *)
(* are projective. A retract of a flat module is flat, by the monomorphism   *)
(* criterion (Stacks 00HD), so projective modules are flat                   *)
(* (FLAT_MODULE_PROJECTIVE).                                                 *)
(* ------------------------------------------------------------------------- *)

let projective_module = new_definition
 `projective_module (r:A ring) (M:B group#(A->B->B)) <=>
        ?g. module_homomorphism r (M,free_module r (group_carrier(FST M))) g /\
            !x. x IN group_carrier(FST M)
                ==> group_sum (FST M) (group_carrier(FST M))
                              (\y. SND M (g x y) y) = x`;;

let PROJECTIVE_MODULE_LIFT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        projective_module r M /\ module r M /\ module r N /\ module r P /\
        module_epimorphism r (N,P) f /\ module_homomorphism r (M,P) g
        ==> ?h. module_homomorphism r (M,N) h /\
                !x. x IN group_carrier(FST M) ==> f(h x) = g x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[projective_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:B->(B->A)` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    MODULE_EPIMORPHISM_FREE_MODULE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = \c:B->A. group_sum (FST(M:B group#(A->B->B)))
                             (group_carrier(FST M)) (\y. SND M (c y) y)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(FST(M:B group#(A->B->B)))`;
                 `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `f:C->D`;
                 `\c:B->A. (g:B->D)((p:(B->A)->B) c)`] FREE_MODULE_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `p:(B->A)->B`)) THEN
    REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `h:(B->A)->C` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `\x. (h:(B->A)->C)((q:B->(B->A)) x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B))))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(q:B->(B->A)) x IN group_carrier
        (FST(free_module r (group_carrier(FST(M:B group#(A->B->B))))))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `q:B->(B->A)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[] THEN EXPAND_TAC "p" THEN ASM_SIMP_TAC[]]]);;

let PROJECTIVE_MODULE_EPIMORPHISM_SPLITS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        projective_module r M /\ module r M /\ module r N /\
        module_epimorphism r (N,M) f
        ==> ?g. module_homomorphism r (M,N) g /\
                !x. x IN group_carrier(FST M) ==> f(g x) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `f:C->B`; `\x:B. x`]
    PROJECTIVE_MODULE_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID]);;

let PROJECTIVE_MODULE_RETRACT = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) i p.
        projective_module r P /\ module r P /\ module r M /\
        module_homomorphism r (M,P) i /\ module_homomorphism r (P,M) p /\
        (!x. x IN group_carrier(FST M) ==> p(i x) = x)
        ==> projective_module r M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    MODULE_EPIMORPHISM_FREE_MODULE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = \c:B->A. group_sum (FST(M:B group#(A->B->B)))
                             (group_carrier(FST M)) (\y. SND M (c y) y)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `P:C group#(A->C->C)`;
    `free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B))))`;
    `M:B group#(A->B->B)`; `q:(B->A)->B`; `p:C->B`]
    PROJECTIVE_MODULE_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:C->(B->A)` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[projective_module] THEN
  EXISTS_TAC `\x. (h:C->(B->A))((i:B->C) x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `P:C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i:B->C) x`) THEN ANTS_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `i:B->C`)) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "q" THEN ASM_SIMP_TAC[]]]);;

let PROJECTIVE_MODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool). projective_module r (free_module r k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[projective_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`]
    MODULE_EPIMORPHISM_FREE_MODULE_CARRIER) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:K->bool`;
    `free_module (r:A ring) (group_carrier(FST(free_module r (k:K->bool))))`;
    `free_module (r:A ring) (k:K->bool)`;
    `\c:(K->A)->A. group_sum (FST(free_module (r:A ring) (k:K->bool)))
                     (group_carrier(FST(free_module r k)))
                     (\y. SND(free_module r k) (c y) y)`;
    `\x:K->A. x`] FREE_MODULE_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let PROJECTIVE_MODULE_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ isomorphic_module r (M,N) /\
        projective_module r M
        ==> projective_module r N`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f:B->C` o
    GEN_REWRITE_RULE I [ISOMORPHIC_MODULE_GEN]) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `f:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`;
                       `M:B group#(A->B->B)`; `g:C->B`; `f:B->C`]
    PROJECTIVE_MODULE_RETRACT) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let PROJECTIVE_MODULE_RETRACT_FREE = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) i p.
        module r M /\
        module_homomorphism r (M,free_module r k) i /\
        module_homomorphism r (free_module r k,M) p /\
        (!x. x IN group_carrier(FST M) ==> p(i x) = x)
        ==> projective_module r M`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                       `free_module (r:A ring) (k:K->bool)`;
                       `i:B->(K->A)`; `p:(K->A)->B`]
    PROJECTIVE_MODULE_RETRACT) THEN
  ASM_REWRITE_TAC[PROJECTIVE_MODULE_FREE_MODULE; MODULE_FREE_MODULE]);;

let FLAT_MODULE_RETRACT = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) i p.
        flat_module r P /\ module r P /\ module r M /\
        module_homomorphism r (M,P) i /\ module_homomorphism r (P,M) p /\
        (!x. x IN group_carrier(FST M) ==> p(i x) = x)
        ==> flat_module r M`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_MODULE_SPECIAL_TYPE THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN]) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `N:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `u:A->A`; `\x:B. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `N':A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `\x:A. x`; `i:B->C`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `\x:A. x`; `p:C->B`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `N:A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `\x:A. x`; `i:B->C`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `N:A group#(A->A->A)`; `P:C group#(A->C->C)`;
                 `u:A->A`; `\x:C. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `i:B->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `u:A->A`)) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (N':A group#(A->A->A),M:B group#(A->B->B))))
        ==> tensor_module_map r (N',P) (N',M) (\x:A. x) (p:C->B)
             (tensor_module_map r (N',M) (N',P:C group#(A->C->C))
                (\x:A. x) (i:B->C) z) = z`
  (LABEL_TAC "a") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `tensor_module r (N':A group#(A->A->A),M:B group#(A->B->B))`;
      `\z. tensor_module_map r (N',P) (N',M) (\x:A. x) (p:C->B)
             (tensor_module_map r (N',M) (N':A group#(A->A->A),
                                           P:C group#(A->C->C))
                (\x:A. x) (i:B->C) z)`;
      `\z:((A#B)->A)->bool. z`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (N':A group#(A->A->A),P:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (N':A group#(A->A->A),M:B group#(A->B->B))))
        ==> tensor_module_map r (N,M) (N:A group#(A->A->A),P) (\x:A. x)
              (i:B->C)
             (tensor_module_map r (N',M) (N,M) (u:A->A) (\x:B. x) z) =
            tensor_module_map r (N',P) (N,P:C group#(A->C->C)) u (\x:C. x)
             (tensor_module_map r (N',M) (N',P) (\x:A. x) i z)`
  (LABEL_TAC "b") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `N':A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `tensor_module r (N:A group#(A->A->A),P:C group#(A->C->C))`;
      `\z. tensor_module_map r (N,M) (N:A group#(A->A->A),P) (\x:A. x)
              (i:B->C)
             (tensor_module_map r (N',M) (N,M:B group#(A->B->B))
                (u:A->A) (\x:B. x) z)`;
      `\z. tensor_module_map r (N',P) (N,P:C group#(A->C->C))
             (u:A->A) (\x:C. x)
             (tensor_module_map r (N',M:B group#(A->B->B))
                (N':A group#(A->A->A),P) (\x:A. x) (i:B->C) z)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (N:A group#(A->A->A),M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (N':A group#(A->A->A),P:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:((A#B)->A)->bool`; `w:((A#B)->A)->bool`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "a" (fun th -> MP_TAC(SPEC `w:((A#B)->A)->bool` th) THEN
                             MP_TAC(SPEC `z:((A#B)->A)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:C group#(A->C->C)`;
                 `N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`]
    FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REMOVE_THEN "b" (fun th -> MP_TAC(SPEC `w:((A#B)->A)->bool` th) THEN
                             MP_TAC(SPEC `z:((A#B)->A)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

let FLAT_MODULE_PROJECTIVE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ projective_module r M ==> flat_module r M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:B->(B->A)` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [projective_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    MODULE_EPIMORPHISM_FREE_MODULE_CARRIER) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B))))`;
    `g:B->(B->A)`;
    `\c:B->A. group_sum (FST(M:B group#(A->B->B))) (group_carrier(FST M))
                        (\y. SND M (c y) y)`] FLAT_MODULE_RETRACT) THEN
  ASM_REWRITE_TAC[FLAT_MODULE_FREE_MODULE; MODULE_FREE_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Over a local ring, finitely generated projective modules are free         *)
(* (PROJECTIVE_MODULE_LOCAL_FREE; Matsumura, Theorem 2.5; Stacks 00NX). A    *)
(* generating set s of least size has only nonunit coefficients in its       *)
(* relations (FINITELY_GENERATED_MODULE_NONUNIT_RELATIONS), since a unit     *)
(* coefficient would make a generator redundant                              *)
(* (MODULE_SPAN_DELETE_UNIT_RELATION). With m the maximal ideal, F =         *)
(* free_module r s and g a splitting of the cover F -> M, the kernel of the  *)
(* cover lies in m F, so F = g(M) + m F. Nakayama's lemma                    *)
(* (MODULE_NAKAYAMA_LOCAL) gives g(M) = F, so the cover is an isomorphism    *)
(* and s is a basis of M.                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITELY_GENERATED_MODULE_NONUNIT_RELATIONS = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finitely_generated_module r M
        ==> ?s. FINITE s /\ s SUBSET group_carrier(FST M) /\
                module_span r M s = group_carrier(FST M) /\
                !c. (!x. x IN s ==> c x IN ring_carrier r) /\
                    group_sum (FST M) s (\x. SND M (c x) x) = group_id(FST M)
                    ==> !x. x IN s ==> ~ring_unit r (c x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[finitely_generated_module] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n s. FINITE s /\ s SUBSET group_carrier G /\
          module_span r (G,e:A->B->B) s = group_carrier G /\ CARD s = n`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN X_GEN_TAC `a:B` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CARD(t DELETE (a:B))`) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC CARD_PSUBSET THEN
    ASM SET_TAC[];
    REWRITE_TAC[]] THEN
  EXISTS_TAC `t DELETE (a:B)` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`;
                 `c:B->A`; `a:B`] MODULE_SPAN_DELETE_UNIT_RELATION) THEN
  ASM_SIMP_TAC[FINITE_DELETE] THEN DISCH_TAC THEN ASM SET_TAC[]);;

let PROJECTIVE_MODULE_LOCAL_FREE = prove
 (`!r (M:B group#(A->B->B)).
        local_ring r /\ module r M /\ finitely_generated_module r M /\
        projective_module r M
        ==> ?b. FINITE b /\ module_basis r M b`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    FINITELY_GENERATED_MODULE_NONUNIT_RELATIONS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `free_module (r:A ring) (s:B->bool)`;
                 `\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x)`]
    PROJECTIVE_MODULE_EPIMORPHISM_SPLITS) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_EPIMORPHISM_GEN; FST] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
      MODULE_SPAN_FREE_MODULE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
    DISCH_THEN(X_CHOOSE_THEN `g:B->(B->A)` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `m = {a:A | a IN ring_carrier r /\ ~ring_unit r a}` THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`;
    `module_ideal_product r (free_module (r:A ring) (s:B->bool)) m
       (group_carrier(FST(free_module r s)))`] SUBMODULE_CLOSED)) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(free_module r (s:B->bool))) /\
        group_sum G s (\x. (e:A->B->B) (z x) x) = group_id G
        ==> z IN module_ideal_product r (free_module r s) m
                   (group_carrier(FST(free_module r s)))`
  (LABEL_TAC "K") THENL
   [X_GEN_TAC `z:B->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:B. x IN s ==> z x IN (m:A->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:B->A`) THEN
      UNDISCH_TAC
       `(z:B->A) IN group_carrier(FST(free_module r (s:B->bool)))` THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FREE_MODULE_EXPANSION) THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPEC
     `\w:B->A. w IN module_ideal_product r (free_module r (s:B->bool)) m
                      (group_carrier(FST(free_module r s)))`
     GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `i:B` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
      `SND(free_module (r:A ring) (s:B->bool))`] MODULE_IDEAL_PRODUCT_INC)) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `g:B->(B->A)`)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> is_abs(rand(concl th)))) THEN
  REWRITE_TAC[FST] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[group_homomorphism; FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> is_abs(rand(concl th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN
   `group_setmul (FST(free_module r (s:B->bool)))
      (IMAGE (g:B->(B->A)) (group_carrier G))
      (module_ideal_product r (free_module r s) m
         (group_carrier(FST(free_module r s)))) =
    group_carrier(FST(free_module r s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `z:B->A` THEN DISCH_TAC THEN
      ABBREV_TAC `y = group_sum G s (\x. (e:A->B->B) (z x) x)` THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `(g:B->(B->A)) y` THEN
      EXISTS_TAC
       `group_mul (FST(free_module r (s:B->bool)))
          (group_inv (FST(free_module r s)) ((g:B->(B->A)) y)) z` THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
        USE_THEN "K" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LINV];
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID]]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`;
    `IMAGE (g:B->(B->A)) (group_carrier G)`] MODULE_NAKAYAMA_LOCAL)) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_CARRIER];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism r (free_module r s,(G,e))
      (\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_ISOMORPHISM_GEN; group_isomorphism;
                group_isomorphisms; FST] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; EXISTS_TAC `g:B->(B->A)`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o REWRITE_RULE[FST] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> is_abs(rand(concl th)))) THEN
      REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o REWRITE_RULE[FST] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> rand(concl th) = `g:B->(B->A)`)) THEN
      REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                         is_comb(rator(lhs(concl th))) &&
                         rator(rator(lhs(concl th))) =
                         `IMAGE:(B->B->A)->(B->bool)->(B->A)->bool`)) THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:B->bool)`;
                 `(G:B group,e:A->B->B)`;
                 `\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x)`;
                 `IMAGE (free_module_basis (r:A ring) (s:B->bool)) s`]
    MODULE_BASIS_ISOMORPHIC_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:B. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`; `i:B`] GROUP_SUM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite presentation, base change and localization of projective modules.  *)
(* If f has a section g, the complementary projection x |-> x - g(f(x)) has  *)
(* image the kernel of f (MODULE_EXACTNESS_RETRACTION), so a finitely        *)
(* generated projective module is finitely presented                         *)
(* (FINITELY_PRESENTED_PROJECTIVE_MODULE; Stacks 00NX). Base change          *)
(* preserves projectivity, since it turns M as a retract of free_module r    *)
(* (carrier M) into a retract of a module isomorphic to free_module s        *)
(* (carrier M) (PROJECTIVE_MODULE_BASE_CHANGE); so does localization, which  *)
(* is a base change. Hence a finitely generated projective module is free at *)
(* every prime p, over the local ring of fractions with denominators outside *)
(* p (PROJECTIVE_MODULE_LOCALLY_FREE; Matsumura, Theorem 7.12, the "only if" *)
(* part; Stacks 00NX).                                                       *)
(* ------------------------------------------------------------------------- *)

let FINITELY_PRESENTED_PROJECTIVE_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finitely_generated_module r M /\ projective_module r M
        ==> finitely_presented_module r M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool`
   (X_CHOOSE_THEN `f:(B->A)->B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `free_module (r:A ring) (s:B->bool)`; `f:(B->A)->B`]
    PROJECTIVE_MODULE_EPIMORPHISM_SPLITS) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->(B->A)` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (s:B->bool)`;
    `free_module (r:A ring) (s:B->bool)`; `M:B group#(A->B->B)`;
    `s:B->bool`;
    `\x. group_mul (FST(free_module (r:A ring) (s:B->bool))) x
           (group_inv (FST(free_module r s))
             ((g:B->(B->A)) ((f:(B->A)->B) x)))`;
    `f:(B->A)->B`] FINITELY_PRESENTED_MODULE_EXACT) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               ISOMORPHIC_MODULE_REFL] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `f:(B->A)->B`; `g:B->(B->A)`] MODULE_EXACTNESS_RETRACTION)) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE]);;

let PROJECTIVE_MODULE_BASE_CHANGE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M /\ projective_module r M
        ==> projective_module s (base_change_module (r,s) h M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:B->(B->A)` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [projective_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    MODULE_EPIMORPHISM_FREE_MODULE_CARRIER) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
  ABBREV_TAC `p = \c:B->A. group_sum (FST(M:B group#(A->B->B)))
                             (group_carrier(FST M)) (\y. SND M (c y) y)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
                    ==> (p:(B->A)->B) (g x) = x` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `F' = free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B))))` THEN
  SUBGOAL_THEN `module r (F':(B->A)group#(A->(B->A)->(B->A)))` ASSUME_TAC
  THENL [EXPAND_TAC "F'" THEN REWRITE_TAC[MODULE_FREE_MODULE]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `FST(F':(B->A)group#(A->(B->A)->(B->A)))`;
    `SND(F':(B->A)group#(A->(B->A)->(B->A)))`; `g:B->(B->A)`]
   BASE_CHANGE_MAP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(F':(B->A)group#(A->(B->A)->(B->A)))`;
    `SND(F':(B->A)group#(A->(B->A)->(B->A)))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `p:(B->A)->B`] BASE_CHANGE_MAP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`s:C ring`; `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `base_change_module (r,s) (h:A->C)
       (F':(B->A)group#(A->(B->A)->(B->A)))`;
    `base_change_map (r,s) (h:A->C)
       (M:B group#(A->B->B),F':(B->A)group#(A->(B->A)->(B->A))) g`;
    `base_change_map (r,s) (h:A->C)
       (F':(B->A)group#(A->(B->A)->(B->A)),M:B group#(A->B->B)) p`]
   PROJECTIVE_MODULE_RETRACT) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`s:C ring`;
      `free_module (s:C ring) (group_carrier(FST(M:B group#(A->B->B))))`;
      `base_change_module (r,s) (h:A->C)
         (F':(B->A)group#(A->(B->A)->(B->A)))`]
     PROJECTIVE_MODULE_ISOMORPHIC) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_BASE_CHANGE_MODULE;
                 PROJECTIVE_MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_BASE_CHANGE_MODULE] THEN
    EXPAND_TAC "F'" THEN ASM_SIMP_TAC[ISOMORPHIC_BASE_CHANGE_FREE_MODULE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `g:B->(B->A)`)) THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
    `M:B group#(A->B->B)`;
    `tensor_module r (algebra_module (r:A ring,s:C ring) h,
                      M:B group#(A->B->B))`;
    `\z. base_change_map (r,s) (h:A->C)
           (F':(B->A)group#(A->(B->A)->(B->A)),M:B group#(A->B->B)) p
           (base_change_map (r,s) h (M,F') g z)`;
    `\z:((C#B)->A)->bool. z`] MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
  REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[base_change_map] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `tensor_module r (algebra_module (r:A ring,s:C ring) h,
                       F':(B->A)group#(A->(B->A)->(B->A)))` THEN
    REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
        `M:B group#(A->B->B)`; `algebra_module (r:A ring,s:C ring) h`;
        `F':(B->A)group#(A->(B->A)->(B->A))`; `\c:C. c`; `g:B->(B->A)`]
       TENSOR_MODULE_MAP_GEN);
      MP_TAC(ISPECL
       [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
        `F':(B->A)group#(A->(B->A)->(B->A))`;
        `algebra_module (r:A ring,s:C ring) h`;
        `M:B group#(A->B->B)`; `\c:C. c`; `p:(B->A)->B`]
       TENSOR_MODULE_MAP_GEN)] THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ID];
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[]]);;

let PROJECTIVE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ projective_module r M
        ==> projective_module (ring_localization r s)
                              (module_localization r s M)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (M:B group#(A->B->B))`;
    `module_localization r (s:A->bool) (M:B group#(A->B->B))`]
   PROJECTIVE_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_BASE_CHANGE_MODULE;
               RING_HOMOMORPHISM_FRACTIONATE;
               PROJECTIVE_MODULE_BASE_CHANGE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_BASE_CHANGE_MODULE;
               RING_HOMOMORPHISM_FRACTIONATE;
               ISOMORPHIC_LOCALIZATION_BASE_CHANGE]);;

let PROJECTIVE_MODULE_LOCALLY_FREE = prove
 (`!r (M:B group#(A->B->B)) p.
        module r M /\ finitely_generated_module r M /\
        projective_module r M /\ prime_ideal r p
        ==> ?b. FINITE b /\
                module_basis (ring_localization r (ring_carrier r DIFF p))
                  (module_localization r (ring_carrier r DIFF p) M) b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PROJECTIVE_MODULE_LOCAL_FREE THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  ASM_SIMP_TAC[LOCAL_RING_LOCALIZATION; MODULE_MODULE_LOCALIZATION;
               FINITELY_GENERATED_MODULE_LOCALIZATION;
               PROJECTIVE_MODULE_LOCALIZATION]);;

(* ------------------------------------------------------------------------- *)
(* Finitely presented flat modules over a local ring are free                *)
(* (FLAT_FINITELY_PRESENTED_MODULE_LOCAL_FREE; Matsumura, Theorem 7.10,      *)
(* which needs M only finite; Stacks 00NX and 00NZ). Let f: N -> M be onto   *)
(* with kernel K, and j an ideal such that j (x) M -> M is injective, for    *)
(* instance with M flat. Then K INTER jN SUBSET jK                           *)
(* (IDEAL_TENSOR_MONOMORPHISM_KERNEL_IDEAL_PRODUCT and                       *)
(* FLAT_MODULE_KERNEL_IDEAL_PRODUCT; the vanishing of Tor_1(M, r/j) of       *)
(* Matsumura, Theorem 7.8, without Tor). An element x of K INTER jN is the   *)
(* multiplication image of some t in j (x) N. The injectivity puts t in the  *)
(* kernel of j (x) N -> j (x) M, which by right exactness is the image of j  *)
(* (x) K, and that multiplies into jK. For the cover of M by the free module *)
(* on a generating set of least size, the kernel K lies in mF                *)
(* (FINITELY_GENERATED_MODULE_LOCAL_MINIMAL_COVER), so K = mK; K is finitely *)
(* generated because M is finitely presented, so K = 0 by Nakayama's lemma.  *)
(* The algebra forms FLAT_FINITELY_PRESENTED_ALGEBRA_LOCAL_FREE and          *)
(* FLAT_FINITE_ALGEBRA_NOETHERIAN_LOCAL_FREE give a finite basis of a flat   *)
(* algebra that is finitely presented, or finite over a Noetherian local     *)
(* ring.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) h t.
        module r P /\ submodule r P t /\
        module_homomorphism r (tensor_module r (M,N),P) h /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> h(module_tensor r (M,N) x y) IN t)
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N))) ==> h z IN t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `P:D group`; `g:A->D->D`; `h:(((B#C)->A)->bool)->D`; `t:D->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `P:D group`; `g:A->D->D`; `h:(((B#C)->A)->bool)->D`; `t:D->bool`]
   SUBMODULE_HOMOMORPHIC_PREIMAGE)) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `{module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) x y |
      x,y | x IN group_carrier G /\ y IN group_carrier H}`;
    `{z | z IN group_carrier(FST(tensor_module r
                 ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))) /\
          (h:(((B#C)->A)->bool)->D) z IN t}`]
   MODULE_SPAN_MINIMAL)) THEN
  ASM_REWRITE_TAC[MODULE_SPAN_MODULE_TENSOR] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    SET_TAC[]]);;

let IDEAL_TENSOR_MONOMORPHISM_KERNEL_IDEAL_PRODUCT = prove
 (`!r (N:C group#(A->C->C)) (M:B group#(A->B->B)) f j.
        module r N /\ module r M /\ ring_ideal r j /\
        module_epimorphism r (N,M) f /\
        module_monomorphism r
         (tensor_module r
           ((subgroup_generated (ring_additive_group r) j,ring_mul r),M),M)
         (tensor_lift r
           ((subgroup_generated (ring_additive_group r) j,ring_mul r),M)
           M (SND M))
        ==> group_kernel (FST N,FST M) f INTER
            module_ideal_product r N j (group_carrier(FST N)) SUBSET
            module_ideal_product r N j (group_kernel (FST N,FST M) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "monoM"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_RING_IDEAL) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `f:C->B`]
   SUBMODULE_GROUP_KERNEL)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `k = group_kernel (FST(N:C group#(A->C->C)),FST(M:B group#(A->B->B))) f` THEN
  DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
    `k:C->bool`] MODULE_SUBMODULE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (FST(N:C group#(A->C->C))) k) = k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(N:C group#(A->C->C))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_exactness r
     ((subgroup_generated (FST(N:C group#(A->C->C))) k,SND N),N,
      (M:B group#(A->B->B))) ((\x. x),f)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; FST; IMAGE_ID] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; t]
                                    MODULE_BILINEAR_RING_IDEAL))
   [`N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
    `(subgroup_generated (FST(N:C group#(A->C->C))) k,SND N)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) (j:A->bool),
         ring_mul r)` THEN
  ABBREV_TAC
   `K' = (subgroup_generated (FST(N:C group#(A->C->C))) k,SND N)` THEN
  SUBGOAL_THEN
   `group_carrier(FST(K':C group#(A->C->C))) = k /\
    SND K' = SND(N:C group#(A->C->C))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K'" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(FST(J:A group#(A->A->A))) = j`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      ((K':C group#(A->C->C)),(N:C group#(A->C->C))) (\x:C. x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K'" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `N:C group#(A->C->C)`;
                 `N:C group#(A->C->C)`; `SND(N:C group#(A->C->C))`]
    TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`; `SND(M:B group#(A->B->B))`]
    TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `K':C group#(A->C->C)`;
                 `K':C group#(A->C->C)`; `SND(N:C group#(A->C->C))`]
    TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `K':C group#(A->C->C)`;
                 `J:A group#(A->A->A)`; `N:C group#(A->C->C)`;
                 `\z:A. z`; `\x:C. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `N:C group#(A->C->C)`;
                 `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `\z:A. z`; `f:C->B`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `K':C group#(A->C->C)`; `N:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `J:A group#(A->A->A)`;
                 `\x:C. x`; `f:C->B`] TENSOR_MODULE_RIGHT_EXACT_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `muN = tensor_lift (r:A ring) (J:A group#(A->A->A),N) N
                      (SND(N:C group#(A->C->C)))` THEN
  ABBREV_TAC
   `muM = tensor_lift (r:A ring) (J:A group#(A->A->A),M) M
                      (SND(M:B group#(A->B->B)))` THEN
  ABBREV_TAC
   `muK = tensor_lift (r:A ring) (J:A group#(A->A->A),K') K'
                      (SND(N:C group#(A->C->C)))` THEN
  ABBREV_TAC
   `ti = tensor_module_map (r:A ring)
          (J:A group#(A->A->A),K':C group#(A->C->C))
          (J,N:C group#(A->C->C)) (\z:A. z) (\x:C. x)` THEN
  ABBREV_TAC
   `tf = tensor_module_map (r:A ring)
          (J:A group#(A->A->A),N:C group#(A->C->C))
          (J,M:B group#(A->B->B)) (\z:A. z) (f:C->B)` THEN
  SUBGOAL_THEN `!y:C. y IN k ==> y IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `k:C->bool`] SUBMODULE_IMP_SUBSET)) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      (tensor_module r (J:A group#(A->A->A),K':C group#(A->C->C)),
       (N:C group#(A->C->C)))
      (muK:(((A#C)->A)->bool)->C)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `muK = (\x:C. x) o (muK:(((A#C)->A)->bool)->C)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `K':C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN j ==> a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
              (J:A group#(A->A->A),N:C group#(A->C->C))))
        ==> (f:C->B) (muN z) = (muM:(((A#B)->A)->bool)->B) (tf z)`
  (LABEL_TAC "natA") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `N:C group#(A->C->C)`;
      `M:B group#(A->B->B)`;
      `\z. (f:C->B) ((muN:(((A#C)->A)->bool)->C) z)`;
      `\z. (muM:(((A#B)->A)->bool)->B)
             ((tf:(((A#C)->A)->bool)->(((A#B)->A)->bool)) z)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
              (J:A group#(A->A->A),K':C group#(A->C->C))))
        ==> (muN:(((A#C)->A)->bool)->C) (ti z) =
            (muK:(((A#C)->A)->bool)->C) z`
  (LABEL_TAC "natB") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `K':C group#(A->C->C)`;
      `N:C group#(A->C->C)`;
      `\z. (muN:(((A#C)->A)->bool)->C)
             ((ti:(((A#C)->A)->bool)->(((A#C)->A)->bool)) z)`;
      `muK:(((A#C)->A)->bool)->C`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (J:A group#(A->A->A),N:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r N j (group_carrier(FST(N:C group#(A->C->C))))
    SUBSET IMAGE (muN:(((A#C)->A)->bool)->C)
             (group_carrier(FST(tensor_module r
                (J:A group#(A->A->A),N:C group#(A->C->C)))))`
  (LABEL_TAC "imN") THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `j:A->bool`; `group_carrier(FST(N:C group#(A->C->C)))`;
      `IMAGE (muN:(((A#C)->A)->bool)->C)
             (group_carrier(FST(tensor_module r
                (J:A group#(A->A->A),N:C group#(A->C->C)))))`]
     MODULE_IDEAL_PRODUCT_MINIMAL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC
       `tensor_module r (J:A group#(A->A->A),N:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`;
        `FST(tensor_module r (J:A group#(A->A->A),N:C group#(A->C->C)))`;
        `SND(tensor_module r (J:A group#(A->A->A),N:C group#(A->C->C)))`]
       SUBMODULE_CARRIER)) THEN
      REWRITE_TAC[MODULE_TENSOR_MODULE];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `module_tensor r (J:A group#(A->A->A),N:C group#(A->C->C))
                    a y` THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                     `N:C group#(A->C->C)`] MODULE_TENSOR_BILINEAR_GEN) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `J:A group#(A->A->A)`; `K':C group#(A->C->C)`;
    `N:C group#(A->C->C)`; `muK:(((A#C)->A)->bool)->C`;
    `module_ideal_product r (N:C group#(A->C->C)) j k`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`]
     MODULE_IDEAL_PRODUCT_INC)) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "imK")] THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:C` THEN STRIP_TAC THEN
  USE_THEN "imN" (MP_TAC o SPEC `x:C` o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((A#C)->A)->bool`
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(f:C->B) x = group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(x:C) IN group_kernel (FST(N:C group#(A->C->C)),
                             FST(M:B group#(A->B->B))) f`
    MP_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(tf:(((A#C)->A)->bool)->(((A#B)->A)->bool)) t =
    group_id(FST(tensor_module r
      (J:A group#(A->A->A),M:B group#(A->B->B))))`
  ASSUME_TAC THENL
   [REMOVE_THEN "monoM" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) =
                         `tf:(((A#C)->A)->bool)->(((A#B)->A)->bool)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `muM:(((A#B)->A)->bool)->B`)) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "natA" (MP_TAC o SPEC `t:((A#C)->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `IMAGE (ti:(((A#C)->A)->bool)->(((A#C)->A)->bool))
      (group_carrier(FST(tensor_module r
         (J:A group#(A->A->A),K':C group#(A->C->C))))) =
    {x | x IN group_carrier(FST(tensor_module r (J,N:C group#(A->C->C)))) /\
         (tf:(((A#C)->A)->bool)->(((A#B)->A)->bool)) x =
         group_id(FST(tensor_module r (J,M:B group#(A->B->B))))}` THEN
  DISCH_THEN(MP_TAC o SPEC `t:((A#C)->A)->bool` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((A#C)->A)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rhs(concl th) = `x:C`)) THEN
  ASM_SIMP_TAC[]);;

let FLAT_MODULE_KERNEL_IDEAL_PRODUCT = prove
 (`!r (N:C group#(A->C->C)) (M:B group#(A->B->B)) f j.
        module r N /\ module r M /\ flat_module r M /\ ring_ideal r j /\
        module_epimorphism r (N,M) f
        ==> group_kernel (FST N,FST M) f INTER
            module_ideal_product r N j (group_carrier(FST N)) SUBSET
            module_ideal_product r N j (group_kernel (FST N,FST M) f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IDEAL_TENSOR_MONOMORPHISM_KERNEL_IDEAL_PRODUCT THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [flat_module]) THEN
  ASM_REWRITE_TAC[]);;

let FINITELY_GENERATED_MODULE_LOCAL_MINIMAL_COVER = prove
 (`!r (M:B group#(A->B->B)).
        local_ring r /\ module r M /\ finitely_generated_module r M
        ==> ?s. FINITE s /\ s SUBSET group_carrier(FST M) /\
                module_span r M s = group_carrier(FST M) /\
                group_kernel (FST(free_module r s),FST M)
                  (\c. group_sum (FST M) s (\x. SND M (c x) x)) SUBSET
                module_ideal_product r (free_module r s)
                  {a | a IN ring_carrier r /\ ~ring_unit r a}
                  (group_carrier(FST(free_module r s)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    FINITELY_GENERATED_MODULE_NONUNIT_RELATIONS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "nu"))))) THEN
  EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = {a:A | a IN ring_carrier r /\ ~ring_unit r a}` THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`;
    `module_ideal_product r (free_module (r:A ring) (s:B->bool)) m
       (group_carrier(FST(free_module r s)))`] SUBMODULE_CLOSED)) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (K ALL_TAC))))) THEN
  REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `z:B->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN s ==> z x IN (m:A->bool)` ASSUME_TAC THENL
   [USE_THEN "nu" (MP_TAC o SPEC `z:B->A`) THEN
    UNDISCH_TAC
     `(z:B->A) IN group_carrier(FST(free_module r (s:B->bool)))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FREE_MODULE_EXPANSION) THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPEC
   `\w:B->A. w IN module_ideal_product r (free_module r (s:B->bool)) m
                    (group_carrier(FST(free_module r s)))`
   GROUP_SUM_CLOSED)) THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:B` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`] MODULE_IDEAL_PRODUCT_INC)) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE]);;

let FLAT_FINITELY_PRESENTED_MODULE_LOCAL_FREE = prove
 (`!r (M:B group#(A->B->B)).
        local_ring r /\ module r M /\ finitely_presented_module r M /\
        flat_module r M
        ==> ?b. FINITE b /\ module_basis r M b`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    FINITELY_GENERATED_MODULE_LOCAL_MINIMAL_COVER) THEN
  ASM_SIMP_TAC[FINITELY_PRESENTED_IMP_FINITELY_GENERATED_MODULE; FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism r (free_module r s,(G,e))
      (\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN; FST] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
      MODULE_SPAN_FREE_MODULE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
    ALL_TAC] THEN
  ABBREV_TAC `m = {a:A | a IN ring_carrier r /\ ~ring_unit r a}` THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (s:B->bool)`;
    `(G:B group,e:A->B->B)`;
    `\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x)`; `m:A->bool`]
   FLAT_MODULE_KERNEL_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; FST] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`;
    `\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x)`]
   FINITELY_PRESENTED_MODULE_KERNEL) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`; `G:B group`; `e:A->B->B`;
    `\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x)`]
   SUBMODULE_GROUP_KERNEL)) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  ABBREV_TAC
   `k = group_kernel (FST(free_module (r:A ring) (s:B->bool)),G)
          (\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x))` THEN
  SUBGOAL_THEN
   `(k:(B->A)->bool) SUBSET
    module_ideal_product r (free_module (r:A ring) (s:B->bool)) m k`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(k:(B->A)->bool) SUBSET
       module_ideal_product r (free_module (r:A ring) (s:B->bool)) m
         (group_carrier(FST(free_module r s)))`;
      `(k:(B->A)->bool) INTER
       module_ideal_product r (free_module (r:A ring) (s:B->bool)) m
         (group_carrier(FST(free_module r s))) SUBSET
       module_ideal_product r (free_module r s) m k`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`; `k:(B->A)->bool`]
   MODULE_SUBMODULE)) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`; `k:(B->A)->bool`]
   SUBMODULE_CLOSED)) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (FST(free_module (r:A ring) (s:B->bool))) k) = k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `SND(free_module (r:A ring) (s:B->bool))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET k
        ==> module_span r (subgroup_generated
               (FST(free_module (r:A ring) (s:B->bool))) k,
               SND(free_module r s)) t =
            module_span r (free_module r s) t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
      `SND(free_module (r:A ring) (s:B->bool))`; `k:(B->A)->bool`;
      `t:(B->A)->bool`] MODULE_SPAN_SUBGROUP_GENERATED)) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (s:B->bool))`;
    `SND(free_module (r:A ring) (s:B->bool))`; `d:(B->A)->bool`]
   MODULE_SPAN_SUPERSET)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (FST(free_module (r:A ring) (s:B->bool))) k`;
    `SND(free_module (r:A ring) (s:B->bool))`; `m:A->bool`]
   MODULE_NAKAYAMA_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[finitely_generated_module] THEN
      EXISTS_TAC `d:(B->A)->bool` THEN ASM_SIMP_TAC[];
      EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[LOCAL_RING_UNIT_ADD_NONUNIT];
      REWRITE_TAC[module_ideal_product] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `{SND(free_module (r:A ring) (s:B->bool)) a x | a,x |
         a IN m /\ x IN k} SUBSET k`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(a:A) IN m` THEN EXPAND_TAC "m" THEN
        SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM MODULE_IDEAL_PRODUCT_GEN] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_SUBSET THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE]];
    ASM_REWRITE_TAC[SUBGROUP_GENERATED] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism r (free_module r s,(G,e))
      (\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
    SUBGOAL_THEN
     `group_homomorphism (FST(free_module (r:A ring) (s:B->bool)),G)
        (\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> is_abs(rand(concl th)))) THEN
      REWRITE_TAC[FST];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`FST(free_module (r:A ring) (s:B->bool))`; `G:B group`;
      `\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x)`]
     GROUP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[group_monomorphism] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:B->bool)`;
                 `(G:B group,e:A->B->B)`;
                 `\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x)`;
                 `IMAGE (free_module_basis (r:A ring) (s:B->bool)) s`]
    MODULE_BASIS_ISOMORPHIC_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:B. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`; `i:B`] GROUP_SUM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]);;

let FLAT_FINITELY_PRESENTED_ALGEBRA_LOCAL_FREE = prove
 (`!r s (h:A->B).
        local_ring r /\ ring_homomorphism(r,s) h /\
        finitely_presented_module r (algebra_module (r,s) h) /\
        flat_module r (algebra_module (r,s) h)
        ==> ?b. FINITE b /\ module_basis r (algebra_module (r,s) h) b`,
  MESON_TAC[FLAT_FINITELY_PRESENTED_MODULE_LOCAL_FREE; MODULE_ALGEBRA_MODULE]);;

let FLAT_FINITE_ALGEBRA_NOETHERIAN_LOCAL_FREE = prove
 (`!r s (h:A->B).
        noetherian_ring r /\ local_ring r /\ ring_homomorphism(r,s) h /\
        finitely_generated_module r (algebra_module (r,s) h) /\
        flat_module r (algebra_module (r,s) h)
        ==> ?b. FINITE b /\ module_basis r (algebra_module (r,s) h) b`,
  MESON_TAC[FLAT_FINITELY_PRESENTED_ALGEBRA_LOCAL_FREE;
            NOETHERIAN_FINITELY_PRESENTED_MODULE; MODULE_ALGEBRA_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Flat base change. If M is flat over r then its base change along h: r ->  *)
(* s is flat over s (FLAT_MODULE_BASE_CHANGE; Matsumura, Section 7, change   *)
(* of coefficient ring (1); Stacks 00HI). For an injection u: N' -> N of     *)
(* s-modules, the cancellation isomorphisms between N' (x)_s (s (x)_r M) and *)
(* N' (x)_r M (TENSOR_MODULE_BASE_CHANGE_CANCEL) carry u (x)_s 1 to u (x)_r  *)
(* 1, which is injective by flatness over r; the two composites agree on the *)
(* tensors p (x) (1 (x) x), which suffices by                                *)
(* BASE_CHANGE_MODULE_HOMOMORPHISM_EQ. So localization preserves flatness    *)
(* (FLAT_MODULE_MODULE_LOCALIZATION), and a finitely presented flat module   *)
(* is free at every prime p (FLAT_FINITELY_PRESENTED_MODULE_LOCALLY_FREE;    *)
(* Stacks 00NX, (1) implies (4)).                                            *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_BASE_CHANGE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M /\ flat_module r M
        ==> flat_module s (base_change_module (r,s) h M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_MODULE_SPECIAL_TYPE THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN
  MAP_EVERY X_GEN_TAC
   [`N':C group#(C->C->C)`; `N:C group#(C->C->C)`; `u:C->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `N':C group#(C->C->C)`;
                 `M:B group#(A->B->B)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:(((C#(((C#B)->A)->bool))->C)->bool)->(((C#B)->A)->bool)`
   (X_CHOOSE_THEN
    `g1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->C)->bool)`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `N:C group#(C->C->C)`;
                 `M:B group#(A->B->B)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f2:(((C#(((C#B)->A)->bool))->C)->bool)->(((C#B)->A)->bool)`
   (X_CHOOSE_THEN
    `g2:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->C)->bool)`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(N':C group#(C->C->C))`; `SND(N':C group#(C->C->C))`]
   MODULE_RESTRICT_SCALARS)) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(N:C group#(C->C->C))`; `SND(N:C group#(C->C->C))`]
   MODULE_RESTRICT_SCALARS)) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(N':C group#(C->C->C))`; `SND(N':C group#(C->C->C))`;
    `FST(N:C group#(C->C->C))`; `SND(N:C group#(C->C->C))`; `u:C->C`]
   MODULE_HOMOMORPHISM_RESTRICT_SCALARS)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `Nr' = (FST(N':C group#(C->C->C)),\a. SND N' ((h:A->C) a))` THEN
  ABBREV_TAC `Nr = (FST(N:C group#(C->C->C)),\a. SND N ((h:A->C) a))` THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `Nr':C group#(A->C->C)`; `Nr:C group#(A->C->C)`; `u:C->C`]
    FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ANTS_TAC THENL
   [EXPAND_TAC "Nr'" THEN ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "injr")) THEN
  UNDISCH_THEN
   `!x y. x IN group_carrier(FST(N':C group#(C->C->C))) /\
          y IN group_carrier(FST N') /\ (u:C->C) x = u y ==> x = y`
   (K ALL_TAC) THEN
  REMOVE_THEN "injr" MP_TAC THEN
  SUBGOAL_THEN
   `FST(Nr':C group#(A->C->C)) = FST(N':C group#(C->C->C)) /\
    FST(Nr:C group#(A->C->C)) = FST(N:C group#(C->C->C))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Nr'"; "Nr"] THEN REWRITE_TAC[FST]; ALL_TAC] THEN
  ABBREV_TAC
   `Tr = tensor_module_map (r:A ring)
          (Nr':C group#(A->C->C),M:B group#(A->B->B))
          (Nr:C group#(A->C->C),M) (u:C->C) (\x:B. x)` THEN
  ABBREV_TAC
   `B' = base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))` THEN
  MP_TAC(ISPECL [`r:A ring`; `Nr':C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `Nr:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `u:C->C`; `\x:B. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> concl th =
     `module_homomorphism s (N':C group#(C->C->C),N) (u:C->C)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> concl th =
     `module_homomorphism s (N':C group#(C->C->C),N) (u:C->C)`)) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier s
        ==> !z. z IN group_carrier(FST(tensor_module r
                  (Nr':C group#(A->C->C),M:B group#(A->B->B))))
                ==> (Tr:(((C#B)->A)->bool)->(((C#B)->A)->bool))
                      (SND(left_tensor_module (r,s) (h:A->C)
                            (N':C group#(C->C->C),M)) c z) =
                    SND(left_tensor_module (r,s) h
                         (N:C group#(C->C->C),M)) c (Tr z)`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `N':C group#(C->C->C)`;
                   `M:B group#(A->B->B)`; `c:C`] LEFT_TENSOR_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `N:C group#(C->C->C)`;
                   `M:B group#(A->B->B)`; `c:C`] LEFT_TENSOR_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `Nr':C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `tensor_module r (Nr:C group#(A->C->C),M:B group#(A->B->B))`;
      `\z. (Tr:(((C#B)->A)->bool)->(((C#B)->A)->bool))
             (SND(left_tensor_module (r,s) (h:A->C)
                   (N':C group#(C->C->C),M:B group#(A->B->B))) c z)`;
      `\z. SND(left_tensor_module (r,s) (h:A->C)
                (N:C group#(C->C->C),M:B group#(A->B->B))) c
             ((Tr:(((C#B)->A)->bool)->(((C#B)->A)->bool)) z)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (Nr':C group#(A->C->C),M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (Nr:C group#(A->C->C),M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:B`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL [`c:C`; `x:C`] o MATCH_MP MODULE_SMUL_GEN o
          check (fun th -> concl th = `module s (N':C group#(C->C->C))`)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module s (B':(((C#B)->A)->bool)group#
                 (C->(((C#B)->A)->bool)->(((C#B)->A)->bool)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "B'" THEN ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:C ring`; `N':C group#(C->C->C)`;
    `B':(((C#B)->A)->bool)group#(C->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
    `N:C group#(C->C->C)`;
    `B':(((C#B)->A)->bool)group#(C->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
    `u:C->C`; `\x:((C#B)->A)->bool. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Ts = tensor_module_map s
          (N':C group#(C->C->C),
           B':(((C#B)->A)->bool)group#
              (C->(((C#B)->A)->bool)->(((C#B)->A)->bool)))
          (N,B') (u:C->C) (\x:((C#B)->A)->bool. x)` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `N':C group#(C->C->C)`;
                 `M:B group#(A->B->B)`] MODULE_LEFT_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `N:C group#(C->C->C)`;
                 `M:B group#(A->B->B)`] MODULE_LEFT_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism s
     (left_tensor_module (r,s) (h:A->C)
        (N':C group#(C->C->C),M:B group#(A->B->B)),
      left_tensor_module (r,s) h (N:C group#(C->C->C),M))
     (Tr:(((C#B)->A)->bool)->(((C#B)->A)->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; LEFT_TENSOR_MODULE] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> rand(concl th) =
               `Tr:(((C#B)->A)->bool)->(((C#B)->A)->bool)`)) THEN
      REWRITE_TAC[];
      USE_THEN "lin" (fun th -> SIMP_TAC[th])];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if can (term_match [] `module_isomorphism (s:R ring) (P,Q) (f:X->Y)`)
           (concl th)
    then CONJ th (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th) else th) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) &&
       can (term_match [] `module_isomorphism (s:R ring) (P,Q) (f:X->Y)`)
           (lhand(concl th))
    then STRIP_ASSUME_TAC th else NO_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let b = snd(strip_forall(concl th)) in
    is_imp b && is_eq(rand b) && is_var(lhand(rand b)))) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s
              (N':C group#(C->C->C),
               B':(((C#B)->A)->bool)group#
                  (C->(((C#B)->A)->bool)->(((C#B)->A)->bool)))))
        ==> (f2:(((C#(((C#B)->A)->bool))->C)->bool)->(((C#B)->A)->bool))
              ((Ts:(((C#(((C#B)->A)->bool))->C)->bool)->
                   (((C#(((C#B)->A)->bool))->C)->bool)) z) =
            (Tr:(((C#B)->A)->bool)->(((C#B)->A)->bool))
              ((f1:(((C#(((C#B)->A)->bool))->C)->bool)->
                   (((C#B)->A)->bool)) z)`
  (LABEL_TAC "phi") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`s:C ring`; `N':C group#(C->C->C)`;
      `B':(((C#B)->A)->bool)group#
          (C->(((C#B)->A)->bool)->(((C#B)->A)->bool))`;
      `left_tensor_module (r,s) (h:A->C)
         (N:C group#(C->C->C),M:B group#(A->B->B))`;
      `\z. (f2:(((C#(((C#B)->A)->bool))->C)->bool)->(((C#B)->A)->bool))
             ((Ts:(((C#(((C#B)->A)->bool))->C)->bool)->
                  (((C#(((C#B)->A)->bool))->C)->bool)) z)`;
      `\z. (Tr:(((C#B)->A)->bool)->(((C#B)->A)->bool))
             ((f1:(((C#(((C#B)->A)->bool))->C)->bool)->
                  (((C#B)->A)->bool)) z)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module s
         (N:C group#(C->C->C),
          B':(((C#B)->A)->bool)group#
             (C->(((C#B)->A)->bool)->(((C#B)->A)->bool)))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `left_tensor_module (r,s) (h:A->C)
          (N':C group#(C->C->C),M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
        X_GEN_TAC `p:C` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`s:C ring`; `N':C group#(C->C->C)`;
          `B':(((C#B)->A)->bool)group#
              (C->(((C#B)->A)->bool)->(((C#B)->A)->bool))`]
         MODULE_BILINEAR_MODULE_TENSOR) THEN
        ASM_REWRITE_TAC[MODULE_BILINEAR_ALT] THEN
        DISCH_THEN(MP_TAC o SPEC `p:C` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(BETA_RULE(REWRITE_RULE[PAIR] (ISPECL
         [`r:A ring`; `s:C ring`; `h:A->C`;
          `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
          `FST(left_tensor_module (r,s) (h:A->C)
                 (N:C group#(C->C->C),M:B group#(A->B->B)))`;
          `SND(left_tensor_module (r,s) (h:A->C)
                 (N:C group#(C->C->C),M:B group#(A->B->B)))`;
          `\w. (f2:(((C#(((C#B)->A)->bool))->C)->bool)->(((C#B)->A)->bool))
                 ((Ts:(((C#(((C#B)->A)->bool))->C)->bool)->
                      (((C#(((C#B)->A)->bool))->C)->bool))
                   (module_tensor s
                     (N':C group#(C->C->C),
                      B':(((C#B)->A)->bool)group#
                         (C->(((C#B)->A)->bool)->(((C#B)->A)->bool))) p w))`;
          `\w. (Tr:(((C#B)->A)->bool)->(((C#B)->A)->bool))
                 ((f1:(((C#(((C#B)->A)->bool))->C)->bool)->(((C#B)->A)->bool))
                   (module_tensor s
                     (N':C group#(C->C->C),
                      B':(((C#B)->A)->bool)group#
                         (C->(((C#B)->A)->bool)->(((C#B)->A)->bool))) p w))`]
         BASE_CHANGE_MODULE_HOMOMORPHISM_EQ))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
          EXISTS_TAC
           `tensor_module s
             (N:C group#(C->C->C),
              B':(((C#B)->A)->bool)group#
                 (C->(((C#B)->A)->bool)->(((C#B)->A)->bool)))` THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
          EXISTS_TAC
           `tensor_module s
             (N':C group#(C->C->C),
              B':(((C#B)->A)->bool)group#
                 (C->(((C#B)->A)->bool)->(((C#B)->A)->bool)))` THEN
          ASM_REWRITE_TAC[ETA_AX];
          MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
          EXISTS_TAC
           `left_tensor_module (r,s) (h:A->C)
              (N':C group#(C->C->C),M:B group#(A->B->B))` THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
          EXISTS_TAC
           `tensor_module s
             (N':C group#(C->C->C),
              B':(((C#B)->A)->bool)group#
                 (C->(((C#B)->A)->bool)->(((C#B)->A)->bool)))` THEN
          ASM_REWRITE_TAC[ETA_AX];
          X_GEN_TAC `x:B` THEN DISCH_TAC THEN
          SUBGOAL_THEN
           `module_tensor r
              (algebra_module (r,s) (h:A->C),M:B group#(A->B->B))
              (ring_1 s) x IN
            group_carrier(FST(B':(((C#B)->A)->bool)group#
                                 (C->(((C#B)->A)->bool)->
                                     (((C#B)->A)->bool))))`
          ASSUME_TAC THENL
           [EXPAND_TAC "B'" THEN REWRITE_TAC[BASE_CHANGE_MODULE] THEN
            MP_TAC(ISPECL
             [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
              `M:B group#(A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
            ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                         RING_ADDITIVE_GROUP; RING_1];
            ALL_TAC] THEN
          ASM_SIMP_TAC[RING_1] THEN
          MP_TAC(REWRITE_RULE[PAIR] (ISPECL
           [`s:C ring`; `FST(N:C group#(C->C->C))`;
            `SND(N:C group#(C->C->C))`] MODULE_1_SMUL)) THEN
          MP_TAC(REWRITE_RULE[PAIR] (ISPECL
           [`s:C ring`; `FST(N':C group#(C->C->C))`;
            `SND(N':C group#(C->C->C))`] MODULE_1_SMUL)) THEN
          ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "injr") THEN
  MAP_EVERY X_GEN_TAC
   [`z:((C#(((C#B)->A)->bool))->C)->bool`;
    `w:((C#(((C#B)->A)->bool))->C)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(f1:(((C#(((C#B)->A)->bool))->C)->bool)->(((C#B)->A)->bool)) z = f1 w`
  MP_TAC THENL
   [USE_THEN "injr" MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) =
        `f1:(((C#(((C#B)->A)->bool))->C)->bool)->(((C#B)->A)->bool)`)) THEN
    REWRITE_TAC[LEFT_TENSOR_MODULE] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REMOVE_THEN "phi" (fun th -> ASM_SIMP_TAC[GSYM th]);
    DISCH_THEN(MP_TAC o AP_TERM
     `g1:(((C#B)->A)->bool)->(((C#(((C#B)->A)->bool))->C)->bool)`) THEN
    ASM_SIMP_TAC[]]);;

let FLAT_MODULE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ flat_module r M
        ==> flat_module (ring_localization r s) (module_localization r s M)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (M:B group#(A->B->B))`;
    `module_localization r (s:A->bool) (M:B group#(A->B->B))`]
   FLAT_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_BASE_CHANGE_MODULE;
               RING_HOMOMORPHISM_FRACTIONATE; FLAT_MODULE_BASE_CHANGE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_BASE_CHANGE_MODULE;
               RING_HOMOMORPHISM_FRACTIONATE;
               ISOMORPHIC_LOCALIZATION_BASE_CHANGE]);;

let FLAT_FINITELY_PRESENTED_MODULE_LOCALLY_FREE = prove
 (`!r (M:B group#(A->B->B)) p.
        module r M /\ finitely_presented_module r M /\ flat_module r M /\
        prime_ideal r p
        ==> ?b. FINITE b /\
                module_basis (ring_localization r (ring_carrier r DIFF p))
                  (module_localization r (ring_carrier r DIFF p) M) b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FLAT_FINITELY_PRESENTED_MODULE_LOCAL_FREE THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  ASM_SIMP_TAC[LOCAL_RING_LOCALIZATION; MODULE_MODULE_LOCALIZATION;
               FINITELY_PRESENTED_MODULE_LOCALIZATION;
               FLAT_MODULE_MODULE_LOCALIZATION]);;

(* ------------------------------------------------------------------------- *)
(* Flatness through a flat cover. Let f: N -> M be onto with kernel K, and j *)
(* an ideal such that j (x) N -> N is injective. Then j (x) M -> M is        *)
(* injective as soon as K INTER jN SUBSET jK                                 *)
(* (IDEAL_TENSOR_MONOMORPHISM_FROM_KERNEL_IDEAL_PRODUCT). So if N is flat, M *)
(* is flat as soon as this holds for every ideal j                           *)
(* (FLAT_MODULE_FROM_KERNEL_IDEAL_PRODUCT). With the converse, this          *)
(* characterizes injectivity of j (x) M -> M                                 *)
(* (IDEAL_TENSOR_MONOMORPHISM_EQ_KERNEL_IDEAL_PRODUCT) and flatness of M     *)
(* (FLAT_MODULE_EQ_KERNEL_IDEAL_PRODUCT), the condition being Tor_1(r/j, M)  *)
(* = 0 (Matsumura, Theorem 7.7, with the ideal criterion; Stacks 00HD). An   *)
(* element z of j (x) M with zero image in M lifts to some t in j (x) N. The *)
(* image of t in N lies in K INTER jN, hence in jK, so it is also the image  *)
(* of some t' in j (x) K. Then t is the image of t' in j (x) N, because j    *)
(* (x) N -> N is injective, and z = 0 by exactness.                          *)
(* ------------------------------------------------------------------------- *)

let IDEAL_TENSOR_MONOMORPHISM_FROM_KERNEL_IDEAL_PRODUCT = prove
 (`!r (N:C group#(A->C->C)) (M:B group#(A->B->B)) f j.
        module r N /\ module r M /\ ring_ideal r j /\
        module_epimorphism r (N,M) f /\
        module_monomorphism r
         (tensor_module r
           ((subgroup_generated (ring_additive_group r) j,ring_mul r),N),N)
         (tensor_lift r
           ((subgroup_generated (ring_additive_group r) j,ring_mul r),N)
           N (SND N)) /\
        group_kernel (FST N,FST M) f INTER
        module_ideal_product r N j (group_carrier(FST N)) SUBSET
        module_ideal_product r N j (group_kernel (FST N,FST M) f)
        ==> module_monomorphism r
             (tensor_module r
               ((subgroup_generated (ring_additive_group r) j,ring_mul r),M),M)
             (tensor_lift r
               ((subgroup_generated (ring_additive_group r) j,ring_mul r),M)
               M (SND M))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "monoN") (LABEL_TAC "hyp")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_RING_IDEAL) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `f:C->B`]
   SUBMODULE_GROUP_KERNEL)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `k = group_kernel (FST(N:C group#(A->C->C)),FST(M:B group#(A->B->B))) f` THEN
  DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
    `k:C->bool`] MODULE_SUBMODULE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (FST(N:C group#(A->C->C))) k) = k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(N:C group#(A->C->C))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_exactness r
     ((subgroup_generated (FST(N:C group#(A->C->C))) k,SND N),N,
      (M:B group#(A->B->B))) ((\x. x),f)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; FST; IMAGE_ID] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; t]
                                    MODULE_BILINEAR_RING_IDEAL))
   [`N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
    `(subgroup_generated (FST(N:C group#(A->C->C))) k,SND N)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) (j:A->bool),
         ring_mul r)` THEN
  ABBREV_TAC
   `K' = (subgroup_generated (FST(N:C group#(A->C->C))) k,SND N)` THEN
  SUBGOAL_THEN
   `group_carrier(FST(K':C group#(A->C->C))) = k /\
    SND K' = SND(N:C group#(A->C->C))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K'" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(FST(J:A group#(A->A->A))) = j`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      ((K':C group#(A->C->C)),(N:C group#(A->C->C))) (\x:C. x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K'" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `N:C group#(A->C->C)`;
                 `N:C group#(A->C->C)`; `SND(N:C group#(A->C->C))`]
    TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`; `SND(M:B group#(A->B->B))`]
    TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `K':C group#(A->C->C)`;
                 `K':C group#(A->C->C)`; `SND(N:C group#(A->C->C))`]
    TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `K':C group#(A->C->C)`;
                 `J:A group#(A->A->A)`; `N:C group#(A->C->C)`;
                 `\z:A. z`; `\x:C. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `N:C group#(A->C->C)`;
                 `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `\z:A. z`; `f:C->B`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `K':C group#(A->C->C)`; `N:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `J:A group#(A->A->A)`;
                 `\x:C. x`; `f:C->B`] TENSOR_MODULE_RIGHT_EXACT_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `muN = tensor_lift (r:A ring) (J:A group#(A->A->A),N) N
                      (SND(N:C group#(A->C->C)))` THEN
  ABBREV_TAC
   `muM = tensor_lift (r:A ring) (J:A group#(A->A->A),M) M
                      (SND(M:B group#(A->B->B)))` THEN
  ABBREV_TAC
   `muK = tensor_lift (r:A ring) (J:A group#(A->A->A),K') K'
                      (SND(N:C group#(A->C->C)))` THEN
  ABBREV_TAC
   `ti = tensor_module_map (r:A ring)
          (J:A group#(A->A->A),K':C group#(A->C->C))
          (J,N:C group#(A->C->C)) (\z:A. z) (\x:C. x)` THEN
  ABBREV_TAC
   `tf = tensor_module_map (r:A ring)
          (J:A group#(A->A->A),N:C group#(A->C->C))
          (J,M:B group#(A->B->B)) (\z:A. z) (f:C->B)` THEN
  SUBGOAL_THEN `!y:C. y IN k ==> y IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `k:C->bool`] SUBMODULE_IMP_SUBSET)) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      (tensor_module r (J:A group#(A->A->A),K':C group#(A->C->C)),
       (N:C group#(A->C->C)))
      (muK:(((A#C)->A)->bool)->C)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `muK = (\x:C. x) o (muK:(((A#C)->A)->bool)->C)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `K':C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN j ==> a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
              (J:A group#(A->A->A),N:C group#(A->C->C))))
        ==> (f:C->B) (muN z) = (muM:(((A#B)->A)->bool)->B) (tf z)`
  (LABEL_TAC "natA") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `N:C group#(A->C->C)`;
      `M:B group#(A->B->B)`;
      `\z. (f:C->B) ((muN:(((A#C)->A)->bool)->C) z)`;
      `\z. (muM:(((A#B)->A)->bool)->B)
             ((tf:(((A#C)->A)->bool)->(((A#B)->A)->bool)) z)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
              (J:A group#(A->A->A),K':C group#(A->C->C))))
        ==> (muN:(((A#C)->A)->bool)->C) (ti z) =
            (muK:(((A#C)->A)->bool)->C) z`
  (LABEL_TAC "natB") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `K':C group#(A->C->C)`;
      `N:C group#(A->C->C)`;
      `\z. (muN:(((A#C)->A)->bool)->C)
             ((ti:(((A#C)->A)->bool)->(((A#C)->A)->bool)) z)`;
      `muK:(((A#C)->A)->bool)->C`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (J:A group#(A->A->A),N:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
              (J:A group#(A->A->A),N:C group#(A->C->C))))
        ==> (muN:(((A#C)->A)->bool)->C) z IN
            module_ideal_product r N j (group_carrier(FST N))`
  (LABEL_TAC "inN") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`]
     MODULE_IDEAL_PRODUCT_INC)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r N j (k:C->bool) SUBSET
    IMAGE (muK:(((A#C)->A)->bool)->C)
      (group_carrier(FST(tensor_module r
         (J:A group#(A->A->A),K':C group#(A->C->C)))))`
  (LABEL_TAC "kK") THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `j:A->bool`; `k:C->bool`;
      `IMAGE (muK:(((A#C)->A)->bool)->C)
         (group_carrier(FST(tensor_module r
            (J:A group#(A->A->A),K':C group#(A->C->C)))))`]
     MODULE_IDEAL_PRODUCT_MINIMAL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC
       `tensor_module r (J:A group#(A->A->A),K':C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`;
        `FST(tensor_module r (J:A group#(A->A->A),K':C group#(A->C->C)))`;
        `SND(tensor_module r (J:A group#(A->A->A),K':C group#(A->C->C)))`]
       SUBMODULE_CARRIER)) THEN
      REWRITE_TAC[MODULE_TENSOR_MODULE];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `module_tensor r (J:A group#(A->A->A),K':C group#(A->C->C))
                    a y` THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                     `K':C group#(A->C->C)`] MODULE_TENSOR_BILINEAR_GEN) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B))),FST M)
     (muM:(((A#B)->A)->bool)->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `muM:(((A#B)->A)->bool)->B`)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`FST(tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B)))`;
    `FST(M:B group#(A->B->B))`; `muM:(((A#B)->A)->bool)->B`]
   GROUP_MONOMORPHISM_ALT) THEN
  ASM_REWRITE_TAC[group_monomorphism] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `z:((A#B)->A)->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:((A#B)->A)->bool` o
    GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
    check (fun th -> rand(concl th) =
           `tf:(((A#C)->A)->bool)->(((A#B)->A)->bool)`)) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((A#C)->A)->bool`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(muN:(((A#C)->A)->bool)->C) t IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `muN:(((A#C)->A)->bool)->C`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(muN:(((A#C)->A)->bool)->C) t IN k` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(muN:(((A#C)->A)->bool)->C) t IN
      group_kernel (FST(N:C group#(A->C->C)),FST(M:B group#(A->B->B))) f`
    MP_TAC THENL
     [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "natA" (fun th -> ASM_SIMP_TAC[th]);
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(muN:(((A#C)->A)->bool)->C) t IN
    module_ideal_product r (N:C group#(A->C->C)) j k`
  ASSUME_TAC THENL
   [USE_THEN "hyp" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  USE_THEN "kK" (MP_TAC o SPEC `(muN:(((A#C)->A)->bool)->C) t` o
    REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((A#C)->A)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(ti:(((A#C)->A)->bool)->(((A#C)->A)->bool)) w IN
    group_carrier(FST(tensor_module r
      (J:A group#(A->A->A),N:C group#(A->C->C))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) =
             `ti:(((A#C)->A)->bool)->(((A#C)->A)->bool)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `t = (ti:(((A#C)->A)->bool)->(((A#C)->A)->bool)) w`
  SUBST1_TAC THENL
   [REMOVE_THEN "monoN" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "natB" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  UNDISCH_TAC
   `IMAGE (ti:(((A#C)->A)->bool)->(((A#C)->A)->bool))
      (group_carrier(FST(tensor_module r
         (J:A group#(A->A->A),K':C group#(A->C->C))))) =
    {x | x IN group_carrier(FST(tensor_module r (J,N:C group#(A->C->C)))) /\
         (tf:(((A#C)->A)->bool)->(((A#B)->A)->bool)) x =
         group_id(FST(tensor_module r (J,M:B group#(A->B->B))))}` THEN
  DISCH_THEN(MP_TAC o SPEC
   `(ti:(((A#C)->A)->bool)->(((A#C)->A)->bool)) w` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
  EXISTS_TAC `w:((A#C)->A)->bool` THEN ASM_REWRITE_TAC[]);;

let FLAT_MODULE_FROM_KERNEL_IDEAL_PRODUCT = prove
 (`!r (N:C group#(A->C->C)) (M:B group#(A->B->B)) f.
        module r N /\ module r M /\ flat_module r N /\
        module_epimorphism r (N,M) f /\
        (!j. ring_ideal r j
             ==> group_kernel (FST N,FST M) f INTER
                 module_ideal_product r N j (group_carrier(FST N)) SUBSET
                 module_ideal_product r N j (group_kernel (FST N,FST M) f))
        ==> flat_module r M`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [flat_module] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC IDEAL_TENSOR_MONOMORPHISM_FROM_KERNEL_IDEAL_PRODUCT THEN
  MAP_EVERY EXISTS_TAC [`N:C group#(A->C->C)`; `f:C->B`] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [flat_module]) THEN
  ASM_REWRITE_TAC[]);;

let IDEAL_TENSOR_MONOMORPHISM_EQ_KERNEL_IDEAL_PRODUCT = prove
 (`!r (N:C group#(A->C->C)) (M:B group#(A->B->B)) f j.
        module r N /\ module r M /\ ring_ideal r j /\
        module_epimorphism r (N,M) f /\
        module_monomorphism r
         (tensor_module r
           ((subgroup_generated (ring_additive_group r) j,ring_mul r),N),N)
         (tensor_lift r
           ((subgroup_generated (ring_additive_group r) j,ring_mul r),N)
           N (SND N))
        ==> (module_monomorphism r
             (tensor_module r
               ((subgroup_generated (ring_additive_group r) j,ring_mul r),M),M)
             (tensor_lift r
               ((subgroup_generated (ring_additive_group r) j,ring_mul r),M)
               M (SND M)) <=>
             group_kernel (FST N,FST M) f INTER
             module_ideal_product r N j (group_carrier(FST N)) SUBSET
             module_ideal_product r N j (group_kernel (FST N,FST M) f))`,
  SMT_TAC[IDEAL_TENSOR_MONOMORPHISM_KERNEL_IDEAL_PRODUCT;
            IDEAL_TENSOR_MONOMORPHISM_FROM_KERNEL_IDEAL_PRODUCT]);;

let FLAT_MODULE_EQ_KERNEL_IDEAL_PRODUCT = prove
 (`!r (N:C group#(A->C->C)) (M:B group#(A->B->B)) f.
        module r N /\ module r M /\ flat_module r N /\
        module_epimorphism r (N,M) f
        ==> (flat_module r M <=>
             !j. ring_ideal r j
                 ==> group_kernel (FST N,FST M) f INTER
                     module_ideal_product r N j (group_carrier(FST N))
                     SUBSET
                     module_ideal_product r N j
                       (group_kernel (FST N,FST M) f))`,
  SMT_TAC[FLAT_MODULE_KERNEL_IDEAL_PRODUCT;
            FLAT_MODULE_FROM_KERNEL_IDEAL_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* Finitely presented and locally free implies projective (Matsumura,        *)
(* Theorem 7.12, p. 52, proved here without Hom and localization; Stacks     *)
(* 00NX). A linear map th from a finitely presented M into a localization    *)
(* N_S lifts to N after a denominator: g(x)/1 = t th(x) for some t IN S and  *)
(* g: M -> N (FINITELY_PRESENTED_MODULE_HOMOMORPHISM_DENOMINATOR). It is     *)
(* proved for any map j: N -> P with the two properties of N -> N_S in       *)
(* MODULE_LOCALIZATION_FRACTIONATE_DENOMINATOR, using a common element of S  *)
(* for finitely many conditions (RING_MULTSYS_FINITE_COMMON) and             *)
(* factorization through an epimorphism                                      *)
(* (MODULE_HOMOMORPHISM_EPIMORPHISM_FACTOR). So if f: N -> M is onto and f_S *)
(* splits, then f h = t for some t IN S and h: M -> N                        *)
(* (MODULE_EPIMORPHISM_LOCALIZATION_SPLITTING). The t for which such an h    *)
(* exists form an ideal; if it lies in no maximal ideal it contains 1, and f *)
(* splits (MODULE_HOMOMORPHISM_SPLITS_LOCALLY). For the cover of M by a free *)
(* module, with M_m free and hence projective for each maximal m, this makes *)
(* M projective (FINITELY_PRESENTED_LOCALLY_FREE_IMP_PROJECTIVE_MODULE).     *)
(* With the results above: M is finitely generated and projective iff it is  *)
(* finitely presented and flat, iff it is finitely presented with M_p free   *)
(* for every prime p, iff the same holds for every maximal ideal             *)
(* (FINITELY_GENERATED_PROJECTIVE_MODULE_EQ).                                *)
(* ------------------------------------------------------------------------- *)

let FINITELY_PRESENTED_MODULE_HOMOMORPHISM_DENOMINATOR = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    j th.
        ring_multsys r s /\ module r M /\ module r N /\ module r P /\
        finitely_presented_module r M /\
        module_homomorphism r (N,P) j /\ module_homomorphism r (M,P) th /\
        (!z. z IN group_carrier(FST P)
             ==> ?t y. t IN s /\ y IN group_carrier(FST N) /\
                       SND P t z = j y) /\
        (!y. y IN group_carrier(FST N) /\ j y = group_id(FST P)
             ==> ?u. u IN s /\ SND N u y = group_id(FST N))
        ==> ?t g. t IN s /\ module_homomorphism r (M,N) g /\
                  !x. x IN group_carrier(FST M) ==> j(g x) = SND P t (th x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "frac")
     (LABEL_TAC "zero"))))))))) THEN
  SUBGOAL_THEN `!x:A. x IN s ==> x IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. x IN s /\ y IN s ==> ring_mul r x y IN s`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  REWRITE_TAC[finitely_presented_module; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:B->bool`; `p:(B->A)->B`; `c:(B->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    check (fun th -> can (term_match [] `c:(B->A)->bool SUBSET q`)
                         (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`p:(B->A)->B`; `th:B->D`; `j:C->D`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_FREE_MODULE]) THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (th:B->D)((p:(B->A)->B)(free_module_basis r (k:B->bool) i)) IN
            group_carrier(FST(P:D group#(A->D->D)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`;
    `\t i. i IN k
           ==> ?y. y IN group_carrier(FST(N:C group#(A->C->C))) /\
                   SND (P:D group#(A->D->D)) t
                    ((th:B->D)((p:(B->A)->B)
                       (free_module_basis r (k:B->bool) i))) =
                   (j:C->D) y`;
    `k:B->bool`] RING_MULTSYS_FINITE_COMMON) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      USE_THEN "frac" (MP_TAC o SPEC
       `(th:B->D)((p:(B->A)->B)(free_module_basis r (k:B->bool) i))`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
      MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `i:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        MP_TAC)) THEN
      DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `SND (N:C group#(A->C->C)) v y` THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_GEN
        (ASSUME `module r (N:C group#(A->C->C))`)] THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
        check (fun th -> rand(concl th) = `j:C->D`)) THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL_GEN
        (ASSUME `module r (P:D group#(A->D->D))`);
        FREE_MODULE_BASIS_IN_FREE_MODULE]];
    DISCH_THEN(X_CHOOSE_THEN `t:A`
      (STRIP_ASSUME_TAC o REWRITE_RULE[IMP_IMP]))] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
    [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:B->C` ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B->bool`; `FST(N:C group#(A->C->C))`;
                 `SND(N:C group#(A->C->C))`; `n:B->C`]
    FREE_MODULE_UNIVERSAL) THEN
  ASM_SIMP_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(B->A)->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `h:(B->A)->C`)) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(free_module (r:A ring) (k:B->bool)))
        ==> (j:C->D)((h:(B->A)->C) f) =
            SND (P:D group#(A->D->D)) t ((th:B->D)((p:(B->A)->B) f))`
  (LABEL_TAC "jh") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_EQ THEN
    EXISTS_TAC `P:D group#(A->D->D)` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `P:D group#(A->D->D)` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c SUBSET group_kernel (FST(free_module (r:A ring) (k:B->bool)),
                           FST(M:B group#(A->B->B))) (p:(B->A)->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         `module_span r (free_module (r:A ring) (k:B->bool)) (c:(B->A)->bool)`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (k:B->bool))`;
                   `SND(free_module (r:A ring) (k:B->bool))`; `c:(B->A)->bool`]
      MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[PAIR] THEN
    UNDISCH_TAC
     `c SUBSET group_carrier(FST(free_module (r:A ring) (k:B->bool)))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`;
    `\u (y:B->A). y IN c
                  ==> SND (N:C group#(A->C->C)) u ((h:(B->A)->C) y) =
                      group_id(FST N)`;
    `c:(B->A)->bool`] RING_MULTSYS_FINITE_COMMON) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:B->A` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "zero" MATCH_MP_TAC THEN
      SUBGOAL_THEN
       `(y:B->A) IN group_carrier(FST(free_module (r:A ring) (k:B->bool))) /\
        (p:(B->A)->B) y = group_id(FST(M:B group#(A->B->B)))`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `c SUBSET group_kernel (FST(free_module (r:A ring) (k:B->bool)),
                                 FST(M:B group#(A->B->B))) (p:(B->A)->B)` THEN
        REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `y:B->A`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> rand(concl th) = `th:B->D`)) THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(P:D group#(A->D->D))`;
                     `SND(P:D group#(A->D->D))`] MODULE_SMUL_ID) THEN
      ASM_SIMP_TAC[PAIR];
      MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `y:B->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        MP_TAC)) THEN
      DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(y:B->A) IN group_carrier(FST(free_module (r:A ring) (k:B->bool)))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL_GEN
        (ASSUME `module r (N:C group#(A->C->C))`)] THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                     `SND(N:C group#(A->C->C))`] MODULE_SMUL_ID) THEN
      ASM_SIMP_TAC[PAIR]];
    DISCH_THEN(X_CHOOSE_THEN `u:A`
      (STRIP_ASSUME_TAC o REWRITE_RULE[IMP_IMP]))] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (k:B->bool)`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `p:(B->A)->B`;
    `\y. SND (N:C group#(A->C->C)) u ((h:(B->A)->C) y)`]
   MODULE_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `N:C group#(A->C->C)` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (k:B->bool))`;
      `SND(free_module (r:A ring) (k:B->bool))`; `FST(N:C group#(A->C->C))`;
      `SND(N:C group#(A->C->C))`;
      `\y. SND (N:C group#(A->C->C)) u ((h:(B->A)->C) y)`;
      `\y:B->A. group_id(FST(N:C group#(A->C->C)))`; `c:(B->A)->bool`]
     MODULE_HOMOMORPHISM_EQ_ON_SPAN)) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ZERO] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
          EXISTS_TAC `N:C group#(A->C->C)`) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         `module_span r (free_module (r:A ring) (k:B->bool)) (c:(B->A)->bool)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:B->C` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul r u t:A`; `g:B->C`] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC
   `IMAGE (p:(B->A)->B)
      (group_carrier(FST(free_module (r:A ring) (k:B->bool)))) =
    group_carrier(FST(M:B group#(A->B->B)))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `j:C->D`)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REMOVE_THEN "jh" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL_GEN
    (ASSUME `module r (P:D group#(A->D->D))`)]);;

let MODULE_LOCALIZATION_FRACTIONATE_DENOMINATOR = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> (!z. z IN group_carrier(FST(module_localization r s M))
                 ==> ?t y. t IN s /\ y IN group_carrier(FST M) /\
                           SND(module_localization r s M)
                             (ring_fractionate r s t) z =
                           module_fractionate r s M y) /\
            (!y. y IN group_carrier(FST M) /\
                 module_fractionate r s M y =
                 group_id(FST(module_localization r s M))
                 ==> ?u. u IN s /\ SND M u y = group_id(FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN s ==> x IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `z:(B#A->bool)` THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `y:B`] THEN
    ASM_SIMP_TAC[ring_fractionate; module_fractionate; RING_MULTSYS] THEN
    MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
    ASM_SIMP_TAC[RING_MULTSYS; MATCH_MP MODULE_SMUL_GEN
      (ASSUME `module r (M:B group#(A->B->B))`)] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL_GEN
      (ASSUME `module r (M:B group#(A->B->B))`);
      MATCH_MP MODULE_SMUL_GEN (ASSUME `module r (M:B group#(A->B->B))`);
      RING_MUL_LID];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                   `y:B`; `ring_1 r:A`; `group_id(FST(M:B group#(A->B->B)))`;
                   `ring_1 r:A`] MODULE_LOCALEQUIV_EQUIV) THEN
    ASM_SIMP_TAC[GROUP_ID; RING_MULTSYS] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `module_fractionate r s (M:B group#(A->B->B)) y =
        group_id(FST(module_localization r s M))` THEN
      ASM_REWRITE_TAC[module_fractionate];
      REWRITE_TAC[module_localequiv] THEN STRIP_TAC THEN
      EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `SND M (ring_mul r u (ring_1 r)) (y:B) =
        SND (M:B group#(A->B->B)) (ring_mul r u (ring_1 r))
            (group_id(FST M))` THEN
      ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
      ASM_SIMP_TAC[PAIR]]]);;

let MODULE_LOCALIZATION_MAP_FRACTIONATE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u x.
        ring_multsys r s /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u /\ x IN group_carrier(FST M)
        ==> module_localization_map r s M N u (module_fractionate r s M x) =
            module_fractionate r s N (u x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_fractionate] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_SIMP_TAC[RING_MULTSYS]);;

let MODULE_EPIMORPHISM_LOCALIZATION_SPLITTING = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        ring_multsys r s /\ module r M /\ module r N /\
        finitely_presented_module r M /\ module_epimorphism r (N,M) f /\
        module_homomorphism (ring_localization r s)
         (module_localization r s M,module_localization r s N) g /\
        (!z. z IN group_carrier(FST(module_localization r s M))
             ==> module_localization_map r s N M f (g z) = z)
        ==> ?t h. t IN s /\ module_homomorphism r (M,N) h /\
                  !x. x IN group_carrier(FST M) ==> f(h x) = SND M t x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN s ==> x IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
    MODULE_MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module r (FST(module_localization r s (N:C group#(A->C->C))),
              \c. SND(module_localization r s N) (ring_fractionate r s c))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `ring_localization r (s:A->bool)` THEN
    ASM_REWRITE_TAC[PAIR; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((FST(module_localization r s (M:B group#(A->B->B))),
       \c. SND(module_localization r s M) (ring_fractionate r s c)),
      (FST(module_localization r s (N:C group#(A->C->C))),
       \c. SND(module_localization r s N) (ring_fractionate r s c)))
     (g:((B#A)->bool)->((C#A)->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ring_localization r (s:A->bool)`;
      `ring_fractionate r (s:A->bool)`;
      `FST(module_localization r s (M:B group#(A->B->B)))`;
      `SND(module_localization r s (M:B group#(A->B->B)))`;
      `FST(module_localization r s (N:C group#(A->C->C)))`;
      `SND(module_localization r s (N:C group#(A->C->C)))`;
      `g:((B#A)->bool)->((C#A)->bool)`]
     MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
    MODULE_LOCALIZATION_FRACTIONATE_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `(FST(module_localization r s (N:C group#(A->C->C))),
      \c. SND(module_localization r s N) (ring_fractionate r s c))`;
    `module_fractionate r s (N:C group#(A->C->C))`;
    `\x. (g:((B#A)->bool)->((C#A)->bool))
           (module_fractionate r s (M:B group#(A->B->B)) x)`]
   FINITELY_PRESENTED_MODULE_HOMOMORPHISM_DENOMINATOR) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `(FST(module_localization r s (M:B group#(A->B->B))),
       \c. SND(module_localization r s M) (ring_fractionate r s c))` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE; ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `h0:B->C`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST M)
        ==> (h0:B->C) x IN group_carrier(FST(N:C group#(A->C->C))) /\
            (f:C->B)(h0 x) IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `h0:B->C`)) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `f:C->B`))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST M)
        ==> module_fractionate r s M ((f:C->B)((h0:B->C) x)) =
            module_fractionate r s (M:B group#(A->B->B)) (SND M t x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`;
                   `M:B group#(A->B->B)`; `f:C->B`]
      MODULE_LOCALIZATION_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `(h0:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `h0:B->C`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`;
                   `M:B group#(A->B->B)`; `f:C->B`; `(h0:B->C) x`]
      MODULE_LOCALIZATION_MAP_FRACTIONATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) =
        `module_localization_map r s (N:C group#(A->C->C))
           (M:B group#(A->B->B)) f`)) THEN
    DISCH_THEN(fun th -> W(fun (_,w) ->
      MP_TAC(PART_MATCH (lhand o rand) th (lhand w)))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) =
          `g:((B#A)->bool)->((C#A)->bool)`)) THEN
      ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
      MODULE_HOMOMORPHISM_FRACTIONATE) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    FINITELY_PRESENTED_IMP_FINITELY_GENERATED_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIR]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`;
    `\v x. x IN q
           ==> SND (M:B group#(A->B->B)) v ((f:C->B)((h0:B->C) x)) =
               SND M v (SND M t x)`;
    `q:B->bool`] RING_MULTSYS_FINITE_COMMON) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                     `(f:C->B)((h0:B->C) x)`; `ring_1 r:A`;
                     `SND (M:B group#(A->B->B)) t x`; `ring_1 r:A`]
        MODULE_LOCALEQUIV_EQUIV) THEN
      ASM_SIMP_TAC[RING_MULTSYS; MATCH_MP MODULE_SMUL_GEN
        (ASSUME `module r (M:B group#(A->B->B))`)] THEN
      MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL
       [UNDISCH_TAC
         `!x. x IN group_carrier(FST M)
              ==> module_fractionate r s M ((f:C->B)((h0:B->C) x)) =
                  module_fractionate r s (M:B group#(A->B->B)) (SND M t x)` THEN
        DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
        ASM_REWRITE_TAC[module_fractionate];
        ALL_TAC] THEN
      REWRITE_TAC[module_localequiv] THEN STRIP_TAC THEN
      EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `SND M (ring_mul r u (ring_1 r)) ((f:C->B)((h0:B->C) x)) =
        SND (M:B group#(A->B->B)) (ring_mul r u (ring_1 r))
            (SND M t x)` THEN
      ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `x:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        MP_TAC)) THEN
      DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL_GEN
        (ASSUME `module r (M:B group#(A->B->B))`);
        MATCH_MP MODULE_SMUL_GEN (ASSUME `module r (M:B group#(A->B->B))`)] THEN
      SUBGOAL_THEN `(f:C->B)((h0:B->C) x) IN group_carrier(FST M) /\
                    SND (M:B group#(A->B->B)) t x IN group_carrier(FST M)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_GEN
          (ASSUME `module r (M:B group#(A->B->B))`)] THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> rand(concl th) = `f:C->B`)) THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> rand(concl th) = `h0:B->C`)) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL_GEN
          (ASSUME `module r (M:B group#(A->B->B))`)]]];
    DISCH_THEN(X_CHOOSE_THEN `v:A`
      (STRIP_ASSUME_TAC o REWRITE_RULE[IMP_IMP]))] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul r v t:A`; `\x. SND (N:C group#(A->C->C)) v ((h0:B->C) x)`] THEN
  ASM_SIMP_TAC[RING_MULTSYS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `\x. SND (M:B group#(A->B->B)) v ((f:C->B)((h0:B->C) x))`;
    `\x. SND (M:B group#(A->B->B)) v (SND M t x)`; `q:B->bool`]
   MODULE_HOMOMORPHISM_EQ_ON_SPAN)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  DISCH_THEN(fun th -> W(fun (_,w) ->
    MP_TAC(PART_MATCH (lhand o rand) th (lhand w)))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `h0:B->C`)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL_GEN
    (ASSUME `module r (M:B group#(A->B->B))`); RING_MULTSYS]);;

let FINITELY_PRESENTED_LOCALLY_FREE_IMP_PROJECTIVE_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finitely_presented_module r M /\
        (!m. maximal_ideal r m
             ==> ?b. FINITE b /\
                     module_basis (ring_localization r (ring_carrier r DIFF m))
                       (module_localization r (ring_carrier r DIFF m) M) b)
        ==> projective_module r M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_EPIMORPHISM_FREE_MODULE_CARRIER) THEN
  ABBREV_TAC
   `p = \c. group_sum (FST M) (group_carrier(FST M))
                     (\y. SND (M:B group#(A->B->B)) (c y) y)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B))))`;
    `p:(B->A)->B`] MODULE_HOMOMORPHISM_SPLITS_LOCALLY) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:((B#A)->bool)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    ABBREV_TAC `S = ring_carrier r DIFF (m:A->bool)` THEN
    MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `M:B group#(A->B->B)`]
      MODULE_MODULE_LOCALIZATION) THEN
    MP_TAC(ISPECL [`r:A ring`; `S:A->bool`;
      `free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B))))`]
      MODULE_MODULE_LOCALIZATION) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `projective_module (ring_localization r S)
       (module_localization r S (M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`ring_localization (r:A ring) (S:A->bool)`;
        `free_module (ring_localization (r:A ring) (S:A->bool))
                     (b:((B#A)->bool)->bool)`;
        `module_localization (r:A ring) S (M:B group#(A->B->B))`]
       PROJECTIVE_MODULE_ISOMORPHIC) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE; PROJECTIVE_MODULE_FREE_MODULE] THEN
      REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
      ASM_SMT_TAC[MODULE_ISOMORPHISM_FREE_MODULE_BASIS];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_localization (r:A ring) (S:A->bool)`;
      `module_localization r S (M:B group#(A->B->B))`;
      `module_localization r S
        (free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B)))))`;
      `module_localization_map r S
        (free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B)))))
        M (p:(B->A)->B)`]
     PROJECTIVE_MODULE_EPIMORPHISM_SPLITS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_LOCALIZATION_MAP_EPIMORPHISM THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:((B#A)->bool)->(((B->A)#A)->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `S:A->bool`; `M:B group#(A->B->B)`;
      `free_module (r:A ring) (group_carrier(FST(M:B group#(A->B->B))))`;
      `p:(B->A)->B`; `g:((B#A)->bool)->(((B->A)#A)->bool)`]
     MODULE_EPIMORPHISM_LOCALIZATION_SPLITTING) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:A` THEN
    UNDISCH_TAC `(t:A) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_DIFF] THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `h:B->(B->A)` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`;
      `group_carrier(FST(M:B group#(A->B->B)))`; `h:B->(B->A)`;
      `p:(B->A)->B`] PROJECTIVE_MODULE_RETRACT_FREE) THEN
    ASM_REWRITE_TAC[]]);;

let FINITELY_GENERATED_PROJECTIVE_MODULE_EQ = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> ((finitely_generated_module r M /\ projective_module r M <=>
              finitely_presented_module r M /\ flat_module r M) /\
             (finitely_generated_module r M /\ projective_module r M <=>
              finitely_presented_module r M /\
              !p. prime_ideal r p
                  ==> ?b. FINITE b /\
                          module_basis
                           (ring_localization r (ring_carrier r DIFF p))
                           (module_localization r (ring_carrier r DIFF p) M)
                           b) /\
             (finitely_generated_module r M /\ projective_module r M <=>
              finitely_presented_module r M /\
              !m. maximal_ideal r m
                  ==> ?b. FINITE b /\
                          module_basis
                           (ring_localization r (ring_carrier r DIFF m))
                           (module_localization r (ring_carrier r DIFF m) M)
                           b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT
   `(a ==> b) /\ (b ==> c) /\ (c ==> d) /\ (d ==> a)
    ==> (a <=> b) /\ (a <=> c) /\ (a <=> d)`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[FINITELY_PRESENTED_PROJECTIVE_MODULE;
                  FLAT_MODULE_PROJECTIVE];
    ASM_MESON_TAC[FLAT_FINITELY_PRESENTED_MODULE_LOCALLY_FREE];
    MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL];
    ASM_MESON_TAC[FINITELY_PRESENTED_LOCALLY_FREE_IMP_PROJECTIVE_MODULE;
                  FINITELY_PRESENTED_IMP_FINITELY_GENERATED_MODULE]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely presented algebras. h: r -> s is finitely presented when some    *)
(* epimorphism from a                                                        *)
(* polynomial ring r[X_1,...,X_n] onto s, compatible with h, has a finitely  *)
(* generated kernel. Such an algebra is of finite type, and over a           *)
(* Noetherian ring every algebra of finite type is finitely presented. Up to *)
(* isomorphism these are the algebras poly_quotient r (1..n) ps with ps      *)
(* finite.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finitely presented algebras. The definition asks for one presentation     *)
(* r[X_1,...,X_n] -> s with a finitely generated kernel                      *)
(* (finitely_presented_algebra), so the algebra is of finite type            *)
(* (FINITELY_PRESENTED_IMP_FINITE_TYPE_ALGEBRA, through                      *)
(* FINITE_TYPE_ALGEBRA_POLY_EPIMORPHISM). Over a Noetherian ring the         *)
(* polynomial ring is Noetherian (NOETHERIAN_POLY_RING, the Hilbert basis    *)
(* theorem), so every algebra of finite type is finitely presented           *)
(* (NOETHERIAN_FINITELY_PRESENTED_ALGEBRA). By the first isomorphism theorem *)
(* for algebras (ISOMORPHIC_ALGEBRA_QUOTIENT_KERNEL), the finitely presented *)
(* algebras are those isomorphic to poly_quotient r (1..n) ps for a finite   *)
(* set ps of polynomials (FINITELY_PRESENTED_ALGEBRA_POLY_QUOTIENT), and     *)
(* these are finitely presented                                              *)
(* (FINITELY_PRESENTED_ALGEBRA_POLY_QUOTIENT_SELF). That the kernel of every *)
(* presentation is then finitely generated is not proved here.               *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_ALGEBRA_QUOTIENT_KERNEL = prove
 (`!r t s (k:A->C) (h:A->B) (f:C->B).
        ring_homomorphism(r,t) k /\ ring_epimorphism(t,s) f /\
        (!a. a IN ring_carrier r ==> f(k a) = h a)
        ==> isomorphic_algebra
             (r,quotient_ring t (ring_kernel(t,s) f),s)
             (ring_coset t (ring_kernel(t,s) f) o k,h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[isomorphic_algebra; algebra_isomorphism; o_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN
   `(!p. p IN ring_carrier t ==> (f:C->B) p IN ring_carrier s) /\
    (!p q. p IN ring_carrier t /\ q IN ring_carrier t
           ==> f(ring_sub t p q) = ring_sub s (f p) (f q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:C ring`; `s:B ring`;
                 `ring_kernel (t:C ring,s:B ring) (f:C->B)`; `f:C->B`]
    QUOTIENT_RING_UNIVERSAL) THEN
  ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; SUBSET_REFL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(C->bool)->B` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (k:A->C) a IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM; QUOTIENT_RING_CARRIER;
               RING_IDEAL_RING_KERNEL; SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF;
               ETA_AX] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) =
                       `ring_carrier(s:B ring)`)) THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_REFL]]);;

let finitely_presented_algebra = new_definition
 `finitely_presented_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism(r,s) h /\
        ?n f. ring_epimorphism(poly_ring r (1..n),s) f /\
              (!c. c IN ring_carrier r ==> f(poly_const r c) = h c) /\
              finitely_generated_ideal (poly_ring r (1..n))
                                       (ring_kernel(poly_ring r (1..n),s) f)`;;

let FINITELY_PRESENTED_IMP_FINITE_TYPE_ALGEBRA = prove
 (`!r s (h:A->B).
        finitely_presented_algebra (r,s) h ==> finite_type_algebra (r,s) h`,
  REWRITE_TAC[finitely_presented_algebra;
              FINITE_TYPE_ALGEBRA_POLY_EPIMORPHISM] THEN
  MESON_TAC[]);;

let NOETHERIAN_FINITELY_PRESENTED_ALGEBRA = prove
 (`!r s (h:A->B).
        noetherian_ring r
        ==> (finitely_presented_algebra (r,s) h <=>
             finite_type_algebra (r,s) h)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  REWRITE_TAC[FINITELY_PRESENTED_IMP_FINITE_TYPE_ALGEBRA] THEN
  REWRITE_TAC[finitely_presented_algebra;
              FINITE_TYPE_ALGEBRA_POLY_EPIMORPHISM] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:((num->num)->A)->B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `noetherian_ring(poly_ring (r:A ring) (1..n))` MP_TAC THENL
   [ASM_REWRITE_TAC[NOETHERIAN_POLY_RING; FINITE_NUMSEG]; ALL_TAC] THEN
  REWRITE_TAC[noetherian_ring] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
  ASM_MESON_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM]);;

let FINITELY_PRESENTED_ALGEBRA_POLY_QUOTIENT = prove
 (`!r s (h:A->B).
        finitely_presented_algebra (r,s) h <=>
        ring_homomorphism(r,s) h /\
        ?n ps. FINITE ps /\ ps SUBSET ring_carrier(poly_ring r (1..n)) /\
               isomorphic_algebra (r,poly_quotient r (1..n) ps,s)
                                  (poly_quotient_const r (1..n) ps,h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_presented_algebra] THEN
  ASM_CASES_TAC `ring_homomorphism(r:A ring,s:B ring) h` THEN
  ASM_REWRITE_TAC[poly_quotient; poly_quotient_const;
                  finitely_generated_ideal] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:((num->num)->A)->B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ps:((num->num)->A)->bool` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `ps:((num->num)->A)->bool`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_ALGEBRA_QUOTIENT_KERNEL THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
     `ps:((num->num)->A)->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `g:(((num->num)->A)->bool)->B`
      STRIP_ASSUME_TAC o REWRITE_RULE[isomorphic_algebra;
                                      algebra_isomorphism; o_THM]) THEN
    ABBREV_TAC
     `j = ideal_generated (poly_ring (r:A ring) (1..n)) ps` THEN
    SUBGOAL_THEN `ring_ideal (poly_ring (r:A ring) (1..n)) j` ASSUME_TAC THENL
     [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `(g:(((num->num)->A)->bool)->B) o
                ring_coset (poly_ring (r:A ring) (1..n)) j`] THEN
    ASM_SIMP_TAC[o_THM; POLY_CONST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN
      EXISTS_TAC `quotient_ring (poly_ring (r:A ring) (1..n)) j` THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET;
                   RING_ISOMORPHISM_IMP_EPIMORPHISM];
      EXISTS_TAC `ps:((num->num)->A)->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
      REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `p:(num->num)->A` THEN
      ASM_CASES_TAC `p IN ring_carrier(poly_ring (r:A ring) (1..n))` THENL
       [ASM_REWRITE_TAC[];
        ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]] THEN
      TRANS_TAC EQ_TRANS
       `ring_coset (poly_ring (r:A ring) (1..n)) j p =
        ring_0(quotient_ring (poly_ring r (1..n)) j)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN EQ_TAC THEN SIMP_TAC[] THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_0; QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      ASM_MESON_TAC[]]]);;

let FINITELY_PRESENTED_ALGEBRA_POLY_QUOTIENT_SELF = prove
 (`!r n ps:((num->num)->A)->bool.
        FINITE ps /\ ps SUBSET ring_carrier(poly_ring r (1..n))
        ==> finitely_presented_algebra (r,poly_quotient r (1..n) ps)
                                       (poly_quotient_const r (1..n) ps)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FINITELY_PRESENTED_ALGEBRA_POLY_QUOTIENT;
                                    POLY_QUOTIENT] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `ps:((num->num)->A)->bool`] THEN
  ASM_REWRITE_TAC[ISOMORPHIC_ALGEBRA_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Base change. A ring epimorphism lets a homomorphism that kills its kernel *)
(* factor through it (RING_HOMOMORPHISM_EPIMORPHISM_FACTOR). Let f: r[X] ->  *)
(* t present t over r, with kernel generated by ps, and h: r -> s. Then s[X] *)
(* -> s (x) t, constants by tensor_ring_inl and X_i |-> 1 (x) f(X_i), is     *)
(* onto, and its kernel is generated by the images of ps under r[X] -> s[X], *)
(* the change of coefficients along h (TENSOR_RING_POLY_PRESENTATION). It is *)
(* onto because its image is a subring containing both factors. For the      *)
(* kernel, the map s (x) t -> s[X]/(ps) built by tensor_ring_lift is a left  *)
(* inverse modulo (ps), checked on constants and variables with              *)
(* POLY_EXTEND_UNIQUE. So finite presentation is stable under base change    *)
(* (FINITELY_PRESENTED_ALGEBRA_BASE_CHANGE). With t = r[X] and ps empty,     *)
(* s[X] is isomorphic to s (x) r[X] as an s-algebra                          *)
(* (ISOMORPHIC_ALGEBRA_POLY_RING_TENSOR_RING).                               *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_POLY_PRESENTATION = prove
 (`!r s t (h:A->B) (k:A->C) (v:V->bool) f ps.
        ring_homomorphism(r,s) h /\ ring_epimorphism(poly_ring r v,t) f /\
        (!a. a IN ring_carrier r ==> f(poly_const r a) = k a) /\
        ps SUBSET ring_carrier(poly_ring r v) /\
        ring_kernel(poly_ring r v,t) f = ideal_generated (poly_ring r v) ps
        ==> ring_epimorphism (poly_ring s v,tensor_ring (r,s,t) (h,k))
             (poly_extend (s,tensor_ring (r,s,t) (h,k))
                (tensor_ring_inl (r,s,t) (h,k))
                (\i. tensor_ring_inr (r,s,t) (h,k) (f(poly_var r i)))) /\
            (!b. b IN ring_carrier s
                 ==> poly_extend (s,tensor_ring (r,s,t) (h,k))
                       (tensor_ring_inl (r,s,t) (h,k))
                       (\i. tensor_ring_inr (r,s,t) (h,k) (f(poly_var r i)))
                       (poly_const s b) =
                     tensor_ring_inl (r,s,t) (h,k) b) /\
            ring_kernel(poly_ring s v,tensor_ring (r,s,t) (h,k))
             (poly_extend (s,tensor_ring (r,s,t) (h,k))
                (tensor_ring_inl (r,s,t) (h,k))
                (\i. tensor_ring_inr (r,s,t) (h,k) (f(poly_var r i)))) =
            ideal_generated (poly_ring s v)
             (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o h)
                                 (poly_var s)) ps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ps ==> p IN ring_carrier(poly_ring (r:A ring) (v:V->bool))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN `ring_homomorphism(r,t) (k:A->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:((V->num)->A)->C) o poly_const r` THEN
    ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (v:V->bool)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN v
        ==> tensor_ring_inr (r,s,t) (h:A->B,k:A->C) ((f:((V->num)->A)->C)
          (poly_var r i)) IN
            ring_carrier(tensor_ring (r,s,t) (h:A->B,k:A->C)) /\
            poly_var s i IN ring_carrier(poly_ring (s:B ring) (v:V->bool)) /\
            poly_var r i IN ring_carrier(poly_ring (r:A ring) (v:V->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_VAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (s:B ring) (v:V->bool),tensor_ring (r,s,t)
     (h:A->B,k:A->C)) (poly_extend (s,tensor_ring (r,s,t) (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,t) (h,k))
      (\i. tensor_ring_inr (r,s,t) (h,k)
             ((f:((V->num)->A)->C) (poly_var r i)))) /\
    ring_homomorphism(poly_ring (r:A ring) (v:V->bool),poly_ring s v)
      (poly_extend (r,poly_ring (s:B ring) (v:V->bool)) (poly_const s o
        (h:A->B))
      (poly_var s))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,poly_ring (s:B ring) (v:V->bool))
      (poly_const s o (h:A->B)) /\
    (!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ps ==> (poly_extend (r,poly_ring (s:B ring) (v:V->bool))
     (poly_const s o (h:A->B))
      (poly_var s)) p IN ring_carrier(poly_ring (s:B ring) (v:V->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (v:V->bool)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:A ring) (v:V->bool))
        ==> (poly_extend (s,tensor_ring (r,s,t) (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,t) (h,k))
      (\i. tensor_ring_inr (r,s,t) (h,k)
             ((f:((V->num)->A)->C) (poly_var r i)))) ((poly_extend (r,poly_ring
               (s:B ring) (v:V->bool)) (poly_const s o (h:A->B))
      (poly_var s)) p) = tensor_ring_inr (r,s,t) (h:A->B,k:A->C)
        ((f:((V->num)->A)->C) p)`
  (LABEL_TAC "GC") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r,s,t) (h:A->B,k:A->C)`;
      `v:V->bool`;
      `tensor_ring_inr (r,s,t) (h:A->B,k:A->C) o (k:A->C)`;
      `\i:V. tensor_ring_inr (r,s,t) (h:A->B,k:A->C) ((f:((V->num)->A)->C)
        (poly_var r i))`;
      `tensor_ring_inr (r,s,t) (h:A->B,k:A->C) o (f:((V->num)->A)->C)`;
        `p:(V->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r,s,t) (h:A->B,k:A->C)`;
      `v:V->bool`;
      `tensor_ring_inr (r,s,t) (h:A->B,k:A->C) o (k:A->C)`;
      `\i:V. tensor_ring_inr (r,s,t) (h:A->B,k:A->C) ((f:((V->num)->A)->C)
        (poly_var r i))`;
      `(poly_extend (s,tensor_ring (r,s,t) (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,t) (h,k))
      (\i. tensor_ring_inr (r,s,t) (h,k)
             ((f:((V->num)->A)->C) (poly_var r i)))) o (poly_extend
               (r,poly_ring (s:B ring) (v:V->bool)) (poly_const s o (h:A->B))
      (poly_var s))`; `p:(V->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    SUBGOAL_THEN
     `ring_homomorphism(r,tensor_ring (r,s,t) (h:A->B,k:A->C)) (tensor_ring_inr
       (r,s,t) (h:A->B,k:A->C) o (k:A->C)) /\
      ring_homomorphism(poly_ring (r:A ring) (v:V->bool),tensor_ring (r,s,t)
        (h:A->B,k:A->C))
        (tensor_ring_inr (r,s,t) (h:A->B,k:A->C) o (f:((V->num)->A)->C)) /\
      ring_homomorphism(poly_ring (r:A ring) (v:V->bool),tensor_ring (r,s,t)
        (h:A->B,k:A->C)) ((poly_extend (s,tensor_ring (r,s,t) (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,t) (h,k))
      (\i. tensor_ring_inr (r,s,t) (h,k)
             ((f:((V->num)->A)->C) (poly_var r i)))) o (poly_extend
               (r,poly_ring (s:B ring) (v:V->bool)) (poly_const s o (h:A->B))
      (poly_var s)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM; POLY_EXTEND_CONST; POLY_EXTEND_VAR; POLY_CONST;
                 TENSOR_RING_INL_INR] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[ring_epimorphism] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
      TENSOR_RING_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [X_GEN_TAC `b:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `poly_const s (b:B):(V->num)->B` THEN
        ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_CONST];
        X_GEN_TAC `y:C` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        UNDISCH_TAC `(y:C) IN ring_carrier t` THEN
        UNDISCH_TAC
         `IMAGE (f:((V->num)->A)->C) (ring_carrier(poly_ring (r:A ring)
           (v:V->bool))) =
          ring_carrier t` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `p:(V->num)->A` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `(poly_extend (r,poly_ring (s:B ring) (v:V->bool))
          (poly_const s o (h:A->B))
      (poly_var s)) (p:(V->num)->A)` THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `poly_ring (s:B ring) (v:V->bool)` THEN
      ASM_REWRITE_TAC[CARRIER_SUBRING_OF]];
    ASM_SIMP_TAC[POLY_EXTEND_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:(V->num)->A) IN ring_carrier(poly_ring (r:A ring)
      (v:V->bool))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    USE_THEN "GC" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `(f:((V->num)->A)->C) p = ring_0 t` SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_kernel(poly_ring (r:A ring) (v:V->bool),t) (f:((V->num)->A)->C) =
        ideal_generated (poly_ring r v) ps` THEN
      REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `p:(V->num)->A`) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0]]] THEN
  SUBGOAL_THEN `ring_ideal (poly_ring (s:B ring) (v:V->bool)) (ideal_generated
    (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (v:V->bool)`; `t:C ring`; `quotient_ring (poly_ring
     (s:B ring) (v:V->bool)) (ideal_generated (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps))`;
    `f:((V->num)->A)->C`; `ring_coset (poly_ring (s:B ring) (v:V->bool))
      (ideal_generated (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) o (poly_extend (r,poly_ring (s:B
                            ring) (v:V->bool)) (poly_const s o (h:A->B))
      (poly_var s))`] RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (s:B ring) (v:V->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(poly_extend (r,poly_ring (s:B ring) (v:V->bool))
        (poly_const s o (h:A->B))
      (poly_var s)) (p:(V->num)->A) IN ideal_generated (poly_ring (s:B ring)
        (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)` ASSUME_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
          REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `p:(V->num)->A` THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
      MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (s:B ring) (v:V->bool)` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `be:C->((V->num)->B)->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `quotient_ring (poly_ring (s:B ring)
     (v:V->bool)) (ideal_generated (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps))`;
    `h:A->B`; `k:A->C`; `ring_coset (poly_ring (s:B ring) (v:V->bool))
      (ideal_generated (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) o (poly_extend (r,poly_ring (s:B
                            ring) (v:V->bool)) (poly_const s o (h:A->B))
      (poly_var s)) o poly_const r`;
    `ring_coset (poly_ring (s:B ring) (v:V->bool)) (ideal_generated (poly_ring
      (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) o poly_const s`;
                            `be:C->((V->num)->B)->bool`] TENSOR_RING_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (s:B ring) (v:V->bool)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; o_THM];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term ((=) `be:C->((V->num)->B)->bool`)) (concl th)
        then MP_TAC(SPEC `poly_const r (a:A):(V->num)->A` th) else NO_TAC) THEN
      ASM_SIMP_TAC[POLY_CONST; o_THM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `la = tensor_ring_lift (r,s,t,quotient_ring (poly_ring (s:B ring)
     (v:V->bool)) (ideal_generated (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)))
          (h,k,ring_coset (poly_ring (s:B ring) (v:V->bool)) (ideal_generated
            (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) o (poly_extend (r,poly_ring (s:B
                            ring) (v:V->bool)) (poly_const s o (h:A->B))
      (poly_var s)) o poly_const r)
          (ring_coset (poly_ring (s:B ring) (v:V->bool)) (ideal_generated
            (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) o poly_const
                            s,be:C->((V->num)->B)->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (s:B ring) (v:V->bool))
        ==> (la:((B#C->A)->bool)->((V->num)->B)->bool) ((poly_extend
          (s,tensor_ring (r,s,t) (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,t) (h,k))
      (\i. tensor_ring_inr (r,s,t) (h,k)
             ((f:((V->num)->A)->C) (poly_var r i)))) p) = ring_coset (poly_ring
               (s:B ring) (v:V->bool)) (ideal_generated (poly_ring (s:B ring)
                 (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebra_homomorphism]) THEN
    SUBGOAL_THEN
     `!i. i IN v
          ==> (f:((V->num)->A)->C)(poly_var r i) IN ring_carrier t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (v:V->bool)` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(s,quotient_ring (poly_ring (s:B ring) (v:V->bool))
       (ideal_generated (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps))) (ring_coset (poly_ring (s:B ring)
                            (v:V->bool)) (ideal_generated (poly_ring (s:B ring)
                              (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) o poly_const s) /\
      ring_homomorphism(poly_ring (s:B ring) (v:V->bool),quotient_ring
        (poly_ring (s:B ring) (v:V->bool)) (ideal_generated (poly_ring (s:B
          ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)))
       ((la:((B#C->A)->bool)->((V->num)->B)->bool) o (poly_extend
         (s,tensor_ring (r,s,t) (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,t) (h,k))
      (\i. tensor_ring_inr (r,s,t) (h,k)
             ((f:((V->num)->A)->C) (poly_var r i)))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
       [EXISTS_TAC `poly_ring (s:B ring) (v:V->bool)` THEN
        ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
        EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN
          ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `quotient_ring (poly_ring (s:B ring)
      (v:V->bool)) (ideal_generated (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps))`; `v:V->bool`;
      `ring_coset (poly_ring (s:B ring) (v:V->bool)) (ideal_generated
        (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) o poly_const s`;
      `\i:V. ring_coset (poly_ring (s:B ring) (v:V->bool)) (ideal_generated
        (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) (poly_var s i)`;
      `(la:((B#C->A)->bool)->((V->num)->B)->bool) o (poly_extend (s,tensor_ring
        (r,s,t) (h:A->B,k:A->C))
      (tensor_ring_inl (r,s,t) (h,k))
      (\i. tensor_ring_inr (r,s,t) (h,k)
             ((f:((V->num)->A)->C) (poly_var r i))))`;
      `p:(V->num)->B`] POLY_EXTEND_UNIQUE) THEN
    MP_TAC(ISPECL [`s:B ring`; `quotient_ring (poly_ring (s:B ring)
      (v:V->bool)) (ideal_generated (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps))`; `v:V->bool`;
      `ring_coset (poly_ring (s:B ring) (v:V->bool)) (ideal_generated
        (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) o poly_const s`;
      `\i:V. ring_coset (poly_ring (s:B ring) (v:V->bool)) (ideal_generated
        (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps)) (poly_var s i)`;
      `ring_coset (poly_ring (s:B ring) (v:V->bool)) (ideal_generated
        (poly_ring (s:B ring) (v:V->bool))
      (IMAGE (poly_extend (r,poly_ring s v) (poly_const s o (h:A->B))
                          (poly_var s)) ps))`; `p:(V->num)->B`]
                            POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM; POLY_EXTEND_CONST; POLY_EXTEND_VAR; POLY_CONST] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `p:(V->num)->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(V->num)->B`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1 o
    GEN_REWRITE_RULE I [algebra_homomorphism]) THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

let FINITELY_PRESENTED_ALGEBRA_BASE_CHANGE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ finitely_presented_algebra (r,t) k
        ==> finitely_presented_algebra (s,tensor_ring (r,s,t) (h,k))
                                       (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_presented_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:((num->num)->A)->C`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ps:((num->num)->A)->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finitely_generated_ideal]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`; `1..n`;
    `f:((num->num)->A)->C`; `ps:((num->num)->A)->bool`]
   TENSOR_RING_POLY_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  EXISTS_TAC `n:num` THEN
  EXISTS_TAC
   `poly_extend (s,tensor_ring (r,s,t) (h:A->B,k:A->C))
     (tensor_ring_inl (r,s,t) (h,k))
     (\i. tensor_ring_inr (r,s,t) (h,k)
            ((f:((num->num)->A)->C) (poly_var r i)))` THEN
  ASM_REWRITE_TAC[finitely_generated_ideal] THEN
  EXISTS_TAC
   `IMAGE (poly_extend (r,poly_ring (s:B ring) (1..n))
                       (poly_const s o (h:A->B)) (poly_var s))
          (ps:((num->num)->A)->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  REWRITE_TAC[POLY_VAR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    SIMP_TAC[]]);;

let ISOMORPHIC_ALGEBRA_POLY_RING_TENSOR_RING = prove
 (`!r s (h:A->B) (v:V->bool).
        ring_homomorphism(r,s) h
        ==> isomorphic_algebra
             (s,poly_ring s v,tensor_ring (r,s,poly_ring r v) (h,poly_const r))
             (poly_const s,tensor_ring_inl (r,s,poly_ring r v) (h,poly_const
               r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `poly_ring (r:A ring) (v:V->bool)`; `h:A->B`;
    `poly_const (r:A ring):A->(V->num)->A`; `v:V->bool`;
    `\x:(V->num)->A. x`; `{}:((V->num)->A)->bool`]
   TENSOR_RING_POLY_PRESENTATION) THEN
  ASM_REWRITE_TAC[RING_EPIMORPHISM_ID; EMPTY_SUBSET; IDEAL_GENERATED_EMPTY;
                  IMAGE_CLAUSES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[RING_0];
    ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
  EXISTS_TAC
   `poly_extend (s,tensor_ring (r,s,poly_ring r v) (h:A->B,poly_const r))
     (tensor_ring_inl (r,s,poly_ring r v) (h,poly_const r))
     (\i. tensor_ring_inr (r,s,poly_ring r v) (h,poly_const r)
            (poly_var r (i:V)))` THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  X_GEN_TAC `x:(V->num)->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION] o check
   (fun th -> is_eq(concl th) && is_comb(lhand(concl th)) &&
              can (term_match [] `ring_kernel (a,b) (c:X->Y)`)
                  (lhand(concl th)))) THEN
  DISCH_THEN(MP_TAC o SPEC `x:(V->num)->B`) THEN
  ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM; IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* Independence of the presentation (Stacks 00R2). If s is finitely          *)
(* presented over r, every presentation r[Y] -> s has a finitely generated   *)
(* kernel (FINITELY_PRESENTED_ALGEBRA_KERNEL). Let f: r[X] -> s have kernel  *)
(* (ps) and g: r[Y] -> s be onto. Choose b_i in r[Y] with g(b_i) = f(X_i)    *)
(* and a_j in r[X] with f(a_j) = g(Y_j), and let phi: r[X] -> r[Y] and       *)
(* alpha: r[Y] -> r[X] send X_i to b_i and Y_j to a_j. Then g o phi = f and  *)
(* f o alpha = g. The kernel of g is generated by phi(ps) and the phi(a_j) - *)
(* Y_j: modulo that ideal I, phi o alpha is the identity (checked on the     *)
(* variables), and alpha maps the kernel of g into (ps), which phi maps into *)
(* I.                                                                        *)
(* ------------------------------------------------------------------------- *)

let FINITELY_PRESENTED_ALGEBRA_KERNEL = prove
 (`!r s (h:A->B) m g.
        finitely_presented_algebra (r,s) h /\
        ring_epimorphism(poly_ring r (1..m),s) g /\
        (!c. c IN ring_carrier r ==> g(poly_const r c) = h c)
        ==> finitely_generated_ideal (poly_ring r (1..m))
                                     (ring_kernel(poly_ring r (1..m),s) g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_presented_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:((num->num)->A)->B`
     STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ps:((num->num)->A)->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finitely_generated_ideal]) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ring_epimorphism] o
    check (fun th -> rand(concl th) = t))) [`f:((num->num)->A)->B`;
      `g:((num->num)->A)->B`] THEN
  SUBGOAL_THEN
   `(!i. poly_var r i IN ring_carrier(poly_ring (r:A ring) (1..n)) <=>
     trivial_ring r \/ i IN 1..n) /\
    (!j. poly_var r j IN ring_carrier(poly_ring (r:A ring) (1..m)) <=>
      trivial_ring r \/ j IN 1..m)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b:num->(num->num)->A. !i. i IN 1..n
        ==> b i IN ring_carrier(poly_ring (r:A ring) (1..m)) /\
            (g:((num->num)->A)->B) (b i) = (f:((num->num)->A)->B) (poly_var r
              i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:((num->num)->A)->B) (poly_var r i) IN
                  IMAGE (g:((num->num)->A)->B) (ring_carrier(poly_ring (r:A
                    ring) (1..m)))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:num->(num->num)->A. !j. j IN 1..m
        ==> a j IN ring_carrier(poly_ring (r:A ring) (1..n)) /\
            (f:((num->num)->A)->B) (a j) = (g:((num->num)->A)->B) (poly_var r
              j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:((num->num)->A)->B) (poly_var r j) IN
                  IMAGE (f:((num->num)->A)->B) (ring_carrier(poly_ring (r:A
                    ring) (1..n)))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (1..m)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (r:A ring) (1..n),poly_ring (r:A ring) (1..m))
     (poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) /\
    ring_homomorphism(poly_ring (r:A ring) (1..m),poly_ring (r:A ring) (1..n))
      (poly_extend (r,poly_ring (r:A ring) (1..n)) (poly_const r)
          (a:num->(num->num)->A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (r:A ring) (1..n),s)
      ((g:((num->num)->A)->B) o (poly_extend (r,poly_ring (r:A ring) (1..m))
        (poly_const r)
          (b:num->(num->num)->A))) /\
    ring_homomorphism(poly_ring (r:A ring) (1..m),s)
      ((f:((num->num)->A)->B) o (poly_extend (r,poly_ring (r:A ring) (1..n))
        (poly_const r)
          (a:num->(num->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `poly_ring (r:A ring) (1..m)`;
      EXISTS_TAC `poly_ring (r:A ring) (1..n)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. p IN ring_carrier(poly_ring (r:A ring) (1..n))
         ==> (g:((num->num)->A)->B) ((poly_extend (r,poly_ring (r:A ring)
           (1..m)) (poly_const r)
          (b:num->(num->num)->A)) p) = (f:((num->num)->A)->B) p) /\
    (!p. p IN ring_carrier(poly_ring (r:A ring) (1..m))
         ==> (f:((num->num)->A)->B) ((poly_extend (r,poly_ring (r:A ring)
           (1..n)) (poly_const r)
          (a:num->(num->num)->A)) p) = (g:((num->num)->A)->B) p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `p:(num->num)->A` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `1..n`; `h:A->B`;
        `\i. (f:((num->num)->A)->B) (poly_var r i)`;
        `(g:((num->num)->A)->B) o (poly_extend (r,poly_ring (r:A ring) (1..m))
          (poly_const r)
          (b:num->(num->num)->A))`; `p:(num->num)->A`]
        POLY_EXTEND_UNIQUE) THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `1..n`; `h:A->B`;
        `\i. (f:((num->num)->A)->B) (poly_var r i)`;
        `f:((num->num)->A)->B`; `p:(num->num)->A`]
        POLY_EXTEND_UNIQUE);
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `1..m`; `h:A->B`;
        `\j. (g:((num->num)->A)->B) (poly_var r j)`;
        `(f:((num->num)->A)->B) o (poly_extend (r,poly_ring (r:A ring) (1..n))
          (poly_const r)
          (a:num->(num->num)->A))`; `p:(num->num)->A`]
        POLY_EXTEND_UNIQUE) THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `1..m`; `h:A->B`;
        `\j. (g:((num->num)->A)->B) (poly_var r j)`;
        `g:((num->num)->A)->B`; `p:(num->num)->A`]
        POLY_EXTEND_UNIQUE)] THEN
    ASM_SIMP_TAC[o_THM; POLY_EXTEND_CONST; POLY_EXTEND_VAR; POLY_CONST;
                 RING_HOMOMORPHISM_POLY_CONST] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[finitely_generated_ideal] THEN
  EXISTS_TAC `IMAGE (poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ps UNION
     IMAGE (\j. ring_sub (poly_ring r (1..m))
                  ((poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) (a j)) (poly_var r j)) (1..m)` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG] THEN
  SUBGOAL_THEN
   `IMAGE (poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ps UNION
     IMAGE (\j. ring_sub (poly_ring r (1..m))
                  ((poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) (a j)) (poly_var r j)) (1..m) SUBSET
            ring_carrier(poly_ring (r:A ring) (1..m))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN ASM SET_TAC[];
      MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; ring_kernel;
                IN_ELIM_THM] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM SET_TAC[];
      SUBGOAL_THEN `(x:(num->num)->A) IN ring_carrier(poly_ring (r:A ring)
        (1..n))` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC
       `ideal_generated (poly_ring (r:A ring) (1..n)) ps =
        ring_kernel(poly_ring (r:A ring) (1..n),s) (f:((num->num)->A)->B)` THEN
      REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `x:(num->num)->A`) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC];
      ASM SET_TAC[];
      SUBGOAL_THEN `(poly_extend (r,poly_ring (r:A ring) (1..n)) (poly_const r)
          (a:num->(num->num)->A)) (poly_var r x) IN ring_carrier(poly_ring (r:A
            ring) (1..n)) /\
                    (poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ((a:num->(num->num)->A) x) IN
            ring_carrier(poly_ring (r:A ring) (1..m))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
         [EXISTS_TAC `poly_ring (r:A ring) (1..m)`; EXISTS_TAC `poly_ring (r:A
           ring) (1..n)`] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`poly_ring (r:A ring) (1..m)`; `s:B ring`;
        `g:((num->num)->A)->B`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (1..m)` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `I0 = ideal_generated (poly_ring (r:A ring) (1..m))
     (IMAGE (poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ps UNION
     IMAGE (\j. ring_sub (poly_ring r (1..m))
                  ((poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) (a j)) (poly_var r j)) (1..m))` THEN
  SUBGOAL_THEN `ring_ideal (poly_ring (r:A ring) (1..m))
    (I0:((num->num)->A)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN
   `!j. j IN 1..m
        ==> (poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ((a:num->(num->num)->A) j) IN
            ring_carrier(poly_ring (r:A ring) (1..m))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,quotient_ring (poly_ring (r:A ring) (1..m))
     (I0:((num->num)->A)->bool)) (ring_coset (poly_ring (r:A ring) (1..m))
       (I0:((num->num)->A)->bool) o poly_const r) /\
    ring_homomorphism(poly_ring (r:A ring) (1..m),quotient_ring (poly_ring (r:A
      ring) (1..m)) (I0:((num->num)->A)->bool)) (ring_coset (poly_ring (r:A
        ring) (1..m)) (I0:((num->num)->A)->bool) o (poly_extend (r,poly_ring
          (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) o (poly_extend (r,poly_ring (r:A ring)
            (1..n)) (poly_const r)
          (a:num->(num->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (1..m)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (r:A ring) (1..m))
        ==> ring_coset (poly_ring (r:A ring) (1..m)) (I0:((num->num)->A)->bool)
          ((poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ((poly_extend (r,poly_ring (r:A ring) (1..n))
            (poly_const r)
          (a:num->(num->num)->A)) p)) = ring_coset (poly_ring (r:A ring)
            (1..m)) (I0:((num->num)->A)->bool) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(num->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring (poly_ring (r:A ring) (1..m))
      (I0:((num->num)->A)->bool)`; `1..m`; `ring_coset (poly_ring (r:A ring)
        (1..m)) (I0:((num->num)->A)->bool) o poly_const r`;
      `\j. ring_coset (poly_ring (r:A ring) (1..m)) (I0:((num->num)->A)->bool)
        (poly_var r j)`; `ring_coset (poly_ring (r:A ring) (1..m))
          (I0:((num->num)->A)->bool)`; `p:(num->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring (poly_ring (r:A ring) (1..m))
      (I0:((num->num)->A)->bool)`; `1..m`; `ring_coset (poly_ring (r:A ring)
        (1..m)) (I0:((num->num)->A)->bool) o poly_const r`;
      `\j. ring_coset (poly_ring (r:A ring) (1..m)) (I0:((num->num)->A)->bool)
        (poly_var r j)`; `ring_coset (poly_ring (r:A ring) (1..m))
          (I0:((num->num)->A)->bool) o (poly_extend (r,poly_ring (r:A ring)
            (1..m)) (poly_const r)
          (b:num->(num->num)->A)) o (poly_extend (r,poly_ring (r:A ring)
            (1..n)) (poly_const r)
          (a:num->(num->num)->A))`;
      `p:(num->num)->A`] POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM; POLY_EXTEND_CONST; POLY_EXTEND_VAR; POLY_CONST;
                 RING_HOMOMORPHISM_POLY_CONST] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_COSET_EQ] THEN EXPAND_TAC "I0" THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[IN_UNION] THEN
      DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `j:num` THEN
      ASM_REWRITE_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `p:(num->num)->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(poly_extend (r,poly_ring (r:A ring) (1..n)) (poly_const r)
          (a:num->(num->num)->A)) p IN ring_carrier(poly_ring (r:A ring)
            (1..n))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (1..m)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel(poly_ring (r:A ring) (1..n),quotient_ring (poly_ring (r:A ring)
     (1..m)) (I0:((num->num)->A)->bool)) (ring_coset (poly_ring (r:A ring)
       (1..m)) (I0:((num->num)->A)->bool) o (poly_extend (r,poly_ring (r:A
         ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A))) =
    {x | x IN ring_carrier(poly_ring (r:A ring) (1..n)) /\ (poly_extend
      (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) x IN (I0:((num->num)->A)->bool)}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:(num->num)->A` THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; o_THM] THEN
    ASM_CASES_TAC `(y:(num->num)->A) IN ring_carrier(poly_ring (r:A ring)
      (1..n))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ((poly_extend (r,poly_ring (r:A ring) (1..n))
            (poly_const r)
          (a:num->(num->num)->A)) p) IN (I0:((num->num)->A)->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ideal_generated (poly_ring (r:A ring) (1..n)) ps SUBSET
      {x | x IN ring_carrier(poly_ring (r:A ring) (1..n)) /\ (poly_extend
        (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) x IN (I0:((num->num)->A)->bool)}`
    MP_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:(num->num)->A` THEN
        DISCH_TAC THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "I0" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:(num->num)->A` THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && is_comb(lhand(concl th)) &&
          can (term_match [] `ring_kernel (x,y) (z:X->Y)`) (lhand(concl th))))
        THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `poly_ring (r:A ring) (1..m)` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `(poly_extend (r,poly_ring (r:A ring) (1..n))
        (poly_const r)
          (a:num->(num->num)->A)) p`) THEN ANTS_TAC THENL
       [UNDISCH_TAC
         `ideal_generated (poly_ring (r:A ring) (1..n)) ps =
          ring_kernel(poly_ring (r:A ring) (1..n),s) (f:((num->num)->A)->B)`
            THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(num->num)->A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_coset:((num->num)->A)ring->
       (((num->num)->A)->bool)->((num->num)->A)->((num->num)->A)->bool`))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_coset (poly_ring (r:A ring) (1..m)) (I0:((num->num)->A)->bool)
     ((poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ((poly_extend (r,poly_ring (r:A ring) (1..n))
            (poly_const r)
          (a:num->(num->num)->A)) p)) = I0`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (1..m)`; `I0:((num->num)->A)->bool`;
      `(poly_extend (r,poly_ring (r:A ring) (1..m)) (poly_const r)
          (b:num->(num->num)->A)) ((poly_extend (r,poly_ring (r:A ring) (1..n))
            (poly_const r)
          (a:num->(num->num)->A)) p)`] RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (1..n)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (1..m)`; `I0:((num->num)->A)->bool`;
    `p:(num->num)->A`]
    RING_COSET_EQ_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Epimorphic images (Stacks 00F4 = Lemma 10.6.2, part (2), in the case      *)
(* where the second map is onto). If f: r -> s and g: s -> t are ring        *)
(* epimorphisms with finitely generated kernels, then g o f has a finitely   *)
(* generated kernel (FINITELY_GENERATED_IDEAL_RING_KERNEL_COMPOSE). It is    *)
(* generated by the generators of ker f and lifts of the generators of ker   *)
(* g, since f maps the ideal generated by the lifts onto ker g               *)
(* (IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE). So an epimorphic image of a        *)
(* finitely presented algebra, by a map with finitely generated kernel, is   *)
(* finitely presented (FINITELY_PRESENTED_ALGEBRA_EPIMORPHISM). In           *)
(* particular so is a quotient by a finitely generated ideal                 *)
(* (FINITELY_PRESENTED_ALGEBRA_QUOTIENT_RING).                               *)
(* ------------------------------------------------------------------------- *)

let FINITELY_PRESENTED_ALGEBRA_EPIMORPHISM = prove
 (`!r s t (h:A->B) (g:B->C).
        finitely_presented_algebra (r,s) h /\ ring_epimorphism(s,t) g /\
        finitely_generated_ideal s (ring_kernel(s,t) g)
        ==> finitely_presented_algebra (r,t) (g o h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_presented_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:((num->num)->A)->B`
     STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism] o
    check (fun th -> rand(concl th) = `g:B->C`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `(g:B->C) o (f:((num->num)->A)->B)`] THEN
  ASM_SIMP_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITELY_GENERATED_IDEAL_RING_KERNEL_COMPOSE THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[]]);;

let FINITELY_PRESENTED_ALGEBRA_QUOTIENT_RING = prove
 (`!r s (h:A->B) j.
        finitely_presented_algebra (r,s) h /\ finitely_generated_ideal s j
        ==> finitely_presented_algebra (r,quotient_ring s j)
                                       (ring_coset s j o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITELY_PRESENTED_ALGEBRA_EPIMORPHISM THEN
  EXISTS_TAC `s:B ring` THEN
  SUBGOAL_THEN `ring_ideal s (j:B->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `finitely_generated_ideal s (j:B->bool)` THEN
    REWRITE_TAC[finitely_generated_ideal] THEN
    MESON_TAC[RING_IDEAL_IDEAL_GENERATED];
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_KERNEL_RING_COSET]]);;

(* ------------------------------------------------------------------------- *)
(* Transitivity (Stacks 00F4 = Lemma 10.6.2, part (2)). A polynomial ring in *)
(* finitely many variables over a finitely presented algebra is finitely     *)
(* presented (FINITELY_PRESENTED_ALGEBRA_POLY_RING). If f: r[X_1..X_n] -> s  *)
(* has kernel (ps), the map r[X_1..X_(n+m)] -> s[Y_1..Y_m] that sends X_i to *)
(* the constant f(X_i) for i <= n and X_(n+j) to Y_j is onto                 *)
(* (POLY_RING_INDUCT). Its kernel is generated by ps, since modulo that      *)
(* ideal the map has a left inverse, built from                              *)
(* RING_HOMOMORPHISM_EPIMORPHISM_FACTOR and poly_extend. Composing with a    *)
(* presentation of t over s and applying                                     *)
(* FINITELY_PRESENTED_ALGEBRA_EPIMORPHISM gives transitivity                 *)
(* (FINITELY_PRESENTED_ALGEBRA_TRANS). By FINITELY_PRESENTED_ALGEBRA_EQ,     *)
(* only the values of the structure map on the carrier matter.               *)
(* ------------------------------------------------------------------------- *)

let FINITELY_PRESENTED_ALGEBRA_EQ = prove
 (`!r s (h:A->B) h'.
        (!c. c IN ring_carrier r ==> h' c = h c) /\
        finitely_presented_algebra (r,s) h
        ==> finitely_presented_algebra (r,s) h'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_presented_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:((num->num)->A)->B`
     STRIP_ASSUME_TAC)))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `h:A->B` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`n:num`; `f:((num->num)->A)->B`] THEN
    ASM_SIMP_TAC[]]);;

let FINITELY_PRESENTED_ALGEBRA_POLY_RING = prove
 (`!r s (h:A->B) m.
        finitely_presented_algebra (r,s) h
        ==> finitely_presented_algebra (r,poly_ring s (1..m))
                                       (poly_const s o h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_presented_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:((num->num)->A)->B`
     STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ps:((num->num)->A)->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finitely_generated_ideal]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism] o
    check (fun th -> rand(concl th) = `(f:((num->num)->A)->B)`)) THEN
  SUBGOAL_THEN
   `(!i. i IN 1..n ==> poly_var r i IN ring_carrier (poly_ring (r:A ring)
     (1..n))) /\
    (!i. i IN 1..n ==> poly_var r i IN ring_carrier (poly_ring (r:A ring)
      (1..n+m))) /\
    (!j. j IN 1..m ==> poly_var r (n + j) IN ring_carrier (poly_ring (r:A ring)
      (1..n+m))) /\
    (!j. j IN 1..m ==> poly_var s j IN ring_carrier (poly_ring (s:B ring)
      (1..m))) /\
    (!i. i IN 1..n ==> i <= n) /\
    (!j. j IN 1..m ==> ~(n + j <= n) /\ (n + j) - n = j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_VAR; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    TRY DISJ2_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B
     ring):B->(num->num)->B) o (h:A->B)) /\
    ring_homomorphism((poly_ring (r:A ring) (1..n)),(poly_ring (s:B ring)
      (1..m))) ((poly_const (s:B ring):B->(num->num)->B) o
      (f:((num->num)->A)->B)) /\
    ring_homomorphism((poly_ring (r:A ring) (1..n)),(poly_ring (r:A ring)
      (1..n+m))) (poly_extend (r,(poly_ring (r:A ring) (1..n+m))) (poly_const
      (r:A ring):A->(num->num)->A) (poly_var (r:A ring):num->(num->num)->A)) /\
    ring_homomorphism((poly_ring (r:A ring) (1..n+m)),(poly_ring (s:B ring)
      (1..m))) (poly_extend (r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B
      ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then (poly_const (s:B
      ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var (r:A
      ring):num->(num->num)->A) i)) else poly_var s (i - n)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST];
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
        ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THENL
         [REWRITE_TAC[POLY_CONST] THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `(poly_ring (r:A ring) (1..n))` THEN ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          UNDISCH_TAC `i IN 1..n+m` THEN UNDISCH_TAC `(i:num) <= n` THEN
          REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          UNDISCH_TAC `i IN 1..n+m` THEN UNDISCH_TAC `~((i:num) <= n)` THEN
          REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism((poly_ring (r:A ring) (1..n)),(poly_ring (s:B
    ring) (1..m))) ((poly_extend (r,(poly_ring (s:B ring) (1..m))) ((poly_const
    (s:B ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then (poly_const
    (s:B ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var (r:A
    ring):num->(num->num)->A) i)) else poly_var s (i - n))) o (poly_extend
    (r,(poly_ring (r:A ring) (1..n+m))) (poly_const (r:A
    ring):A->(num->num)->A) (poly_var (r:A ring):num->(num->num)->A)))`
    ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `(poly_ring (r:A
     ring) (1..n+m))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s) /\
    (!i. i IN 1..n ==> (f:((num->num)->A)->B) ((poly_var (r:A
      ring):num->(num->num)->A) i) IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `r:A ring`; EXISTS_TAC `(poly_ring (r:A ring) (1..n))`] THEN
       ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier (poly_ring (r:A ring) (1..n)) ==> (poly_extend
     (r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B
     ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then (poly_const (s:B
     ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var (r:A
     ring):num->(num->num)->A) i)) else poly_var s (i - n))) ((poly_extend
     (r,(poly_ring (r:A ring) (1..n+m))) (poly_const (r:A
     ring):A->(num->num)->A) (poly_var (r:A ring):num->(num->num)->A)) p) =
     (poly_const (s:B ring):B->(num->num)->B) ((f:((num->num)->A)->B) p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(num->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(poly_ring (s:B ring) (1..m))`; `1..n`;
      `((poly_const (s:B ring):B->(num->num)->B) o (h:A->B))`;
      `\i. (poly_const (s:B ring):B->(num->num)->B) ((f:((num->num)->A)->B)
        ((poly_var (r:A ring):num->(num->num)->A) i))`; `(poly_extend
        (r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B
        ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then (poly_const
        (s:B ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var (r:A
        ring):num->(num->num)->A) i)) else poly_var s (i - n))) o (poly_extend
        (r,(poly_ring (r:A ring) (1..n+m))) (poly_const (r:A
        ring):A->(num->num)->A) (poly_var (r:A ring):num->(num->num)->A))`;
        `p:(num->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    MP_TAC(ISPECL [`r:A ring`; `(poly_ring (s:B ring) (1..m))`; `1..n`;
      `((poly_const (s:B ring):B->(num->num)->B) o (h:A->B))`;
      `\i. (poly_const (s:B ring):B->(num->num)->B) ((f:((num->num)->A)->B)
        ((poly_var (r:A ring):num->(num->num)->A) i))`; `(poly_const (s:B
        ring):B->(num->num)->B) o (f:((num->num)->A)->B)`; `p:(num->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM; POLY_EXTEND_CONST; POLY_EXTEND_VAR; POLY_CONST;
                 RING_HOMOMORPHISM_POLY_CONST] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (poly_extend (r,(poly_ring (s:B ring) (1..m)))
    ((poly_const (s:B ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then
    (poly_const (s:B ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var
    (r:A ring):num->(num->num)->A) i)) else poly_var s (i - n))) (ring_carrier
    (poly_ring (r:A ring) (1..n+m))) = ring_carrier (poly_ring (s:B ring)
    (1..m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `(poly_ring
        (r:A ring) (1..n+m))` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET] THEN
      MATCH_MP_TAC(ISPECL [`s:B ring`; `1..m`] POLY_RING_INDUCT) THEN
      BETA_TAC THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(c:B) IN IMAGE (f:((num->num)->A)->B) (ring_carrier
          (poly_ring (r:A ring) (1..n)))` MP_TAC THENL
         [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
        DISCH_THEN(X_CHOOSE_THEN `p:(num->num)->A` STRIP_ASSUME_TAC) THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(poly_extend (r,(poly_ring (r:A
          ring) (1..n+m))) (poly_const (r:A ring):A->(num->num)->A) (poly_var
          (r:A ring):num->(num->num)->A)) p` THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `(poly_ring
          (r:A ring) (1..n))` THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `(poly_var (r:A ring):num->(num->num)->A) (n + j)` THEN
          ASM_SIMP_TAC[POLY_EXTEND_VAR];
        MAP_EVERY X_GEN_TAC [`x:(num->num)->B`; `y:(num->num)->B`] THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `a:(num->num)->A` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `b:(num->num)->A` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `ring_add (poly_ring (r:A ring) (1..n+m)) a b` THEN
        ASM_SIMP_TAC[RING_ADD; MATCH_MP RING_HOMOMORPHISM_ADD
          (ASSUME `ring_homomorphism((poly_ring (r:A ring) (1..n+m)),(poly_ring
            (s:B ring) (1..m))) (poly_extend (r,(poly_ring (s:B ring) (1..m)))
            ((poly_const (s:B ring):B->(num->num)->B) o (h:A->B)) (\i. if i <=
            n then (poly_const (s:B ring):B->(num->num)->B)
            ((f:((num->num)->A)->B) ((poly_var (r:A ring):num->(num->num)->A)
            i)) else poly_var s (i - n)))`)];
        MAP_EVERY X_GEN_TAC [`x:(num->num)->B`; `y:(num->num)->B`] THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `a:(num->num)->A` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `b:(num->num)->A` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `ring_mul (poly_ring (r:A ring) (1..n+m)) a b` THEN
        ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism((poly_ring (r:A ring) (1..n+m)),(poly_ring
            (s:B ring) (1..m))) (poly_extend (r,(poly_ring (s:B ring) (1..m)))
            ((poly_const (s:B ring):B->(num->num)->B) o (h:A->B)) (\i. if i <=
            n then (poly_const (s:B ring):B->(num->num)->B)
            ((f:((num->num)->A)->B) ((poly_var (r:A ring):num->(num->num)->A)
            i)) else poly_var s (i - n)))`)]]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n + m:num`; `(poly_extend (r,(poly_ring (s:B ring)
    (1..m))) ((poly_const (s:B ring):B->(num->num)->B) o (h:A->B)) (\i. if i <=
    n then (poly_const (s:B ring):B->(num->num)->B) ((f:((num->num)->A)->B)
    ((poly_var (r:A ring):num->(num->num)->A) i)) else poly_var s (i - n)))`]
    THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[ring_epimorphism]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[POLY_EXTEND_CONST]; ALL_TAC] THEN
  ABBREV_TAC `I0 = ideal_generated (poly_ring (r:A ring) (1..n+m)) (IMAGE
    (poly_extend (r,(poly_ring (r:A ring) (1..n+m))) (poly_const (r:A
    ring):A->(num->num)->A) (poly_var (r:A ring):num->(num->num)->A)) ps)` THEN
  SUBGOAL_THEN `ring_ideal (poly_ring (r:A ring) (1..n+m))
    (I0:((num->num)->A)->bool)` ASSUME_TAC
  THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN `IMAGE (poly_extend (r,(poly_ring (r:A ring) (1..n+m)))
    (poly_const (r:A ring):A->(num->num)->A) (poly_var (r:A
    ring):num->(num->num)->A)) ps SUBSET ring_carrier (poly_ring (r:A ring)
    (1..n+m))` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `(poly_ring (r:A
      ring) (1..n))` THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(poly_ring (r:A ring) (1..n))`; `s:B ring`; `(quotient_ring
    (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))`;
    `(f:((num->num)->A)->B)`; `(ring_coset (poly_ring (r:A ring) (1..n+m))
    (I0:((num->num)->A)->bool)) o (poly_extend (r,(poly_ring (r:A ring)
    (1..n+m))) (poly_const (r:A ring):A->(num->num)->A) (poly_var (r:A
    ring):num->(num->num)->A))`]
    RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `(poly_ring (r:A
       ring) (1..n+m))` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        lhand(concl th) = `ideal_generated (poly_ring (r:A ring) (1..n)) ps`))
          THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
        X_GEN_TAC `p:(num->num)->A` THEN DISCH_TAC THEN
        CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(poly_extend (r,(poly_ring (r:A ring) (1..n+m)))
          (poly_const (r:A ring):A->(num->num)->A) (poly_var (r:A
          ring):num->(num->num)->A)) p IN ring_carrier (poly_ring (r:A ring)
          (1..n+m)) /\
                      (poly_extend (r,(poly_ring (r:A ring) (1..n+m)))
                        (poly_const (r:A ring):A->(num->num)->A) (poly_var (r:A
                        ring):num->(num->num)->A)) p IN
                        (I0:((num->num)->A)->bool)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
          EXPAND_TAC "I0" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
          ASM SET_TAC[];
          ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]];
        MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `(poly_ring (r:A
          ring) (1..n+m))` THEN
        ASM_REWRITE_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN `th1:B->((num->num)->A)->bool`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r ==> (th1:B->((num->num)->A)->bool) ((h:A->B) a) =
     (ring_coset (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))
     ((poly_const (r:A ring):A->(num->num)->A) a)) /\
    (!i. i IN 1..n ==> (th1:B->((num->num)->A)->bool) ((f:((num->num)->A)->B)
      ((poly_var (r:A ring):num->(num->num)->A) i)) = (ring_coset (poly_ring
      (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool)) ((poly_var (r:A
      ring):num->(num->num)->A) i))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(poly_const (r:A ring):A->(num->num)->A) a`
        o check (fun th ->
        is_forall(concl th) && free_in `(th1:B->((num->num)->A)->bool)` (concl
          th))) THEN
      ASM_SIMP_TAC[POLY_CONST; o_THM; POLY_EXTEND_CONST;
                   RING_HOMOMORPHISM_POLY_CONST];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(poly_var (r:A ring):num->(num->num)->A) i`
        o check (fun th ->
        is_forall(concl th) && free_in `(th1:B->((num->num)->A)->bool)` (concl
          th))) THEN
      ASM_SIMP_TAC[o_THM; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> free_in
    `(th1:B->((num->num)->A)->bool)` (concl th) &&
    can (find_term ((=) `(poly_extend (r,(poly_ring (r:A ring) (1..n+m)))
      (poly_const (r:A ring):A->(num->num)->A) (poly_var (r:A
      ring):num->(num->num)->A))`)) (concl th))) THEN
  SUBGOAL_THEN `!j. j IN 1..m ==> (ring_coset (poly_ring (r:A ring) (1..n+m))
    (I0:((num->num)->A)->bool)) ((poly_var (r:A ring):num->(num->num)->A) (n +
    j)) IN ring_carrier (quotient_ring (poly_ring (r:A ring) (1..n+m))
    (I0:((num->num)->A)->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `(poly_ring (r:A ring) (1..n+m))` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism((poly_ring (s:B ring) (1..m)),(quotient_ring
    (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))) (poly_extend
    (s,(quotient_ring (poly_ring (r:A ring) (1..n+m))
    (I0:((num->num)->A)->bool))) (th1:B->((num->num)->A)->bool) (\j.
    (ring_coset (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))
    ((poly_var (r:A ring):num->(num->num)->A) (n + j))))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,(quotient_ring (poly_ring (r:A ring) (1..n+m))
     (I0:((num->num)->A)->bool))) ((ring_coset (poly_ring (r:A ring) (1..n+m))
     (I0:((num->num)->A)->bool)) o (poly_const (r:A ring):A->(num->num)->A)) /\
    ring_homomorphism((poly_ring (r:A ring) (1..n+m)),(quotient_ring (poly_ring
      (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))) ((poly_extend
      (s,(quotient_ring (poly_ring (r:A ring) (1..n+m))
      (I0:((num->num)->A)->bool))) (th1:B->((num->num)->A)->bool) (\j.
      (ring_coset (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))
      ((poly_var (r:A ring):num->(num->num)->A) (n + j)))) o (poly_extend
      (r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B
      ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then (poly_const (s:B
      ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var (r:A
      ring):num->(num->num)->A) i)) else poly_var s (i - n))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `(poly_ring (r:A ring) (1..n+m))`; EXISTS_TAC `(poly_ring (s:B
       ring) (1..m))`] THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r ==> (poly_extend (s,(quotient_ring (poly_ring (r:A
     ring) (1..n+m)) (I0:((num->num)->A)->bool)))
     (th1:B->((num->num)->A)->bool) (\j. (ring_coset (poly_ring (r:A ring)
     (1..n+m)) (I0:((num->num)->A)->bool)) ((poly_var (r:A
     ring):num->(num->num)->A) (n + j)))) ((poly_extend (r,(poly_ring (s:B
     ring) (1..m))) ((poly_const (s:B ring):B->(num->num)->B) o (h:A->B)) (\i.
     if i <= n then (poly_const (s:B ring):B->(num->num)->B)
     ((f:((num->num)->A)->B) ((poly_var (r:A ring):num->(num->num)->A) i)) else
     poly_var s (i - n))) ((poly_const (r:A ring):A->(num->num)->A) a)) =
     (ring_coset (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))
     ((poly_const (r:A ring):A->(num->num)->A) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY_EXTEND_CONST; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN 1..n+m ==> (poly_extend (s,(quotient_ring (poly_ring (r:A ring)
     (1..n+m)) (I0:((num->num)->A)->bool))) (th1:B->((num->num)->A)->bool) (\j.
     (ring_coset (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))
     ((poly_var (r:A ring):num->(num->num)->A) (n + j)))) ((poly_extend
     (r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B
     ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then (poly_const (s:B
     ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var (r:A
     ring):num->(num->num)->A) i)) else poly_var s (i - n))) ((poly_var (r:A
     ring):num->(num->num)->A) i)) = (ring_coset (poly_ring (r:A ring)
     (1..n+m)) (I0:((num->num)->A)->bool)) ((poly_var (r:A
     ring):num->(num->num)->A) i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `(i:num) <= n` THENL
     [SUBGOAL_THEN `i IN 1..n` ASSUME_TAC THENL
       [UNDISCH_TAC `i IN 1..n+m` THEN UNDISCH_TAC `(i:num) <= n` THEN
        REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST; POLY_CONST];
      SUBGOAL_THEN `?j. j IN 1..m /\ i = n + j`
       (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
      THENL
       [EXISTS_TAC `i - n:num` THEN UNDISCH_TAC `i IN 1..n+m` THEN
        UNDISCH_TAC `~((i:num) <= n)` THEN REWRITE_TAC[IN_NUMSEG] THEN
          ARITH_TAC;
        ASM_SIMP_TAC[POLY_EXTEND_VAR]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN ring_carrier (poly_ring (r:A ring) (1..n+m)) ==>
    (poly_extend (s,(quotient_ring (poly_ring (r:A ring) (1..n+m))
    (I0:((num->num)->A)->bool))) (th1:B->((num->num)->A)->bool) (\j.
    (ring_coset (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))
    ((poly_var (r:A ring):num->(num->num)->A) (n + j)))) ((poly_extend
    (r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B ring):B->(num->num)->B)
    o (h:A->B)) (\i. if i <= n then (poly_const (s:B ring):B->(num->num)->B)
    ((f:((num->num)->A)->B) ((poly_var (r:A ring):num->(num->num)->A) i)) else
    poly_var s (i - n))) p) = (ring_coset (poly_ring (r:A ring) (1..n+m))
    (I0:((num->num)->A)->bool)) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(num->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(quotient_ring (poly_ring (r:A ring) (1..n+m))
      (I0:((num->num)->A)->bool))`; `1..n+m`; `(ring_coset (poly_ring (r:A
      ring) (1..n+m)) (I0:((num->num)->A)->bool)) o (poly_const (r:A
      ring):A->(num->num)->A)`;
      `\i. (ring_coset (poly_ring (r:A ring) (1..n+m))
        (I0:((num->num)->A)->bool)) ((poly_var (r:A ring):num->(num->num)->A)
        i)`; `(ring_coset (poly_ring (r:A ring) (1..n+m))
        (I0:((num->num)->A)->bool))`; `p:(num->num)->A`] POLY_EXTEND_UNIQUE)
        THEN
    MP_TAC(ISPECL [`r:A ring`; `(quotient_ring (poly_ring (r:A ring) (1..n+m))
      (I0:((num->num)->A)->bool))`; `1..n+m`; `(ring_coset (poly_ring (r:A
      ring) (1..n+m)) (I0:((num->num)->A)->bool)) o (poly_const (r:A
      ring):A->(num->num)->A)`;
      `\i. (ring_coset (poly_ring (r:A ring) (1..n+m))
        (I0:((num->num)->A)->bool)) ((poly_var (r:A ring):num->(num->num)->A)
        i)`; `(poly_extend (s,(quotient_ring (poly_ring (r:A ring) (1..n+m))
        (I0:((num->num)->A)->bool))) (th1:B->((num->num)->A)->bool) (\j.
        (ring_coset (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool))
        ((poly_var (r:A ring):num->(num->num)->A) (n + j)))) o (poly_extend
        (r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B
        ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then (poly_const
        (s:B ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var (r:A
        ring):num->(num->num)->A) i)) else poly_var s (i - n)))`;
        `p:(num->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[finitely_generated_ideal] THEN
  EXISTS_TAC `IMAGE (poly_extend (r,(poly_ring (r:A ring) (1..n+m)))
    (poly_const (r:A ring):A->(num->num)->A) (poly_var (r:A
    ring):num->(num->num)->A)) ps` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [EXPAND_TAC "I0" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(num->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `p IN ring_carrier (poly_ring (r:A ring) (1..n)) /\
      (f:((num->num)->A)->B) p = ring_0 s`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `p IN ring_kernel((poly_ring (r:A ring) (1..n)),s)
       (f:((num->num)->A)->B)` MP_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          lhand(concl th) = `ideal_generated (poly_ring (r:A ring) (1..n))
            ps`)) THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ring_kernel; IN_ELIM_THM]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `(poly_ring
       (r:A ring) (1..n))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ISPECL [`s:B ring`; `1..m`] RING_HOMOMORPHISM_POLY_CONST)]];
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(num->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(poly_ring (r:A ring) (1..n+m))`;
      `I0:((num->num)->A)->bool`; `p:(num->num)->A`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS `(poly_extend (s,(quotient_ring (poly_ring (r:A ring)
      (1..n+m)) (I0:((num->num)->A)->bool))) (th1:B->((num->num)->A)->bool)
      (\j. (ring_coset (poly_ring (r:A ring) (1..n+m))
      (I0:((num->num)->A)->bool)) ((poly_var (r:A ring):num->(num->num)->A) (n
      + j)))) ((poly_extend (r,(poly_ring (s:B ring) (1..m))) ((poly_const (s:B
      ring):B->(num->num)->B) o (h:A->B)) (\i. if i <= n then (poly_const (s:B
      ring):B->(num->num)->B) ((f:((num->num)->A)->B) ((poly_var (r:A
      ring):num->(num->num)->A) i)) else poly_var s (i - n))) p)` THEN CONJ_TAC
      THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism((poly_ring (s:B ring) (1..m)),(quotient_ring
          (poly_ring (r:A ring) (1..n+m)) (I0:((num->num)->A)->bool)))
          (poly_extend (s,(quotient_ring (poly_ring (r:A ring) (1..n+m))
          (I0:((num->num)->A)->bool))) (th1:B->((num->num)->A)->bool) (\j.
          (ring_coset (poly_ring (r:A ring) (1..n+m))
          (I0:((num->num)->A)->bool)) ((poly_var (r:A ring):num->(num->num)->A)
          (n + j))))`); QUOTIENT_RING_0]]]);;

let FINITELY_PRESENTED_ALGEBRA_TRANS = prove
 (`!r s t (h:A->B) (k:B->C).
        finitely_presented_algebra (r,s) h /\
        finitely_presented_algebra (s,t) k
        ==> finitely_presented_algebra (r,t) (k o h)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [finitely_presented_algebra]) THEN
  GEN_REWRITE_TAC LAND_CONV [finitely_presented_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `g:((num->num)->B)->C`
     STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `(poly_ring (s:B ring) (1..m))`; `t:C ring`;
    `((poly_const (s:B ring):B->(num->num)->B) o (h:A->B))`;
    `g:((num->num)->B)->C`] FINITELY_PRESENTED_ALGEBRA_EPIMORPHISM) THEN
  ASM_SIMP_TAC[FINITELY_PRESENTED_ALGEBRA_POLY_RING] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITELY_PRESENTED_ALGEBRA_EQ THEN
  EXISTS_TAC `(g:((num->num)->B)->C) o ((poly_const (s:B
    ring):B->(num->num)->B) o (h:A->B))` THEN
  ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local flatness criterion, nilpotent case. For a nilpotent ideal i, M  *)
(* is flat iff i (x) M -> M                                                  *)
(* is injective and M/iM, which is (r/i) (x) M, is flat over r/i (Matsumura, *)
(* Theorem 22.3, (1) <=> (3) in case (a)). No Noetherian hypothesis is       *)
(* needed. The proof goes through a kernel form: for a cover f: free_module  *)
(* r k -> M with kernel K, M is flat iff K INTER iF SUBSET iK and (K + iF)   *)
(* INTER lF SUBSET lK + iF for every ideal l containing i. Over a local ring *)
(* with nilpotent maximal ideal m, for instance an Artinian local ring, the  *)
(* second condition holds automatically, so M is flat iff K INTER mF SUBSET  *)
(* mK.                                                                       *)
(*                                                                           *)
(* The last two sections prove the equational criterion of flatness          *)
(* (Matsumura, Theorem 7.6) and its consequence that a finitely generated    *)
(* flat module over a local ring is free (Matsumura, Theorem 7.10), again    *)
(* with no Noetherian or finite presentation hypothesis.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The nilpotent criterion in kernel form. In a free module F the ideal      *)
(* product jF is the set of vectors with all coordinates in j                *)
(* (MODULE_IDEAL_PRODUCT_FREE_MODULE), so x y IN jF implies y IN (j:x)F      *)
(* (MODULE_IDEAL_PRODUCT_FREE_MODULE_COLON). Let n be a submodule with n     *)
(* INTER iF SUBSET in and (n + iF) INTER lF SUBSET ln + iF for all ideals l  *)
(* containing i. Then n INTER lF SUBSET ln for those l                       *)
(* (SUBMODULE_IDEAL_PRODUCT_INTER_BASE). If i x SUBSET j, an element of n    *)
(* INTER jF lying in (j + rx)n lies in jn (MODULE_IDEAL_PRODUCT_DESCENT),    *)
(* and likewise for finitely many such x                                     *)
(* (MODULE_IDEAL_PRODUCT_DESCENT_FINITE). Induction gives n INTER jF SUBSET  *)
(* jn for every ideal j containing a power of i                              *)
(* (MODULE_IDEAL_PRODUCT_NILPOTENT_INDUCT), so for every j when i is         *)
(* nilpotent, and FLAT_MODULE_EQ_KERNEL_IDEAL_PRODUCT then gives             *)
(* FLAT_MODULE_NILPOTENT_KERNEL_CRITERION.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_IDEAL_PRODUCT_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) j.
        ring_ideal r j
        ==> module_ideal_product r (free_module r k) j
              (group_carrier(FST(free_module r k))) =
            {y | y IN group_carrier(FST(free_module r k)) /\
                 !i. i IN k ==> y i IN j}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`]
     MODULE_IDEAL_PRODUCT_MINIMAL)) THEN
    ASM_SIMP_TAC[SUBMODULE_FREE_MODULE_COORDINATES] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(x:K->A) IN group_carrier(FST(free_module r (k:K->bool)))` THEN
      ASM_SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:K->A` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FREE_MODULE_EXPANSION) THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`;
      `module_ideal_product r (free_module (r:A ring) (k:K->bool)) j
         (group_carrier(FST(free_module r k)))`] SUBMODULE_CLOSED)) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPEC
     `\w:K->A. w IN module_ideal_product r (free_module r (k:K->bool)) j
                      (group_carrier(FST(free_module r k)))`
     GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`] MODULE_IDEAL_PRODUCT_INC)) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE]]);;

let MODULE_IDEAL_PRODUCT_FREE_MODULE_COLON = prove
 (`!(r:A ring) (k:K->bool) j x y.
        ring_ideal r j /\ x IN ring_carrier r /\
        y IN group_carrier(FST(free_module r k)) /\
        SND(free_module r k) x y IN
        module_ideal_product r (free_module r k) j
          (group_carrier(FST(free_module r k)))
        ==> y IN module_ideal_product r (free_module r k)
                   {a | a IN ring_carrier r /\ ring_mul r x a IN j}
                   (group_carrier(FST(free_module r k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `SND(free_module r (k:K->bool)) x y IN
    module_ideal_product r (free_module (r:A ring) k) j
      (group_carrier(FST(free_module r k)))` THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE; RING_IDEAL_COLON_ELEMENT] THEN
  REWRITE_TAC[IN_ELIM_THM; FREE_MODULE_OPERATIONS] THEN
  UNDISCH_TAC `(y:K->A) IN group_carrier(FST(free_module r k))` THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  SIMP_TAC[RESTRICTION] THEN MESON_TAC[]);;

let SUBMODULE_IDEAL_PRODUCT_INTER_BASE = prove
 (`!r G (e:A->B->B) n i l.
        module r (G,e) /\ submodule r (G,e) n /\
        ring_ideal r i /\ ring_ideal r l /\ i SUBSET l /\
        n INTER module_ideal_product r (G,e) i (group_carrier G) SUBSET
        module_ideal_product r (G,e) i n /\
        group_setmul G n (module_ideal_product r (G,e) i (group_carrier G))
        INTER module_ideal_product r (G,e) l (group_carrier G) SUBSET
        group_setmul G (module_ideal_product r (G,e) l n)
                       (module_ideal_product r (G,e) i (group_carrier G))
        ==> n INTER module_ideal_product r (G,e) l (group_carrier G) SUBSET
            module_ideal_product r (G,e) l n`,
  INTRO_TAC "!r G e n i l; mod sub ri rl il b a" THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_ideal_product r (G,e:A->B->B) l n`]
    SUBMODULE_CLOSED) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_ideal_product r (G,e:A->B->B) i (group_carrier G)`]
    SUBMODULE_CLOSED) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e:A->B->B) l n SUBSET n /\
    module_ideal_product r (G,e:A->B->B) i n SUBSET
    module_ideal_product r (G,e) l n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_SUBSET THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_IDEAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `x:B` o REWRITE_RULE[SUBSET; IN_INTER]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `group_id G:B`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(y:B) IN n /\ (y:B) IN group_carrier G /\
                (z:B) IN group_carrier G` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN n` ASSUME_TAC THENL
   [SUBGOAL_THEN `z = group_mul G (group_inv G y) (x:B)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                   GROUP_INV];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN module_ideal_product r (G,e:A->B->B) l n`
  ASSUME_TAC THENL
   [USE_THEN "b" (MP_TAC o SPEC `z:B` o REWRITE_RULE[SUBSET; IN_INTER]) THEN
    ASM SET_TAC[];
    ASM_SIMP_TAC[]]);;

let MODULE_IDEAL_PRODUCT_DESCENT = prove
 (`!r G (e:A->B->B) i n j x y.
        module r (G,e) /\ submodule r (G,e) n /\
        ring_ideal r i /\ ring_ideal r j /\ x IN ring_carrier r /\
        (!a. a IN i ==> ring_mul r x a IN j) /\
        (!z. z IN group_carrier G /\
             e x z IN module_ideal_product r (G,e) j (group_carrier G)
             ==> z IN module_ideal_product r (G,e)
                        {a | a IN ring_carrier r /\ ring_mul r x a IN j}
                        (group_carrier G)) /\
        (!l. ring_ideal r l /\ i SUBSET l
             ==> n INTER module_ideal_product r (G,e) l (group_carrier G)
                 SUBSET module_ideal_product r (G,e) l n) /\
        y IN n /\ y IN module_ideal_product r (G,e) j (group_carrier G) /\
        y IN module_ideal_product r (G,e) (ideal_generated r (x INSERT j)) n
        ==> y IN module_ideal_product r (G,e) j n`,
  INTRO_TAC "!r G e i n j x y; mod sub ri rj x xi colon base yn yj yx" THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e) (ideal_generated r (x INSERT j)) n SUBSET
    group_setmul G (IMAGE ((e:A->B->B) x) n)
                   (module_ideal_product r (G,e) j n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                     `(G:B group,e:A->B->B)`; `(e:A->B->B) x`; `n:B->bool`]
        SUBMODULE_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
      MAP_EVERY X_GEN_TAC [`b:A`; `w:B`] THEN
        ASM_SIMP_TAC[IDEAL_GENERATED_INSERT; IDEAL_GENERATED_SING_ALT;
                     IDEAL_GENERATED_RING_IDEAL] THEN
        REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `d:A`
           (CONJUNCTS_THEN2
             (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) ASSUME_TAC)
             ASSUME_TAC)))
         ASSUME_TAC) THEN
        ASM_REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
        MAP_EVERY EXISTS_TAC
         [`(e:A->B->B) x (e c w)`; `(e:A->B->B) d w`] THEN
        SUBGOAL_THEN `(d:A) IN ring_carrier r /\ (w:B) IN group_carrier G`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [EXISTS_TAC `(e:A->B->B) c w` THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th;
                                             MATCH_MP MODULE_MUL_SMUL th;
                                             RING_MUL])]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B` (X_CHOOSE_THEN `y1:B`
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) ASSUME_TAC)
     ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_ideal_product r (G,e:A->B->B) j n`]
    SUBMODULE_CLOSED) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_ideal_product r (G,e:A->B->B) j (group_carrier G)`]
    SUBMODULE_CLOSED) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e:A->B->B) j n SUBSET
    module_ideal_product r (G,e) j (group_carrier G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B) IN group_carrier G /\ (y1:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) x w IN module_ideal_product r (G,e) j (group_carrier G)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(e:A->B->B) x w = group_mul G y (group_inv G y1)` SUBST1_TAC THENL
     [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                   GROUP_INV; MODULE_SMUL] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:B) IN module_ideal_product r (G,e:A->B->B)
            {a | a IN ring_carrier (r:A ring) /\ ring_mul r x a IN j} n`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(w:B) IN module_ideal_product r (G,e:A->B->B)
              {a | a IN ring_carrier (r:A ring) /\ ring_mul r x a IN j}
              (group_carrier G)`
    ASSUME_TAC THENL
     [USE_THEN "colon" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "base" (MP_TAC o SPEC
     `{a | a IN ring_carrier (r:A ring) /\ ring_mul r x a IN j}`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_COLON_ELEMENT] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) x w IN module_ideal_product r (G,e) j n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`;
      `{a | a IN ring_carrier (r:A ring) /\ ring_mul r x a IN j}`;
      `n:B->bool`;
      `{z | z IN group_carrier G /\
            (e:A->B->B) x z IN module_ideal_product r (G,e) j n}`]
     MODULE_IDEAL_PRODUCT_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                       `e:A->B->B`; `(e:A->B->B) x`;
                       `module_ideal_product r (G,e:A->B->B) j n`]
          SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR;
                     SUBMODULE_MODULE_IDEAL_PRODUCT];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
         [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
          FIRST_ASSUM(fun th ->
            ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
          MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_SIMP_TAC[]]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:B`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let MODULE_IDEAL_PRODUCT_DESCENT_FINITE = prove
 (`!r G (e:A->B->B) i n y.
        module r (G,e) /\ submodule r (G,e) n /\ ring_ideal r i /\
        (!j x z. ring_ideal r j /\ x IN ring_carrier r /\
                 z IN group_carrier G /\
                 e x z IN module_ideal_product r (G,e) j (group_carrier G)
                 ==> z IN module_ideal_product r (G,e)
                            {a | a IN ring_carrier r /\ ring_mul r x a IN j}
                            (group_carrier G)) /\
        (!l. ring_ideal r l /\ i SUBSET l
             ==> n INTER module_ideal_product r (G,e) l (group_carrier G)
                 SUBSET module_ideal_product r (G,e) l n) /\
        y IN n
        ==> !t. FINITE t
                ==> !j. ring_ideal r j /\ t SUBSET ring_carrier r /\
                        (!x a. x IN t /\ a IN i ==> ring_mul r x a IN j) /\
                        y IN module_ideal_product r (G,e) j
                               (group_carrier G) /\
                        y IN module_ideal_product r (G,e)
                               (ideal_generated r (t UNION j)) n
                        ==> y IN module_ideal_product r (G,e) j n`,
  INTRO_TAC "!r G e i n y; mod sub ri colon base yn" THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_EMPTY] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_RING_IDEAL];
    MAP_EVERY X_GEN_TAC [`x:A`; `t:A->bool`] THEN
    INTRO_TAC "ih xt ft" THEN X_GEN_TAC `j:A->bool` THEN
    INTRO_TAC "rj tsub tj yj yt"] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ t SUBSET ring_carrier r /\
                j SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INSERT_SUBSET; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:A->bool) SUBSET ideal_generated r (x INSERT j)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `i:A->bool`;
                       `n:B->bool`; `j:A->bool`; `x:A`; `y:B`]
    MODULE_IDEAL_PRODUCT_DESCENT) THEN
  ASM_SIMP_TAC[IN_INSERT] THEN
  USE_THEN "ih" (MATCH_MP_TAC o SPEC `ideal_generated r ((x:A) INSERT j)`) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul r x' a IN (j:A->bool)` MP_TAC THENL
     [ASM_SIMP_TAC[IN_INSERT]; ASM SET_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                   `ideal_generated r ((x:A) INSERT j)`;
                   `group_carrier G:B->bool`]
      MODULE_IDEAL_PRODUCT_MONO_IDEAL) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `ideal_generated r (((x:A) INSERT t) UNION j) SUBSET
      ideal_generated r (t UNION ideal_generated r (x INSERT j))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(x:A) IN ideal_generated r (x INSERT j)` MP_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(j:A->bool) SUBSET ideal_generated r (x INSERT j)` THEN
      REPEAT DISCH_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
      MAP_EVERY UNDISCH_TAC
       [`(j:A->bool) SUBSET ideal_generated r (x INSERT j)`;
        `(x:A) IN ideal_generated r (x INSERT j)`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `ideal_generated r (((x:A) INSERT t) UNION j)`;
                   `ideal_generated r (t UNION ideal_generated r
                                         ((x:A) INSERT j))`;
                   `n:B->bool`]
      MODULE_IDEAL_PRODUCT_MONO_IDEAL) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_IDEAL_PRODUCT_NILPOTENT_INDUCT = prove
 (`!r G (e:A->B->B) i n.
        module r (G,e) /\ submodule r (G,e) n /\ ring_ideal r i /\
        (!j x z. ring_ideal r j /\ x IN ring_carrier r /\
                 z IN group_carrier G /\
                 e x z IN module_ideal_product r (G,e) j (group_carrier G)
                 ==> z IN module_ideal_product r (G,e)
                            {a | a IN ring_carrier r /\ ring_mul r x a IN j}
                            (group_carrier G)) /\
        (!l. ring_ideal r l /\ i SUBSET l
             ==> n INTER module_ideal_product r (G,e) l (group_carrier G)
                 SUBSET module_ideal_product r (G,e) l n)
        ==> !m j. ring_ideal r j /\ ideal_pow r i (SUC m) SUBSET j
                  ==> n INTER module_ideal_product r (G,e) j (group_carrier G)
                      SUBSET module_ideal_product r (G,e) j n`,
  INTRO_TAC "!r G e i n; mod sub ri colon base" THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ideal_pow; IDEAL_PROD_CARRIER];
    X_GEN_TAC `j:A->bool` THEN INTRO_TAC "rj ij"] THEN
  ABBREV_TAC `L = ideal_pow r (i:A->bool) (SUC m)` THEN
  SUBGOAL_THEN `ring_ideal r (L:A->bool) /\ L SUBSET ring_carrier r /\
                j SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_ideal r (L:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r (ring_setadd r (j:A->bool) L) /\
    j SUBSET ring_setadd r j L /\ L SUBSET ring_setadd r j L`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_SETADD_SUPERSET_LEFT;
                 RING_SETADD_SUPERSET_RIGHT; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_setadd r (j:A->bool) L`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:B) IN module_ideal_product r (G,e:A->B->B) (ring_setadd r j L) n`
  MP_TAC THENL
   [USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_INTER]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                   `ring_setadd r (j:A->bool) L`;
                   `group_carrier G:B->bool`]
      MODULE_IDEAL_PRODUCT_MONO_IDEAL) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[module_ideal_product]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `{(e:A->B->B) b w | b,w | b IN ring_setadd r j L /\ w IN n}`;
                 `y:B`] MODULE_SPAN_FINITARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g. g IN t0
        ==> ?a. a IN L /\
                g IN module_ideal_product r (G,e:A->B->B)
                       (ideal_generated r (a INSERT j)) n`
  MP_TAC THENL
   [X_GEN_TAC `g:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:B) IN {(e:A->B->B) b w | b,w | b IN ring_setadd r j L /\ w IN n}`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_setadd] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `w:B`
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
         ASSUME_TAC)
       SUBST1_TAC))) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (d:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        MATCH_MP SUBMODULE_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->A` (LABEL_TAC "f")) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `i:A->bool`;
                 `n:B->bool`; `y:B`] MODULE_IDEAL_PRODUCT_DESCENT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE (f:B->A) t0`) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `g:B` THEN
    DISCH_TAC THEN
    USE_THEN "f" (fun th ->
      STRIP_ASSUME_TAC(MP (SPEC `g:B` th) (ASSUME `(g:B) IN t0`))) THEN
    ASM SET_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:B` THEN DISCH_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "f" (fun th ->
      STRIP_ASSUME_TAC(MP (SPEC `g:B` th) (ASSUME `(g:B) IN t0`))) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> concl th =
        `ideal_pow r i (SUC(SUC m)) SUBSET (j:A->bool)`)) THEN
    ONCE_REWRITE_TAC[IDEAL_POW_SUC] THEN ASM_REWRITE_TAC[ideal_prod] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (f:B->A) g IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SETMUL THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
      REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `(f:B->A) g`] THEN
      ASM_SIMP_TAC[RING_MUL_SYM]];
    SUBGOAL_THEN
       `module_span r (G,e) t0 SUBSET
        module_ideal_product r (G,e:A->B->B)
          (ideal_generated r (IMAGE (f:B->A) t0 UNION j)) n`
      MP_TAC THENL
       [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
        ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
        REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `g:B` THEN STRIP_TAC THEN
        USE_THEN "f" (fun th ->
          STRIP_ASSUME_TAC(MP (SPEC `g:B` th) (ASSUME `(g:B) IN t0`))) THEN
        MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `ideal_generated r ((f:B->A) g INSERT j)`;
                       `ideal_generated r (IMAGE (f:B->A) t0 UNION j)`;
                       `n:B->bool`] MODULE_IDEAL_PRODUCT_MONO_IDEAL) THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
         [MATCH_MP_TAC IDEAL_GENERATED_MONO THEN ASM SET_TAC[];
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]]);;

let FLAT_MODULE_NILPOTENT_KERNEL_CRITERION = prove
 (`!r i n (k:K->bool) (M:B group#(A->B->B)) f.
        ring_ideal r i /\ ideal_pow r i n = {ring_0 r} /\ module r M /\
        module_epimorphism r (free_module r k,M) f
        ==> (flat_module r M <=>
             group_kernel (FST(free_module r k),FST M) f INTER
             module_ideal_product r (free_module r k) i
               (group_carrier(FST(free_module r k))) SUBSET
             module_ideal_product r (free_module r k) i
               (group_kernel (FST(free_module r k),FST M) f) /\
             !l. ring_ideal r l /\ i SUBSET l
                 ==> group_setmul (FST(free_module r k))
                       (group_kernel (FST(free_module r k),FST M) f)
                       (module_ideal_product r (free_module r k) i
                         (group_carrier(FST(free_module r k)))) INTER
                     module_ideal_product r (free_module r k) l
                       (group_carrier(FST(free_module r k))) SUBSET
                     group_setmul (FST(free_module r k))
                       (module_ideal_product r (free_module r k) l
                         (group_kernel (FST(free_module r k),FST M) f))
                       (module_ideal_product r (free_module r k) i
                         (group_carrier(FST(free_module r k)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `f:(K->A)->B`] SUBMODULE_GROUP_KERNEL)) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  ABBREV_TAC
   `k0 = group_kernel (FST(free_module (r:A ring) (k:K->bool)),
                       FST(M:B group#(A->B->B))) f` THEN
  DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                     `M:B group#(A->B->B)`; `f:(K->A)->B`; `i:A->bool`]
        FLAT_MODULE_KERNEL_IDEAL_PRODUCT) THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE];
      X_GEN_TAC `l:A->bool` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                       `M:B group#(A->B->B)`; `f:(K->A)->B`; `l:A->bool`]
          FLAT_MODULE_KERNEL_IDEAL_PRODUCT) THEN
        ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
          `SND(free_module (r:A ring) (k:K->bool))`;
          `module_ideal_product r (free_module (r:A ring) (k:K->bool)) l
             (group_carrier(FST(free_module r k)))`] SUBMODULE_CLOSED)) THEN
        ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
        STRIP_TAC THEN
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
          `SND(free_module (r:A ring) (k:K->bool))`; `i:A->bool`; `l:A->bool`;
          `group_carrier(FST(free_module (r:A ring) (k:K->bool)))`]
         MODULE_IDEAL_PRODUCT_MONO_IDEAL)) THEN
        ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
          `SND(free_module (r:A ring) (k:K->bool))`; `k0:(K->A)->bool`]
         SUBMODULE_IMP_SUBSET)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        REWRITE_TAC[SUBSET; IN_INTER; group_setmul; IN_ELIM_THM] THEN
        X_GEN_TAC `x:K->A` THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `u:K->A` (X_CHOOSE_THEN `z:K->A` STRIP_ASSUME_TAC))
         ASSUME_TAC) THEN
        MAP_EVERY EXISTS_TAC [`u:K->A`; `z:K->A`] THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(u:K->A) IN group_carrier(FST(free_module r (k:K->bool))) /\
          (z:K->A) IN module_ideal_product r (free_module r k) l
                        (group_carrier(FST(free_module r k)))`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(z:K->A) IN group_carrier(FST(free_module r (k:K->bool)))`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_INTER] o
          check (fun th -> is_binary "SUBSET" (concl th) &&
                           is_binary "INTER" (lhand(concl th)) &&
                           lhand(lhand(concl th)) = `k0:(K->A)->bool`)) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `u = group_mul (FST(free_module r (k:K->bool))) x
                (group_inv (FST(free_module r k)) (z:K->A))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                       GROUP_INV];
          ASM_SIMP_TAC[]]];
    STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                           `M:B group#(A->B->B)`; `f:(K->A)->B`]
        FLAT_MODULE_FROM_KERNEL_IDEAL_PRODUCT) THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE; FLAT_MODULE_FREE_MODULE] THEN
      X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
        `SND(free_module (r:A ring) (k:K->bool))`; `i:A->bool`;
        `k0:(K->A)->bool`] MODULE_IDEAL_PRODUCT_NILPOTENT_INDUCT)) THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN
          MATCH_MP_TAC MODULE_IDEAL_PRODUCT_FREE_MODULE_COLON THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `l:A->bool` THEN STRIP_TAC THEN
          MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
           [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
            `SND(free_module (r:A ring) (k:K->bool))`; `k0:(K->A)->bool`;
            `i:A->bool`; `l:A->bool`] SUBMODULE_IDEAL_PRODUCT_INTER_BASE)) THEN
          ASM_SIMP_TAC[MODULE_FREE_MODULE]];
        DISCH_THEN(MP_TAC o SPECL [`n:num`; `j:A->bool`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `ideal_pow r (i:A->bool) n` THEN
        ASM_SIMP_TAC[IDEAL_POW_SUC_SUBSET] THEN
        REWRITE_TAC[SUBSET; IN_SING] THEN ASM_MESON_TAC[IN_RING_IDEAL_0]]]);;

(* ------------------------------------------------------------------------- *)
(* Local rings with nilpotent maximal ideal. An ideal containing the maximal *)
(* ideal m is m or the whole ring, and both satisfy the second condition, so *)
(* M is flat iff K INTER mF SUBSET mK, i.e. m (x) M -> M is injective        *)
(* (FLAT_MODULE_LOCAL_NILPOTENT_KERNEL). An Artinian local ring has          *)
(* nilpotent maximal ideal (ARTINIAN_LOCAL_RING_NILPOTENT_NONUNITS), giving  *)
(* FLAT_MODULE_ARTINIAN_LOCAL_KERNEL; and a finitely generated flat module   *)
(* over an Artinian local ring has a finite basis                            *)
(* (FLAT_MODULE_ARTINIAN_LOCAL_FREE), being finitely presented over a        *)
(* Noetherian ring.                                                          *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_LOCAL_NILPOTENT_KERNEL = prove
 (`!r n (k:K->bool) (M:B group#(A->B->B)) f.
        local_ring r /\
        ideal_pow r {a | a IN ring_carrier r /\ ~ring_unit r a} n =
        {ring_0 r} /\
        module r M /\ module_epimorphism r (free_module r k,M) f
        ==> (flat_module r M <=>
             group_kernel (FST(free_module r k),FST M) f INTER
             module_ideal_product r (free_module r k)
               {a | a IN ring_carrier r /\ ~ring_unit r a}
               (group_carrier(FST(free_module r k))) SUBSET
             module_ideal_product r (free_module r k)
               {a | a IN ring_carrier r /\ ~ring_unit r a}
               (group_kernel (FST(free_module r k),FST M) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `m = {a:A | a IN ring_carrier r /\ ~ring_unit r a}` THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `k:K->bool`;
                 `M:B group#(A->B->B)`; `f:(K->A)->B`]
    FLAT_MODULE_NILPOTENT_KERNEL_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `q ==> (p /\ q <=> p)`) THEN
  X_GEN_TAC `l:A->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `f:(K->A)->B`] SUBMODULE_GROUP_KERNEL)) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  ABBREV_TAC
   `k0 = group_kernel (FST(free_module (r:A ring) (k:K->bool)),
                       FST(M:B group#(A->B->B))) f` THEN
  DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `module_ideal_product r (free_module (r:A ring) (k:K->bool)) l k0`]
   SUBMODULE_CLOSED)) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(l:A->bool) SUBSET m` THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`; `l:A->bool`; `m:A->bool`;
      `group_carrier(FST(free_module (r:A ring) (k:K->bool)))`]
     MODULE_IDEAL_PRODUCT_MONO_IDEAL)) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`;
      `module_ideal_product r (free_module (r:A ring) (k:K->bool)) m
         (group_carrier(FST(free_module r k)))`] SUBMODULE_CLOSED)) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
    STRIP_TAC THEN
    REWRITE_TAC[SUBSET; IN_INTER; group_setmul; IN_ELIM_THM] THEN
    X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`group_id(FST(free_module (r:A ring) (k:K->bool)))`; `x:K->A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
      ASM SET_TAC[]];
    UNDISCH_TAC `~((l:A->bool) SUBSET m)` THEN
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_1 r IN (l:A->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(u:A) IN ring_carrier r /\ ring_unit r u`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~((u:A) IN m)` THEN EXPAND_TAC "m" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_1 r = ring_mul r (ring_inv r u) (u:A)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LINV];
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[RING_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(k0:(K->A)->bool) SUBSET
      module_ideal_product r (free_module r (k:K->bool)) l k0`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:K->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:K->A) IN group_carrier(FST(free_module r k))`
      ASSUME_TAC THENL
       [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
          `SND(free_module (r:A ring) (k:K->bool))`; `k0:(K->A)->bool`]
         SUBMODULE_IMP_SUBSET)) THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `z = SND(free_module r (k:K->bool)) (ring_1 r) (z:K->A)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
          `SND(free_module (r:A ring) (k:K->bool))`] MODULE_1_SMUL)) THEN
        ASM_SIMP_TAC[MODULE_FREE_MODULE];
        MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
          `SND(free_module (r:A ring) (k:K->bool))`]
         MODULE_IDEAL_PRODUCT_INC)) THEN
        ASM_REWRITE_TAC[MODULE_FREE_MODULE]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(k0:(K->A)->bool) SUBSET
      module_ideal_product r (free_module r (k:K->bool)) l k0` THEN
    REWRITE_TAC[SUBSET; IN_INTER; group_setmul; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

let ARTINIAN_LOCAL_RING_NILPOTENT_NONUNITS = prove
 (`!r:A ring.
        artinian_ring r /\ local_ring r
        ==> ?n. ideal_pow r {a | a IN ring_carrier r /\ ~ring_unit r a} n =
                {ring_0 r}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  ASM_SIMP_TAC[GSYM ARTINIAN_RING_JACOBSON_RADICAL;
               JACOBSON_RADICAL_LOCAL_RING]);;

let FLAT_MODULE_ARTINIAN_LOCAL_KERNEL = prove
 (`!r (k:K->bool) (M:B group#(A->B->B)) f.
        artinian_ring r /\ local_ring r /\ module r M /\
        module_epimorphism r (free_module r k,M) f
        ==> (flat_module r M <=>
             group_kernel (FST(free_module r k),FST M) f INTER
             module_ideal_product r (free_module r k)
               {a | a IN ring_carrier r /\ ~ring_unit r a}
               (group_carrier(FST(free_module r k))) SUBSET
             module_ideal_product r (free_module r k)
               {a | a IN ring_carrier r /\ ~ring_unit r a}
               (group_kernel (FST(free_module r k),FST M) f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` ARTINIAN_LOCAL_RING_NILPOTENT_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MATCH_MP_TAC FLAT_MODULE_LOCAL_NILPOTENT_KERNEL THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

let FLAT_MODULE_ARTINIAN_LOCAL_FREE = prove
 (`!r (M:B group#(A->B->B)).
        artinian_ring r /\ local_ring r /\ module r M /\
        finitely_generated_module r M /\ flat_module r M
        ==> ?b. FINITE b /\ module_basis r M b`,
  MESON_TAC[FLAT_FINITELY_PRESENTED_MODULE_LOCAL_FREE;
            NOETHERIAN_FINITELY_PRESENTED_MODULE;
            ARTINIAN_IMP_NOETHERIAN_RING]);;

(* ------------------------------------------------------------------------- *)
(* Base change along r -> r/i. The map x |-> 1 (x) x from M onto (r/i) (x) M *)
(* kills iM (BASE_CHANGE_QUOTIENT_RING_IDEAL_PRODUCT). The lift of x |-> x + *)
(* iM shows that its kernel is exactly iM, and that (r/i) (x) M is           *)
(* isomorphic to M/iM as an r/i-module, with the action of r/i induced from  *)
(* M (module_mod_ideal; BASE_CHANGE_MODULE_QUOTIENT_RING). Along any ring    *)
(* epimorphism r -> s, spans and ideal products over s are those over r      *)
(* (MODULE_SPAN_RING_EPIMORPHISM, MODULE_IDEAL_PRODUCT_RING_EPIMORPHISM),    *)
(* and the base change is the image of M                                     *)
(* (BASE_CHANGE_MODULE_CARRIER_RING_EPIMORPHISM). Ideal products commute     *)
(* with linear maps (MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE), so faithful    *)
(* flatness passes to isomorphic modules                                     *)
(* (FAITHFULLY_FLAT_MODULE_ISOMORPHIC), and the ideal product of the images  *)
(* is the image of lt (BASE_CHANGE_MODULE_IDEAL_PRODUCT). For r -> r/i, the  *)
(* image of x lies in the image of t iff x lies in t + iM                    *)
(* (BASE_CHANGE_QUOTIENT_RING_PREIMAGE), and the kernel of the base change   *)
(* of an epimorphism f: N -> M is the image of ker(f) + iN                   *)
(* (BASE_CHANGE_QUOTIENT_RING_KERNEL).                                       *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_QUOTIENT_RING_IDEAL_PRODUCT = prove
 (`!r j (M:B group#(A->B->B)) x.
        ring_ideal r j /\ module r M /\
        x IN module_ideal_product r M j (group_carrier(FST M))
        ==> module_tensor r
             (algebra_module (r,quotient_ring r j) (ring_coset r j),M)
             (ring_1(quotient_ring r j)) x =
            group_id(FST(tensor_module r
              (algebra_module (r,quotient_ring r j) (ring_coset r j),M)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `j:A->bool`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SUBGOAL_THEN
   `ring_1(quotient_ring r j) IN
    group_carrier(FST(algebra_module (r,quotient_ring r j)
                                     (ring_coset r (j:A->bool))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool))`;
    `(G:B group,(e:A->B->B))`] MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1(quotient_ring r (j:A->bool))` o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`;
    `FST(tensor_module r
      (algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool)),
       (G:B group,(e:A->B->B))))`;
    `SND(tensor_module r
      (algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool)),
       (G:B group,(e:A->B->B))))`;
    `module_tensor r
      (algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool)),
       (G:B group,(e:A->B->B))) (ring_1(quotient_ring r j))`]
   SUBMODULE_GROUP_KERNEL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G) SUBSET
    group_kernel
     (G,FST(tensor_module r
      (algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool)),
       (G:B group,(e:A->B->B)))))
     (module_tensor r
      (algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool)),
       (G:B group,(e:A->B->B))) (ring_1(quotient_ring r j)))`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
      (ASSUME `module r (G:B group,e:A->B->B)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool))`;
    `(G:B group,(e:A->B->B))`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `module_tensor r
      (algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool)),
       (G:B group,(e:A->B->B)))
      (SND(algebra_module (r,quotient_ring r j) (ring_coset r j)) a
          (ring_1(quotient_ring r j))) y` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool))) a
        (ring_1(quotient_ring r j)) =
    group_id(FST(algebra_module (r,quotient_ring r j) (ring_coset r j)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    SUBGOAL_THEN `ring_coset r j (a:A) IN ring_carrier(quotient_ring r j)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[RING_MUL_RID; RING_COSET_EQ_IDEAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool))`;
    `(G:B group,(e:A->B->B))`] MODULE_TENSOR_ZERO_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let BASE_CHANGE_MODULE_QUOTIENT_RING = prove
 (`!r j (M:B group#(A->B->B)).
        ring_ideal r j /\ module r M
        ==> (!x. x IN group_carrier(FST M)
                 ==> (module_tensor r
                       (algebra_module (r,quotient_ring r j) (ring_coset r j),
                        M)
                       (ring_1(quotient_ring r j)) x =
                      group_id(FST(base_change_module (r,quotient_ring r j)
                                                      (ring_coset r j) M)) <=>
                      x IN module_ideal_product r M j
                                                (group_carrier(FST M)))) /\
            (?f. module_isomorphism (quotient_ring r j)
                  (base_change_module (r,quotient_ring r j) (ring_coset r j) M,
                   module_mod_ideal r M j) f /\
                 !x. x IN group_carrier(FST M)
                     ==> f(module_tensor r
                            (algebra_module (r,quotient_ring r j)
                                            (ring_coset r j),M)
                            (ring_1(quotient_ring r j)) x) =
                         right_coset (FST M)
                          (module_ideal_product r M j (group_carrier(FST M)))
                          x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `j:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `j:A->bool`]
    MODULE_MOD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                 `ring_coset r (j:A->bool)`; `(G:B group,(e:A->B->B))`]
    MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(G:B group,(e:A->B->B))`]
    BASE_CHANGE_QUOTIENT_RING_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[FST; GSYM BASE_CHANGE_MODULE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> module_tensor r
             (algebra_module (r,quotient_ring r j) (ring_coset r j),
              (G,(e:A->B->B)))
             (ring_1(quotient_ring r j)) x IN
            group_carrier(FST(base_change_module (r,quotient_ring r j)
                                                 (ring_coset r j) (G,e)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[BASE_CHANGE_MODULE] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool))`;
      `(G:B group,(e:A->B->B))`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; FST; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[normal_subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(module_mod_ideal r (G,(e:A->B->B)) j) = quotient_group G n`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[module_mod_ideal; FST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b x. b IN ring_carrier r /\ x IN group_carrier G
          ==> SND(module_mod_ideal r (G,(e:A->B->B)) j) (ring_coset r j b)
               (right_coset G n x) =
              right_coset G n (e b x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC MODULE_MOD_IDEAL_ACTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?kp. module_homomorphism (quotient_ring r j)
           (base_change_module (r,quotient_ring r j) (ring_coset r j)
                               (G,(e:A->B->B)),
            module_mod_ideal r (G,e) j) kp /\
          !c x. c IN ring_carrier(quotient_ring r j) /\ x IN group_carrier G
                ==> kp(module_tensor r
                         (algebra_module (r,quotient_ring r j)
                                         (ring_coset r j),(G,e)) c x) =
                    SND(module_mod_ideal r (G,e) j) c (right_coset G n x)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring r (j:A->bool)`; `ring_coset r (j:A->bool)`;
      `G:B group`; `e:A->B->B`;
      `FST(module_mod_ideal r (G,(e:A->B->B)) j)`;
      `SND(module_mod_ideal r (G,(e:A->B->B)) j)`;
      `right_coset G (n:B->bool)`] BASE_CHANGE_LIFT) THEN
    ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[module_homomorphism; GROUP_HOMOMORPHISM_RIGHT_COSET];
      SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> kp(module_tensor r
                 (algebra_module (r,quotient_ring r j) (ring_coset r j),
                  (G,(e:A->B->B)))
                 (ring_1(quotient_ring r j)) x) =
            right_coset G n x`
  (LABEL_TAC "kp1") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_1] THEN
    MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
                   `FST(module_mod_ideal r (G,(e:A->B->B)) j)`;
                   `SND(module_mod_ideal r (G,(e:A->B->B)) j)`]
      MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `kp(group_id(FST(base_change_module (r,quotient_ring r j) (ring_coset r j)
                      (G,(e:A->B->B))))) = (n:B->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `x:B`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "kp1" (fun th ->
        MP_TAC(MP (SPEC `x:B` th) (ASSUME `(x:B) IN group_carrier G`))) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `kp:((((A->bool)#B)->A)->bool)->(B->bool)` THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM_ALT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:B->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `module_tensor r
         (algebra_module (r,quotient_ring r j) (ring_coset r (j:A->bool)),
          (G:B group,(e:A->B->B)))
         (ring_1(quotient_ring r j)) x` THEN
      ASM_SIMP_TAC[]];
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:(((A->bool)#B)->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring r (j:A->bool)`; `ring_coset r (j:A->bool)`;
      `G:B group`; `e:A->B->B`; `z:(((A->bool)#B)->A)->bool`]
     BASE_CHANGE_MODULE_RING_EPIMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `(x:B) IN n` (fun th -> ASM_SMT_TAC[th]) THEN
    MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `x:B`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "kp1" (fun th ->
        MP_TAC(MP (SPEC `x:B` th) (ASSUME `(x:B) IN group_carrier G`))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `n:B->bool`] QUOTIENT_GROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let MODULE_IDEAL_PRODUCT_RING_EPIMORPHISM = prove
 (`!r s (h:A->C) (P:B group#(C->B->B)) l t.
        ring_epimorphism(r,s) h
        ==> module_ideal_product s P (IMAGE h l) t =
            module_ideal_product r (FST P,\a. SND P (h a)) l t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULE_IDEAL_PRODUCT_GEN; SND] THEN
  ASM_SIMP_TAC[MODULE_SPAN_RING_EPIMORPHISM] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  MESON_TAC[]);;

let MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f j t.
        module r M /\ module r N /\ module_homomorphism r (M,N) f /\
        j SUBSET ring_carrier r /\ t SUBSET group_carrier(FST M)
        ==> IMAGE f (module_ideal_product r M j t) =
            module_ideal_product r N j (IMAGE f t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULE_IDEAL_PRODUCT_GEN] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[MODULE_SMUL_GEN; SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[SUBSET]);;

let FAITHFULLY_FLAT_MODULE_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ isomorphic_module r (M,N) /\
        faithfully_flat_module r M
        ==> faithfully_flat_module r N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[faithfully_flat_module] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FLAT_MODULE_ISOMORPHIC THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN
  ASM_REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    ISOMORPHIC_MODULE_SYM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C->B` (MP_TAC o
    REWRITE_RULE[MODULE_EPIMORPHISM_GEN] o
    MATCH_MP MODULE_ISOMORPHISM_IMP_EPIMORPHISM)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `f:C->B`; `m:A->bool`;
                 `group_carrier(FST(N:C group#(A->C->C)))`]
    MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN MESON_TAC[]);;

let BASE_CHANGE_MODULE_CARRIER_RING_EPIMORPHISM = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_epimorphism(r,s) h /\ module r M
        ==> group_carrier(FST(base_change_module (r,s) h M)) =
            IMAGE (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                  (group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:((C#B)->A)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `z:((C#B)->A)->bool`]
      BASE_CHANGE_MODULE_RING_EPIMORPHISM) THEN
    ASM_MESON_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
      MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM; module_homomorphism;
                 group_homomorphism]]);;

let BASE_CHANGE_MODULE_IDEAL_PRODUCT = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) l t.
        ring_epimorphism(r,s) h /\ module r M /\ l SUBSET ring_carrier r /\
        t SUBSET group_carrier(FST M)
        ==> module_ideal_product s (base_change_module (r,s) h M) (IMAGE h l)
             (IMAGE (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                    t) =
            IMAGE (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                  (module_ideal_product r M l t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_RING_EPIMORPHISM] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`;
    `SND(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`]
    MODULE_RESTRICT_SCALARS) THEN
  ASM_SIMP_TAC[PAIR; MODULE_BASE_CHANGE_MODULE]);;

let BASE_CHANGE_QUOTIENT_RING_PREIMAGE = prove
 (`!r i (M:B group#(A->B->B)) t.
        ring_ideal r i /\ module r M /\ t SUBSET group_carrier(FST M)
        ==> {x | x IN group_carrier(FST M) /\
                 module_tensor r
                  (algebra_module (r,quotient_ring r i) (ring_coset r i),M)
                  (ring_1(quotient_ring r i)) x IN
                 IMAGE (module_tensor r
                         (algebra_module (r,quotient_ring r i)
                                         (ring_coset r i),M)
                         (ring_1(quotient_ring r i))) t} =
            group_setmul (FST M) t
             (module_ideal_product r M i (group_carrier(FST M)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`;
    `FST(base_change_module (r,quotient_ring r i) (ring_coset r i)
                            (M:B group#(A->B->B)))`;
    `module_tensor r
      (algebra_module (r,quotient_ring r i) (ring_coset r (i:A->bool)),
       M:B group#(A->B->B)) (ring_1(quotient_ring r i))`;
    `t:B->bool`] GROUP_HOMOMORPHISM_PREIMAGE_IMAGE_RIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (i:A->bool)`;
                   `ring_coset r (i:A->bool)`; `M:B group#(A->B->B)`]
      MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `M:B group#(A->B->B)`]
    BASE_CHANGE_MODULE_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `module_ideal_product r (M:B group#(A->B->B)) i (group_carrier(FST M))`]
   SUBMODULE_IMP_SUBSET)) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; group_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

let BASE_CHANGE_QUOTIENT_RING_KERNEL = prove
 (`!r i (N:C group#(A->C->C)) (M:B group#(A->B->B)) f.
        ring_ideal r i /\ module r N /\ module r M /\
        module_epimorphism r (N,M) f
        ==> group_kernel
             (FST(base_change_module (r,quotient_ring r i) (ring_coset r i) N),
              FST(base_change_module (r,quotient_ring r i) (ring_coset r i) M))
             (base_change_map (r,quotient_ring r i) (ring_coset r i)
                              (N,M) f) =
            IMAGE (module_tensor r
                    (algebra_module (r,quotient_ring r i) (ring_coset r i),N)
                    (ring_1(quotient_ring r i)))
                  (group_setmul (FST N) (group_kernel (FST N,FST M) f)
                    (module_ideal_product r N i (group_carrier(FST N))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
    `module_ideal_product r (N:C group#(A->C->C)) i (group_carrier(FST N))`]
   SUBMODULE_IMP_SUBSET)) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST N) /\
         (f:C->B) x IN module_ideal_product r M i (group_carrier(FST M))} =
    group_setmul (FST N) (group_kernel (FST N,FST M) f)
     (module_ideal_product r (N:C group#(A->C->C)) i (group_carrier(FST N)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                   `f:C->B`; `i:A->bool`;
                   `group_carrier(FST(N:C group#(A->C->C)))`]
      MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; SUBSET_REFL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`FST(N:C group#(A->C->C))`; `FST(M:B group#(A->B->B))`;
      `f:C->B`;
      `module_ideal_product r (N:C group#(A->C->C)) i (group_carrier(FST N))`]
      GROUP_HOMOMORPHISM_PREIMAGE_IMAGE_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SETMUL_SYM THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                     `SND(N:C group#(A->C->C))`] MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[group_kernel] THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (i:A->bool)`;
                 `ring_coset r (i:A->bool)`; `N:C group#(A->C->C)`]
    BASE_CHANGE_MODULE_CARRIER_RING_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `M:B group#(A->B->B)`]
    BASE_CHANGE_MODULE_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring r (i:A->bool)`; `ring_coset r (i:A->bool)`;
    `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `f:C->B`]
   BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1(quotient_ring r (i:A->bool))` o
             CONJUNCT2) THEN
  REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(N:C group#(A->C->C)))
        ==> (f:C->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (f:C->B) (group_carrier(FST(N:C group#(A->C->C)))) =
      group_carrier(FST(M:B group#(A->B->B)))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST N)
        ==> (module_tensor r
              (algebra_module (r,quotient_ring r i) (ring_coset r i),
               (N:C group#(A->C->C)))
              (ring_1(quotient_ring r i)) x IN
             group_kernel
              (FST(base_change_module (r,quotient_ring r i) (ring_coset r i)
                                      N),
               FST(base_change_module (r,quotient_ring r i) (ring_coset r i)
                                      (M:B group#(A->B->B))))
              (base_change_map (r,quotient_ring r i) (ring_coset r i)
                               (N,M) f) <=>
             (f:C->B) x IN module_ideal_product r M i (group_carrier(FST M)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  UNDISCH_THEN
   `{x | x IN group_carrier(FST N) /\
         (f:C->B) x IN module_ideal_product r M i (group_carrier(FST M))} =
    group_setmul (FST N) (group_kernel (FST N,FST M) f)
     (module_ideal_product r (N:C group#(A->C->C)) i (group_carrier(FST N)))`
   (SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `z:(((A->bool)#C)->A)->bool` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `z IN group_carrier(FST(base_change_module (r,quotient_ring r i)
                              (ring_coset r i) (N:C group#(A->C->C))))`
    MP_TAC THENL
     [UNDISCH_TAC
       `z IN group_kernel
         (FST(base_change_module (r,quotient_ring r i) (ring_coset r i)
                                 (N:C group#(A->C->C))),
          FST(base_change_module (r,quotient_ring r i) (ring_coset r i)
                                 (M:B group#(A->B->B))))
         (base_change_map (r,quotient_ring r i) (ring_coset r i) (N,M) f)` THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
      ASM_SMT_TAC[]];
    STRIP_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The criterion in its deformation-theory form (Matsumura, Theorem 22.3,    *)
(* (1) <=> (3), case (a)). Let N be flat and f: N -> M onto with kernel K.   *)
(* Every ideal of r/i is the image of an ideal l containing i. With the      *)
(* facts above and MODULE_IDEAL_PRODUCT_SETMUL_ABSORB, the kernel criterion  *)
(* FLAT_MODULE_EQ_KERNEL_IDEAL_PRODUCT over r/i, applied to the base change  *)
(* of f, becomes (K + iN) INTER lN SUBSET lK + iN for every such l           *)
(* (FLAT_MODULE_BASE_CHANGE_QUOTIENT_RING_KERNEL). That is the second        *)
(* condition of FLAT_MODULE_NILPOTENT_KERNEL_CRITERION. Its first condition  *)
(* is the injectivity of i (x) M -> M                                        *)
(* (IDEAL_TENSOR_MONOMORPHISM_EQ_KERNEL_IDEAL_PRODUCT). So for a nilpotent   *)
(* ideal i, M is flat iff i (x) M -> M is injective and (r/i) (x) M is flat  *)
(* over r/i (FLAT_MODULE_NILPOTENT_CRITERION), or equivalently M/iM is       *)
(* (FLAT_MODULE_NILPOTENT_CRITERION_MOD_IDEAL).                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_IDEAL_PRODUCT_SETMUL_ABSORB = prove
 (`!r G (e:A->C->C) i l k.
        module r (G,e) /\ ring_ideal r i /\ ring_ideal r l /\ i SUBSET l /\
        submodule r (G,e) k
        ==> group_setmul G
             (group_setmul G k
               (module_ideal_product r (G,e) i (group_carrier G)))
             (module_ideal_product r (G,e) i (group_carrier G)) =
            group_setmul G k
             (module_ideal_product r (G,e) i (group_carrier G)) /\
            group_setmul G (module_ideal_product r (G,e) l (group_carrier G))
             (module_ideal_product r (G,e) i (group_carrier G)) =
            module_ideal_product r (G,e) l (group_carrier G) /\
            group_setmul G
             (module_ideal_product r (G,e) l
               (group_setmul G k
                 (module_ideal_product r (G,e) i (group_carrier G))))
             (module_ideal_product r (G,e) i (group_carrier G)) =
            group_setmul G (module_ideal_product r (G,e) l k)
             (module_ideal_product r (G,e) i (group_carrier G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->C->C)) i (group_carrier G)` THEN
  ABBREV_TAC
   `lN = module_ideal_product r (G,(e:A->C->C)) l (group_carrier G)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `submodule r (G,(e:A->C->C)) n /\ submodule r (G,e) lN /\
    submodule r (G,e) (module_ideal_product r (G,e) l k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["n"; "lN"] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:C->bool) SUBSET lN` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["n"; "lN"] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G,(e:A->C->C)) (group_setmul G k n) /\
    submodule r (G,e) (group_setmul G (module_ideal_product r (G,e) l k) n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(k:C->bool) subgroup_of G /\ (n:C->bool) subgroup_of G /\
    (lN:C->bool) subgroup_of G /\
    module_ideal_product r (G,(e:A->C->C)) l k subgroup_of G /\
    group_setmul G k n subgroup_of G /\
    group_setmul G (module_ideal_product r (G,e) l k) n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(k:C->bool) SUBSET group_carrier G /\ (n:C->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_SETMUL_ASSOC; GROUP_SETMUL_SUBGROUP];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [TRANS_TAC SUBSET_TRANS `group_setmul G lN (lN:C->bool)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SETMUL_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
        ASM_SIMP_TAC[GROUP_SETMUL_SUBGROUP; SUBSET_REFL]];
      ASM_SIMP_TAC[GROUP_SETMUL_INC]];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [TRANS_TAC SUBSET_TRANS
       `group_setmul G
         (group_setmul G (module_ideal_product r (G,(e:A->C->C)) l k) n)
         (group_setmul G (module_ideal_product r (G,e) l k) n)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SETMUL_MONO THEN CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_REWRITE_TAC[] THEN
          MAP_EVERY X_GEN_TAC [`a:A`; `x:C`] THEN
          REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
          REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
          MAP_EVERY X_GEN_TAC [`y:C`; `z:C`] THEN
          DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
          MAP_EVERY EXISTS_TAC [`(e:A->C->C) a y`; `(e:A->C->C) a z`] THEN
          SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
           [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
          SUBGOAL_THEN `(y:C) IN group_carrier G /\ (z:C) IN group_carrier G`
          STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_INC; MATCH_MP MODULE_SMUL_MUL
            (ASSUME `module r (G:C group,e:A->C->C)`)] THEN
          ASM_SMT_TAC[submodule];
          ASM_SIMP_TAC[GROUP_SETMUL_INC]];
        ASM_SIMP_TAC[GROUP_SETMUL_SUBGROUP; SUBSET_REFL]];
      MATCH_MP_TAC GROUP_SETMUL_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN
      ASM_SIMP_TAC[GROUP_SETMUL_INC]]]);;

let IMAGE_INTER_SUBSET_PREIMAGE = prove
 (`!(f:A->B) d a b c.
        a SUBSET d /\ b SUBSET d /\ c SUBSET d
        ==> (IMAGE f a INTER IMAGE f b SUBSET IMAGE f c <=>
             {x | x IN d /\ f x IN IMAGE f a} INTER
             {x | x IN d /\ f x IN IMAGE f b} SUBSET
             {x | x IN d /\ f x IN IMAGE f c})`,
  SET_TAC[]);;

let FLAT_MODULE_BASE_CHANGE_QUOTIENT_RING_KERNEL = prove
 (`!r i (N:C group#(A->C->C)) (M:B group#(A->B->B)) f.
        ring_ideal r i /\ module r N /\ module r M /\ flat_module r N /\
        module_epimorphism r (N,M) f
        ==> (flat_module (quotient_ring r i)
              (base_change_module (r,quotient_ring r i) (ring_coset r i) M) <=>
             !l. ring_ideal r l /\ i SUBSET l
                 ==> group_setmul (FST N) (group_kernel (FST N,FST M) f)
                      (module_ideal_product r N i (group_carrier(FST N)))
                     INTER
                     module_ideal_product r N l (group_carrier(FST N))
                     SUBSET
                     group_setmul (FST N)
                      (module_ideal_product r N l
                         (group_kernel (FST N,FST M) f))
                      (module_ideal_product r N i (group_carrier(FST N))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MP_TAC(ISPECL
   [`quotient_ring r (i:A->bool)`;
    `base_change_module (r,quotient_ring r i) (ring_coset r i)
                        (N:C group#(A->C->C))`;
    `base_change_module (r,quotient_ring r i) (ring_coset r i)
                        (M:B group#(A->B->B))`;
    `base_change_map (r,quotient_ring r i) (ring_coset r i)
       (N:C group#(A->C->C),M:B group#(A->B->B)) f`]
   FLAT_MODULE_EQ_KERNEL_IDEAL_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; FLAT_MODULE_BASE_CHANGE] THEN
    REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring r (i:A->bool)`; `ring_coset r (i:A->bool)`;
      `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `f:C->B`]
     BASE_CHANGE_MAP) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BASE_CHANGE_MAP_EPIMORPHISM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!P. (!j. ring_ideal (quotient_ring (r:A ring) i) j ==> P j) <=>
        (!l. ring_ideal r l /\ i SUBSET l ==> P(IMAGE (ring_coset r i) l))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `j:(A->bool)->bool`]
        QUOTIENT_RING_IDEAL_CORRESPONDENCE) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> q')) ==> ((p ==> q) <=> (p ==> q'))`) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (i:A->bool)`;
                 `ring_coset r (i:A->bool)`; `N:C group#(A->C->C)`]
    BASE_CHANGE_MODULE_CARRIER_RING_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `N:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `f:C->B`]
    BASE_CHANGE_QUOTIENT_RING_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!s. submodule r (N:C group#(A->C->C)) s ==> s SUBSET group_carrier(FST N)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`; `s:C->bool`]
      SUBMODULE_IMP_SUBSET) THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `f:C->B`]
   SUBMODULE_GROUP_KERNEL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `submodule r (N:C group#(A->C->C))
     (group_setmul (FST N) (group_kernel (FST N,FST(M:B group#(A->B->B))) f)
       (module_ideal_product r N i (group_carrier(FST N))))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `group_kernel (FST(N:C group#(A->C->C)),FST(M:B group#(A->B->B))) f`;
      `module_ideal_product r (N:C group#(A->C->C)) i (group_carrier(FST N))`]
     SUBMODULE_GROUP_SETMUL)) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `l SUBSET ring_carrier(r:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[BASE_CHANGE_MODULE_IDEAL_PRODUCT; SUBSET_REFL] THEN
  W(MP_TAC o
    INST [`group_carrier(FST(N:C group#(A->C->C)))`,`d:C->bool`] o
    PART_MATCH (lhand o rand) IMAGE_INTER_SUBSET_PREIMAGE o lhand o snd) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BASE_CHANGE_QUOTIENT_RING_PREIMAGE;
               SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
    `i:A->bool`; `l:A->bool`;
    `group_kernel (FST(N:C group#(A->C->C)),FST(M:B group#(A->B->B))) f`]
   MODULE_IDEAL_PRODUCT_SETMUL_ABSORB)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let FLAT_MODULE_NILPOTENT_CRITERION = prove
 (`!r i n (M:B group#(A->B->B)).
        ring_ideal r i /\ ideal_pow r i n = {ring_0 r} /\ module r M
        ==> (flat_module r M <=>
             module_monomorphism r
              (tensor_module r
                ((subgroup_generated (ring_additive_group r) i,ring_mul r),M),
               M)
              (tensor_lift r
                ((subgroup_generated (ring_additive_group r) i,ring_mul r),M)
                M (SND M)) /\
             flat_module (quotient_ring r i)
              (base_change_module (r,quotient_ring r i) (ring_coset r i) M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_EPIMORPHISM_FREE_MODULE_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `i:A->bool`; `n:num`;
    `group_carrier(FST(M:B group#(A->B->B)))`; `M:B group#(A->B->B)`;
    `\c. group_sum (FST M) (group_carrier(FST M))
                   (\y. SND (M:B group#(A->B->B)) (c y) y)`]
   FLAT_MODULE_NILPOTENT_KERNEL_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THEN CONV_TAC SYM_CONV THENL
   [MATCH_MP_TAC IDEAL_TENSOR_MONOMORPHISM_EQ_KERNEL_IDEAL_PRODUCT THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `group_carrier(FST(M:B group#(A->B->B)))`]
      FLAT_MODULE_FREE_MODULE) THEN
    REWRITE_TAC[flat_module] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FLAT_MODULE_BASE_CHANGE_QUOTIENT_RING_KERNEL THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; FLAT_MODULE_FREE_MODULE]]);;

let FLAT_MODULE_NILPOTENT_CRITERION_MOD_IDEAL = prove
 (`!r i n (M:B group#(A->B->B)).
        ring_ideal r i /\ ideal_pow r i n = {ring_0 r} /\ module r M
        ==> (flat_module r M <=>
             module_monomorphism r
              (tensor_module r
                ((subgroup_generated (ring_additive_group r) i,ring_mul r),M),
               M)
              (tensor_lift r
                ((subgroup_generated (ring_additive_group r) i,ring_mul r),M)
                M (SND M)) /\
             flat_module (quotient_ring r i) (module_mod_ideal r M i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `n:num`; `M:B group#(A->B->B)`]
    FLAT_MODULE_NILPOTENT_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN
   `isomorphic_module (quotient_ring r i)
     (base_change_module (r,quotient_ring r i) (ring_coset r i)
                         (M:B group#(A->B->B)),
      module_mod_ideal r M i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
    MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `M:B group#(A->B->B)`]
      BASE_CHANGE_MODULE_QUOTIENT_RING) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (quotient_ring r i)
     (base_change_module (r,quotient_ring r i) (ring_coset r i)
                         (M:B group#(A->B->B))) /\
    module (quotient_ring r i) (module_mod_ideal r M i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_MOD_IDEAL]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_ring r (i:A->bool)`;
      `base_change_module (r,quotient_ring r i) (ring_coset r i)
                          (M:B group#(A->B->B))`;
      `module_mod_ideal r (M:B group#(A->B->B)) i`] FLAT_MODULE_ISOMORPHIC);
    MP_TAC(ISPECL
     [`quotient_ring r (i:A->bool)`;
      `module_mod_ideal r (M:B group#(A->B->B)) i`;
      `base_change_module (r,quotient_ring r i) (ring_coset r i)
                          (M:B group#(A->B->B))`] FLAT_MODULE_ISOMORPHIC)] THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Local forms. Over a local ring whose maximal ideal m is nilpotent, for    *)
(* instance an Artinian local ring, M is flat iff m (x) M -> M is injective  *)
(* (FLAT_MODULE_LOCAL_NILPOTENT_TENSOR, FLAT_MODULE_ARTINIAN_LOCAL_TENSOR):  *)
(* this is FLAT_MODULE_LOCAL_NILPOTENT_KERNEL with                           *)
(* IDEAL_TENSOR_MONOMORPHISM_EQ_KERNEL_IDEAL_PRODUCT. It is the case of      *)
(* Matsumura, Theorem 22.3, in which M/mM is automatically flat over the     *)
(* field r/m, so only Tor_1(r/m, M) = 0 is needed.                           *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_LOCAL_NILPOTENT_TENSOR = prove
 (`!r n (M:B group#(A->B->B)).
        local_ring r /\
        ideal_pow r {a | a IN ring_carrier r /\ ~ring_unit r a} n =
        {ring_0 r} /\
        module r M
        ==> (flat_module r M <=>
             module_monomorphism r
              (tensor_module r
                ((subgroup_generated (ring_additive_group r)
                   {a | a IN ring_carrier r /\ ~ring_unit r a},ring_mul r),M),
               M)
              (tensor_lift r
                ((subgroup_generated (ring_additive_group r)
                   {a | a IN ring_carrier r /\ ~ring_unit r a},ring_mul r),M)
                M (SND M)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_EPIMORPHISM_FREE_MODULE_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `n:num`; `group_carrier(FST(M:B group#(A->B->B)))`;
    `M:B group#(A->B->B)`;
    `\c. group_sum (FST M) (group_carrier(FST M))
                   (\y. SND (M:B group#(A->B->B)) (c y) y)`]
   FLAT_MODULE_LOCAL_NILPOTENT_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC IDEAL_TENSOR_MONOMORPHISM_EQ_KERNEL_IDEAL_PRODUCT THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(FST(M:B group#(A->B->B)))`]
    FLAT_MODULE_FREE_MODULE) THEN
  REWRITE_TAC[flat_module] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS]);;

let FLAT_MODULE_ARTINIAN_LOCAL_TENSOR = prove
 (`!r (M:B group#(A->B->B)).
        artinian_ring r /\ local_ring r /\ module r M
        ==> (flat_module r M <=>
             module_monomorphism r
              (tensor_module r
                ((subgroup_generated (ring_additive_group r)
                   {a | a IN ring_carrier r /\ ~ring_unit r a},ring_mul r),M),
               M)
              (tensor_lift r
                ((subgroup_generated (ring_additive_group r)
                   {a | a IN ring_carrier r /\ ~ring_unit r a},ring_mul r),M)
                M (SND M)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` ARTINIAN_LOCAL_RING_NILPOTENT_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MATCH_MP_TAC FLAT_MODULE_LOCAL_NILPOTENT_TENSOR THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The equational criterion of flatness. If M is flat and sum_i a_i x_i = 0  *)
(* with the a_i in r and the x_i in M, then there are finitely many y in M   *)
(* and b_iy in r with sum_i a_i b_iy = 0 for each y and x_i = sum_y b_iy y:  *)
(* every solution in M of a linear equation over r is a linear combination   *)
(* of solutions in r (FLAT_MODULE_EQUATIONAL_CRITERION; Matsumura, Theorem   *)
(* 7.6, for one equation). No tensor products are needed. On the cover f:    *)
(* free_module r M -> M with kernel K, the element z = sum_i a_i e(x_i) of K *)
(* lies in IF for the ideal I generated by the a_i, so z is in IK by         *)
(* FLAT_MODULE_KERNEL_IDEAL_PRODUCT. An element of IK is sum_i a_i u_i with  *)
(* the u_i in K (MODULE_IDEAL_PRODUCT_GENERATED_REPRESENTATION), and b_i =   *)
(* e(x_i) - u_i will do, since finite sums in a free module are computed     *)
(* coordinatewise (FREE_MODULE_GROUP_SUM_APPLY).                             *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_EQUATIONAL_CRITERION = prove
 (`!r (M:B group#(A->B->B)) k (a:K->A) (x:K->B).
        module r M /\ flat_module r M /\ FINITE k /\
        (!i. i IN k ==> a i IN ring_carrier r /\ x i IN group_carrier(FST M)) /\
        group_sum (FST M) k (\i. SND M (a i) (x i)) = group_id(FST M)
        ==> ?t (b:K->B->A).
                FINITE t /\ t SUBSET group_carrier(FST M) /\
                (!i y. i IN k /\ y IN t ==> b i y IN ring_carrier r) /\
                (!y. y IN t
                     ==> ring_sum r k (\i. ring_mul r (a i) (b i y)) =
                         ring_0 r) /\
                (!i. i IN k
                     ==> x i = group_sum (FST M) t (\y. SND M (b i y) y))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `k:K->bool`;
                       `a:K->A`; `x:K->B`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier G:B->bool`] MODULE_FREE_MODULE) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `module r (FST (free_module (r:A ring) (group_carrier (G:B
    group))),SND (free_module (r:A ring) (group_carrier (G:B group))))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (FST (free_module (r:A ring) (group_carrier (G:B
    group))))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND (free_module (r:A ring)
      (group_carrier (G:B group)))`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:B->A. w IN group_carrier (FST (free_module (r:A ring)
    (group_carrier (G:B group))))
                ==> (!y. y IN group_carrier G ==> w y IN ring_carrier r) /\
                    FINITE {y | y IN group_carrier G /\ ~(w y = ring_0 r)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism r ((free_module (r:A ring) (group_carrier
    (G:B group))),(G,e)) (\c:B->A. group_sum G (group_carrier G) (\i.
    (e:A->B->B) (c i) i))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `group_carrier G:B->bool`; `G:B group`;
                   `e:A->B->B`; `\y:B. y`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (FST (free_module (r:A ring) (group_carrier (G:B
     group))),G) (\c:B->A. group_sum G (group_carrier G) (\i. (e:A->B->B) (c i)
     i)) /\
    (!c w. c IN ring_carrier r /\ w IN group_carrier (FST (free_module (r:A
      ring) (group_carrier (G:B group))))
           ==> group_sum G (group_carrier G)
                 (\i. (e:A->B->B) (SND (free_module (r:A ring) (group_carrier
                   (G:B group))) c w i) i) =
               e c (group_sum G (group_carrier G) (\i. e (w i) i)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((free_module (r:A ring) (group_carrier
     (G:B group))),(G,e)) (\c:B->A. group_sum G (group_carrier G) (\i.
     (e:A->B->B) (c i) i))` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier G
          ==> group_sum G (group_carrier G) (\i. (e:A->B->B)
            ((free_module_basis (r:A ring) (group_carrier (G:B group))) y i) i)
            = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `group_carrier G:B->bool`; `G:B group`;
                   `e:A->B->B`; `\y:B. y`; `y:B`] GROUP_SUM_FREE_MODULE_BASIS)
                     THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_epimorphism r ((free_module (r:A ring) (group_carrier
    (G:B group))),(G,e)) (\c:B->A. group_sum G (group_carrier G) (\i.
    (e:A->B->B) (c i) i))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [UNDISCH_TAC `group_homomorphism (FST (free_module (r:A ring)
       (group_carrier (G:B group))),G) (\c:B->A. group_sum G (group_carrier G)
       (\i. (e:A->B->B) (c i) i))` THEN
      SIMP_TAC[group_homomorphism];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      EXISTS_TAC `(free_module_basis (r:A ring) (group_carrier (G:B group))) y`
        THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:K. i IN k
          ==> (free_module_basis (r:A ring) (group_carrier (G:B group)))
            ((x:K->B) i) IN group_carrier (FST (free_module (r:A ring)
            (group_carrier (G:B group)))) /\
              SND (free_module (r:A ring) (group_carrier (G:B group)))
                ((a:K->A) i) ((free_module_basis (r:A ring) (group_carrier (G:B
                group))) (x i)) IN group_carrier (FST (free_module (r:A ring)
                (group_carrier (G:B group))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    MODULE_ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = group_sum (FST (free_module (r:A ring) (group_carrier (G:B group)))) k
          (\i. SND (free_module (r:A ring) (group_carrier (G:B group)))
            ((a:K->A) i) ((free_module_basis (r:A ring) (group_carrier (G:B
            group))) ((x:K->B) i)))` THEN
  SUBGOAL_THEN `(z:B->A) IN (group_kernel (FST (free_module (r:A ring)
    (group_carrier (G:B group))),G) (\c:B->A. group_sum G (group_carrier G)
    (\i. (e:A->B->B) (c i) i)))` ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "z" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`FST (free_module (r:A ring) (group_carrier (G:B group)))`;
      `G:B group`; `(\c:B->A. group_sum G (group_carrier G) (\i. (e:A->B->B) (c
      i) i))`; `k:K->bool`;
                   `\i. SND (free_module (r:A ring) (group_carrier (G:B
                     group))) ((a:K->A) i) ((free_module_basis (r:A ring)
                     (group_carrier (G:B group))) ((x:K->B) i))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G k (\i. (e:A->B->B) ((a:K->A) i) ((x:K->B) i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN
       ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (ideal_generated (r:A ring) (IMAGE (a:K->A) k))`
    ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:B->A) IN module_ideal_product r (free_module (r:A ring) (group_carrier
     (G:B group))) (ideal_generated (r:A ring) (IMAGE (a:K->A) k))
     (group_carrier (FST (free_module (r:A ring) (group_carrier (G:B group)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(FST (free_module (r:A ring) (group_carrier
     (G:B group))),SND (free_module (r:A ring) (group_carrier (G:B group))))`;
     `(ideal_generated (r:A ring) (IMAGE (a:K->A) k))`;
                   `group_carrier (FST (free_module (r:A ring) (group_carrier
                     (G:B group))))`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of] THEN REWRITE_TAC[PAIR] THEN
    STRIP_TAC THEN EXPAND_TAC "z" THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC `\w:B->A. w IN module_ideal_product r
      (free_module (r:A ring) (group_carrier (G:B group))) (ideal_generated
      (r:A ring) (IMAGE (a:K->A) k))
                                     (group_carrier (FST (free_module (r:A
                                       ring) (group_carrier (G:B group)))))`
      GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST (free_module (r:A
      ring) (group_carrier (G:B group)))`;
      `SND (free_module (r:A ring) (group_carrier (G:B group)))`]
        MODULE_IDEAL_PRODUCT_INC)) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(free_module (r:A ring) (group_carrier (G:B
    group)))`; `(G,e):B group#(A->B->B)`; `(\c:B->A. group_sum G (group_carrier
    G) (\i. (e:A->B->B) (c i) i))`; `(ideal_generated (r:A ring) (IMAGE
    (a:K->A) k))`]
    FLAT_MODULE_KERNEL_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_INTER] THEN
  DISCH_THEN(MP_TAC o SPEC `z:B->A`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(free_module (r:A ring) (group_carrier (G:B
    group)))`; `k:K->bool`; `a:K->A`; `(group_kernel (FST (free_module (r:A
    ring) (group_carrier (G:B group))),G) (\c:B->A. group_sum G (group_carrier
    G) (\i. (e:A->B->B) (c i) i)))`; `z:B->A`]
    MODULE_IDEAL_PRODUCT_GENERATED_REPRESENTATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`r:A ring`; `FST (free_module (r:A
      ring) (group_carrier (G:B group)))`;
      `SND (free_module (r:A ring) (group_carrier (G:B group)))`; `G:B group`;
        `e:A->B->B`; `(\c:B->A. group_sum G (group_carrier G) (\i. (e:A->B->B)
        (c i) i))`] SUBMODULE_GROUP_KERNEL)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:K->B->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!i:K. i IN k
          ==> (u:K->B->A) i IN group_carrier (FST (free_module (r:A ring)
            (group_carrier (G:B group)))) /\
              group_sum G (group_carrier G) (\j. (e:A->B->B) (u i j) j) =
              group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:K->B->A) i IN (group_kernel (FST (free_module (r:A ring)
      (group_carrier (G:B group))),G) (\c:B->A. group_sum G (group_carrier G)
      (\i. (e:A->B->B) (c i) i)))` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[group_kernel; IN_ELIM_THM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = \i:K y:B. ring_sub r ((free_module_basis (r:A ring) (group_carrier (G:B
     group))) ((x:K->B) i) y) ((u:K->B->A) i y)` THEN
  EXISTS_TAC
   `{y:B | y IN group_carrier G /\
           ?i:K. i IN k /\ ~((b:K->B->A) i y = ring_0 r)}` THEN
  EXISTS_TAC `b:K->B->A` THEN
  SUBGOAL_THEN
   `!i y. i IN k /\ y IN group_carrier G ==> (b:K->B->A) i y IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "b" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUB THEN
    FIRST_ASSUM(MP_TAC o SPEC `(free_module_basis (r:A ring) (group_carrier
      (G:B group))) ((x:K->B) i)` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `FINITE:(B->bool)->bool`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `(u:K->B->A) i` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `FINITE:(B->bool)->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\i:K. {y:B | y IN group_carrier G /\
                                ~((free_module_basis (r:A ring) (group_carrier
                                  (G:B group))) ((x:K->B) i) y = ring_0 r)}
                                  UNION
                         {y | y IN group_carrier G /\
                              ~((u:K->B->A) i y = ring_0 r)}) k)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; FINITE_UNION] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `(free_module_basis (r:A ring) (group_carrier
        (G:B group))) ((x:K->B) i)` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `FINITE:(B->bool)->bool`)) (concl th))) THEN
      FIRST_ASSUM(MP_TAC o SPEC `(u:K->B->A) i` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `FINITE:(B->bool)->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `y:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
      UNDISCH_TAC `~((b:K->B->A) i y = ring_0 r)` THEN
      EXPAND_TAC "b" THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `(free_module_basis (r:A ring) (group_carrier (G:B group)))
        ((x:K->B) i) y = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(u:K->B->A) i y = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_SUB_REFL; RING_0]];
    SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i:K. i IN k ==> (free_module_basis (r:A ring) (group_carrier (G:B
       group))) ((x:K->B) i) y IN ring_carrier r /\
                      (u:K->B->A) i y IN ring_carrier r`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `(free_module_basis (r:A ring) (group_carrier
        (G:B group))) ((x:K->B) j)` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `FINITE:(B->bool)->bool`)) (concl th))) THEN
      FIRST_ASSUM(MP_TAC o SPEC `(u:K->B->A) j` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `FINITE:(B->bool)->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "b" THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r k (\i. ring_sub r (ring_mul r ((a:K->A) i)
        ((free_module_basis (r:A ring) (group_carrier (G:B group))) ((x:K->B)
          i) y)) (ring_mul r (a i) ((u:K->B->A) i y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_LDISTRIB THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_sum r k (\i. ring_mul r ((a:K->A) i) ((free_module_basis (r:A ring)
       (group_carrier (G:B group))) ((x:K->B) i) y)) =
      ring_sum r k (\i. ring_mul r (a i) ((u:K->B->A) i y))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(z:B->A) y` THEN CONJ_TAC THENL
       [EXPAND_TAC "z" THEN
        MP_TAC(ISPECL [`r:A ring`; `group_carrier G:B->bool`; `k:K->bool`;
          `\i:K. SND (free_module (r:A ring) (group_carrier (G:B group)))
            ((a:K->A) i) ((free_module_basis (r:A ring) (group_carrier (G:B
            group))) ((x:K->B) i))`; `y:B`]
          FREE_MODULE_GROUP_SUM_APPLY) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION];
        FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `z:B->A`)) THEN
        MP_TAC(ISPECL [`r:A ring`; `group_carrier G:B->bool`; `k:K->bool`;
          `\i:K. SND (free_module (r:A ring) (group_carrier (G:B group)))
            ((a:K->A) i) ((u:K->B->A) i)`; `y:B`]
          FREE_MODULE_GROUP_SUM_APPLY) THEN
        ANTS_TAC THENL [MODULE_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION]];
      MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_SUM]];
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(free_module_basis (r:A ring) (group_carrier (G:B group))) ((x:K->B) i)
       IN group_carrier (FST (free_module (r:A ring) (group_carrier (G:B
       group)))) /\
      (u:K->B->A) i IN group_carrier (FST (free_module (r:A ring)
        (group_carrier (G:B group))))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G (group_carrier G) (\y. (e:A->B->B) ((b:K->B->A) i y) y)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(b:K->B->A) i y = ring_0 r` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; MODULE_ASM_SIMP_TAC[]]] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G (group_carrier G)
        (\y. (e:A->B->B) (group_div (FST (free_module (r:A ring) (group_carrier
          (G:B group)))) ((free_module_basis (r:A ring) (group_carrier (G:B
          group))) ((x:K->B) i))
                                    ((u:K->B->A) i) y) y)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`FST (free_module (r:A ring) (group_carrier (G:B
       group)))`; `G:B group`; `(\c:B->A. group_sum G (group_carrier G) (\i.
       (e:A->B->B) (c i) i))`]
        GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(free_module_basis (r:A ring) (group_carrier
        (G:B group))) ((x:K->B) i)`; `(u:K->B->A) i`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID];
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      EXPAND_TAC "b" THEN
      REWRITE_TAC[group_div; FREE_MODULE; SUM_GROUP_CLAUSES;
                  RING_ADDITIVE_GROUP] THEN
      ASM_REWRITE_TAC[RESTRICTION; ring_sub]]]);;

(* ------------------------------------------------------------------------- *)
(* Flat modules over a local ring. Let r be local with maximal ideal m and   *)
(* let M be flat. If x_1, ..., x_n in M are independent modulo m, that is,   *)
(* sum_i c_i x_i in mM forces every c_i into m, then they are linearly       *)
(* independent (FLAT_MODULE_LOCAL_INDEPENDENT_FAMILY, and                    *)
(* FLAT_MODULE_LOCAL_INDEPENDENT for sets; Matsumura, Theorem 7.10). The     *)
(* proof is Matsumura's induction on n. Given sum_i a_i x_i = 0, the         *)
(* equational criterion writes x_n = sum_y b_ny y; since x_n is not in mM    *)
(* some b_ny is a unit, so a_n = sum_{i<n} a_i c_i for suitable c_i, and the *)
(* elements x_i + c_i x_n for i < n are again independent modulo m with      *)
(* sum_{i<n} a_i (x_i + c_i x_n) = 0 (FLAT_MODULE_LOCAL_INDEPENDENT_STEP).   *)
(* Hence a finitely generated flat module over a local ring is free, with no *)
(* Noetherian or finite presentation hypothesis                              *)
(* (FLAT_FINITELY_GENERATED_MODULE_LOCAL_FREE): a minimal generating set is  *)
(* independent modulo m, since its relations have nonunit coefficients       *)
(* (FINITELY_GENERATED_MODULE_NONUNIT_RELATIONS). This contains              *)
(* FLAT_FINITELY_PRESENTED_MODULE_LOCAL_FREE and                             *)
(* FLAT_MODULE_ARTINIAN_LOCAL_FREE.                                          *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_LOCAL_INDEPENDENT_STEP = prove
 (`!r m G (e:A->B->B) n k (x:K->B) a.
        local_ring r /\ maximal_ideal r m /\
        module r (G,e) /\ flat_module r (G,e) /\ FINITE k /\ ~(n IN k) /\
        (!i. i IN n INSERT k ==> x i IN group_carrier G) /\
        (!c. (!i. i IN n INSERT k ==> c i IN ring_carrier r) /\
             group_sum G (n INSERT k) (\i. e (c i) (x i)) IN
             module_ideal_product r (G,e) m (group_carrier G)
             ==> !i. i IN n INSERT k ==> c i IN m) /\
        (!i. i IN n INSERT k ==> a i IN ring_carrier r) /\
        group_sum G (n INSERT k) (\i. e (a i) (x i)) = group_id G
        ==> ?c. (!i. i IN k ==> c i IN ring_carrier r) /\
                a n = ring_sum r k (\i. ring_mul r (a i) (c i)) /\
                (!i. i IN k
                     ==> group_mul G (x i) (e (c i) (x n)) IN
                         group_carrier G) /\
                (!d. (!i. i IN k ==> d i IN ring_carrier r) /\
                     group_sum G k
                       (\i. e (d i) (group_mul G (x i) (e (c i) (x n)))) IN
                     module_ideal_product r (G,e) m (group_carrier G)
                     ==> !i. i IN k ==> d i IN m) /\
                group_sum G k
                  (\i. e (a i) (group_mul G (x i) (e (c i) (x n)))) =
                group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ind" o check (fun th ->
    can (find_term ((=)
      `module_ideal_product (r:A ring) (G,e:A->B->B) m (group_carrier G)`))
    (concl th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G,e):B group#(A->B->B)`; `(n:K) INSERT k`;
                 `a:K->A`; `x:K->B`] FLAT_MODULE_EQUATIONAL_CRITERION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INSERT; FST; SND]; ALL_TAC] THEN
  REWRITE_TAC[FST; SND; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `b:K->B->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rel")
     (MP_TAC o SPEC `n:K`))))) THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `(!y. y IN t ==> (b:K->B->A) n y IN ring_carrier r) /\
    (!i y. i IN k /\ y IN t ==> b i y IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_INSERT]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier r ==> (c IN m <=> ~ring_unit r c)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 r IN (m:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN `?y0:B. y0 IN t /\ ~((b:K->B->A) n y0 IN m)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `~(!y:B. P y ==> Q y) ==> ?y. P y /\ ~Q y`) THEN
    DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o REWRITE_RULE[] o SPEC
     `\i:K. if i = n then ring_1 r else ring_0 (r:A ring)`) THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> (p ==> q) ==> F`) THEN
    ASM_REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G (n INSERT k)
        (\i. (e:A->B->B) (if i = n then ring_1 r else ring_0 r)
                         ((x:K->B) i)) =
      x n`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_sum G {n:K}
          (\i. (e:A->B->B) (if i = n then ring_1 r else ring_0 r)
                           ((x:K->B) i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
        REWRITE_TAC[SING_SUBSET; IN_INSERT; IN_SING;
                    TAUT `(p \/ q) /\ ~p <=> q /\ ~p`] THEN
        X_GEN_TAC `j:K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MODULE_ASM_SIMP_TAC[];
        REWRITE_TAC[GROUP_SUM_SING] THEN MODULE_ASM_SIMP_TAC[RING_1]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(x:K->B) n`)) THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
      `\w:B. w IN module_ideal_product r (G,e:A->B->B) m (group_carrier G)`
      GROUP_SUM_CLOSED)) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G,e):B group#(A->B->B)`; `m:A->bool`;
                   `group_carrier G:B->bool`]
      SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r ((b:K->B->A) n y0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `v = ring_inv r ((b:K->B->A) n y0)` THEN
  SUBGOAL_THEN
   `(v:A) IN ring_carrier r /\ ring_mul r ((b:K->B->A) n y0) v = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d:K->A.
      (!i. i IN k ==> c i IN ring_carrier r /\ d i IN ring_carrier r)
      ==> group_sum G k
            (\i. (e:A->B->B) (d i)
                   (group_mul G ((x:K->B) i) (e (c i) (x n)))) =
          group_sum G (n INSERT k)
            (\i. e (if i = n then ring_sum r k (\j. ring_mul r (d j) (c j))
                    else d i) (x i))`
  (LABEL_TAC "idn") THENL
   [MAP_EVERY X_GEN_TAC [`c:K->A`; `d:K->A`] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_mul G
        ((e:A->B->B) (ring_sum r k (\j. ring_mul r ((d:K->A) j) ((c:K->A) j)))
                     ((x:K->B) n))
        (group_sum G k (\i. e (d i) (x i)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      CONV_TAC SYM_CONV THEN
      MODULE_ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT;
                          RING_SUM] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~((j:K) = n)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G k
        (\i. group_mul G ((e:A->B->B) ((d:K->A) i) ((x:K->B) i))
                         (e (ring_mul r (d i) ((c:K->A) i)) (x n)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
      lhand o snd) THEN
    ANTS_TAC THENL
     [MODULE_ASM_SIMP_TAC[FINITE_RESTRICT; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `k:K->bool`;
                   `\j:K. ring_mul r ((d:K->A) j) ((c:K->A) j)`;
                   `(x:K->B) n`] MODULE_RING_SUM_SMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  ABBREV_TAC `c = \i:K. ring_neg r (ring_mul r ((b:K->B->A) i y0) v)` THEN
  SUBGOAL_THEN `!i:K. i IN k ==> (c:K->A) i IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:K->A) n = ring_sum r k (\i. ring_mul r (a i) ((c:K->A) i))`
  ASSUME_TAC THENL
   [REMOVE_THEN "rel" (MP_TAC o SPEC `y0:B`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL] THEN DISCH_TAC THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_neg r (ring_mul r (ring_sum r k
        (\i. ring_mul r ((a:K->A) i) ((b:K->B->A) i y0))) v)` THEN
    CONJ_TAC THENL
     [MP_TAC(INST
       [`(a:K->A) n`,`p:A`; `(b:K->B->A) n y0`,`q:A`;
        `ring_sum r k (\i. ring_mul r ((a:K->A) i) ((b:K->B->A) i y0))`,
        `s:A`; `v:A`,`w:A`]
       (SPEC_ALL(RING_RULE
         `ring_add (r:A ring) (ring_mul r p q) s = ring_0 r /\
          ring_mul r q w = ring_1 r
          ==> (p:A) = ring_neg r (ring_mul r s w)`))) THEN
      ASM_SIMP_TAC[RING_SUM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r k (\i. ring_neg r
        (ring_mul r (ring_mul r ((a:K->A) i) ((b:K->B->A) i y0)) v))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `!i:K. i IN k
              ==> ring_mul r ((a:K->A) i) ((b:K->B->A) i y0) IN
                  ring_carrier r`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_NEG; RING_SUM_RMUL; RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_neg (r:A ring) (ring_mul r (ring_mul r (p:A) q) w) =
        ring_mul r p (ring_neg r (ring_mul r q w))`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `c:K->A` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[GROUP_MUL];
    X_GEN_TAC `d:K->A` THEN STRIP_TAC THEN
    USE_THEN "idn" (MP_TAC o SPECL [`c:K->A`; `d:K->A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\i:K. if i = n then ring_sum r k (\j. ring_mul r ((d:K->A) j)
                                                   ((c:K->A) j))
            else d i`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:K` THEN
    ASM_CASES_TAC `(j:K) = n` THEN ASM_REWRITE_TAC[];
    USE_THEN "idn" (MP_TAC o SPECL [`c:K->A`; `a:K->A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G (n INSERT k) (\i. (e:A->B->B) ((a:K->A) i) ((x:K->B) i))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let FLAT_MODULE_LOCAL_INDEPENDENT_FAMILY = prove
 (`!r m G (e:A->B->B) k (x:K->B) a.
        local_ring r /\ maximal_ideal r m /\
        module r (G,e) /\ flat_module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> x i IN group_carrier G) /\
        (!c. (!i. i IN k ==> c i IN ring_carrier r) /\
             group_sum G k (\i. e (c i) (x i)) IN
             module_ideal_product r (G,e) m (group_carrier G)
             ==> !i. i IN k ==> c i IN m) /\
        (!i. i IN k ==> a i IN ring_carrier r) /\
        group_sum G k (\i. e (a i) (x i)) = group_id G
        ==> !i. i IN k ==> a i = ring_0 r`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`] THEN
  ONCE_REWRITE_TAC[TAUT
   `p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6 /\ p7 /\ p8 /\ p9 ==> q <=>
    p1 /\ p2 /\ p3 /\ p4 ==> p5 ==> p6 /\ p7 ==> p8 /\ p9 ==> q`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:K`; `k:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `x:K->B` THEN STRIP_TAC THEN X_GEN_TAC `a:K->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`; `n:K`;
                 `k:K->bool`; `x:K->B`; `a:K->A`]
    FLAT_MODULE_LOCAL_INDEPENDENT_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K->A` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC
   `\i:K. group_mul G ((x:K->B) i) ((e:A->B->B) ((c:K->A) i) (x n))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:K->A`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_INSERT]; DISCH_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `j:K` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO]);;

let FLAT_MODULE_LOCAL_INDEPENDENT = prove
 (`!r m (M:B group#(A->B->B)) s.
        local_ring r /\ maximal_ideal r m /\
        module r M /\ flat_module r M /\ s SUBSET group_carrier(FST M) /\
        (!t c. FINITE t /\ t SUBSET s /\
               (!x. x IN t ==> c x IN ring_carrier r) /\
               group_sum (FST M) t (\x. SND M (c x) x) IN
               module_ideal_product r M m (group_carrier(FST M))
               ==> !x. x IN t ==> c x IN m)
        ==> module_independent r M s`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`; `s:B->bool`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[module_independent] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                 `t:B->bool`; `\x:B. x`; `c:B->A`]
    FLAT_MODULE_LOCAL_INDEPENDENT_FAMILY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM SET_TAC[];
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let FLAT_FINITELY_GENERATED_MODULE_LOCAL_FREE = prove
 (`!r (M:B group#(A->B->B)).
        local_ring r /\ module r M /\ finitely_generated_module r M /\
        flat_module r M
        ==> ?b. FINITE b /\ module_basis r M b`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    FINITELY_GENERATED_MODULE_NONUNIT_RELATIONS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[module_basis] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = {a:A | a IN ring_carrier r /\ ~ring_unit r a}` THEN
  SUBGOAL_THEN `maximal_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!x. x IN s ==> c x IN ring_carrier r) /\
        group_sum G s (\x. (e:A->B->B) (c x) x) IN
        module_ideal_product r (G,e) m (group_carrier G)
        ==> !x. x IN s ==> c x IN m`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?w:B->A. (!x. x IN s ==> w x IN m) /\
               group_sum G s (\x. (e:A->B->B) (w x) x) =
               group_sum G s (\x. e (c x) x)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `module_homomorphism r (free_module r s,(G,e))
          (\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                       `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:B->bool)`;
                     `(G,e):B group#(A->B->B)`;
                     `\c:B->A. group_sum G s (\x. (e:A->B->B) (c x) x)`;
                     `m:A->bool`;
                     `group_carrier(FST(free_module (r:A ring) (s:B->bool)))`]
        MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE; SUBSET_REFL] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
        MODULE_SPAN_FREE_MODULE_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `group_sum G s (\x. (e:A->B->B) (c x) x)`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:B->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `w:B->A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN s ==> (w:B->A) x IN ring_carrier r`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\x:B. ring_sub r ((c:B->A) x) ((w:B->A) x)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_unit (r:A ring)`)) (concl th))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN
      TRANS_TAC EQ_TRANS
       `group_sum G s (\x. group_mul G ((e:A->B->B) ((c:B->A) x) x)
                                      (group_inv G (e ((w:B->A) x) x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[group_div];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
        lhand o snd) THEN
      ANTS_TAC THENL
       [MODULE_ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV];
        DISCH_THEN SUBST1_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_INV o
        rand o lhand o snd) THEN
      ANTS_TAC THENL
       [MODULE_ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RINV THEN
      REWRITE_TAC[GROUP_SUM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_sub r ((c:B->A) y) ((w:B->A) y) IN m` ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:B->A) y = ring_add r (ring_sub r (c y) ((w:B->A) y)) (w y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM(RING_RULE
       `ring_add (r:A ring) (ring_sub r (p:A) q) q = p`)) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[FORALL_PAIR_THM; FST; SND]
    FLAT_MODULE_LOCAL_INDEPENDENT) THEN
  EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\x:B. if x IN t then (c:B->A) x else ring_0 r`)
    THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G s (\x. (e:A->B->B) (if x IN t then c x else ring_0 r) x) =
      group_sum G t (\x. e (c x) x)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_sum G t
          (\x. (e:A->B->B) (if x IN t then (c:B->A) x else ring_0 r) x)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MODULE_ASM_SIMP_TAC[];
        MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]];
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]]);;
