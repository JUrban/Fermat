(* ========================================================================= *)
(* Facts of commutative algebra: an idempotent from a coprime pair with zero *)
(* product, the characteristic of a quotient ring meeting the integers       *)
(* trivially, the closed form of an affine recurrence s x = lam * x + u      *)
(* along a ring endomorphism s of finite order, the exponents of roots of    *)
(* unity with respect to a primitive root in an integral domain, four facts  *)
(* on integrally closed domains, a minimal prime below a prime ideal         *)
(* avoiding the integers, the Krull intersection theorem for submodules and  *)
(* an ideal in the Jacobson radical, the membership in a submodule c of each *)
(* x approximated by c modulo all t^n * M with t in the Jacobson radical,    *)
(* the prime ideal of an adic completion above the maximal ideal, regular    *)
(* scalars on modules with a basis, the coprimality of the numerator of      *)
(* (p - 1) / 12, and the divisibility of l - chi(l) by 3 for the nontrivial  *)
(* character chi modulo 3.                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 15 theorems of this file is kept.    *)

needs "Library/ringtheory.ml";;
needs "ANT/integral.ml";;
needs "Algebra/completion.ml";;

(* ------------------------------------------------------------------------- *)
(* Krull intersection theorem: for a finitely generated module over a        *)
(* Noetherian ring and an ideal j in the Jacobson radical, the               *)
(* intersection of the submodules c + j^n M is c.                            *)
(* ------------------------------------------------------------------------- *)

let KRULL_INTERSECTION_JACOBSON_SUBMODULE =
  let crf_kjx = prove
   (`!r G (e:A->B->B) j c x.
          noetherian_ring r /\ ring_ideal r j /\ j SUBSET jacobson_radical r /\
          module r (G,e) /\ finitely_generated_module r (G,e) /\
          submodule r (G,e) c /\ x IN group_carrier G /\ ~(x IN c)
          ==> ?n. ~(x IN group_setmul G c (module_ideal_pow r (G,e) j n))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    SUBGOAL_THEN `(c:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `group_id(FST(quotient_module (G,(e:A->B->B)) c)) = c`
    ASSUME_TAC THENL
     [REWRITE_TAC[quotient_module] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
      ALL_TAC] THEN
    UNDISCH_TAC `~((x:B) IN c)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `c:B->bool`; `x:B`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) c`; `j:A->bool`;
                   `right_coset G c (x:B)`] KRULL_INTERSECTION_JACOBSON) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FINITELY_GENERATED_QUOTIENT_MODULE]
      THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`]
      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                   `quotient_module (G,(e:A->B->B)) c`; `j:A->bool`;
                   `right_coset G (c:B->bool)`; `n:num`]
      MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `z:B`)
      THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G /\ (z:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET; MODULE_IDEAL_POW_SUBSET;
       FST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
    ASM_SIMP_TAC[GROUP_RULE
     `!G y z:A. y IN group_carrier G /\ z IN group_carrier G
                ==> group_div G (group_mul G y z) z = y`]) in
  prove
   (`!r G (e:A->B->B) j c.
          noetherian_ring r /\ ring_ideal r j /\ j SUBSET jacobson_radical r /\
          module r (G,e) /\ finitely_generated_module r (G,e) /\
          submodule r (G,e) c
          ==> INTERS {group_setmul G c (module_ideal_pow r (G,e) j n) |
                      n IN (:num)} = c`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `0`) THEN
        SIMP_TAC[MODULE_IDEAL_POW_0; FST;
                 ASSUME `module r (G:B group,(e:A->B->B))`] THEN
        REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN STRIP_TAC THEN
        ASM_MESON_TAC[GROUP_MUL; SUBGROUP_OF_IMP_SUBSET; SUBSET];
        ALL_TAC] THEN
      GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                     `c:B->bool`; `x:B`] crf_kjx) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `group_id G:B`] THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `j:A->bool`;
                     `n:num`] SUBMODULE_MODULE_IDEAL_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET; GROUP_MUL_RID;
                    subgroup_of]]);;
