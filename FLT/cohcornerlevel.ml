(* ========================================================================= *)
(* Idempotent splittings of the Hecke data at a raised level.                *)
(* From an idempotent splitting of the operator subalgebra at level N with a *)
(* residue map pik on the corner of es i0, we get a splitting at level N q   *)
(* (q a prime dividing N) and at level N q^2 (q a prime not dividing N) with *)
(* a corner residue map pik' whose values on the operators are the           *)
(* eigenvalues thetabar', provided the level-raising map is injective on the *)
(* corner. Both main statements go through one abstract helper: an           *)
(* intertwining module homomorphism w that is injective on the corner        *)
(* transports the splitting and the corner residue map.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

needs "FLT/iharacornerring.ml";;
needs "FLT/cohlevelmaps.ml";;
needs "FLT/cohcarrier_commute.ml";;
needs "FLT/heckeopsplit.ml";;
needs "FLT/heckecomm.ml";;
needs "FLT/cohheckecomb.ml";;
needs "FLT/cohcarrier_index.ml";;

(* ========================================================================= *)
(* MODULE_HOMOMORPHISM_PAIR_FACTS:                                           *)
(* Helper, used by both main statements of this file.                        *)
(* A module homomorphism on pairs maps the carrier into the carrier and      *)
(* commutes with the scalars, the group operations and the inverses.         *)
(*                                                                           *)
(* Source: the local let MLR_MHOM of FLT/heckedatalevelraise.ml, up to the   *)
(* name.                                                                     *)
(* ========================================================================= *)

let MODULE_HOMOMORPHISM_PAIR_FACTS = prove
   (`!r (X:B group#(R->B->B)) (Y:C group#(R->C->C)) (f:B->C).
       module_homomorphism r (X,Y) f
       ==> (!x. x IN group_carrier(FST X) ==> f x IN group_carrier(FST Y)) /\
           (!a x. a IN ring_carrier r /\ x IN group_carrier(FST X)
                  ==> f(SND X a x) = SND Y a (f x)) /\
           (!x y. x IN group_carrier(FST X) /\ y IN group_carrier(FST X)
                  ==> f(group_div (FST X) x y) = group_div (FST Y) (f x) (f
                      y))`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP
         MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)]);;

(* ========================================================================= *)
(* MODULE_HOMOMORPHISM_PAIR_MUL:                                             *)
(* Helper, used by both main statements of this file.                        *)
(* A module homomorphism on pairs commutes with the group operation.         *)
(*                                                                           *)
(* Source: the local let MLR_MHOMM of FLT/heckedatalevelraise.ml, up to the  *)
(* name.                                                                     *)
(* ========================================================================= *)

let MODULE_HOMOMORPHISM_PAIR_MUL = prove
   (`!r (X:B group#(R->B->B)) (Y:C group#(R->C->C)) (f:B->C).
       module_homomorphism r (X,Y) f
       ==> !x y. x IN group_carrier(FST X) /\ y IN group_carrier(FST X)
                 ==> f(group_mul (FST X) x y) = group_mul (FST Y) (f x) (f y)`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM;
        GROUP_HOMOMORPHISM_MUL]);;

(* ========================================================================= *)
(* COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE:                             *)
(* Helper, used by the helper                                                *)
(* COHCARRIER_HECKEDATA_EXISTS_CORNER_OF_INTERTWINING_INJECTIVE and both     *)
(* main statements of this file.                                             *)
(* For commuting module endomorphisms op g (g in gens), the ring operations  *)
(* of cohcarrier_heckedata_op_subalgebra as RESTRICTIONs to the carrier, its *)
(* elements as module endomorphisms mapping the carrier into itself, and the *)
(* scalars and the generators as elements.                                   *)
(*                                                                           *)
(* It contains the statement of the local let                                *)
(* COHCARRIER_HECKEDATA_OP_SUBALGEBRA_OPS of FLT/heckedatagenmap.ml; fold    *)
(* the two when that file is next updated.                                   *)
(* ========================================================================= *)

let COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE = prove
 (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B).
        module r (V,e) /\
        (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
        (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                  ==> op g (op g' x) = op g' (op g x))
        ==> ring_0 (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
              RESTRICTION (group_carrier V) (\x. group_id V) /\
            ring_1 (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
              RESTRICTION (group_carrier V) (\x. x) /\
            ring_neg (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
              (\f. RESTRICTION (group_carrier V) (\x. group_inv V (f x))) /\
            ring_add (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
              (\f g. RESTRICTION (group_carrier V)
                       (\x. group_mul V (f x) (g x))) /\
            ring_mul (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
              (\f g. RESTRICTION (group_carrier V) (\x. f (g x))) /\
            (!s. s IN ring_carrier
                       (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
                 ==> module_homomorphism r ((V,e),(V,e)) s) /\
            (!s x. s IN ring_carrier
                         (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) /\
                   x IN group_carrier V
                   ==> s x IN group_carrier V) /\
            (!c. c IN ring_carrier r
                 ==> RESTRICTION (group_carrier V) (e c) IN
                     ring_carrier
                      (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)) /\
            (!g. g IN gens
                 ==> RESTRICTION (group_carrier V) (op g) IN
                     ring_carrier
                      (cohcarrier_heckedata_op_subalgebra r (V,e) gens op))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h h' x. h IN IMAGE (op:G->B->B) gens /\ h' IN IMAGE op gens /\
             x IN group_carrier V ==> h (h' x) = h' (h x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN IMAGE (op:G->B->B) gens
        ==> module_homomorphism (r:A ring) ((V,e),(V,e)) h`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FORALL_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
    `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
    `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; CONJUNCT2 SUBRING_GENERATED]
    THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
      (REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
       THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN
      EXISTS_TAC `g:G` THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* COHCARRIER_HECKEDATA_OP_ALG_HOM_FACTS:                                    *)
(* Helper, used by both main statements of this file.                        *)
(* For commuting module endomorphisms op g, the scalar map and               *)
(* cohcarrier_heckedata_op_alg_hom are ring homomorphisms into the operator  *)
(* subalgebra, the latter onto it, with the generator values RESTRICTIONs of *)
(* op g.                                                                     *)
(*                                                                           *)
(* Source: the local let MLR_BFACTS of FLT/heckedatalevelraise.ml, up to     *)
(* the name. Its two local lets are those of that file.                      *)
(* ========================================================================= *)

let COHCARRIER_HECKEDATA_OP_ALG_HOM_FACTS = prove
   (`!r (V:B group) (e:R->B->B) (gens:G->bool) op.
       module r (V,e) /\
       (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
       (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                 ==> op g (op g' x) = op g' (op g x))
       ==> ring_homomorphism
             (r,cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
             (\a. RESTRICTION (group_carrier V) (e a)) /\
           ring_homomorphism
             (poly_ring r gens,cohcarrier_heckedata_op_subalgebra r (V,e) gens
                 op)
             (cohcarrier_heckedata_op_alg_hom r (V,e) gens op) /\
           IMAGE (cohcarrier_heckedata_op_alg_hom r (V,e) gens op)
                 (ring_carrier(poly_ring r gens)) =
           ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens op) /\
           (!g. g IN gens
                ==> cohcarrier_heckedata_op_alg_hom r (V,e) gens op
                      (poly_var r g) = RESTRICTION (group_carrier V) (op g) /\
                    RESTRICTION (group_carrier V) (op g) IN
                    ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e)
                                   gens op)) /\
           (!a. a IN ring_carrier r
                ==> cohcarrier_heckedata_op_alg_hom r (V,e) gens op
                      (poly_const r a) = RESTRICTION (group_carrier V) (e a)) /\
           module (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) (V,I) /\
           (!f. f IN ring_carrier
                       (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
                ==> EXTENSIONAL (group_carrier V) f /\
                    module_homomorphism r ((V,e),(V,e)) f)`,
  let MLR_OPSC = prove
     (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
            module r (V,e) /\
            (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
            (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                      ==> op g (op g' x) = op g' (op g x))
            ==> ring_homomorphism
                  (r,cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
                  (\a. RESTRICTION (group_carrier V) (e a))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                       `IMAGE (op:G->B->B) gens`]
          MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
        ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
        ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        SET_TAC[]]) in
  let MLR_OPEL = prove
     (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
            module r (V,e) /\
            (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
            (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                      ==> op g (op g' x) = op g' (op g x))
            ==> (!f. f IN ring_carrier
                           (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
                     ==> EXTENSIONAL (group_carrier V) f /\
                         module_homomorphism r ((V,e),(V,e)) f) /\
                ring_add(cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
                  (\f g. RESTRICTION (group_carrier V)
                           (\x. group_mul V (f x) (g x))) /\
                ring_mul(cohcarrier_heckedata_op_subalgebra r (V,e) gens op) =
                  (\f g. RESTRICTION (group_carrier V) (\x. f(g x)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                     `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
      ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `f:B->B` THEN
        REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
        DISCH_THEN(MP_TAC o MATCH_MP
          (REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
        REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; SUBRING_GENERATED] THEN
        ASM_REWRITE_TAC[]]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`; `gens:G->bool`;
                  `op:G->B->B`] MLR_OPEL) THEN
    MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`; `gens:G->bool`;
                  `op:G->B->B`] MLR_OPSC) THEN
    MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`; `gens:G->bool`;
                  `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`; `gens:G->bool`;
                  `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
    MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`;
                   `IMAGE (op:G->B->B) gens`]
      MODULE_BICOMMUTANT_FAMILY_MODULE) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    DISCH_THEN(LABEL_TAC "im") THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism
        (poly_ring r gens,
         cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
        (cohcarrier_heckedata_op_alg_hom r (V:B group,e:R->B->B)
          (gens:G->bool) op)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`poly_ring (r:R ring) (gens:G->bool)`;
        `module_bicommutant_family r (V:B group,e:R->B->B)
           (IMAGE (op:G->B->B) gens)`;
        `ring_carrier(cohcarrier_heckedata_op_subalgebra r (V:B group,e:R->B->B)
           (gens:G->bool) op)`;
        `cohcarrier_heckedata_op_alg_hom r (V:B group,e:R->B->B)
           (gens:G->bool) op`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (cohcarrier_heckedata_op_subalgebra r (V:B group,e:R->B->B)
               (gens:G->bool) op)
             (V:B group,I:(B->B)->B->B)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`cohcarrier_heckedata_op_subalgebra r (V:B group,e:R->B->B)
           (gens:G->bool) op`;
        `module_bicommutant_family r (V:B group,e:R->B->B)
           (IMAGE (op:G->B->B) gens)`;
        `\x:B->B. x`; `V:B group`; `I:(B->B)->B->B`]
       MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
       [REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                    RING_HOMOMORPHISM_INCLUSION];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    USE_THEN "im" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `poly_var (r:R ring) (g:G)` THEN ASM_SIMP_TAC[POLY_VAR]);;

(* ========================================================================= *)
(* COHCARRIER_OP_FAMILY_MODULE_HOMOMORPHISM:                                 *)
(* Helper, used by both main statements of this file.                        *)
(* For a nonzero level M, every operator cohcarrier_op_family M g of a       *)
(* generator g is a module endomorphism of cohcarrier_h1.                    *)
(*                                                                           *)
(* Source: the local let MLR_OPHOM of FLT/heckedatalevelraise.ml, up to the  *)
(* name.                                                                     *)
(* ========================================================================= *)

let COHCARRIER_OP_FAMILY_MODULE_HOMOMORPHISM = prove
   (`!r M (S:num->bool) (V:B group) (e:R->B->B) g.
       ~(M = 0) /\ module r (V,e) /\ g IN cohcarrier_gens M S
       ==> module_homomorphism r
            (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
                (V,e),
             cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
                 (V,e))
            (cohcarrier_op_family M (group_carrier(unit_group(integer_mod_ring
                M))) (V,e) g)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
    FIRST [MATCH_MP_TAC COHCARRIER_HECKE_T_HOMOMORPHISM;
           MATCH_MP_TAC COHCARRIER_DIAMOND_HOMOMORPHISM] THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ASM_MESON_TAC[PRIME_IMP_NZ]);;

(* ========================================================================= *)
(* COHCARRIER_OP_FAMILY_DIAMOND_EQ_RING_1:                                   *)
(* Helper, used by both main statements of this file.                        *)
(* For the full unit group at a nonzero level M and commuting operators, the *)
(* restricted diamond operator of every generator INR d is the identity      *)
(* ring_1 of the operator subalgebra.                                        *)
(*                                                                           *)
(* Source: the local let MLR_D1 of FLT/heckedatalevelraise.ml, up to the     *)
(* name.                                                                     *)
(* ========================================================================= *)

let COHCARRIER_OP_FAMILY_DIAMOND_EQ_RING_1 = prove
   (`!r M (S:num->bool) (V:B group) (e:R->B->B) d.
       ~(M = 0) /\ module r (V,e) /\
       (!g g' x. g IN cohcarrier_gens M S /\ g' IN cohcarrier_gens M S /\
                 x IN group_carrier(FST (cohcarrier_h1 M
                     (group_carrier(unit_group(integer_mod_ring M))) (V:B
                     group,e:R->B->B)))
                 ==> cohcarrier_op_family M
                     (group_carrier(unit_group(integer_mod_ring M))) (V,e) g
                      (cohcarrier_op_family M
                          (group_carrier(unit_group(integer_mod_ring M)))
                          (V,e) g' x) =
                     cohcarrier_op_family M
                         (group_carrier(unit_group(integer_mod_ring M))) (V,e)
                         g'
                      (cohcarrier_op_family M
                          (group_carrier(unit_group(integer_mod_ring M)))
                          (V,e) g x)) /\
       INR d IN cohcarrier_gens M S
       ==> RESTRICTION (group_carrier(FST (cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (V:B
           group,e:R->B->B))))
             (cohcarrier_op_family M
                 (group_carrier(unit_group(integer_mod_ring M))) (V,e) (INR
                 d)) =
           ring_1 (cohcarrier_heckedata_op_subalgebra r
                    (cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M))) (V:B
                        group,e:R->B->B))
                    (cohcarrier_gens M S)
                    (cohcarrier_op_family M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (V,e)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`;
      `FST (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (V:B group,e:R->B->B))`;
      `SND (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (V:B group,e:R->B->B))`;
      `cohcarrier_gens M S`;
      `cohcarrier_op_family M (group_carrier(unit_group(integer_mod_ring M)))
          (V:B group,e:R->B->B)`]
      COHCARRIER_HECKEDATA_OP_ALG_HOM_FACTS) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC
        COHCARRIER_OP_FAMILY_MODULE_HOMOMORPHISM THEN
      EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `(d:int) IN group_carrier(unit_group(integer_mod_ring M))`
        ASSUME_TAC THENL
     [UNDISCH_TAC `INR d IN cohcarrier_gens M S` THEN
      REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
                  distinctness "sum"] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`cohcarrier_heckedata_op_subalgebra r
                    (cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M))) (V:B
                        group,e:R->B->B))
                    (cohcarrier_gens M S)
                    (cohcarrier_op_family M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (V,e))`;
      `FST (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
          (V:B group,e:R->B->B))`;
      `I:((int^2^2->B)->(int^2^2->B))->(int^2^2->B)->(int^2^2->B)`]
          MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 (cohcarrier_heckedata_op_subalgebra r
                    (cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M))) (V:B
                        group,e:R->B->B))
                    (cohcarrier_gens M S)
                    (cohcarrier_op_family M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (V,e)))`) THEN
    REWRITE_TAC[RING_1; EXTENSIONAL; IN_ELIM_THM] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[RESTRICTION;
        COHCARRIER_OP_FAMILY] THEN
    X_GEN_TAC `w:int^2^2->B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC COHCARRIER_DIAMOND_TOP THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* COHCARRIER_HECKEDATA_EXISTS_CORNER_OF_INTERTWINING_INJECTIVE:             *)
(* Helper, used by both main statements of this file.                        *)
(* Given an idempotent splitting n es ms of the operator subalgebra T of     *)
(* (V,e) with a corner residue map pik, a module homomorphism w to (V',e')   *)
(* that intertwines the operators op' g with elements tw g of T and is       *)
(* injective on the corner of es i0, there is an idempotent splitting of the *)
(* operator subalgebra T' of (V',e') with a corner residue map whose values  *)
(* are those of pik through tw.                                              *)
(*                                                                           *)
(* Local helpers (proof-internal lemmas): a corner point of a ring           *)
(* homomorphism to a field on a split ring, the lifting of the elements of   *)
(* T' to T on the corner (subring induction), the uniqueness of the lifts on *)
(* the corner, the closure of the lifting relation under the ring            *)
(* operations, the residue rule of the corner, and the lift of the residue   *)
(* map to T'.                                                                *)
(* ========================================================================= *)

let COHCARRIER_HECKEDATA_EXISTS_CORNER_OF_INTERTWINING_INJECTIVE =
  let mc484_cpt = prove
   (`!(B:X ring) n (ee:num->X) (mb:num->X->bool) (k:Y ring) (chi:X->Y).
          ihara_idempotent_splitting B n ee mb /\ field k /\
          ring_homomorphism (B,k) chi
          ==> ?i. i < n /\ chi (ee i) = ring_1 k /\
                  ring_homomorphism (ihara_corner_ring B (ee i),k) chi`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ihara_idempotent_splitting] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!x:X. x IN ring_carrier B ==> (chi:X->Y) x IN ring_carrier k`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `?i. i < n /\ ~((chi:X->Y) ((ee:num->X) i) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(MESON[]
        `((!i:num. P i ==> Q i) ==> F) ==> ?i. P i /\ ~Q i`) THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o ISPECL [`ee:num->X`; `{i:num | i < n}`] o
        MATCH_MP RING_HOMOMORPHISM_SUM) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `ring_sum k {i:num | i < n} ((chi:X->Y) o (ee:num->X)) = ring_0 k`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[IN_ELIM_THM; o_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(chi:X->Y) ((ee:num->X) i) = ring_1 k` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k ((chi:X->Y) ((ee:num->X) i)) (chi (ee i)) =
        ring_mul k (chi (ee i)) (ring_1 k)`
      MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        DISCH_THEN(MP_TAC o SPECL [`(ee:num->X) i`; `(ee:num->X) i`]) THEN
        ASM_SIMP_TAC[RING_MUL_RID];
        ALL_TAC] THEN
      DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:Y ring`; `(chi:X->Y) ((ee:num->X) i)`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(ee:num->X) i IN ring_carrier B /\ ring_mul B (ee i) (ee i) = ee i`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`B:X ring`; `(ee:num->X) i`] IHARA_CORNER_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_IMAGE_2] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL]) in
  let mc485_ex = prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
      (V':C group) (e':A->C->C) (gens':H->bool) (op':H->C->C)
      (w:B->C) (tw:H->(B->B)) (u:B->B).
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          module r (V',e') /\
          (!g. g IN gens' ==> module_homomorphism r ((V',e'),(V',e')) (op' g))
            /\
          (!g g' x. g IN gens' /\ g' IN gens' /\ x IN group_carrier V'
                    ==> op' g (op' g' x) = op' g' (op' g x)) /\
          module_homomorphism r ((V,e),(V',e')) w /\
          (!g. g IN gens'
               ==> tw g IN
                   ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens
                     op)) /\
          (!g x. g IN gens' /\ x IN group_carrier V
                 ==> op' g (w x) = w (tw g x)) /\
          u IN ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
          ==> !t. t IN ring_carrier
                         (cohcarrier_heckedata_op_subalgebra r (V',e') gens'
                           op')
                  ==> ?s. s IN ring_carrier
                               (cohcarrier_heckedata_op_subalgebra r (V,e) gens
                                 op) /\
                          !x. x IN group_carrier V
                              ==> t (w (u x)) = w (u (s x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V':C group`; `e':A->C->C`; `gens':H->bool`;
      `op':H->C->C`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[cohcarrier_heckedata_op_subalgebra; CONJUNCT2
        SUBRING_GENERATED]) THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier V ==> (w:B->C) x IN group_carrier V') /\
      w (group_id V) = group_id V' /\
      (!x. x IN group_carrier V ==> w (group_inv V x) = group_inv V' (w x)) /\
      (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> w (group_mul V x y) = group_mul V' (w x) (w y)) /\
      (!c x. c IN ring_carrier r /\ x IN group_carrier V
             ==> w ((e:A->B->B) c x) = (e':A->C->C) c (w x))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (r:A ring) ((V,e),(V',e')) (w:B->C)` THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier V ==> (u:B->B) x IN group_carrier V) /\
      u (group_id V) = group_id V /\
      (!x. x IN group_carrier V ==> u (group_inv V x) = group_inv V (u x)) /\
      (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> u (group_mul V x y) = group_mul V (u x) (u y)) /\
      (!c x. c IN ring_carrier r /\ x IN group_carrier V
             ==> u ((e:A->B->B) c x) = e c (u x))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `module_homomorphism (r:A ring) ((V,e),(V,e)) (u:B->B)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV o RAND_CONV)
      [cohcarrier_heckedata_op_subalgebra] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `g:H` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THENL
       [EXISTS_TAC `(tw:H->B->B) g` THEN ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `!x. x IN group_carrier V ==> (tw:H->B->B) g (u x) = u (tw g x)`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN
          MP_TAC(ISPECL
           [`cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e) gens
               (op:G->B->B)`; `(tw:H->B->B) g`; `u:B->B`] RING_MUL_SYM) THEN
          ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
          ASM_REWRITE_TAC[RESTRICTION];
          ALL_TAC] THEN
        ASM_SIMP_TAC[RESTRICTION];
        EXISTS_TAC `RESTRICTION (group_carrier V) ((e:A->B->B) c)` THEN
        ASM_SIMP_TAC[RESTRICTION]];
      EXISTS_TAC `ring_0(cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e)
        gens
                           (op:G->B->B))` THEN
      REWRITE_TAC[RING_0] THEN ASM_SIMP_TAC[RESTRICTION];
      EXISTS_TAC `ring_1(cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e)
        gens
                           (op:G->B->B))` THEN
      REWRITE_TAC[RING_1] THEN ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `t:C->C` THEN
      DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_neg(cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e)
                             gens (op:G->B->B)) s` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_NEG THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`t1:C->C`; `t2:C->C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s1:B->B` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `s2:B->B` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ring_add(cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e)
                             gens (op:G->B->B)) s1 s2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`t1:C->C`; `t2:C->C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s1:B->B` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `s2:B->B` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ring_mul(cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e)
                             gens (op:G->B->B)) s1 s2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RESTRICTION]]]) in
  let mc485_un = prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
      (V':C group) (e':A->C->C) (w:B->C) (u:B->B) (s1:B->B) (s2:B->B).
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          module_homomorphism r ((V,e),(V',e')) w /\
          u IN ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
            /\
          (!x. x IN ihara_corner_submodule (V,I) u /\ w x = group_id V'
               ==> x = group_id V) /\
          s1 IN ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
            /\
          s2 IN ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
            /\
          (!x. x IN group_carrier V ==> w (u (s1 x)) = w (u (s2 x)))
          ==> ring_mul (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) u s1
            =
              ring_mul (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) u
                s2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism (V,V) (u:B->B) /\ group_homomorphism (V,V') (w:B->C)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s1:B->B) x IN group_carrier V /\ (s2:B->B) x IN group_carrier V /\
      (u:B->B) (s1 x) IN group_carrier V /\ u (s2 x) IN group_carrier V`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:B->C) ((u:B->B) ((s2:B->B) x)) IN group_carrier V'`
      ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (V,V') (w:B->C)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:B group`; `(u:B->B) ((s1:B->B) x)`;
      `(u:B->B) ((s2:B->B) x)`] GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ihara_corner_submodule; IN_IMAGE; I_THM] THEN
      EXISTS_TAC `group_div V ((s1:B->B) x) (s2 x)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV]; ASM_SIMP_TAC[GROUP_DIV]];
      MP_TAC(ISPECL [`V:B group`; `V':C group`; `w:B->C`]
        GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_DIV_REFL]) THEN
      ASM_MESON_TAC[GROUP_DIV_REFL]]) in
  let mc485_cl = prove
   (`!(r:A ring) (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
      (V':C group) (e':A->C->C) (gens':H->bool) (op':H->C->C)
      (w:B->C) (tw:H->(B->B)) (u:B->B).
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          module r (V',e') /\
          (!g. g IN gens' ==> module_homomorphism r ((V',e'),(V',e')) (op' g))
            /\
          (!g g' x. g IN gens' /\ g' IN gens' /\ x IN group_carrier V'
                    ==> op' g (op' g' x) = op' g' (op' g x)) /\
          module_homomorphism r ((V,e),(V',e')) w /\
          (!g. g IN gens'
               ==> tw g IN
                   ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens
                     op)) /\
          (!g x. g IN gens' /\ x IN group_carrier V
                 ==> op' g (w x) = w (tw g x)) /\
          u IN ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
          ==> (!g x. g IN gens' /\ x IN group_carrier V
                     ==> RESTRICTION (group_carrier V') (op' g) (w (u x)) =
                         w (u (tw g x))) /\
              (!c x. c IN ring_carrier r /\ x IN group_carrier V
                     ==> RESTRICTION (group_carrier V') (e' c) (w (u x)) =
                         w (u (RESTRICTION (group_carrier V) (e c) x))) /\
              (!x. x IN group_carrier V
                   ==> ring_1 (cohcarrier_heckedata_op_subalgebra r (V',e')
                     gens' op') (w (u x)) = w (u (ring_1
                     (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) x)))
                     /\
              (!x. x IN group_carrier V
                   ==> ring_0 (cohcarrier_heckedata_op_subalgebra r (V',e')
                     gens' op') (w (u x)) = w (u (ring_0
                     (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) x)))
                     /\
              (!t s. s IN ring_carrier (cohcarrier_heckedata_op_subalgebra r
                (V,e) gens op) /\
                     (!x. x IN group_carrier V ==> t (w (u x)) = w (u (s x)))
                     ==> !x. x IN group_carrier V
                             ==> ring_neg (cohcarrier_heckedata_op_subalgebra r
                               (V',e') gens' op') t (w (u x)) =
                                 w (u (ring_neg
                                   (cohcarrier_heckedata_op_subalgebra r (V,e)
                                   gens op) s x))) /\
              (!t1 t2 s1 s2.
                  s1 IN ring_carrier (cohcarrier_heckedata_op_subalgebra r (V,e)
                    gens op) /\ s2 IN ring_carrier
                    (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) /\
                  (!x. x IN group_carrier V ==> t1 (w (u x)) = w (u (s1 x))) /\
                  (!x. x IN group_carrier V ==> t2 (w (u x)) = w (u (s2 x)))
                  ==> !x. x IN group_carrier V
                          ==> ring_add (cohcarrier_heckedata_op_subalgebra r
                            (V',e') gens' op') t1 t2 (w (u x)) =
                              w (u (ring_add (cohcarrier_heckedata_op_subalgebra
                                r (V,e) gens op) s1 s2 x))) /\
              (!t1 t2 s1 s2.
                  s1 IN ring_carrier (cohcarrier_heckedata_op_subalgebra r (V,e)
                    gens op) /\ s2 IN ring_carrier
                    (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) /\
                  (!x. x IN group_carrier V ==> t1 (w (u x)) = w (u (s1 x))) /\
                  (!x. x IN group_carrier V ==> t2 (w (u x)) = w (u (s2 x)))
                  ==> !x. x IN group_carrier V
                          ==> ring_mul (cohcarrier_heckedata_op_subalgebra r
                            (V',e') gens' op') t1 t2 (w (u x)) =
                              w (u (ring_mul (cohcarrier_heckedata_op_subalgebra
                                r (V,e) gens op) s1 s2 x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V':C group`; `e':A->C->C`; `gens':H->bool`;
      `op':H->C->C`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier V ==> (w:B->C) x IN group_carrier V') /\
      w (group_id V) = group_id V' /\
      (!x. x IN group_carrier V ==> w (group_inv V x) = group_inv V' (w x)) /\
      (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> w (group_mul V x y) = group_mul V' (w x) (w y)) /\
      (!c x. c IN ring_carrier r /\ x IN group_carrier V
             ==> w ((e:A->B->B) c x) = (e':A->C->C) c (w x))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (r:A ring) ((V,e),(V',e')) (w:B->C)` THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier V ==> (u:B->B) x IN group_carrier V) /\
      u (group_id V) = group_id V /\
      (!x. x IN group_carrier V ==> u (group_inv V x) = group_inv V (u x)) /\
      (!x y. x IN group_carrier V /\ y IN group_carrier V
             ==> u (group_mul V x y) = group_mul V (u x) (u y)) /\
      (!c x. c IN ring_carrier r /\ x IN group_carrier V
             ==> u ((e:A->B->B) c x) = e c (u x))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `module_homomorphism (r:A ring) ((V,e),(V,e)) (u:B->B)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(tw:H->B->B) g (u x) = u (tw g x)` ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e) gens
             (op:G->B->B)`; `(tw:H->B->B) g`; `u:B->B`] RING_MUL_SYM) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
        ASM_REWRITE_TAC[RESTRICTION];
        ASM_SIMP_TAC[RESTRICTION]];
      ASM_SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[RESTRICTION];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]]) in
  let mc485_rr = RING_RULE
   `!(R:X ring) u a b.
       u IN ring_carrier R /\ a IN ring_carrier R /\ b IN ring_carrier R /\
       ring_mul R u u = u
       ==> ring_mul R u (ring_mul R a b) =
           ring_mul R (ring_mul R u a) (ring_mul R u b)` in
  let mc485_lift = prove
   (`!(TT:X ring) (TT':Y ring) (k:K ring) (R:Y->X->bool) (u:X) (pk:X->K).
          u IN ring_carrier TT /\ ring_mul TT u u = u /\
          ring_homomorphism (ihara_corner_ring TT u,k) pk /\
          (!t. t IN ring_carrier TT' ==> ?s. s IN ring_carrier TT /\ R t s) /\
          (!t s1 s2. t IN ring_carrier TT' /\ s1 IN ring_carrier TT /\
                     s2 IN ring_carrier TT /\ R t s1 /\ R t s2
                     ==> ring_mul TT u s1 = ring_mul TT u s2) /\
          R (ring_0 TT') (ring_0 TT) /\ R (ring_1 TT') (ring_1 TT) /\
          (!t s. t IN ring_carrier TT' /\ s IN ring_carrier TT /\ R t s
                 ==> R (ring_neg TT' t) (ring_neg TT s)) /\
          (!t1 t2 s1 s2. t1 IN ring_carrier TT' /\ t2 IN ring_carrier TT' /\
                         s1 IN ring_carrier TT /\ s2 IN ring_carrier TT /\
                         R t1 s1 /\ R t2 s2
                         ==> R (ring_add TT' t1 t2) (ring_add TT s1 s2) /\
                             R (ring_mul TT' t1 t2) (ring_mul TT s1 s2))
          ==> ?chi. ring_homomorphism (TT',k) chi /\
                    !t s. t IN ring_carrier TT' /\ s IN ring_carrier TT /\ R t s
                          ==> chi t = pk (ring_mul TT u s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?S. !t. t IN ring_carrier TT'
              ==> (S:Y->X) t IN ring_carrier TT /\ R t (S t)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t s. t IN ring_carrier TT' /\ s IN ring_carrier TT /\ R t s
            ==> ring_mul TT u ((S:Y->X) t) = ring_mul TT u s`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `t:Y` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`TT:X ring`; `u:X`] IHARA_CORNER_RING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT DISCH_TAC THEN
    EXISTS_TAC `\t. (pk:X->K) (ring_mul TT u ((S:Y->X) t))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; IMP_CONJ;
                RIGHT_FORALL_IMP_THM] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `ring_mul TT u ((S:Y->X) (ring_0 TT')) = ring_mul TT u (ring_0 TT)`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0];
        ASM_SIMP_TAC[RING_MUL_RZERO]];
      SUBGOAL_THEN
       `ring_mul TT u ((S:Y->X) (ring_1 TT')) = ring_mul TT u (ring_1 TT)`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1];
        ASM_SIMP_TAC[RING_MUL_RID]];
      X_GEN_TAC `t:Y` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul TT u ((S:Y->X) (ring_neg TT' t)) =
        ring_mul TT u (ring_neg TT (S t))`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG];
        ASM_SIMP_TAC[RING_MUL_RNEG]];
      X_GEN_TAC `t1:Y` THEN DISCH_TAC THEN X_GEN_TAC `t2:Y` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul TT u ((S:Y->X) (ring_add TT' t1 t2)) =
        ring_mul TT u (ring_add TT (S t1) (S t2))`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD];
        ASM_SIMP_TAC[RING_ADD_LDISTRIB]];
      X_GEN_TAC `t1:Y` THEN DISCH_TAC THEN X_GEN_TAC `t2:Y` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul TT u ((S:Y->X) (ring_mul TT' t1 t2)) =
        ring_mul TT u (ring_mul TT (S t1) (S t2))`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[mc485_rr; RING_MUL]]]) in
  prove
   (`!(r:A ring) m (V:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
     (V':C group) (e':A->C->C) (gens':H->bool) (op':H->C->C)
     (k:K ring) (alg:A->K) (thetabar':H->K) n (ee:num->(B->B))
     (mb:num->(B->B)->bool) i (pk:(B->B)->K) (w:B->C) (tw:H->(B->B)).
          noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          module r (V',e') /\ finitely_generated_module r (V',e') /\
          (!g. g IN gens' ==> module_homomorphism r ((V',e'),(V',e')) (op' g))
            /\
          (!g g' x. g IN gens' /\ g' IN gens' /\ x IN group_carrier V'
                    ==> op' g (op' g' x) = op' g' (op' g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          IMAGE alg (ring_carrier r) = ring_carrier k /\
          ihara_idempotent_splitting
           (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) n ee mb /\
          i < n /\
          ring_homomorphism
           (ihara_corner_ring
             (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) (ee i),k) pk
               /\
          (!c. c IN ring_carrier r
               ==> pk (ring_mul (cohcarrier_heckedata_op_subalgebra r (V,e) gens
                 op)
                        (ee i) (RESTRICTION (group_carrier V) (e c))) = alg c)
                          /\
          module_homomorphism r ((V,e),(V',e')) w /\
          (!g. g IN gens'
               ==> tw g IN
                   ring_carrier(cohcarrier_heckedata_op_subalgebra r (V,e) gens
                     op) /\
                   (!x. x IN group_carrier V ==> op' g (w x) = w (tw g x)) /\
                   pk (ring_mul (cohcarrier_heckedata_op_subalgebra r (V,e) gens
                     op)
                         (ee i) (tw g)) = thetabar' g) /\
          (!x. x IN ihara_corner_submodule (V,I) (ee i) /\ w x = group_id V'
               ==> x = group_id V)
          ==> ?n' (ee':num->(C->C)) (mb':num->(C->C)->bool) i' (pk':(C->C)->K).
                ihara_idempotent_splitting
                 (cohcarrier_heckedata_op_subalgebra r (V',e') gens' op')
                 n' ee' mb' /\
                i' < n' /\
                ring_homomorphism
                 (ihara_corner_ring
                   (cohcarrier_heckedata_op_subalgebra r (V',e') gens' op')
                   (ee' i'),k) pk' /\
                (!c. c IN ring_carrier r
                     ==> pk' (ring_mul
                               (cohcarrier_heckedata_op_subalgebra r (V',e')
                                  gens' op')
                               (ee' i') (RESTRICTION (group_carrier V') (e' c)))
                                 =
                         alg c) /\
                (!g. g IN gens'
                     ==> pk' (ring_mul
                               (cohcarrier_heckedata_op_subalgebra r (V',e')
                                  gens' op')
                               (ee' i') (RESTRICTION (group_carrier V') (op'
                                 g))) =
                         thetabar' g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[FORALL_AND_THM; RIGHT_IMP_FORALL_THM; IMP_IMP;
                   TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] o
      check (fun th -> free_in `tw:H->B->B` (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o CONJUNCT1 o
      GEN_REWRITE_RULE I [ihara_idempotent_splitting] o
      check (fun th -> free_in `ee:num->B->B` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o funpow 5 CONJUNCT2)
      THEN
    MP_TAC(ISPECL [`r:A ring`; `V':C group`; `e':A->C->C`; `gens':H->bool`;
      `op':H->C->C`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o funpow 5 CONJUNCT2)
      THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`;
      `V':C group`; `e':A->C->C`; `gens':H->bool`; `op':H->C->C`; `w:B->C`;
      `tw:H->B->B`; `(ee:num->B->B) i`] mc485_ex) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
      `op:G->B->B`;
      `V':C group`; `e':A->C->C`; `gens':H->bool`; `op':H->C->C`; `w:B->C`;
      `tw:H->B->B`; `(ee:num->B->B) i`] mc485_cl) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `V':C group`; `e':A->C->C`;
      `gens':H->bool`; `op':H->C->C`] COHCARRIER_HECKEDATA_IDEMPOTENT_SPLITTING)
        THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n':num` (X_CHOOSE_THEN `ee':num->C->C`
      (X_CHOOSE_TAC `mb':num->(C->C)->bool`))) THEN
    MP_TAC(ISPECL [`cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e) gens
      (op:G->B->B)`; `cohcarrier_heckedata_op_subalgebra (r:A ring) (V',e')
      gens' (op':H->C->C)`; `k:K ring`;
      `\(t:C->C) (s:B->B). !x. x IN group_carrier V
                       ==> t ((w:B->C) ((ee:num->B->B) i x)) = w (ee i (s x))`;
      `(ee:num->B->B) i`; `pk:(B->B)->K`] mc485_lift) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
      FIRST [MATCH_MP_TAC mc485_un THEN
             MAP_EVERY EXISTS_TAC [`V':C group`; `e':A->C->C`; `w:B->C`] THEN
             ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
             FIRST_X_ASSUM(fun th ->
               MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] th) THEN
               ASM_REWRITE_TAC[] THEN NO_TAC);
             ASM_MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `chi:(C->C)->K` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`cohcarrier_heckedata_op_subalgebra (r:A ring) (V',e') gens'
      (op':H->C->C)`; `n':num`; `ee':num->C->C`;
      `mb':num->(C->C)->bool`; `k:K ring`; `chi:(C->C)->K`] mc484_cpt) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC)
      THEN
    FIRST_ASSUM(MP_TAC o SPEC `i':num` o CONJUNCT1 o
      GEN_REWRITE_RULE I [ihara_idempotent_splitting] o
      check (fun th -> free_in `ee':num->C->C` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`n':num`; `ee':num->C->C`; `mb':num->(C->C)->bool`;
      `i':num`; `chi:(C->C)->K`] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(cohcarrier_heckedata_op_subalgebra (r:A ring)
       (V',e') gens' (op':H->C->C))
          ==> (chi:(C->C)->K) (ring_mul (cohcarrier_heckedata_op_subalgebra (r:A
            ring) (V',e') gens' (op':H->C->C)) (ee' (i':num)) y) = chi y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`cohcarrier_heckedata_op_subalgebra (r:A ring) (V',e')
        gens' (op':H->C->C)`; `k:K ring`; `chi:(C->C)->K`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC RING_MUL_LID THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
       TRANS_TAC EQ_TRANS `(chi:(C->C)->K) (RESTRICTION (group_carrier V')
         ((e':A->C->C) c))` THEN
       CONJ_TAC THENL
        [ASM_SIMP_TAC[];
         TRANS_TAC EQ_TRANS `(pk:(B->B)->K) (ring_mul
           (cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e) gens
           (op:G->B->B)) (ee (i:num)) (RESTRICTION (group_carrier V)
           ((e:A->B->B) c)))` THEN
         CONJ_TAC THENL
          [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]];
       X_GEN_TAC `g:H` THEN DISCH_TAC THEN
       TRANS_TAC EQ_TRANS `(chi:(C->C)->K) (RESTRICTION (group_carrier V')
         ((op':H->C->C) g))` THEN
       CONJ_TAC THENL
        [ASM_SIMP_TAC[];
         TRANS_TAC EQ_TRANS `(pk:(B->B)->K) (ring_mul
           (cohcarrier_heckedata_op_subalgebra (r:A ring) (V,e) gens
           (op:G->B->B)) (ee (i:num)) ((tw:H->B->B) g))` THEN
         CONJ_TAC THENL
          [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]]]);;

(* ========================================================================= *)
(* COHCARRIER_IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_SQ_PRIME:                *)
(*                                                                           *)
(* Form: as COHCARRIER_IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_PRIME_DVD at    *)
(* the level N q^2 for a prime q not dividing N with q in S, with the three  *)
(* level relations for d = 1, q and q^2; the injectivity hypothesis is on q  *)
(* i_deg 1 - i_deg q o T_q + i_deg q^2 (group_div, then group_mul); the      *)
(* premise l | N q^2 of the U eigenvalue hypothesis follows from l | N and   *)
(* is dropped.                                                               *)
(*                                                                           *)
(* Local helpers (proof-internal lemmas): the generators at level N q^2      *)
(* against level N, the level-raising map as a module homomorphism, T_q at   *)
(* level N q^2 kills it (through COHCARRIER_HECKE_T_COMB_EQ_ZERO), it        *)
(* commutes with T_l for l <> q, and the statement over any module (V,e)     *)
(* proved through                                                            *)
(* COHCARRIER_HECKEDATA_EXISTS_CORNER_OF_INTERTWINING_INJECTIVE.             *)
(* ========================================================================= *)

let COHCARRIER_IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_SQ_PRIME = prove
 (`!(r:R ring) (m:R->bool) (k:K ring) (kappa:R->K) N q (S:num->bool)
  (thetabar:num+int->K) (thetabar':num+int->K)
  n (es:num->(int^2^2->R)->(int^2^2->R)) ms i0 pik.
~(N = 0) /\ prime q /\ ~(q divides N) /\ q IN S /\
local_ring r /\ noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m
  /\
cohcarrier_level_le N (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
  N))) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
cohcarrier_level_le N (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
  N))) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
cohcarrier_level_le N (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
  N))) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2) /\
field k /\ ring_homomorphism(r,k) kappa /\ IMAGE kappa (ring_carrier r) =
  ring_carrier k /\
(!g g' x. g IN cohcarrier_gens N S /\ g' IN cohcarrier_gens N S /\ x IN
  group_carrier(FST (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
  N))) (ring_module r))) ==> (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r)) g
  ((cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module r)) g' x) = (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r)) g'
  ((cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module r)) g x)) /\
(!g g' x. g IN cohcarrier_gens (N * q EXP 2) S /\ g' IN cohcarrier_gens (N * q
  EXP 2) S /\ x IN group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r)))
  ==> (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r)) g
  ((cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r))
  g' x) = (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r))
  g' ((cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r)) g
  x)) /\
(!l. prime l /\ ~(l IN S) /\ ~(l divides N * q EXP 2) ==> thetabar'(INL l) =
  thetabar(INL l)) /\
(!l. prime l /\ l divides N ==> thetabar'(INL l) = thetabar(INL l)) /\
thetabar'(INL q) = ring_0 k /\
(!d. d IN (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) ==>
  thetabar'(INR d) = ring_1 k) /\
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1
  N (group_carrier(unit_group(integer_mod_ring N))) (ring_module r))
  (cohcarrier_gens N S) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r))) n es ms /\
  i0 < n /\
ring_homomorphism(ihara_corner_ring (cohcarrier_heckedata_op_subalgebra r
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (ring_module
  r)) (cohcarrier_gens N S) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r))) (es i0),k)
  pik /\
(!c. c IN ring_carrier r ==> pik(ring_mul (cohcarrier_heckedata_op_subalgebra r
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (ring_module
  r)) (cohcarrier_gens N S) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r))) (es i0)
  (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r)))) (SND
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (ring_module
  r)) c))) = kappa c) /\
(!g. g IN cohcarrier_gens N S ==> pik(ring_mul
  (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r))
  (cohcarrier_gens N S) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r))) (es i0)
  (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r))))
  ((cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module r)) g))) = thetabar g) /\
(!phi. phi IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module r)))) /\
       group_mul (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (ring_module r))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (ring_module r))) (SND (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (ring_module r)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 phi))
         (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
         (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) q
         (ring_module r) phi))) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
         phi) = group_id (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (ring_module r)))
       ==> phi = group_id (FST (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (ring_module r))))
==> ?n' (es':num->(int^2^2->R)->(int^2^2->R)) ms' i0' pik'.
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1
  (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
  (ring_module r)) (cohcarrier_gens (N * q EXP 2) S) (cohcarrier_op_family (N *
  q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
  (ring_module r))) n' es' ms' /\ i0' < n' /\
ring_homomorphism(ihara_corner_ring (cohcarrier_heckedata_op_subalgebra r
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
  EXP 2)))) (ring_module r)) (cohcarrier_gens (N * q EXP 2) S)
  (cohcarrier_op_family (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
  (N * q EXP 2)))) (ring_module r))) (es' i0'),k) pik' /\
(!c. c IN ring_carrier r ==> pik'(ring_mul (cohcarrier_heckedata_op_subalgebra r
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
  EXP 2)))) (ring_module r)) (cohcarrier_gens (N * q EXP 2) S)
  (cohcarrier_op_family (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
  (N * q EXP 2)))) (ring_module r))) (es' i0') (RESTRICTION (group_carrier(FST
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q
  EXP 2)))) (ring_module r)))) (SND (cohcarrier_h1 (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r))
  c))) = kappa c) /\
(!g. g IN cohcarrier_gens (N * q EXP 2) S ==> pik'(ring_mul
  (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r))
  (cohcarrier_gens (N * q EXP 2) S) (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r)))
  (es' i0') (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r))))
  ((cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module r))
  g))) = thetabar' g)`,
  let mc486_gens2 = prove
   (`!N q (S:num->bool) l.
       prime q /\ INL l IN cohcarrier_gens (N * q EXP 2) S /\ ~(l = q)
       ==> INL l IN cohcarrier_gens N S /\ prime l /\
           (~(l IN S) /\ ~(l divides N * q EXP 2) \/ l divides N)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; injectivity "sum";
                distinctness "sum"] THEN
    REWRITE_TAC[TAUT `(p /\ (l:num) = m) <=> (l = m /\ p)`; UNWIND_THM1] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[DIVIDES_RMUL];
      SUBGOAL_THEN `(l:num) divides N` (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`l:num`; `N:num`; `q EXP 2`] PRIME_DIVPROD) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME]])
        in
  let mc486_w2hom = prove
   (`!(r:R ring) (V:B group) (e:R->B->B) N q.
       ~(N = 0) /\ prime q /\
       cohcarrier_level_le N (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring N)))
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
       cohcarrier_level_le N (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring N)))
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
       cohcarrier_level_le N (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring N)))
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
         /\
       module r (V,e)
       ==> module_homomorphism r (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (V:B
         group,e:R->B->B),cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B)) (\phi. group_mul (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 phi))
         (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
         (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) q
         (V:B group,e:R->B->B) phi))) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
         phi))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((q:num) = 0) /\ ~((q:num) EXP 2 = 0) /\ ~(1 = (0:num))`
      STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `module r (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)) /\
      module r (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
      group,e:R->B->B))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    SUBGOAL_THEN `!d. cohcarrier_level_le N (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring N)))
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d /\ ~(d = 0)
       ==> module_homomorphism r (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (V:B
         group,e:R->B->B),cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B)) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL_GEN THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[o_DEF] MODULE_HOMOMORPHISM_COMPOSE)
      THENL
     [EXISTS_TAC `cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
       group,e:R->B->B)` THEN REWRITE_TAC[ETA_AX] THEN
       ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; RING_OF_NUM];
      EXISTS_TAC `cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
        N))) (V:B group,e:R->B->B)` THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[COHCARRIER_HECKE_T_HOMOMORPHISM; CARRIER_SUBGROUP_OF]]) in
  let mc486_w2uq = prove
   (`!(r:R ring) (V:B group) (e:R->B->B) N q (x:int^2^2->B).
       ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (V,e) /\
       x IN group_carrier(FST (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
       ==> cohcarrier_hecke_t (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q (V,e)
         (group_mul (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 x))
         (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
         (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) q
         (V:B group,e:R->B->B) x))) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
         x)) =
           group_id (FST (cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
             group,e:R->B->B)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `N * q EXP 2 = (N * q) * q` SUBST1_TAC THENL
     [CONV_TAC NUM_RING; ALL_TAC] THEN
    REWRITE_TAC[EXP_2] THEN
    SUBGOAL_THEN `~((N:num) * q = 0) /\ ~((q:num) = 0) /\ ~(0 = (q:num))`
      STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
       ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `q:num`; `V:B group`; `e:R->B->B`;
      `x:int^2^2->B`] COHCARRIER_HECKE_T_COMB_EQ_ZERO) THEN
    ASM_SIMP_TAC[AUXLEVEL_LEVEL_LE_TOP; GSYM COHCARRIER_I_DEG_COMP;
      MULT_CLAUSES; ARITH_EQ]) in
  let mc486_w2tl = prove
   (`!(r:R ring) (V:B group) (e:R->B->B) N q (S:num->bool) l (x:int^2^2->B).
       ~(N = 0) /\ prime q /\
       cohcarrier_level_le N (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring N)))
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
       cohcarrier_level_le N (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring N)))
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
       cohcarrier_level_le N (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring N)))
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
         /\
       module r (V,e) /\
       INL l IN cohcarrier_gens (N * q EXP 2) S /\ ~(l = q) /\
       x IN group_carrier(FST (cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
       ==> cohcarrier_hecke_t (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) l (V,e)
         (group_mul (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
         group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 x))
         (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
         (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) q
         (V:B group,e:R->B->B) x))) (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
         x)) =
           group_mul (FST (cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
             group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
             group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
             group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
             N))) l (V,e) x))) (cohcarrier_i_deg (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
             (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
             N))) q (V:B group,e:R->B->B) (cohcarrier_hecke_t N
             (group_carrier(unit_group(integer_mod_ring N))) l (V,e) x))))
             (cohcarrier_i_deg (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP
             2) (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
             N))) l (V,e) x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`; `S:num->bool`; `l:num`] mc486_gens2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)) THEN
    SUBGOAL_THEN `~((q:num) = 0) /\ ~((q:num) EXP 2 = 0) /\ ~((l:num) = 0) /\
                  coprime(l,q) /\ coprime(l,1) /\ coprime(l,q EXP 2)`
                    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; EXP_EQ_0; DISTINCT_PRIME_COPRIME; COPRIME_1;
       COPRIME_REXP];
      ALL_TAC] THEN
    SUBGOAL_THEN `module r (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)) /\
      module r (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
      group,e:R->B->B))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!d f. (d = 1 \/ d = q \/ d = q EXP 2) /\ f IN group_carrier(FST
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
       group,e:R->B->B)))
            ==> cohcarrier_hecke_t (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) l
              (V,e)
                  (cohcarrier_i_deg (N * q EXP 2)
                    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                    d f) =
                cohcarrier_i_deg (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d
                  (cohcarrier_hecke_t N
                  (group_carrier(unit_group(integer_mod_ring N))) l (V,e) f) /\
                cohcarrier_i_deg (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d
                  f IN group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (V:B group,e:R->B->B)))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dc")
       ASSUME_TAC) THEN
      SUBGOAL_THEN `cohcarrier_level_le N (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring N)))
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d /\ ~(d =
        0) /\
                    coprime(l,d)` STRIP_ASSUME_TAC THENL
       [REMOVE_THEN "dc" (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
        ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_CASES_TAC `(l:num) divides N` THENL
         [MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_DVD;
          MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME] THEN
        EXISTS_TAC `r:R ring` THEN
        ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ASM_MESON_TAC[];
        MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q EXP 2`;
          `(group_carrier(unit_group(integer_mod_ring N)))`;
          `(group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))`;
          `d:num`;
          `V:B group`; `e:R->B->B`] COHCARRIER_I_DEG_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
        DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. f IN group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
          ==> cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
            N))) q (V,e) f IN group_carrier(FST (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B))) /\
              cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) l (V,e) f IN group_carrier(FST (cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (V:B
                group,e:R->B->B))) /\
              cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) l (V,e) (cohcarrier_hecke_t N
                (group_carrier(unit_group(integer_mod_ring N))) q (V,e) f) =
              cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) q (V,e) (cohcarrier_hecke_t N
                (group_carrier(unit_group(integer_mod_ring N))) l (V,e) f)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [MP_TAC(ISPECL [`r:R ring`; `N:num`;
         `(group_carrier(unit_group(integer_mod_ring N)))`; `q:num`; `V:B
         group`; `e:R->B->B`]
          COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
        DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`r:R ring`; `N:num`;
          `(group_carrier(unit_group(integer_mod_ring N)))`; `l:num`; `V:B
          group`; `e:R->B->B`]
          COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
        DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_SIMP_TAC[];
        MATCH_MP_TAC COHCARRIER_HECKE_T_COMM_OF_PRIME THEN EXISTS_TAC `r:R ring`
          THEN
        ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c y. c IN ring_carrier r /\ y IN group_carrier(FST (cohcarrier_h1 (N * q
       EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
       group,e:R->B->B)))
            ==> SND (cohcarrier_h1 (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
              group,e:R->B->B)) c y IN group_carrier(FST (cohcarrier_h1 (N * q
              EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              (V:B group,e:R->B->B)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B)`; `c:R`] MODULE_HOMOMORPHISM_SCALAR_GEN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `N * q EXP 2`;
      `(group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))`; `l:num`;
      `V:B group`; `e:R->B->B`]
      COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_PAIR_FACTS) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_PAIR_MUL) THEN
    SUBGOAL_THEN
     `cohcarrier_i_deg (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
       (N * q EXP 2)))) 1 x IN group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
       group,e:R->B->B))) /\
      cohcarrier_i_deg (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
        (N * q EXP 2)))) q (cohcarrier_hecke_t N
        (group_carrier(unit_group(integer_mod_ring N))) q (V,e) x) IN
      group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B))) /\
      cohcarrier_i_deg (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
        (N * q EXP 2)))) (q EXP 2) x IN group_carrier(FST (cohcarrier_h1 (N * q
        EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B)))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `SND (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
      group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 x) IN
      group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B)))` ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM];
        ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; RING_OF_NUM; ARITH_EQ]) in
  let MC487_G2 = prove
   (`!(r:R ring) (V:B group) (e:R->B->B) (m:R->bool) (k:K ring) (kappa:R->K) N q
     (S:num->bool)
    (thetabar:num+int->K) (thetabar':num+int->K)
    n (es:num->(int^2^2->B)->(int^2^2->B)) ms i0 pik.
  ~(N = 0) /\ prime q /\ ~(q divides N) /\ q IN S /\
  local_ring r /\ noetherian_ring r /\ maximal_ideal r m /\ adically_complete r
    m /\
  module r (V,e) /\ finitely_generated_module r (V,e) /\
  cohcarrier_level_le N (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
    N))) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
  cohcarrier_level_le N (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
    N))) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
  cohcarrier_level_le N (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
    N))) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
    /\
  field k /\ ring_homomorphism(r,k) kappa /\ IMAGE kappa (ring_carrier r) =
    ring_carrier k /\
  (!g g' x. g IN cohcarrier_gens N S /\ g' IN cohcarrier_gens N S /\ x IN
    group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))) ==>
    (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N))) (V:B
    group,e:R->B->B)) g ((cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)) g' x)
    = (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
    (V:B group,e:R->B->B)) g' ((cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)) g x))
    /\
  (!g g' x. g IN cohcarrier_gens (N * q EXP 2) S /\ g' IN cohcarrier_gens (N * q
    EXP 2) S /\ x IN group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B))) ==> (cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B)) g ((cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B)) g' x) = (cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B)) g' ((cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B)) g x)) /\
  (!l. prime l /\ ~(l IN S) /\ ~(l divides N * q EXP 2) ==> thetabar'(INL l) =
    thetabar(INL l)) /\
  (!l. prime l /\ l divides N ==> thetabar'(INL l) = thetabar(INL l)) /\
  thetabar'(INL q) = ring_0 k /\
  (!d. d IN (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) ==>
    thetabar'(INR d) = ring_1 k) /\
  ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra r
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
    group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))) n es
    ms /\ i0 < n /\
  ring_homomorphism(ihara_corner_ring (cohcarrier_heckedata_op_subalgebra r
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
    group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))) (es
    i0),k) pik /\
  (!c. c IN ring_carrier r ==> pik(ring_mul (cohcarrier_heckedata_op_subalgebra
    r (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
    group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))) (es
    i0) (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))))
    (SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
    group,e:R->B->B)) c))) = kappa c) /\
  (!g. g IN cohcarrier_gens N S ==> pik(ring_mul
    (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))
    (cohcarrier_gens N S) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))) (es
    i0) (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))))
    ((cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
    (V:B group,e:R->B->B)) g))) = thetabar g) /\
  (!phi. phi IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))) /\
         group_mul (FST (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
           group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
           group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
           group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 phi))
           (cohcarrier_i_deg (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q
           (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
           q (V:B group,e:R->B->B) phi))) (cohcarrier_i_deg (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
           phi) = group_id (FST (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
           group,e:R->B->B)))
         ==> phi = group_id (FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (V:B
           group,e:R->B->B))))
  ==> ?n' (es':num->(int^2^2->B)->(int^2^2->B)) ms' i0' pik'.
  ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra r
    (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N *
    q EXP 2)))) (V:B group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) S)
    (cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B))) n' es' ms' /\ i0' < n' /\
  ring_homomorphism(ihara_corner_ring (cohcarrier_heckedata_op_subalgebra r
    (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N *
    q EXP 2)))) (V:B group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) S)
    (cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B))) (es' i0'),k) pik' /\
  (!c. c IN ring_carrier r ==> pik'(ring_mul (cohcarrier_heckedata_op_subalgebra
    r (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N
    * q EXP 2)))) (V:B group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) S)
    (cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B))) (es' i0') (RESTRICTION (group_carrier(FST (cohcarrier_h1
    (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
    (V:B group,e:R->B->B)))) (SND (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B)) c))) = kappa c) /\
  (!g. g IN cohcarrier_gens (N * q EXP 2) S ==> pik'(ring_mul
    (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) S) (cohcarrier_op_family (N
    * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B))) (es' i0') (RESTRICTION (group_carrier(FST (cohcarrier_h1
    (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
    (V:B group,e:R->B->B)))) ((cohcarrier_op_family (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
    group,e:R->B->B)) g))) = thetabar' g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "kinj") THEN
    SUBGOAL_THEN `~((N:num) * q EXP 2 = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MULT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `module r (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)) /\
      module r (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
      group,e:R->B->B))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    SUBGOAL_THEN `finitely_generated_module r (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
      group,e:R->B->B))` ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_H1_FINITELY_GENERATED THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!g. g IN cohcarrier_gens N S ==> module_homomorphism r (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B
       group,e:R->B->B),cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))
       (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
       (V:B group,e:R->B->B) g)) /\
      (!g. g IN cohcarrier_gens (N * q EXP 2) S ==> module_homomorphism r
        (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
        (N * q EXP 2)))) (V:B group,e:R->B->B),cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B)) (cohcarrier_op_family (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B) g))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC
       COHCARRIER_OP_FAMILY_MODULE_HOMOMORPHISM THEN
      EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(es:num->(int^2^2->B)->(int^2^2->B)) i0 IN ring_carrier
       (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))
       (cohcarrier_gens N S) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
       /\ ring_mul (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))
       (cohcarrier_gens N S) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
       ((es:num->(int^2^2->B)->(int^2^2->B)) i0)
       ((es:num->(int^2^2->B)->(int^2^2->B)) i0) =
       (es:num->(int^2^2->B)->(int^2^2->B)) i0`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ihara_idempotent_splitting]) THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(pik:((int^2^2->B)->(int^2^2->B))->K) (ring_0
      (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))
      (cohcarrier_gens N S) (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))) =
      ring_0 (k:K ring) /\ (pik:((int^2^2->B)->(int^2^2->B))->K)
      ((es:num->(int^2^2->B)->(int^2^2->B)) i0) = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))
       (cohcarrier_gens N S) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))`;
       `(es:num->(int^2^2->B)->(int^2^2->B)) i0`] IHARA_CORNER_RING) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ihara_corner_ring (cohcarrier_heckedata_op_subalgebra r
        (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
        group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
        ((es:num->(int^2^2->B)->(int^2^2->B)) i0)`; `k:K ring`;
        `(pik:((int^2^2->B)->(int^2^2->B))->K)`]
        RING_HOMOMORPHISM_0) THEN
      MP_TAC(ISPECL [`ihara_corner_ring (cohcarrier_heckedata_op_subalgebra r
        (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
        group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
        ((es:num->(int^2^2->B)->(int^2^2->B)) i0)`; `k:K ring`;
        `(pik:((int^2^2->B)->(int^2^2->B))->K)`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `(w:(int^2^2->B)->(int^2^2->B)) = \phi:int^2^2->B. group_mul (FST
      (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N
      * q EXP 2)))) (V:B group,e:R->B->B))) (group_div (FST (cohcarrier_h1 (N *
      q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
      group,e:R->B->B))) (SND (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
      group,e:R->B->B)) (ring_of_num r q) (cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 phi))
      (cohcarrier_i_deg (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
      (N * q EXP 2)))) q (cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) q (V:B group,e:R->B->B)
      phi))) (cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2)
      phi)` THEN
    ABBREV_TAC `(tw:num+int->((int^2^2->B)->(int^2^2->B))) = \g:num+int. if g =
      INL q then ring_0 (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))
      (cohcarrier_gens N S) (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
      else if ?l:num. g = INL l then RESTRICTION (group_carrier(FST
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
      group,e:R->B->B)))) (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B) g)
      else ring_1 (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))
      (cohcarrier_gens N S) (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))`
      THEN
    SUBGOAL_THEN `module_homomorphism r (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B
      group,e:R->B->B),cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
      group,e:R->B->B)) (w:(int^2^2->B)->(int^2^2->B))` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC mc486_w2hom THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:(int^2^2->B)->(int^2^2->B)) (group_id (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))))
       = group_id (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
       group,e:R->B->B))) /\
      (!x. x IN group_carrier(FST (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
        ==> (w:(int^2^2->B)->(int^2^2->B)) x IN group_carrier(FST (cohcarrier_h1
        (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
        2)))) (V:B group,e:R->B->B))))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN])
       THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)))
          ==> ring_0 (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
            (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B))) x = group_id (FST (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B))) /\ ring_1 (cohcarrier_heckedata_op_subalgebra r
            (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (V:B group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
            (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B))) x = x`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`; `FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))`;
       `SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (V:B group,e:R->B->B))`; `cohcarrier_gens N S`; `cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B)`]
        COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)])
        THEN
      SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!d y. INR d IN cohcarrier_gens (N * q EXP 2) S /\ y IN group_carrier(FST
       (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
       (N * q EXP 2)))) (V:B group,e:R->B->B))) ==> cohcarrier_op_family (N * q
       EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
       group,e:R->B->B) (INR d) y = y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `(N:num) * q EXP 2`; `S:num->bool`; `V:B
        group`; `e:R->B->B`;
        `d:int`] COHCARRIER_OP_FAMILY_DIAMOND_EQ_RING_1) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:R ring`; `FST (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B))`; `SND (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B))`; `cohcarrier_gens (N * q EXP 2) S`;
        `cohcarrier_op_family (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B)`]
        COHCARRIER_HECKEDATA_OP_SUBALGEBRA_STRUCTURE) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      DISCH_THEN(MP_TAC o C AP_THM `y:int^2^2->B`) THEN
        ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN cohcarrier_gens (N * q EXP 2) S
          ==> (tw:num+int->((int^2^2->B)->(int^2^2->B))) g IN ring_carrier
            (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
            (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B))) /\
              (!x. x IN group_carrier(FST (cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (V:B
                group,e:R->B->B)))
                   ==> cohcarrier_op_family (N * q EXP 2)
                     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                     (V:B group,e:R->B->B) g ((w:(int^2^2->B)->(int^2^2->B)) x)
                     = (w:(int^2^2->B)->(int^2^2->B))
                     ((tw:num+int->((int^2^2->B)->(int^2^2->B))) g x)) /\
              (pik:((int^2^2->B)->(int^2^2->B))->K) (ring_mul
                (cohcarrier_heckedata_op_subalgebra r (cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (V:B
                group,e:R->B->B)) (cohcarrier_gens N S) (cohcarrier_op_family N
                (group_carrier(unit_group(integer_mod_ring N))) (V:B
                group,e:R->B->B))) ((es:num->(int^2^2->B)->(int^2^2->B)) i0)
                ((tw:num+int->((int^2^2->B)->(int^2^2->B))) g)) =
                (thetabar':num+int->K) g`
    ASSUME_TAC THENL
     [REMOVE_THEN "kinj" (K ALL_TAC) THEN
      X_GEN_TAC `g:num+int` THEN DISCH_TAC THEN
      ASM_CASES_TAC `g = INL q:num+int` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXPAND_TAC "tw" THEN
         REWRITE_TAC[RING_0] THEN
        ASM_SIMP_TAC[RING_MUL_RZERO] THEN
        X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `?l:num. INL q:num+int = INL l` ASSUME_TAC THENL
         [MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[cohcarrier_op_family; OUTL] THEN
        EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC mc486_w2uq THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `?l:num. g = INL l:num+int` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `l:num` SUBST_ALL_TAC) THEN
        SUBGOAL_THEN `~(l:num = q)` ASSUME_TAC THENL
         [UNDISCH_TAC `~(INL l:num+int = INL q)` THEN REWRITE_TAC[CONTRAPOS_THM]
           THEN
          DISCH_THEN SUBST1_TAC THEN REFL_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`N:num`; `q:num`; `S:num->bool`; `l:num`] mc486_gens2)
          THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          ASSUME_TAC)) THEN
        SUBGOAL_THEN `?l':num. INL l:num+int = INL l'` ASSUME_TAC THENL
         [MESON_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "tw" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL
         [MP_TAC(ISPECL [`r:R ring`; `FST (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (V:B
           group,e:R->B->B))`; `SND (cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (V:B
           group,e:R->B->B))`; `cohcarrier_gens N S`; `cohcarrier_op_family N
           (group_carrier(unit_group(integer_mod_ring N))) (V:B
           group,e:R->B->B)`]
            COHCARRIER_HECKEDATA_OP_ALG_HOM_FACTS) THEN
          REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[]];
          X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[RESTRICTION; cohcarrier_op_family; OUTL] THEN
          EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC mc486_w2tl THEN EXISTS_TAC `S:num->bool` THEN
            ASM_REWRITE_TAC[];
          TRANS_TAC EQ_TRANS `(thetabar:num+int->K) (INL l)` THEN CONJ_TAC THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_CASES_TAC `(l:num) divides N` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `~((l:num) IN S) /\ ~((l:num) divides N * q EXP 2)`
          STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?d:int. (g:num+int) = INR d /\ d IN
         group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))`
      (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THENL
       [UNDISCH_TAC `~(?l:num. g = INL l:num+int)` THEN UNDISCH_TAC `g IN
         cohcarrier_gens (N * q EXP 2) S` THEN
        REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "tw" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[RING_1] THEN
      ASM_SIMP_TAC[RING_MUL_RID] THEN
      X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN IMAGE ((es:num->(int^2^2->B)->(int^2^2->B)) i0)
       (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))))
       /\
          (w:(int^2^2->B)->(int^2^2->B)) x = group_id (FST (cohcarrier_h1 (N * q
            EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
            (V:B group,e:R->B->B))) ==> x = group_id (FST (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (V:B
            group,e:R->B->B)))`
    ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `m:R->bool`; `FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (V:B group,e:R->B->B))`;
      `SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N))) (V:B
      group,e:R->B->B))`; `cohcarrier_gens N S`;
      `cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
        (V:B group,e:R->B->B)`; `FST (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B))`; `SND (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B))`; `cohcarrier_gens (N * q EXP 2) S`;
        `cohcarrier_op_family (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (V:B
        group,e:R->B->B)`;
      `k:K ring`; `kappa:R->K`; `thetabar':num+int->K`; `n:num`;
        `(es:num->(int^2^2->B)->(int^2^2->B))`;
      `ms:num->((int^2^2->B)->(int^2^2->B))->bool`; `i0:num`;
        `(pik:((int^2^2->B)->(int^2^2->B))->K)`;
        `(w:(int^2^2->B)->(int^2^2->B))`;
        `(tw:num+int->((int^2^2->B)->(int^2^2->B)))`]
      COHCARRIER_HECKEDATA_EXISTS_CORNER_OF_INTERTWINING_INJECTIVE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ihara_corner_submodule; I_THM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(ring_module (r:R ring))`;
    `SND(ring_module (r:R ring))`; `m:R->bool`; `k:K ring`; `kappa:R->K`;
    `N:num`; `q:num`; `S:num->bool`; `thetabar:num+int->K`;
    `thetabar':num+int->K`; `n:num`; `es:num->(int^2^2->R)->(int^2^2->R)`;
    `ms:num->((int^2^2->R)->(int^2^2->R))->bool`; `i0:num`;
    `pik:((int^2^2->R)->(int^2^2->R))->K`] MC487_G2) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE]);;
