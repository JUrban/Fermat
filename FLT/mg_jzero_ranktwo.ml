(* ========================================================================= *)
(* J_0(N) has rational rank two with cyclotomic determinant: where J_0(N)    *)
(* is not the trivial group, its rational Tate module at p has a basis of    *)
(* two elements over its rational Hecke algebra, and a Frobenius element at  *)
(* a prime q that does not divide N p has determinant q in this basis        *)
(* (RATIONAL_RANK_TWO_CYCLOTOMIC_FAMILY).                                    *)
(*                                                                           *)
(* The basis comes down from J_1(N): there the rational Tate module has a    *)
(* basis {b0,b1} over the algebra of the Hecke and diamond operators         *)
(* (RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL of FLT/mg_lat_rank.ml)     *)
(* and the conorm c and the norm n between J_0(N) and J_1(N) (CJ1_DESCENT    *)
(* of FLT/mg_jzero_descent_geo.ml) act on the rational Tate modules:         *)
(* n o c is multiplication by the degree, c o n is a sum of diamond          *)
(* operators, an element of the upper algebra, and c and n carry the         *)
(* generators of each algebra into the other. Then {n b0,n b1} is a basis    *)
(* downstairs                                                                *)
(* (RATIONAL_TATE_MODULE_JZERO_BASIS_PAIR_OF_DESCENT for every such pair of  *)
(* homomorphisms; RATIONAL_TATE_MODULE_JZERO_RANK_TWO_NONTRIVIAL with the    *)
(* conorm and the norm). The determinant is that of                          *)
(* FLT/mg_jzero_coorddet.ml.                                                 *)
(*                                                                           *)
(* General lemmas (no modular curves):                                       *)
(*   MODULE_BASIS_PAIR_OF_COORDINATES, MODULE_BASIS_PAIR_IMP_COORDINATES     *)
(*     two distinct elements are a basis exactly when every element is a     *)
(*     combination of them and only the zero combination is zero;            *)
(*   OPERATOR_SUBALGEBRA_INTERTWINE   a module homomorphism that carries     *)
(*     the generating operators of one operator algebra to elements of       *)
(*     another carries every element;                                        *)
(*   OPERATOR_SUBALGEBRA_BASIS_PAIR_TRANSFER   the transfer of a basis of    *)
(*     two elements along such a pair c, n;                                  *)
(*   RATIONAL_TATE_MODULE_DESCENT, RATIONAL_TATE_MODULE_MAP_IN_CARRIER,      *)
(*   RATIONAL_TATE_MODULE_DESCENT_INJECTIVE   the maps that homomorphisms    *)
(*     c, n with n o c a power map induce on the rational Tate modules;      *)
(*   FINITELY_GENERATED_EXTENSION_OF_FINITE_OVER_SIMPLE   a field that is    *)
(*     finite over a simple extension of a field is finitely generated over  *)
(*     it.                                                                   *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_jzero_ranktwo_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_coorddet.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_rank.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_descent.ml";;

let mg_jzero_ranktwo_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* A variant of prove: the theorem may carry premises, every one of them     *)
(* closed (none does: the descent is a theorem).                             *)

let mg_jzero_ranktwo_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  let th' =
    if t' = t then th else
    try EQ_MP (ALPHA t' t) th
    with Failure _ -> failwith "mg_jzero_ranktwo_prove: wrong theorem" in
  if forall (fun p -> frees p = []) (hyp th') then th'
  else failwith "mg_jzero_ranktwo_prove: a premise is not closed";;

(* ========================================================================= *)
(* A basis of two elements.                                                  *)
(* ========================================================================= *)

let MODULE_BASIS_PAIR_OF_COORDINATES = prove
 (`!r (G:B group) (e:A->B->B) b0 b1.
        module r (G,e) /\ ~(b0 = b1) /\
        b0 IN group_carrier G /\ b1 IN group_carrier G /\
        (!y. y IN group_carrier G
             ==> ?x x'. x IN ring_carrier r /\ x' IN ring_carrier r /\
                        y = group_mul G (e x b0) (e x' b1)) /\
        (!x x'. x IN ring_carrier r /\ x' IN ring_carrier r /\
                group_mul G (e x b0) (e x' b1) = group_id G
                ==> x = ring_0 r /\ x' = ring_0 r)
        ==> module_basis r (G,e) {b0,b1}`,
  REPEAT GEN_TAC THEN INTRO_TAC "md ne i0 i1 sp ind" THEN
  USE_THEN "md" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `(!a x. a IN ring_carrier r /\ x IN group_carrier G
           ==> (e:A->B->B) a x IN group_carrier G) /\
    (!x. x IN group_carrier G ==> (e:A->B->B) (ring_0 r) x = group_id G)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "md" (fun th ->
      REWRITE_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_0_SMUL th]);
    ALL_TAC] THEN
  REWRITE_TAC[module_basis; module_independent] THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `t = {} \/ t = {b0:B} \/ t = {b1} \/ t = {b0,b1}`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_INSERT; NOT_IN_EMPTY]) THENL
     [REMOVE_THEN "ind" (MP_TAC o SPECL [`(c:B->A) b0`; `ring_0 r:A`]) THEN
      UNDISCH_TAC
       `group_sum G {b0:B} (\x. (e:A->B->B) (c x) x) = group_id G` THEN
      ASM_SIMP_TAC[GROUP_SUM_SING; RING_0; GROUP_MUL_RID; GROUP_ID];
      REMOVE_THEN "ind" (MP_TAC o SPECL [`ring_0 r:A`; `(c:B->A) b1`]) THEN
      UNDISCH_TAC
       `group_sum G {b1:B} (\x. (e:A->B->B) (c x) x) = group_id G` THEN
      ASM_SIMP_TAC[GROUP_SUM_SING; RING_0; GROUP_MUL_LID; GROUP_ID];
      REMOVE_THEN "ind" (MP_TAC o SPECL [`(c:B->A) b0`; `(c:B->A) b1`]) THEN
      UNDISCH_TAC
       `group_sum G {b0:B,b1} (\x. (e:A->B->B) (c x) x) = group_id G` THEN
      MP_TAC(ISPECL [`G:B group`; `\x:B. (e:A->B->B) (c x) x`; `b0:B`;
                     `b1:B`] GROUP_SUM_PAIR) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [USE_THEN "md" (fun th -> REWRITE_TAC[MATCH_MP MODULE_SPAN_SUBSET th]);
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REMOVE_THEN "sp" (MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{b0:B,b1}`]
      SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{b0:B,b1}`]
      MODULE_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[]]);;

let MODULE_BASIS_PAIR_IMP_COORDINATES = prove
 (`!r (G:B group) (e:A->B->B) b0 b1.
        module r (G,e) /\ ~(b0 = b1) /\ module_basis r (G,e) {b0,b1}
        ==> b0 IN group_carrier G /\ b1 IN group_carrier G /\
            (!y. y IN group_carrier G
                 ==> ?x x'. x IN ring_carrier r /\ x' IN ring_carrier r /\
                            y = group_mul G (e x b0) (e x' b1)) /\
            (!x x'. x IN ring_carrier r /\ x' IN ring_carrier r /\
                    group_mul G (e x b0) (e x' b1) = group_id G
                    ==> x = ring_0 r /\ x' = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(b0:B) IN group_carrier G /\ b1 IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a z. a IN ring_carrier r /\ z IN group_carrier G
           ==> (e:A->B->B) a z IN group_carrier G) /\
    (!z. z IN group_carrier G ==> (e:A->B->B) (ring_0 r) z = group_id G)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_0_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B->A. c b0 IN ring_carrier r /\ c b1 IN ring_carrier r
             ==> group_sum G {b0,b1} (\z. (e:A->B->B) (c z) z) =
                 group_mul G (e (c b0) b0) (e (c b1) b1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `\z:B. (e:A->B->B) (c z) z`; `b0:B`; `b1:B`]
      GROUP_SUM_PAIR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{b0:B,b1}`; `y:B`]
      MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND; FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                    NOT_IN_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(c:B->A) b0`; `(c:B->A) b1`] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{b0:B,b1}`;
                   `\y:B. if y = b1 then x':A else x`;
                   `\y:B. ring_0 r:A`]
      MODULE_BASIS_COORDINATES_UNIQUE) THEN
    ASM_SIMP_TAC[FST; SND; FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                 NOT_IN_EMPTY; RING_0; GROUP_MUL_LID; GROUP_ID]]);;

(* ========================================================================= *)
(* Operator algebras under an intertwining homomorphism.                     *)
(* ========================================================================= *)

let OPERATOR_SUBALGEBRA_INTERTWINE = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
    (gw:C group) (e':A->C->C) (gens':H->bool) (op':H->C->C) (f:B->C).
     module r (gv,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((gv,e),(gv,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier gv
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     module r (gw,e') /\
     (!gn. gn IN gens'
           ==> module_homomorphism r ((gw,e'),(gw,e')) (op' gn)) /\
     (!gn gn' x. gn IN gens' /\ gn' IN gens' /\ x IN group_carrier gw
                 ==> op' gn (op' gn' x) = op' gn' (op' gn x)) /\
     module_homomorphism r ((gv,e),(gw,e')) f /\
     (!gn. gn IN gens
           ==> ?a'. a' IN ring_carrier
                           (cohcarrier_heckedata_op_subalgebra r (gw,e')
                              gens' op') /\
                    !x. x IN group_carrier gv ==> f (op gn x) = a' (f x))
     ==> !a. a IN ring_carrier
                   (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
             ==> ?a'. a' IN ring_carrier
                             (cohcarrier_heckedata_op_subalgebra r (gw,e')
                                gens' op') /\
                      !x. x IN group_carrier gv ==> f (a x) = a' (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gv:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] OPERATOR_SUBALGEBRA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "av" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `gw:C group`; `e':A->C->C`; `gens':H->bool`;
                 `op':H->C->C`] OPERATOR_SUBALGEBRA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `aw = cohcarrier_heckedata_op_subalgebra (r:A ring) (gw:C group,e')
           (gens':H->bool) op'` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier gv ==> (f:B->C) x IN group_carrier gw) /\
    f (group_id gv) = group_id gw /\
    (!x. x IN group_carrier gv ==> f (group_inv gv x) = group_inv gw (f x)) /\
    (!x y. x IN group_carrier gv /\ y IN group_carrier gv
           ==> f (group_mul gv x y) = group_mul gw (f x) (f y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier gv
           ==> f ((e:A->B->B) a x) = (e':A->C->C) a (f x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r ((gv:B group,e:A->B->B),(gw:C group,e':A->C->C))
                          f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x. s IN ring_carrier
                 (cohcarrier_heckedata_op_subalgebra (r:A ring)
                    (gv:B group,e) (gens:G->bool) op) /\
          x IN group_carrier gv
          ==> s x IN group_carrier gv`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "av" (MP_TAC o SPEC `s:B->B`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier gw) (\x:C. group_id gw) IN ring_carrier aw /\
    RESTRICTION (group_carrier gw) (\x:C. x) IN ring_carrier aw /\
    (!s'. s' IN ring_carrier aw
          ==> RESTRICTION (group_carrier gw) (\x:C. group_inv gw (s' x)) IN
              ring_carrier aw) /\
    (!s' t'. s' IN ring_carrier aw /\ t' IN ring_carrier aw
             ==> RESTRICTION (group_carrier gw)
                   (\x:C. group_mul gw (s' x) (t' x)) IN ring_carrier aw) /\
    (!s' t'. s' IN ring_carrier aw /\ t' IN ring_carrier aw
             ==> RESTRICTION (group_carrier gw) (\x:C. s' (t' x)) IN
                 ring_carrier aw)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `aw:(C->C)ring` RING_0) THEN
    MP_TAC(ISPEC `aw:(C->C)ring` RING_1) THEN
    MP_TAC(ISPEC `aw:(C->C)ring` RING_NEG) THEN
    MP_TAC(ISPEC `aw:(C->C)ring` RING_ADD) THEN
    MP_TAC(ISPEC `aw:(C->C)ring` RING_MUL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OPERATOR_SUBALGEBRA_INDUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `gn:G` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `gn:G` o check (fun th ->
      can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    SIMP_TAC[RESTRICTION];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION (group_carrier (gw:C group)) ((e':A->C->C) c)` THEN
    ASM_SIMP_TAC[RESTRICTION];
    EXISTS_TAC
     `RESTRICTION (group_carrier (gw:C group)) (\x:C. group_id gw)` THEN
    ASM_SIMP_TAC[RESTRICTION];
    EXISTS_TAC `RESTRICTION (group_carrier (gw:C group)) (\x:C. x)` THEN
    ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `s:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s':C->C` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier (gw:C group))
        (\x:C. group_inv gw ((s':C->C) x))` THEN
    ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s':C->C` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `t':C->C` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier (gw:C group))
        (\x:C. group_mul gw ((s':C->C) x) ((t':C->C) x))` THEN
    ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s':C->C` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `t':C->C` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `RESTRICTION (group_carrier (gw:C group))
        (\x:C. (s':C->C) ((t':C->C) x))` THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

let OPERATOR_SUBALGEBRA_BASIS_PAIR_TRANSFER = prove
 (`!(r:A ring) (gv:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
    (gw:C group) (e':A->C->C) (gens':H->bool) (op':H->C->C)
    (c:B->C) (n:C->B) u w b0 b1.
     module r (gv,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((gv,e),(gv,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier gv
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     module r (gw,e') /\
     (!gn. gn IN gens'
           ==> module_homomorphism r ((gw,e'),(gw,e')) (op' gn)) /\
     (!gn gn' x. gn IN gens' /\ gn' IN gens' /\ x IN group_carrier gw
                 ==> op' gn (op' gn' x) = op' gn' (op' gn x)) /\
     module_homomorphism r ((gv,e),(gw,e')) c /\
     module_homomorphism r ((gw,e'),(gv,e)) n /\
     u IN ring_carrier r /\ w IN ring_carrier r /\
     ring_mul r w u = ring_1 r /\
     (!x. x IN group_carrier gv ==> n (c x) = e u x) /\
     (!gn. gn IN gens
           ==> ?a'. a' IN ring_carrier
                           (cohcarrier_heckedata_op_subalgebra r (gw,e')
                              gens' op') /\
                    !x. x IN group_carrier gv ==> c (op gn x) = a' (c x)) /\
     (!gn. gn IN gens'
           ==> ?a. a IN ring_carrier
                         (cohcarrier_heckedata_op_subalgebra r (gv,e)
                            gens op) /\
                   !y. y IN group_carrier gw ==> n (op' gn y) = a (n y)) /\
     (?ee. ee IN ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r (gw,e') gens' op') /\
           !y. y IN group_carrier gw ==> c (n y) = ee y) /\
     ~(b0 = b1) /\
     module_basis (cohcarrier_heckedata_op_subalgebra r (gw,e') gens' op')
                  (gw,(\t y. t y)) {b0,b1} /\
     (?x. x IN group_carrier gv /\ ~(x = group_id gv))
     ==> ~(n b0 = n b1) /\
         module_basis (cohcarrier_heckedata_op_subalgebra r (gv,e) gens op)
                      (gv,(\t y. t y)) {n b0,n b1}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "m1 o1 c1 m2 o2 c2 hc hn hu hw huw nc gc gn ee ne bas nt" THEN
  MP_TAC(ISPECL [`r:A ring`; `gv:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] OPERATOR_SUBALGEBRA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `gw:C group`; `e':A->C->C`; `gens':H->bool`;
                 `op':H->C->C`] OPERATOR_SUBALGEBRA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `gv:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`; `gw:C group`; `e':A->C->C`; `gens':H->bool`;
                 `op':H->C->C`; `c:B->C`] OPERATOR_SUBALGEBRA_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `gw:C group`; `e':A->C->C`; `gens':H->bool`;
                 `op':H->C->C`; `gv:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`; `n:C->B`] OPERATOR_SUBALGEBRA_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `av = cohcarrier_heckedata_op_subalgebra (r:A ring) (gv:B group,e)
           (gens:G->bool) op` THEN
  ABBREV_TAC
   `aw = cohcarrier_heckedata_op_subalgebra (r:A ring) (gw:C group,e')
           (gens':H->bool) op'` THEN
  DISCH_THEN(LABEL_TAC "ln") THEN DISCH_THEN(LABEL_TAC "lc") THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "we" (el 0 l) THEN LABEL_TAC "w0" (el 1 l) THEN
    LABEL_TAC "wm" (el 5 l) THEN LABEL_TAC "wmod" (el 9 l)) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "ve" (el 0 l) THEN LABEL_TAC "v0" (el 1 l) THEN
    LABEL_TAC "v1" (el 2 l) THEN LABEL_TAC "vn" (el 3 l) THEN
    LABEL_TAC "vm" (el 5 l) THEN LABEL_TAC "vs" (el 7 l) THEN
    LABEL_TAC "vmod" (el 9 l)) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier gv ==> (c:B->C) x IN group_carrier gw) /\
    c (group_id gv) = group_id gw /\
    (!x y. x IN group_carrier gv /\ y IN group_carrier gv
           ==> c (group_mul gv x y) = group_mul gw (c x) (c y)) /\
    (!y. y IN group_carrier gw ==> (n:C->B) y IN group_carrier gv) /\
    n (group_id gw) = group_id gv /\
    (!y z. y IN group_carrier gw /\ z IN group_carrier gw
           ==> n (group_mul gw y z) = group_mul gv (n y) (n z))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hc" MP_TAC THEN USE_THEN "hn" MP_TAC THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s x. s IN ring_carrier av /\ x IN group_carrier gv
           ==> (s:B->B) x IN group_carrier gv) /\
    (!t y. t IN ring_carrier aw /\ y IN group_carrier gw
           ==> (t:C->C) y IN group_carrier gw)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [REMOVE_THEN "ve" (MP_TAC o SPEC `s:B->B`);
      REMOVE_THEN "we" (MP_TAC o SPEC `t:C->C`)] THEN
    ASM_REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a x. a IN ring_carrier r /\ x IN group_carrier gv
           ==> (e:A->B->B) a x IN group_carrier gv) /\
    (!a x y. a IN ring_carrier r /\ x IN group_carrier gv /\
             y IN group_carrier gv
             ==> (e:A->B->B) a (group_mul gv x y) =
                 group_mul gv (e a x) (e a y)) /\
    (!a. a IN ring_carrier r ==> (e:A->B->B) a (group_id gv) = group_id gv) /\
    (!x. x IN group_carrier gv ==> (e:A->B->B) w (e u x) = x) /\
    abelian_group gv /\ abelian_group (gw:C group)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "m1" (fun th ->
      REWRITE_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_ID th;
                  MATCH_MP MODULE_IMP_ABELIAN_GROUP th]) THEN
    USE_THEN "m2" (fun th ->
      REWRITE_TAC[MATCH_MP MODULE_IMP_ABELIAN_GROUP th]) THEN
    CONJ_TAC THENL
     [USE_THEN "m1" (MP_TAC o GEN_REWRITE_RULE I [module_def]) THEN
      SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      USE_THEN "m1" (fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th);
                     MATCH_MP MODULE_1_SMUL th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`aw:(C->C)ring`; `gw:C group`; `\(t:C->C) (y:C). t y`;
                 `b0:C`; `b1:C`] MODULE_BASIS_PAIR_IMP_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sp") (LABEL_TAC "ind")))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier gv
        ==> ?s0 s1. s0 IN ring_carrier av /\ s1 IN ring_carrier av /\
                    x = group_mul gv ((s0:B->B) ((n:C->B) b0))
                                     ((s1:B->B) (n b1))`
  (LABEL_TAC "S") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "sp" (MP_TAC o SPEC `(c:B->C) x`) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:C->C` (X_CHOOSE_THEN `t1:C->C`
      STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "ln" (fun th ->
      MP_TAC(SPEC `t1:C->C` th) THEN MP_TAC(SPEC `t0:C->C` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s0:B->B` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:B->B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul av (RESTRICTION (group_carrier gv) ((e:A->B->B) w))
                   (s0:B->B)`;
      `ring_mul av (RESTRICTION (group_carrier gv) ((e:A->B->B) w))
                   (s1:B->B)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "vm" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `group_mul gv ((e:A->B->B) w ((s0:B->B) ((n:C->B) b0)))
                   (e w ((s1:B->B) (n b1))) =
      e w (group_mul gv (s0 (n b0)) (s1 (n b1)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul gv ((s0:B->B) ((n:C->B) b0)) ((s1:B->B) (n b1)) =
      (e:A->B->B) u x`
    SUBST1_TAC THENL
     [REMOVE_THEN "nc" (fun th -> ASM_SIMP_TAC[GSYM th]);
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier gv ==> (e:A->B->B) u (e w x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "m1" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
    SUBGOAL_THEN `ring_mul r (u:A) w = ring_1 r` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    USE_THEN "m1" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s0 s1. s0 IN ring_carrier av /\ s1 IN ring_carrier av /\
            group_mul gv ((s0:B->B) ((n:C->B) b0)) ((s1:B->B) (n b1)) =
            group_id gv
            ==> s0 = ring_0 av /\ s1 = ring_0 av`
  (LABEL_TAC "I") THENL
   [MAP_EVERY X_GEN_TAC [`s0:B->B`; `s1:B->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "eq"))) THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier gw
          ==> (c:B->C) ((s0:B->B) ((n:C->B) y)) = group_id gw /\
              c ((s1:B->B) (n y)) = group_id gw`
    (LABEL_TAC "W") THENL
     [REMOVE_THEN "lc" (fun th ->
        MP_TAC(SPEC `s1:B->B` th) THEN MP_TAC(SPEC `s0:B->B` th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q0:C->C` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `q1:C->C` STRIP_ASSUME_TAC) THEN
      REMOVE_THEN "ee" (X_CHOOSE_THEN `ee:C->C` STRIP_ASSUME_TAC) THEN
      REMOVE_THEN "eq" (fun eqth ->
        SUBGOAL_THEN
         `group_mul gw ((ring_mul aw (q0:C->C) ee) b0)
                       ((ring_mul aw (q1:C->C) ee) b1) = group_id gw`
        ASSUME_TAC THENL
         [USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN
          ASM_SIMP_TAC[RESTRICTION] THEN
          TRANS_TAC EQ_TRANS
           `(c:B->C) (group_mul gv ((s0:B->B) ((n:C->B) b0))
                                   ((s1:B->B) (n b1)))` THEN
          CONJ_TAC THENL
           [ASM_SIMP_TAC[]; REWRITE_TAC[eqth] THEN ASM_REWRITE_TAC[]];
          ALL_TAC]) THEN
      REMOVE_THEN "ind" (MP_TAC o SPECL
       [`ring_mul aw (q0:C->C) ee`; `ring_mul aw (q1:C->C) ee`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN STRIP_TAC THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `y:C` o check
        (fun th -> is_forall(concl th) &&
                   is_eq(snd(dest_forall(concl th)))))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
       `!x. x IN group_carrier gv
            ==> (s0:B->B) x = group_id gv /\ (s1:B->B) x = group_id gv`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        REMOVE_THEN "W" (MP_TAC o SPEC `(c:B->C) ((e:A->B->B) w x)`) THEN
        ASM_SIMP_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2
          (MP_TAC o AP_TERM `(e:A->B->B) w` o AP_TERM `n:C->B`)
          (MP_TAC o AP_TERM `(e:A->B->B) w` o AP_TERM `n:C->B`)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "ve" (fun th ->
        MP_TAC(SPEC `s1:B->B` th) THEN MP_TAC(SPEC `s0:B->B` th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "v0" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier (gv:B group)` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    REMOVE_THEN "I" (MP_TAC o SPECL
     [`ring_1 av:B->B`; `ring_neg av (ring_1 av):B->B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_1];
        SIMP_TAC[RING_NEG; RING_1];
        ASM_SIMP_TAC[RESTRICTION; GROUP_MUL_RINV]];
      REMOVE_THEN "nt" (X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(MP_TAC o C AP_THM `x0:B` o CONJUNCT1) THEN
      ASM_SIMP_TAC[RESTRICTION]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`av:(B->B)ring`; `gv:B group`; `\(t:B->B) (y:B). t y`;
                   `(n:C->B) b0`; `(n:C->B) b1`]
      MODULE_BASIS_PAIR_OF_COORDINATES) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* J_0(M) and J_1(M): the two rational Hecke algebras as operator algebras   *)
(* of their generators (the form in which the transfer of a basis reads      *)
(* them).                                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rational Hecke algebra of J_0(M) is the algebra of the Hecke          *)
(* operators at the primes on the rational Tate module.                      *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_ALGEBRA_JZERO_EQ_OP_SUBALGEBRA = prove
 (`!(k:B ring) (h:real->B) M p.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p
        ==> cohcarrier_heckedata_op_subalgebra (padic_number_field p)
              (rational_tate_module (jzero k h M) p) {l | prime l}
              (\l y n. hecke_operator_along k h M l (y n)) =
            rational_hecke_algebra (jzero k h M) p (hecke_module_bar k h M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:B ring) h M` ASSUME_TAC THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RATIONAL_HECKE_ALGEBRA_EQ_OP_SUBALGEBRA THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_BAR; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN EXISTS_TAC `hecke_gen l` THEN
    ASM_SIMP_TAC[HECKE_MODULE_BAR_HECKE_GEN] THEN
    REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN DISJ1_TAC THEN
    EXISTS_TAC `l:num` THEN
    ASM_SIMP_TAC[GSYM hecke_gen; HECKE_MODULE_BAR_HECKE_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* The rational Hecke algebra of J_1(M) is the algebra of the Hecke and      *)
(* diamond generators on the rational Tate module.                           *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_ALGEBRA_ONE_JONE_EQ_OP_SUBALGEBRA = prove
 (`!(k:B ring) (h:real->B) M p.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p
        ==> cohcarrier_heckedata_op_subalgebra (padic_number_field p)
              (rational_tate_module (jone k h M) p)
              ({INL l | prime l} UNION IMAGE INR (:num))
              (\gn y n. hecke_diamond_gen_bar k h M gn (y n)) =
            rational_hecke_algebra_one (jone k h M) p
              (hecke_module_one_bar k h M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC RATIONAL_HECKE_ALGEBRA_ONE_EQ_OP_SUBALGEBRA THEN
  ASM_SIMP_TAC[JONE_HECKE_MODULE] THEN CONJ_TAC THENL
   [X_GEN_TAC `gn:num+num` THEN DISCH_TAC THEN
    EXISTS_TAC `poly_var integer_ring (gn:num+num)` THEN
    ASM_SIMP_TAC[JONE_HECKE_MODULE_GEN] THEN
    ASM_REWRITE_TAC[hecke_alg_one; POLY_VAR];
    X_GEN_TAC `gn:num+num` THEN DISCH_TAC THEN DISJ1_TAC THEN
    EXISTS_TAC `gn:num+num` THEN ASM_SIMP_TAC[JONE_HECKE_MODULE_GEN]]);;

(* ========================================================================= *)
(* The rational Tate modules under a pair of homomorphisms c, n with n o c   *)
(* a power map; a function field that is finite over a simple extension of   *)
(* the constants is finitely generated; the rational Tate module of a        *)
(* nontrivial J_0(M) is not trivial (the genus is not 0, so there is a point *)
(* of order p, and J_0(M) is divisible).                                     *)
(* ========================================================================= *)

new_type_abbrev("mgjd_cl",
  `:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;

let RATIONAL_TATE_MODULE_DESCENT = prove
 (`!(G0:A group) (G1:B group) p (c:A->B) (n:B->A) e.
     prime p /\ abelian_group G0 /\ abelian_group G1 /\
     group_homomorphism (G0,G1) c /\ group_homomorphism (G1,G0) n /\
     ~(e = 0) /\
     (!x. x IN group_carrier G0 ==> n (c x) = group_pow G0 x e)
     ==> module_homomorphism (padic_number_field p)
          (rational_tate_module G0 p,rational_tate_module G1 p)
          (\y i. c (y i)) /\
         module_homomorphism (padic_number_field p)
          (rational_tate_module G1 p,rational_tate_module G0 p)
          (\y i. n (y i)) /\
         ring_of_num (padic_number_field p) e IN
         ring_carrier (padic_number_field p) /\
         ring_inv (padic_number_field p)
           (ring_of_num (padic_number_field p) e) IN
         ring_carrier (padic_number_field p) /\
         ring_mul (padic_number_field p)
           (ring_inv (padic_number_field p)
              (ring_of_num (padic_number_field p) e))
           (ring_of_num (padic_number_field p) e) =
         ring_1 (padic_number_field p) /\
         (!y. y IN group_carrier (FST (rational_tate_module G0 p))
              ==> (\i. n (c (y i))) =
                  SND (rational_tate_module G0 p)
                      (ring_of_num (padic_number_field p) e) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (padic_number_field p) /\ ring_char (padic_number_field p) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
      ASM_REWRITE_TAC[field_of_fractions] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      MATCH_MP_TAC PADIC_NUMBER_FIELD_CHAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RATIONAL_TATE_MODULE_HOMOMORPHISM; RING_OF_NUM; RING_INV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_LINV THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G0:A group`; `p:num`] MODULE_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[GSYM RING_OF_INT_OF_NUM; MATCH_MP MODULE_OF_INT_SMUL th]) THEN
  REWRITE_TAC[RATIONAL_TATE_MODULE_ZPOW; GROUP_NPOW; FUN_EQ_THM] THEN
  X_GEN_TAC `i:num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC
   `y IN group_carrier (FST (rational_tate_module (G0:A group) p))` THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE]);;

let FINITELY_GENERATED_EXTENSION_OF_FINITE_OVER_SIMPLE = prove
 (`!(k:A ring) (l:B ring) h z.
        field_extension (k,l) h /\ z IN ring_carrier l /\
        finite_extension
         (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l) I
        ==> finitely_generated_extension (k,l) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FINITELY_GENERATED_EXTENSION) THEN
  ASM_REWRITE_TAC[FINITELY_GENERATED_EXTENSION; IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `(z:B) INSERT b0` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    SUBSET_TRANS)) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
    REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM SET_TAC[]]);;

let RATIONAL_TATE_MODULE_JZERO_NONTRIVIAL = prove
 (`!(k:B ring) (h:real->B) M p.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\ prime p /\
        ~(trivial_group (jzero k h M))
        ==> ?y. y IN group_carrier
                      (FST (rational_tate_module (jzero k h M) p)) /\
                ~(y = group_id (FST (rational_tate_module (jzero k h M) p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(curve_genus (k,modular_function_field_bar (k:B ring) h M)
                  (laurent_const k) = 0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(trivial_group (jzero (k:B ring) h M))` THEN
    REWRITE_TAC[jzero] THEN MATCH_MP_TAC CURVE_PIC0_TRIVIAL_GENUS_ZERO THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
                 CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:((1->num)->B)#((1->num)->B)->bool`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITELY_GENERATED_EXTENSION_OF_FINITE_OVER_SIMPLE THEN
    EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
    ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. x IN group_carrier (jzero (k:B ring) h M) /\
        group_pow (jzero k h M) x p = group_id (jzero k h M) /\
        ~(x = group_id (jzero k h M))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `1`]
      JZERO_TORSION_CARD_GENUS) THEN
    ASM_REWRITE_TAC[EXP_1; MULT_CLAUSES; HAS_SIZE] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; TAUT
     `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
    MP_TAC(ISPECL
     [`{y | y IN group_carrier (jzero (k:B ring) h M) /\
            group_pow (jzero k h M) y p = group_id (jzero k h M)}`;
      `{group_id (jzero (k:B ring) h M)}`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    MP_TAC(SPECL [`p:num`;
      `2 * curve_genus (k,modular_function_field_bar (k:B ring) h M)
                       (laurent_const k)`] EXP_EQ_1) THEN
    MP_TAC(SPECL [`p:num`;
      `2 * curve_genus (k,modular_function_field_bar (k:B ring) h M)
                       (laurent_const k)`] EXP_EQ_0) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC
     `~(curve_genus (k,modular_function_field_bar (k:B ring) h M)
                    (laurent_const k) = 0)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (jzero (k:B ring) h M)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      MODULE_HECKE_MODULE_BAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`x:mgjd_cl`;
    `\(a:mgjd_cl) (n:num).
        @z. z IN group_carrier (jzero (k:B ring) h M) /\
            group_pow (jzero k h M) z p = a`] num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->mgjd_cl` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. (y:num->mgjd_cl) n IN group_carrier (jzero (k:B ring) h M) /\
        group_pow (jzero k h M) (y (SUC n)) p = y n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `(!n:num. P n) /\ (!n. P n ==> Q n) ==> !n. P n /\ Q n`) THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`;
                     `(y:num->mgjd_cl) n`] JZERO_DIVISIBLE) THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
      DISCH_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`;
                     `(y:num->mgjd_cl) n`] JZERO_DIVISIBLE) THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `y:num->mgjd_cl` THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE; RATIONAL_TATE_MODULE_MUL_ID] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP_1];
    DISCH_THEN(MP_TAC o C AP_THM `0`) THEN ASM_REWRITE_TAC[]]);;


(* ========================================================================= *)
(* A homomorphism maps the rational Tate module into the rational Tate       *)
(* module, and for homomorphisms c, n with n o c a power map the map that    *)
(* c induces on the rational Tate modules is injective.                      *)
(* ========================================================================= *)

let RATIONAL_TATE_MODULE_MAP_IN_CARRIER = prove
 (`!(G:A group) (G':B group) p (f:A->B) y.
     prime p /\ abelian_group G /\ abelian_group G' /\
     group_homomorphism (G,G') f /\
     y IN group_carrier (FST (rational_tate_module G p))
     ==> (\i. f (y i)) IN group_carrier (FST (rational_tate_module G' p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `p:num`; `f:A->B`]
    RATIONAL_TATE_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o BINOP_CONV)
   [GSYM PAIR] THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let RATIONAL_TATE_MODULE_DESCENT_INJECTIVE = prove
 (`!(G0:A group) (G1:B group) p (c:A->B) (n:B->A) e.
     prime p /\ abelian_group G0 /\ abelian_group G1 /\
     group_homomorphism (G0,G1) c /\ group_homomorphism (G1,G0) n /\
     ~(e = 0) /\
     (!x. x IN group_carrier G0 ==> n (c x) = group_pow G0 x e)
     ==> !x y. x IN group_carrier (FST (rational_tate_module G0 p)) /\
               y IN group_carrier (FST (rational_tate_module G0 p)) /\
               (!i. c (x i) = c (y i))
               ==> x = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    MP_TAC(MATCH_MP RATIONAL_TATE_MODULE_DESCENT th)) THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    LABEL_TAC "wu" (el 4 l) THEN LABEL_TAC "nc" (el 5 l) THEN
    ASSUME_TAC (el 2 l) THEN ASSUME_TAC (el 3 l)) THEN
  MP_TAC(ISPECL [`G0:A group`; `p:num`] MODULE_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  DISCH_THEN(LABEL_TAC "mv") THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `SND (rational_tate_module (G0:A group) p)
        (ring_of_num (padic_number_field p) e) x =
    SND (rational_tate_module G0 p)
        (ring_of_num (padic_number_field p) e) y`
  ASSUME_TAC THENL
   [REMOVE_THEN "nc" (fun th -> ASM_SIMP_TAC[GSYM th]); ALL_TAC] THEN
  REMOVE_THEN "wu" (fun wu ->
   SUBGOAL_THEN
    `x = SND (rational_tate_module (G0:A group) p)
             (ring_mul (padic_number_field p)
               (ring_inv (padic_number_field p)
                  (ring_of_num (padic_number_field p) e))
               (ring_of_num (padic_number_field p) e)) x /\
     y = SND (rational_tate_module (G0:A group) p)
             (ring_mul (padic_number_field p)
               (ring_inv (padic_number_field p)
                  (ring_of_num (padic_number_field p) e))
               (ring_of_num (padic_number_field p) e)) y`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
    [REWRITE_TAC[wu] THEN
     USE_THEN "mv" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th]);
     ALL_TAC]) THEN
  USE_THEN "mv" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]));;

(* ========================================================================= *)
(* J_0(M) under J_1(M): homomorphisms c : J_0(M) -> J_1(M) and               *)
(* n : J_1(M) -> J_0(M) with c o n a sum of diamond operators and c          *)
(* carrying the Hecke operators. Then c o n commutes with the Hecke          *)
(* operator at a prime on J_1(M): c (n (T z)) = c (T (n z)).                 *)
(* ========================================================================= *)

let JZERO_JONE_NORM_HECKE_CONORM = prove
 (`!(k:B ring) (h:real->B) M (c:mgjd_cl->mgjd_cl) (n:mgjd_cl->mgjd_cl) ds.
     field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
     group_homomorphism (jzero k h M,jone k h M) c /\
     group_homomorphism (jone k h M,jzero k h M) n /\
     FINITE ds /\
     (!y. y IN group_carrier(jone k h M)
          ==> c (n y) =
              group_sum (jone k h M) ds (\d. diamond_one_bar k h M d y)) /\
     (!l x. prime l /\ x IN group_carrier(jzero k h M)
            ==> c (hecke_operator_along k h M l x) =
                hecke_operator_one_along k h M l (c x))
     ==> !l z. prime l /\ z IN group_carrier(jone k h M)
               ==> c (n (hecke_operator_one_along k h M l z)) =
                   c (hecke_operator_along k h M l (n z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] JONE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m1") THEN
  USE_THEN "m1" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `INL l:num+num`]
    HECKE_DIAMOND_GEN_BAR_ENDOMORPHISM) THEN
  ASM_REWRITE_TAC[hecke_diamond_gen_bar; hecke_operator_one_bar; OUTL] THEN
  SUBGOAL_THEN `?l':num. INL l:num+num = INL l'`
   (fun th -> REWRITE_TAC[th]) THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "t1") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    HECKE_DIAMOND_COMMUTE_BAR) THEN
  ASM_REWRITE_TAC[hecke_diamond_commute_bar] THEN
  DISCH_THEN(LABEL_TAC "cm") THEN
  SUBGOAL_THEN
   `!d w. w IN group_carrier (jone (k:B ring) h M)
          ==> diamond_one_bar k h M d w IN group_carrier (jone k h M)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `INR d:num+num`]
      HECKE_DIAMOND_GEN_BAR_ENDOMORPHISM) THEN
    ASM_REWRITE_TAC[hecke_diamond_gen_bar; sum_DISTINCT; OUTR;
                    GSYM sum_DISTINCT] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_operator_one_along (k:B ring) h M l z IN
    group_carrier (jone k h M) /\
    (n:mgjd_cl->mgjd_cl) z IN group_carrier (jzero k h M)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "t1" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    UNDISCH_TAC
     `group_homomorphism (jone (k:B ring) h M,jzero k h M)
                         (n:mgjd_cl->mgjd_cl)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `jone (k:B ring) h M`;
    `hecke_operator_one_along (k:B ring) h M l`; `ds:num->bool`;
    `\d. diamond_one_bar (k:B ring) h M d (z:mgjd_cl)`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `INL l IN {INL l | prime l} UNION IMAGE INR (:num) /\
    INR d IN {INL l | prime l} UNION IMAGE INR (:num) /\
    (?l':num. INL l:num+num = INL l')`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "cm" (MP_TAC o SPECL
   [`INL l:num+num`; `INR d:num+num`; `z:mgjd_cl`]) THEN
  ASM_REWRITE_TAC[hecke_diamond_gen_bar; hecke_operator_one_bar; OUTL; OUTR;
                  sum_DISTINCT; GSYM sum_DISTINCT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The basis of two elements, for every pair c, n with the properties of     *)
(* the conorm and the norm: the transfer of the basis of the rational Tate   *)
(* module of J_1(M) at the generators {l | prime l} downstairs and the       *)
(* Hecke and diamond generators upstairs. The conorm carries the Hecke       *)
(* operator at l to that of J_1(M); the norm carries it back, since the      *)
(* map of c on the rational Tate module is injective; the norm is blind      *)
(* to the diamond operators; and c o n is the operator of the sum of the     *)
(* diamond generators over ds, an element of the upper algebra.              *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_JZERO_BASIS_PAIR_OF_DESCENT = prove
 (`!(k:B ring) (h:real->B) M p (c:mgjd_cl->mgjd_cl) (n:mgjd_cl->mgjd_cl)
     e ds.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
     ~(trivial_group (jzero k h M)) /\
     group_homomorphism (jzero k h M,jone k h M) c /\
     group_homomorphism (jone k h M,jzero k h M) n /\
     ~(e = 0) /\
     (!x. x IN group_carrier(jzero k h M)
          ==> n (c x) = group_pow (jzero k h M) x e) /\
     FINITE ds /\
     (!y. y IN group_carrier(jone k h M)
          ==> c (n y) =
              group_sum (jone k h M) ds (\d. diamond_one_bar k h M d y)) /\
     (!d y. coprime(d,M) /\ y IN group_carrier(jone k h M)
            ==> n (diamond_one_bar k h M d y) = n y) /\
     (!l x. prime l /\ x IN group_carrier(jzero k h M)
            ==> c (hecke_operator_along k h M l x) =
                hecke_operator_one_along k h M l (c x))
     ==> ?b0 b1.
            ~(b0 = b1) /\
            module_basis
             (rational_hecke_algebra (jzero k h M) p (hecke_module_bar k h M))
             (FST(rational_tate_module (jzero k h M) p),(\t y. t y))
             {b0,b1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:B ring) h M`
  (LABEL_TAC "c0") THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m0") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] JONE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m1") THEN
  USE_THEN "m0" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "m1" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier (jone (k:B ring) h M)
         ==> (n:mgjd_cl->mgjd_cl) y IN group_carrier (jzero k h M)) /\
    (!x. x IN group_carrier (jzero (k:B ring) h M)
         ==> (c:mgjd_cl->mgjd_cl) x IN group_carrier (jone k h M)) /\
    n (group_id (jone (k:B ring) h M)) = group_id (jzero k h M) /\
    c (group_id (jzero (k:B ring) h M)) = group_id (jone k h M)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (jone (k:B ring) h M,jzero k h M)
                         (n:mgjd_cl->mgjd_cl)` THEN
    UNDISCH_TAC
     `group_homomorphism (jzero (k:B ring) h M,jone k h M)
                         (c:mgjd_cl->mgjd_cl)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(trivial_group (jone (k:B ring) h M))` ASSUME_TAC THENL
   [UNDISCH_TAC `~(trivial_group (jzero (k:B ring) h M))` THEN
    REWRITE_TAC[CONTRAPOS_THM; trivial_group] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING] THEN
    X_GEN_TAC `x:mgjd_cl` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `e:num`; `x:mgjd_cl`]
        JZERO_DIVISIBLE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:mgjd_cl` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(c:mgjd_cl->mgjd_cl) y = group_id (jone (k:B ring) h M)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(c:mgjd_cl->mgjd_cl) y IN group_carrier (jone (k:B ring) h M)`
        MP_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[IN_SING]];
        ALL_TAC] THEN
      UNDISCH_THEN `group_pow (jzero (k:B ring) h M) y e = x`
       (SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `!x. x IN group_carrier (jzero (k:B ring) h M)
            ==> (n:mgjd_cl->mgjd_cl) (c x) = group_pow (jzero k h M) x e` THEN
      DISCH_THEN(MP_TAC o SPEC `y:mgjd_cl`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:num->mgjd_cl`
   (X_CHOOSE_THEN `b1:num->mgjd_cl` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    RATIONAL_HECKE_ALGEBRA_JZERO_EQ_OP_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E0") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    RATIONAL_HECKE_ALGEBRA_ONE_JONE_EQ_OP_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E1") THEN
  MP_TAC(ISPECL [`jzero (k:B ring) h M`; `p:num`]
    MODULE_RATIONAL_TATE_MODULE) THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`]
    MODULE_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "v1") THEN
  DISCH_THEN(LABEL_TAC "v0") THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) h M`; `jone (k:B ring) h M`; `p:num`;
    `c:mgjd_cl->mgjd_cl`; `n:mgjd_cl->mgjd_cl`; `e:num`]
   RATIONAL_TATE_MODULE_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    LABEL_TAC "cv" (el 0 l) THEN LABEL_TAC "nv" (el 1 l) THEN
    LABEL_TAC "u" (el 2 l) THEN LABEL_TAC "w" (el 3 l) THEN
    LABEL_TAC "wu" (el 4 l) THEN LABEL_TAC "nc" (el 5 l)) THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) h M`; `jone (k:B ring) h M`; `p:num`;
    `c:mgjd_cl->mgjd_cl`; `n:mgjd_cl->mgjd_cl`; `e:num`]
   RATIONAL_TATE_MODULE_DESCENT_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inj") THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `c:mgjd_cl->mgjd_cl`;
    `n:mgjd_cl->mgjd_cl`; `ds:num->bool`]
   JZERO_JONE_NORM_HECKE_CONORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "jcn") THEN
  SUBGOAL_THEN
   `!l. prime l
        ==> group_homomorphism (jzero (k:B ring) h M,jzero k h M)
                               (hecke_operator_along k h M l)`
  (LABEL_TAC "h0") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `hecke_module_bar (k:B ring) h M (hecke_gen l)` THEN
    ASM_SIMP_TAC[HECKE_MODULE_BAR_HECKE_GEN] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `hecke_alg` THEN
    ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[GSYM hecke_alg];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    HECKE_DIAMOND_GEN_BAR_ENDOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "h1") THEN
  SUBGOAL_THEN
   `(!y i. y IN group_carrier
             (FST (rational_tate_module (jzero (k:B ring) h M) p))
           ==> y i IN group_carrier (jzero k h M)) /\
    (!y i. y IN group_carrier
             (FST (rational_tate_module (jone (k:B ring) h M) p))
           ==> y i IN group_carrier (jone k h M))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier
            (FST (rational_tate_module (jzero (k:B ring) h M) p))
         ==> (\i. (c:mgjd_cl->mgjd_cl) (x i)) IN
             group_carrier (FST (rational_tate_module (jone k h M) p))) /\
    (!y. y IN group_carrier
            (FST (rational_tate_module (jone (k:B ring) h M) p))
         ==> (\i. (n:mgjd_cl->mgjd_cl) (y i)) IN
             group_carrier (FST (rational_tate_module (jzero k h M) p))) /\
    (!l x. prime l /\
           x IN group_carrier
              (FST (rational_tate_module (jzero (k:B ring) h M) p))
           ==> (\i. hecke_operator_along k h M l (x i)) IN
               group_carrier (FST (rational_tate_module (jzero k h M) p))) /\
    (!gn y. y IN group_carrier
              (FST (rational_tate_module (jone (k:B ring) h M) p))
            ==> (\i. hecke_diamond_gen_bar k h M gn (y i)) IN
                group_carrier (FST (rational_tate_module (jone k h M) p)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cin") (CONJUNCTS_THEN2 (LABEL_TAC "nin")
    (CONJUNCTS_THEN2 (LABEL_TAC "tin0") (LABEL_TAC "tin1")))) THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_MAP_IN_CARRIER THENL
     [EXISTS_TAC `jzero (k:B ring) h M`; EXISTS_TAC `jone (k:B ring) h M`;
      EXISTS_TAC `jzero (k:B ring) h M`; EXISTS_TAC `jone (k:B ring) h M`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!gn. gn IN {l | prime l}
          ==> module_homomorphism (padic_number_field p)
               (rational_tate_module (jzero (k:B ring) h M) p,
                rational_tate_module (jzero k h M) p)
               (\(y:num->mgjd_cl) (i:num).
                    hecke_operator_along k h M gn (y i))) /\
    (!gn gn' x.
          gn IN {l | prime l} /\ gn' IN {l | prime l} /\
          x IN group_carrier
             (FST (rational_tate_module (jzero (k:B ring) h M) p))
          ==> (\i:num. hecke_operator_along k h M gn
                         (hecke_operator_along k h M gn' (x i))) =
              (\i. hecke_operator_along k h M gn'
                         (hecke_operator_along k h M gn (x i))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "o0") (LABEL_TAC "k0")) THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RATIONAL_TATE_MODULE_HOMOMORPHISM THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ABS_TAC THEN
      USE_THEN "c0" (MATCH_MP_TAC o
        REWRITE_RULE[hecke_operators_commute_bar]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!gn. gn IN {INL l | prime l} UNION IMAGE INR (:num)
          ==> module_homomorphism (padic_number_field p)
               (rational_tate_module (jone (k:B ring) h M) p,
                rational_tate_module (jone k h M) p)
               (\(y:num->mgjd_cl) (i:num).
                    hecke_diamond_gen_bar k h M gn (y i))) /\
    (!gn gn' x.
          gn IN {INL l | prime l} UNION IMAGE INR (:num) /\
          gn' IN {INL l | prime l} UNION IMAGE INR (:num) /\
          x IN group_carrier
             (FST (rational_tate_module (jone (k:B ring) h M) p))
          ==> (\i:num. hecke_diamond_gen_bar k h M gn
                         (hecke_diamond_gen_bar k h M gn' (x i))) =
              (\i. hecke_diamond_gen_bar k h M gn'
                         (hecke_diamond_gen_bar k h M gn (x i))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "o1") (LABEL_TAC "k1")) THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RATIONAL_TATE_MODULE_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN ABS_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
        HECKE_DIAMOND_COMMUTE_BAR) THEN
      ASM_REWRITE_TAC[hecke_diamond_commute_bar] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module (jzero (k:B ring) h M) p)`;
    `SND(rational_tate_module (jzero (k:B ring) h M) p)`;
    `{l | prime l}`;
    `\l (y:num->mgjd_cl) (i:num).
        hecke_operator_along (k:B ring) h M l (y i)`]
   OPERATOR_SUBALGEBRA_FACTS) THEN
  REWRITE_TAC[PAIR] THEN
  USE_THEN "E0" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "g0" (el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module (jone (k:B ring) h M) p)`;
    `SND(rational_tate_module (jone (k:B ring) h M) p)`;
    `{INL l | prime l} UNION IMAGE INR (:num)`;
    `\gn (y:num->mgjd_cl) (i:num).
        hecke_diamond_gen_bar (k:B ring) h M gn (y i)`]
   OPERATOR_SUBALGEBRA_FACTS) THEN
  REWRITE_TAC[PAIR] THEN
  USE_THEN "E1" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "g1" (el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module (jone (k:B ring) h M) p)`;
    `SND(rational_tate_module (jone (k:B ring) h M) p)`;
    `ring_carrier hecke_alg_one`;
    `rational_hecke_rep_one (hecke_module_one_bar (k:B ring) h M)`]
   OPERATOR_SUBALGEBRA_FACTS) THEN
  REWRITE_TAC[PAIR; GSYM rational_hecke_algebra_one] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`jone (k:B ring) h M`; `p:num`;
      `hecke_module_one_bar (k:B ring) h M`]
     RATIONAL_HECKE_REP_ONE_ENDOMORPHISMS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "gd1" (el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) h M`; `p:num`; `hecke_module_bar (k:B ring) h M`]
   RATIONAL_HECKE_ALGEBRA_RING_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i0") THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier (jone (k:B ring) h M)
        ==> hecke_module_one_bar k h M
              (ring_sum hecke_alg_one ds diamond_gen) z =
            group_sum (jone k h M) ds (\d. diamond_one_bar k h M d z)`
  (LABEL_TAC "fs") THENL
   [MP_TAC(ISPECL
     [`hecke_alg_one`; `jone (k:B ring) h M`;
      `hecke_module_one_bar (k:B ring) h M`; `ds:num->bool`; `diamond_gen`]
     MODULE_RING_SUM_SMUL) THEN
    ASM_REWRITE_TAC[POLY_EXTEND_HECKE_GEN_ONE] THEN
    DISCH_THEN(fun th -> SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      JONE_HECKE_MODULE_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[el 4 (CONJUNCTS th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l:num. hecke_diamond_gen_bar (k:B ring) h M (INL l) =
             hecke_operator_one_along k h M l) /\
    (!d:num. hecke_diamond_gen_bar (k:B ring) h M (INR d) =
             diamond_one_bar k h M d)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hl") (LABEL_TAC "hd")) THENL
   [REWRITE_TAC[hecke_diamond_gen_bar; hecke_operator_one_bar; OUTL; OUTR;
                sum_DISTINCT; GSYM sum_DISTINCT] THEN
    GEN_TAC THEN
    SUBGOAL_THEN `?l':num. INL l:num+num = INL l'`
     (fun th -> REWRITE_TAC[th]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module (jzero (k:B ring) h M) p)`;
    `SND(rational_tate_module (jzero (k:B ring) h M) p)`;
    `{l | prime l}`;
    `\l (y:num->mgjd_cl) (i:num).
        hecke_operator_along (k:B ring) h M l (y i)`;
    `FST(rational_tate_module (jone (k:B ring) h M) p)`;
    `SND(rational_tate_module (jone (k:B ring) h M) p)`;
    `{INL l | prime l} UNION IMAGE INR (:num)`;
    `\gn (y:num->mgjd_cl) (i:num).
        hecke_diamond_gen_bar (k:B ring) h M gn (y i)`;
    `\(y:num->mgjd_cl) (i:num). (c:mgjd_cl->mgjd_cl) (y i)`;
    `\(y:num->mgjd_cl) (i:num). (n:mgjd_cl->mgjd_cl) (y i)`;
    `ring_of_num (padic_number_field p) e`;
    `ring_inv (padic_number_field p) (ring_of_num (padic_number_field p) e)`;
    `b0:num->mgjd_cl`; `b1:num->mgjd_cl`]
   OPERATOR_SUBALGEBRA_BASIS_PAIR_TRANSFER) THEN
  REWRITE_TAC[PAIR] THEN
  USE_THEN "E0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "E1" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
     EXISTS_TAC
      `RESTRICTION
        (group_carrier (FST (rational_tate_module (jone (k:B ring) h M) p)))
        (\(y:num->mgjd_cl) (i:num).
             hecke_diamond_gen_bar k h M (INL l) (y i))` THEN
     CONJ_TAC THENL
      [USE_THEN "g1" MATCH_MP_TAC THEN
       REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
       EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
       X_GEN_TAC `x:num->mgjd_cl` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[RESTRICTION]];
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
     X_GEN_TAC `gn:num+num` THEN DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
      [DISCH_THEN(X_CHOOSE_THEN `l:num`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
       EXISTS_TAC
        `RESTRICTION
          (group_carrier (FST (rational_tate_module (jzero (k:B ring) h M) p)))
          (\(y:num->mgjd_cl) (i:num). hecke_operator_along k h M l (y i))` THEN
       CONJ_TAC THENL
        [USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
         ALL_TAC] THEN
       X_GEN_TAC `y:num->mgjd_cl` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[RESTRICTION] THEN
       USE_THEN "inj" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
       REPEAT CONJ_TAC THENL
        [USE_THEN "nin" (MP_TAC o SPEC
          `(\i. hecke_operator_one_along (k:B ring) h M l
                  ((y:num->mgjd_cl) i))`) THEN
         REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
         REMOVE_THEN "tin1" (MP_TAC o SPECL
          [`INL l:num+num`; `y:num->mgjd_cl`]) THEN
         ASM_REWRITE_TAC[];
         USE_THEN "tin0" (MP_TAC o SPECL
          [`l:num`; `(\i. (n:mgjd_cl->mgjd_cl) ((y:num->mgjd_cl) i))`]) THEN
         REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
         X_GEN_TAC `i:num` THEN USE_THEN "jcn" MATCH_MP_TAC THEN
         ASM_SIMP_TAC[]];
       DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
       EXISTS_TAC
        `ring_1 (rational_hecke_algebra (jzero (k:B ring) h M) p
                   (hecke_module_bar k h M))` THEN
       CONJ_TAC THENL [REWRITE_TAC[RING_1]; ALL_TAC] THEN
       X_GEN_TAC `y:num->mgjd_cl` THEN DISCH_TAC THEN
       ASM_CASES_TAC `coprime(d:num,M)` THEN
       ASM_SIMP_TAC[RESTRICTION; DIAMOND_ONE_BAR_NOT_COPRIME]];
      EXISTS_TAC
      `RESTRICTION
        (group_carrier (FST (rational_tate_module (jone (k:B ring) h M) p)))
        (rational_hecke_rep_one (hecke_module_one_bar k h M)
           (ring_sum hecke_alg_one ds diamond_gen))` THEN
     CONJ_TAC THENL
      [USE_THEN "gd1" MATCH_MP_TAC THEN REWRITE_TAC[RING_SUM];
       X_GEN_TAC `y:num->mgjd_cl` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[RESTRICTION; rational_hecke_rep_one]];
      MATCH_MP_TAC RATIONAL_TATE_MODULE_JZERO_NONTRIVIAL THEN
     ASM_REWRITE_TAC[]];
    SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* With the conorm and the norm between J_0(M) and J_1(M).                   *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_JZERO_RANK_TWO_NONTRIVIAL = mg_jzero_ranktwo_prove
 (`!(k:B ring) (h:real->B) (M:num) (p:num).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
    ~(trivial_group (jzero k h M))
    ==> ?b0 b1.
          ~(b0 = b1) /\
          module_basis
           (rational_hecke_algebra (jzero k h M) p (hecke_module_bar k h M))
           (FST(rational_tate_module (jzero k h M) p),(\t y. t y)) {b0,b1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `M:num`] CJ1_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:mgjd_cl->mgjd_cl`
   (X_CHOOSE_THEN `n:mgjd_cl->mgjd_cl`
     (X_CHOOSE_THEN `e:num`
       (X_CHOOSE_THEN `ds:num->bool` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_JZERO_BASIS_PAIR_OF_DESCENT THEN
  MAP_EVERY EXISTS_TAC
   [`c:mgjd_cl->mgjd_cl`; `n:mgjd_cl->mgjd_cl`; `e:num`; `ds:num->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Rational rank two with cyclotomic determinant: the basis, and the         *)
(* determinant of a Frobenius element at a prime q that does not divide M p  *)
(* (COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JZERO_OF_NOT_DVD).            *)
(* ========================================================================= *)

let RATIONAL_RANK_TWO_CYCLOTOMIC_FAMILY = mg_jzero_ranktwo_prove
 (`!(k:B ring) (h:real->B) (M:num) (p:num).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
    ~(trivial_group (jzero k h M))
    ==> rational_rank_two_cyclotomic k h M p (hecke_module_bar k h M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rational_rank_two_cyclotomic;
              rational_rank_two_cyclotomic_of] THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    RATIONAL_TATE_MODULE_JZERO_RANK_TWO_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:num->mgjd_cl`
   (X_CHOOSE_THEN `b1:num->mgjd_cl` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`b0:num->mgjd_cl`; `b1:num->mgjd_cl`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JZERO_OF_NOT_DVD THEN
  MAP_EVERY EXISTS_TAC
   [`b0:num->mgjd_cl`; `b1:num->mgjd_cl`; `v:B->bool`; `m:B->bool`;
    `sg:B->B`] THEN
  ASM_SIMP_TAC[CB1_J0_INPUTS; CB1_J0_COMM] THEN
  UNDISCH_TAC `~(q divides M * p)` THEN
  MATCH_MP_TAC(TAUT `(~a ==> c) /\ (~b ==> c) ==> ~c ==> a /\ b`) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    SIMP_TAC[DIVIDES_RMUL]]);;

remove_type_abbrev "mgjd_cl";;

the_interface := mg_jzero_ranktwo_saved_interface;;
type_invention_error := mg_jzero_ranktwo_saved_tie;;
