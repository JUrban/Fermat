(* ========================================================================= *)
(* Tensor products over a field. A finite sum of pure tensors x i (x) y i    *)
(* with the y i distinct and independent vanishes only when every x i is     *)
(* zero, for modules over a field (MODULE_TENSOR_SUM_INDEPENDENT_EQ_0) and   *)
(* for the tensor product of two algebras over a field                       *)
(* (TENSOR_RING_SUM_INDEPENDENT_EQ_0); and a prime ideal of s missing the    *)
(* nonzero part of the image of an integral domain r under a homomorphism    *)
(* with trivial kernel (PRIME_IDEAL_EXCLUDING_INJECTIVE_IMAGE). Helpers for  *)
(* the constant field extension of a curve.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "Library/tensor.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Algebra/algebras.ml";;

(* ------------------------------------------------------------------------- *)
(* Sums of pure tensors with independent right factors. The local lets:      *)
(* insspan, independence of z over the span of s; coordfun, the              *)
(* coordinate functional of a basis vector; mab, module => abelian.          *)
(* ------------------------------------------------------------------------- *)

let MODULE_TENSOR_SUM_INDEPENDENT_EQ_0 =
  let insspan = prove
   (`!r G (e:A->C->C) s z a m.
          module r (G,e) /\ module_independent r (G,e) (z INSERT s) /\
          ~(z IN s) /\ a IN ring_carrier r /\ m IN module_span r (G,e) s /\
          group_mul G (e a z) m = group_id G
          ==> a = ring_0 r`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:C group,e:A->C->C)`; `s:C->bool`; `m:C`]
      MODULE_SPAN_FINITARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:C->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `G:C group`; `e:A->C->C`; `z:C`;
                         `t:C->bool`; `a:A`; `m:C`]
      MODULE_INDEPENDENT_INSERT_IMP) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `(G:C group,e:A->C->C)`;
                         `(z:C) INSERT s`; `(z:C) INSERT t`]
      MODULE_INDEPENDENT_MONO) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]) in
  let coordfun =
    let ac4 = prove
     (`!G x1 y1 x2 (y2:C).
          abelian_group G /\
          x1 IN group_carrier G /\ y1 IN group_carrier G /\
          x2 IN group_carrier G /\ y2 IN group_carrier G
          ==> group_mul G (group_mul G x1 y1) (group_mul G x2 y2) =
              group_mul G (group_mul G x1 x2) (group_mul G y1 y2)`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[abelian_group]) in
    prove
    (`!r G (e:A->C->C) b z.
          field r /\ module r (G,e) /\ module_basis r (G,e) b /\ z IN b
          ==> ?cf. module_homomorphism r ((G,e),ring_module r) cf /\
                    cf z = ring_1 r /\
                    !w. w IN b /\ ~(w = z) ==> cf w = ring_0 r`,
    REPEAT GEN_TAC THEN REWRITE_TAC[module_basis] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP MODULE_SMUL th) THEN
                          STRIP_ASSUME_TAC(MATCH_MP MODULE_SMUL_MUL th)) THEN
    ABBREV_TAC `s = (b:C->bool) DELETE z` THEN
    SUBGOAL_THEN `b = (z:C) INSERT s /\ ~(z IN s)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `abelian_group(G:C group) /\ z IN group_carrier G /\
                  s SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_INDEPENDENT_IMP_SUBSET;
                    INSERT_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:C group`; `e:A->C->C`]
                  MODULE_SPAN_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. n IN group_carrier G
          ==> ?a m. a IN ring_carrier r /\ m IN module_span r (G,e) s /\
                    m IN group_carrier G /\ group_mul G ((e:A->C->C) a z) m = n`
    (LABEL_TAC "E") THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:C group`; `e:A->C->C`; `s:C->bool`; `z:C`]
        MODULE_SPAN_INSERT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "E" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `cf:C->A` (X_CHOOSE_TAC `cm:C->C`)) THEN
    SUBGOAL_THEN
     `!a m. a IN ring_carrier r /\ m IN module_span r (G,e) s
            ==> cf(group_mul G ((e:A->C->C) a z) m) = a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(m:C) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G ((e:A->C->C) a z) m`) THEN
      ASM_SIMP_TAC[GROUP_MUL; MODULE_SMUL] THEN
      ABBREV_TAC `a' = (cf:C->A)(group_mul G ((e:A->C->C) a z) m)` THEN
      ABBREV_TAC `m' = (cm:C->C)(group_mul G ((e:A->C->C) a z) m)` THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`r:A ring`; `a:A`; `a':A`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(ISPECL [`r:A ring`; `G:C group`; `e:A->C->C`; `s:C->bool`;
         `z:C`; `ring_sub r a a':A`; `group_div G (m:C) m'`]
        insspan) THEN
      ASM_SIMP_TAC[RING_SUB; group_div; MODULE_SUB_SMUL] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ac4 o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_SMUL; GROUP_INV];
                      DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ac4 o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_SMUL; GROUP_INV];
                      DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_RINV; MODULE_SMUL; GROUP_MUL_LID; GROUP_ID];
      ALL_TAC] THEN
    EXISTS_TAC `cf:C->A` THEN
    REWRITE_TAC[ring_module; module_homomorphism; GROUP_HOMOMORPHISM;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
      USE_THEN "E"
       (MP_TAC o C MATCH_MP (ASSUME `(y:C) IN group_carrier G`)) THEN
      USE_THEN "E"
       (MP_TAC o C MATCH_MP (ASSUME `(x:C) IN group_carrier G`)) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a1:A`; `m1:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
      MAP_EVERY X_GEN_TAC [`a2:A`; `m2:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G ((e:A->C->C) a1 z) m1)
                    (group_mul G (e a2 z) m2) =
        group_mul G (e (ring_add r a1 a2) z) (group_mul G m1 m2)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[MODULE_ADD_SMUL] THEN MATCH_MP_TAC ac4 THEN
        ASM_SIMP_TAC[MODULE_SMUL];
        ASM_SIMP_TAC[RING_ADD]];
      MAP_EVERY X_GEN_TAC [`c:A`; `x:C`] THEN STRIP_TAC THEN
      USE_THEN "E"
       (MP_TAC o C MATCH_MP (ASSUME `(x:C) IN group_carrier G`)) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a1:A`; `m1:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
      FIRST_ASSUM(ASSUME_TAC o GSYM o MATCH_MP MODULE_MUL_SMUL) THEN
      ASM_SIMP_TAC[MODULE_SMUL_MUL; GSYM MODULE_MUL_SMUL; MODULE_SMUL;
                   RING_MUL];
      SUBGOAL_THEN `z = group_mul G ((e:A->C->C) (ring_1 r) z) (group_id G)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL (ASSUME `module r (G,e:A->C->C)`);
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[RING_1]];
      X_GEN_TAC `w:C` THEN REWRITE_TAC[IN_INSERT] THEN
      ASM_CASES_TAC `w:C = z` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(w:C) IN group_carrier G` ASSUME_TAC THENL
       [UNDISCH_TAC `(w:C) IN s` THEN
        UNDISCH_TAC `(s:C->bool) SUBSET group_carrier G` THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(w:C) IN module_span r (G,e:A->C->C) s` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:C group`; `e:A->C->C`; `s:C->bool`]
          MODULE_SPAN_SUPERSET) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `w = group_mul G ((e:A->C->C) (ring_0 r) z) w`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL (ASSUME `module r (G,e:A->C->C)`);
                     GROUP_MUL_LID];
        ASM_SIMP_TAC[RING_0]]]) in
  let mab = prove
   (`!(r:A ring) (M:Z group#(A->Z->Z)). module r M ==> abelian_group(FST M)`,
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MESON_TAC[MODULE_IMP_ABELIAN_GROUP]) in
  prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) k (x:K->B) (y:K->C).
        field r /\ module r M /\ module r N /\ FINITE k /\
        (!i. i IN k ==> x i IN group_carrier(FST M)) /\
        (!i j. i IN k /\ j IN k /\ y i = y j ==> i = j) /\
        module_independent r N (IMAGE y k) /\
        group_sum (FST(tensor_module r (M,N))) k
                  (\i. module_tensor r (M,N) (x i) (y i)) =
        group_id(FST(tensor_module r (M,N)))
        ==> !i. i IN k ==> x i = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                       `f:A->C->C`; `k:K->bool`; `x:K->B`; `y:K->C`] THEN
  STRIP_TAC THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  MAP_EVERY (fun th -> ASSUME_TAC th)
   (let thG = ASSUME `module r (G:B group,e:A->B->B)` in
    [MATCH_MP MODULE_SMUL thG; MATCH_MP MODULE_SMUL_MUL thG;
     GSYM(MATCH_MP MODULE_MUL_SMUL thG); MATCH_MP MODULE_1_SMUL thG;
     MATCH_MP MODULE_0_SMUL thG]) THEN
  SUBGOAL_THEN `!i. i IN k ==> (y:K->C) i IN group_carrier H` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `IMAGE (y:K->C) k`]
      MODULE_INDEPENDENT_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `IMAGE (y:K->C) k`]
    MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `b:C->bool`;
                 `(y:K->C) j`] coordfun) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `IMAGE (y:K->C) k SUBSET b` THEN
    UNDISCH_TAC `(j:K) IN k` THEN SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `cf:C->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(!n. n IN group_carrier H ==> (cf:C->A) n IN ring_carrier r) /\
    (!n1 n2. n1 IN group_carrier H /\ n2 IN group_carrier H
             ==> cf(group_mul H n1 n2) = ring_add r (cf n1) (cf n2)) /\
    (!c n. c IN ring_carrier r /\ n IN group_carrier H
           ==> cf((f:A->C->C) c n) = ring_mul r c (cf n))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r ((H:C group,f:A->C->C),ring_module r)
                          (cf:C->A)` THEN
    REWRITE_TAC[ring_module; module_homomorphism; GROUP_HOMOMORPHISM;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`; `G:B group`; `e:A->B->B`;
                 `\m n. (e:A->B->B) ((cf:C->A) n) m`] TENSOR_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[module_bilinear; module_homomorphism; GROUP_HOMOMORPHISM;
                    SUBSET; FORALL_IN_IMAGE; BETA_THM] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_ADD_SMUL; RING_MUL] THEN
    TRY(AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_SIMP_TAC[]);
    STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
              MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism]) THEN
  UNDISCH_TAC
   `group_sum (FST(tensor_module r ((G:B group,e:A->B->B),
                                    (H:C group,f:A->C->C))))
      (k:K->bool)
      (\i. module_tensor r ((G,e),(H,f)) ((x:K->B) i) ((y:K->C) i)) =
    group_id(FST(tensor_module r ((G,e),(H,f))))` THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `tensor_lift r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) (G,e)
      (\m n. e ((cf:C->A) n) m)`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (ISPECL [`FST(tensor_module r ((G:B group,e:A->B->B),
                                   (H:C group,f:A->C->C)))`;
             `G:B group`] GROUP_SUM_HOMOMORPHIC_IMAGE) o
     lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC mab THEN EXISTS_TAC `r:A ring` THEN
      REWRITE_TAC[MODULE_TENSOR_MODULE];
      MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                     `f:A->C->C`] MODULE_TENSOR_BILINEAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `!a (x:B) i. a = x ==> a = i ==> x = i`) THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (k:K->bool) (\i. if i = j then (x:K->B) j else group_id G)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(cf:C->A)((y:K->C) i) = ring_0 r` SUBST1_TAC THENL
     [UNDISCH_TAC
        `!w. w IN b /\ ~(w = (y:K->C) j) ==> (cf:C->A) w = ring_0 r` THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `IMAGE (y:K->C) k SUBSET b` THEN
        UNDISCH_TAC `(i:K) IN k` THEN SET_TAC[];
        UNDISCH_TAC `~(i:K = j)` THEN UNDISCH_TAC `(i:K) IN k` THEN
        UNDISCH_TAC `(j:K) IN k` THEN
        UNDISCH_TAC `!i j. i IN k /\ j IN k /\ (y:K->C) i = y j ==> i = j` THEN
        MESON_TAC[]];
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_SIMP_TAC[]]);;

let TENSOR_RING_SUM_INDEPENDENT_EQ_0 = prove
 (`!r s t (h:A->B) (k:A->C) i (c:K->B) (y:K->C).
        field r /\ ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        FINITE i /\
        (!j. j IN i ==> c j IN ring_carrier s) /\
        (!j j'. j IN i /\ j' IN i /\ y j = y j' ==> j = j') /\
        module_independent r (algebra_module (r,t) k) (IMAGE y i) /\
        ring_sum (tensor_ring (r,s,t) (h,k)) i
          (\j. module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                 (c j) (y j)) =
        ring_0 (tensor_ring (r,s,t) (h,k))
        ==> !j. j IN i ==> c j = ring_0 s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`;
                 `algebra_module (r,t) (k:A->C)`; `i:K->bool`; `c:K->B`;
                 `y:K->C`] MODULE_TENSOR_SUM_INDEPENDENT_EQ_0) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
               GSYM RING_ADDITIVE_GROUP_TENSOR_RING;
               GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A prime ideal missing the image of a domain.                              *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_EXCLUDING_INJECTIVE_IMAGE = prove
 (`!r s (f:A->B).
        integral_domain r /\ ring_homomorphism(r,s) f /\
        (!x. x IN ring_carrier r /\ f x = ring_0 s ==> x = ring_0 r)
        ==> ?p. prime_ideal s p /\
                !x. x IN ring_carrier r /\ f x IN p ==> x = ring_0 r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [integral_domain]) THEN
  MP_TAC(ISPECL [`s:B ring`; `IMAGE (f:A->B) (ring_carrier r DIFF {ring_0 r})`]
    PRIME_IDEAL_EXCLUDING_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_multsys] THEN REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      REWRITE_TAC[IN_IMAGE; IN_DIFF; IN_SING] THEN
      EXISTS_TAC `ring_1 r:A` THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[IN_DIFF; IN_SING] THEN
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN X_GEN_TAC `b:A` THEN STRIP_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_DIFF; IN_SING] THEN
      EXISTS_TAC `ring_mul r a b:A` THEN ASM_SMT_TAC[RING_MUL];
      REWRITE_TAC[IN_IMAGE; IN_DIFF; IN_SING] THEN ASM_MESON_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DISJOINT]) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE; IN_DIFF;
                IN_SING] THEN
    ASM_MESON_TAC[]]);;
