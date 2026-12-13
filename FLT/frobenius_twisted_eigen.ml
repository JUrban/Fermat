(* ========================================================================= *)
(* Additive maps on a finite group killed by p into a finite field of        *)
(* characteristic p that are eigenvectors of an endomorphism and are twisted *)
(* by the Frobenius: a count, with the linear algebra around it.             *)
(*                                                                           *)
(* W is a finite abelian group killed by a prime p, w a finite field of      *)
(* characteristic p, u and fb maps of W into itself and lam an element of w  *)
(* with lam^p different from lam. The additive maps f of W into w with       *)
(* f(u x) = lam f(x) and f(fb x)^p = f(x) number at most the square root of  *)
(* the order of W (FROBENIUS_TWISTED_EIGEN_ADDITIVE_CARD_SQUARE_LE): a basis *)
(* over F_p of the space of these maps is independent over w, so are the     *)
(* p-th powers of its elements, and the two families together are            *)
(* independent because u multiplies the first by lam and the second by       *)
(* lam^p. For W of order at most the square of the order of a finite field k *)
(* of characteristic p there are at most as many maps as elements of k       *)
(* (FROBENIUS_TWISTED_EIGEN_ADDITIVE_CARD_LE).                               *)
(*                                                                           *)
(* Around it: if l and m are commuting roots of X^2 - t X + d, their product *)
(* is a root of (X - d)(X^2 - (t^2 - 2 d) X + d^2)                           *)
(* (RING_QUADRATIC_PRODUCT_CUBIC); over a field, a submodule above a         *)
(* finitely generated submodule W in which any two elements have a           *)
(* nontrivial combination in W has dimension at most dim W + 1               *)
(* (MODULE_DIMENSION_LE_SUC_OF_DEPENDENT_PAIRS); two families of functions   *)
(* that are independent together on a finite set N have at most CARD N / 2   *)
(* members each (FUNCTIONS_INDEPENDENT_PAIR_CARD_LE); families with          *)
(* different eigenvalues under one map of the points are independent         *)
(* together when each is (FUNCTIONS_INDEPENDENT_EIGEN_PAIR).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

let frobenius_twisted_eigen_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localfield_twistkummer.ml";;
type_invention_error := true;;

let frobenius_twisted_eigen_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Over a field: a submodule L above a finitely generated submodule W in     *)
(* which any two elements have a nontrivial combination in W is spanned by W *)
(* and one more element, so it is finitely generated of dimension at most    *)
(* dim W + 1.                                                                *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_UNIT_SMUL_CANCEL = prove
 (`!k G (e:K->B->B) N a x.
        field k /\ module k (G,e) /\ submodule k (G,e) N /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ x IN group_carrier G /\
        e a x IN N
        ==> x IN N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x:B = e (ring_inv k a:K) (e a x)` SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); RING_INV;
                   FIELD_MUL_LINV; MATCH_MP MODULE_1_SMUL th]);
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [submodule]) THEN
    ASM_SIMP_TAC[RING_INV]]);;

let MODULE_DIMENSION_LE_SUC_OF_DEPENDENT_PAIRS = prove
 (`!(k:K ring) (M:B group#(K->B->B)) W L.
        field k /\ module k M /\ submodule k M W /\ submodule k M L /\
        W SUBSET L /\
        finitely_generated_module k (subgroup_generated (FST M) W,SND M) /\
        (!x y. x IN L /\ y IN L
               ==> ?c1 c2. c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
                           ~(c1 = ring_0 k /\ c2 = ring_0 k) /\
                           group_mul (FST M) (SND M c1 x) (SND M c2 y) IN W)
        ==> finitely_generated_module k
              (subgroup_generated (FST M) L,SND M) /\
            module_dimension k (subgroup_generated (FST M) L,SND M) <=
            module_dimension k (subgroup_generated (FST M) W,SND M) + 1`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:K ring`; `G:B group`; `e:K->B->B`; `W:B->bool`; `L:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "dep"))))))) THEN
  ASM_CASES_TAC `(L:B->bool) SUBSET W` THENL
   [SUBGOAL_THEN `L:B->bool = W` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ];
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [SUBSET]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(W:B->bool) subgroup_of G /\ (L:B->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(W:B->bool) SUBSET group_carrier G /\ (L:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (subgroup_generated G (W:B->bool),(e:K->B->B)) /\
    module k (subgroup_generated G (L:B->bool),e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `(x0:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `subgroup_generated G (W:B->bool)`;
                 `e:K->B->B`] FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_dimension k (subgroup_generated G (W:B->bool),(e:K->B->B)) =
    CARD(b:B->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET W` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_span k (G,(e:K->B->B)) b = (W:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `G:B group`; `e:K->B->B`; `W:B->bool`;
                   `b:B->bool`] MODULE_SPAN_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_span k (G,(e:K->B->B)) (x0 INSERT b) = (L:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `sp = module_span k (G,(e:K->B->B)) (x0 INSERT b)` THEN
    SUBGOAL_THEN `submodule k (G,(e:K->B->B)) sp` ASSUME_TAC THENL
     [EXPAND_TAC "sp" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(sp:B->bool) subgroup_of G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `(x0:B) IN sp /\ (W:B->bool) SUBSET sp`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:K ring`; `G:B group`; `e:K->B->B`;
                       `(x0:B) INSERT b`] MODULE_SPAN_SUPERSET) THEN
        ASM_REWRITE_TAC[INSERT_SUBSET] THEN
        ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
        MP_TAC(ISPECL [`k:K ring`; `(G:B group,e:K->B->B)`; `b:B->bool`;
                       `(x0:B) INSERT b`] MODULE_SPAN_MONO) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN SET_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "dep" (MP_TAC o SPECL [`x0:B`; `y:B`]) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c1:K`; `c2:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:K->B->B) c1 x0 IN group_carrier G /\ e c2 y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `G:B group`; `e:K->B->B`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    ASM_CASES_TAC `c2:K = ring_0 k` THENL
     [UNDISCH_TAC `~((x0:B) IN W)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC SUBMODULE_UNIT_SMUL_CANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`k:K ring`; `G:B group`; `e:K->B->B`; `c1:K`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `group_mul G ((e:K->B->B) c1 x0) (e c2 y) IN (W:B->bool)` THEN
      MP_TAC(ISPECL [`k:K ring`; `G:B group`; `e:K->B->B`]
        MODULE_0_SMUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_MUL_RID]);
      ALL_TAC] THEN
    MATCH_MP_TAC SUBMODULE_UNIT_SMUL_CANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `G:B group`; `e:K->B->B`; `c2:K`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e:K->B->B) c1 x0 IN sp` ASSUME_TAC THENL
     [UNDISCH_TAC `submodule k (G,(e:K->B->B)) sp` THEN
      REWRITE_TAC[submodule] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `sp:B->bool`; `(e:K->B->B) c1 x0`;
                   `(e:K->B->B) c2 y`] IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED] THEN
    EXISTS_TAC `(x0:B) INSERT b` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD((x0:B) INSERT b)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPANNING_CARD_GE_DIMENSION THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_INSERT;
                 INSERT_SUBSET] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `G:B group`; `e:K->B->B`; `L:B->bool`;
                   `(x0:B) INSERT b`] MODULE_SPAN_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CARD_CLAUSES] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two families of functions with values in a field, with the same finite    *)
(* index set. If no nontrivial combination of the two families together      *)
(* vanishes on a finite set N, the index set has at most CARD N / 2          *)
(* elements. If each family is independent on a set D, and a map u of D into *)
(* itself multiplies the functions of the first family by lam and those of   *)
(* the second by mu, lam and mu different, the two families together are     *)
(* independent on D. A combination of additive functions on a group is       *)
(* additive.                                                                 *)
(* ------------------------------------------------------------------------- *)

let FUNCTIONS_INDEPENDENT_PAIR_CARD_LE = prove
 (`!w (f:I->X->W) f' k N.
        field w /\ FINITE k /\ FINITE N /\
        (!i x. i IN k /\ x IN N
               ==> f i x IN ring_carrier w /\ f' i x IN ring_carrier w) /\
        (!c c'. (!i. i IN k
                     ==> c i IN ring_carrier w /\ c' i IN ring_carrier w) /\
                (!x. x IN N
                     ==> ring_add w
                          (ring_sum w k (\i. ring_mul w (c i) (f i x)))
                          (ring_sum w k (\i. ring_mul w (c' i) (f' i x))) =
                         ring_0 w)
                ==> !i. i IN k ==> c i = ring_0 w /\ c' i = ring_0 w)
        ==> 2 * CARD k <= CARD N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`w:W ring`;
    `\(j:I#bool) (x:X).
        if SND j then (f:I->X->W) (FST j) x else f' (FST j) x`;
    `(k:I->bool) CROSS (:bool)`; `N:X->bool`]
   FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  ASM_SIMP_TAC[CARD_CROSS; FINITE_CROSS; FINITE_BOOL; CARD_BOOL] THEN
  ANTS_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `cc:I#bool->W` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\i:I. (cc:I#bool->W) (i,T)`; `\i:I. (cc:I#bool->W) (i,F)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN
     `(k:I->bool) CROSS (:bool) =
      IMAGE (\i. i,T) k UNION IMAGE (\i. i,F) k`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_UNION; IN_IMAGE;
                  PAIR_EQ; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                  FORALL_PAIR_THM; PAIR_EQ] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    REWRITE_TAC[PAIR_EQ] THEN
    (ANTS_TAC THENL [SIMP_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[o_DEF];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:I`; `b:bool`] THEN DISCH_TAC THEN
    BOOL_CASES_TAC `b:bool` THEN ASM_SIMP_TAC[]]);;

let FUNCTIONS_INDEPENDENT_EIGEN_PAIR = prove
 (`!w (f:I->X->W) f' k D u lam mu.
        field w /\ FINITE k /\
        (!x. x IN D ==> u x IN D) /\
        lam IN ring_carrier w /\ mu IN ring_carrier w /\ ~(lam = mu) /\
        (!i x. i IN k /\ x IN D
               ==> f i x IN ring_carrier w /\ f' i x IN ring_carrier w) /\
        (!i x. i IN k /\ x IN D ==> f i (u x) = ring_mul w lam (f i x)) /\
        (!i x. i IN k /\ x IN D ==> f' i (u x) = ring_mul w mu (f' i x)) /\
        (!c. (!i. i IN k ==> c i IN ring_carrier w) /\
             (!x. x IN D
                  ==> ring_sum w k (\i. ring_mul w (c i) (f i x)) =
                      ring_0 w)
             ==> !i. i IN k ==> c i = ring_0 w) /\
        (!c. (!i. i IN k ==> c i IN ring_carrier w) /\
             (!x. x IN D
                  ==> ring_sum w k (\i. ring_mul w (c i) (f' i x)) =
                      ring_0 w)
             ==> !i. i IN k ==> c i = ring_0 w)
        ==> !c c'. (!i. i IN k
                        ==> c i IN ring_carrier w /\
                            c' i IN ring_carrier w) /\
                   (!x. x IN D
                        ==> ring_add w
                             (ring_sum w k (\i. ring_mul w (c i) (f i x)))
                             (ring_sum w k (\i. ring_mul w (c' i) (f' i x))) =
                            ring_0 w)
                   ==> !i. i IN k ==> c i = ring_0 w /\ c' i = ring_0 w`,
  let lemma1 = prove
   (`!r (lam:A) mu s1 s2.
        field r /\ lam IN ring_carrier r /\ mu IN ring_carrier r /\
        s1 IN ring_carrier r /\ s2 IN ring_carrier r /\ ~(lam = mu) /\
        ring_add r s1 s2 = ring_0 r /\
        ring_add r (ring_mul r lam s1) (ring_mul r mu s2) = ring_0 r
        ==> s1 = ring_0 r /\ s2 = ring_0 r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN FIELD_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_add r (ring_0 r) s2:A = ring_0 r` THEN
      ASM_SIMP_TAC[RING_ADD_LZERO]])
  and lemma2 = prove
   (`!w (h:I->X->W) c k u lam x.
        FINITE k /\ lam IN ring_carrier w /\
        (!i. i IN k ==> c i IN ring_carrier w /\ h i x IN ring_carrier w /\
                        h i (u x) = ring_mul w lam (h i x))
        ==> ring_sum w k (\i. ring_mul w (c i) (h i (u x))) =
            ring_mul w lam (ring_sum w k (\i. ring_mul w (c i) (h i x)))`,
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o
      REWRITE_RULE[CONJ_ASSOC]) THEN
    UNDISCH_TAC `(lam:W) IN ring_carrier w` THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`(h:I->X->W) i x`,`b:W`) THEN
    SPEC_TAC(`(c:I->W) i`,`a:W`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN
    REPEAT DISCH_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "u") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "in") (CONJUNCTS_THEN2 (LABEL_TAC "e1")
         (CONJUNCTS_THEN2 (LABEL_TAC "e2") (CONJUNCTS_THEN2
           (LABEL_TAC "i1") (LABEL_TAC "i2"))))))))))) THEN
  MAP_EVERY X_GEN_TAC [`c:I->W`; `c':I->W`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "rel")) THEN
  SUBGOAL_THEN
   `!x. x IN D
        ==> ring_sum w k (\i. ring_mul w (c i) ((f:I->X->W) i x)) =
            ring_0 w /\
            ring_sum w k (\i. ring_mul w (c' i) ((f':I->X->W) i x)) =
            ring_0 w`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN MATCH_MP_TAC lemma1 THEN
    MAP_EVERY EXISTS_TAC [`lam:W`; `mu:W`] THEN
    ASM_REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
     [USE_THEN "rel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "rel" (MP_TAC o SPEC `(u:X->X) x`) THEN
    ANTS_TAC THENL
     [USE_THEN "u" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    BINOP_TAC THEN MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "i1" (MP_TAC o SPEC `c:I->W`);
    USE_THEN "i2" (MP_TAC o SPEC `c':I->W`)] THEN
  (ANTS_TAC THENL
    [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]));;

let RING_SUM_COMBINATION_ADDITIVE = prove
 (`!(G:X group) (w:W ring) (h:I->X->W) c k x y.
        FINITE k /\ (!i. i IN k ==> c i IN ring_carrier w) /\
        (!i x. i IN k /\ x IN group_carrier G ==> h i x IN ring_carrier w) /\
        (!i x y. i IN k /\ x IN group_carrier G /\ y IN group_carrier G
                 ==> h i (group_mul G x y) = ring_add w (h i x) (h i y)) /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> ring_sum w k (\i. ring_mul w (c i) (h i (group_mul G x y))) =
            ring_add w (ring_sum w k (\i. ring_mul w (c i) (h i x)))
                       (ring_sum w k (\i. ring_mul w (c i) (h i y)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_ADD_LDISTRIB]);;

(* ------------------------------------------------------------------------- *)
(* The count. W a finite abelian group killed by p, w a finite field of      *)
(* characteristic p, u and fb maps of W into itself, lam in w with lam^p     *)
(* different from lam. The additive maps f of W into w with f(u x) =         *)
(* lam f(x) and f(fb x)^p = f(x) are a vector space Phi over F_p. A basis of *)
(* Phi over F_p is independent over w (FROBENIUS_TWISTED_INDEPENDENT), and   *)
(* so are the p-th powers of its elements; the first family is multiplied by *)
(* lam under u and the second by lam^p, so the two families together are     *)
(* independent over w. Additive maps are determined on a basis of W over     *)
(* F_p, so twice the dimension of Phi is at most the dimension of W: the     *)
(* square of the number of such maps is at most the order of W.              *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_TWISTED_EIGEN_ADDITIVE_CARD_SQUARE_LE = prove
 (`!(W:B group) (w:C ring) u fb lam.
        field w /\ FINITE(ring_carrier w) /\
        abelian_group W /\ FINITE(group_carrier W) /\
        (!x. x IN group_carrier W
             ==> group_pow W x (ring_char w) = group_id W) /\
        (!x. x IN group_carrier W ==> u x IN group_carrier W) /\
        (!x. x IN group_carrier W ==> fb x IN group_carrier W) /\
        lam IN ring_carrier w /\ ~(ring_pow w lam (ring_char w) = lam)
        ==> CARD {f | f IN EXTENSIONAL (group_carrier W) /\
                      (!x. x IN group_carrier W ==> f x IN ring_carrier w) /\
                      (!x y. x IN group_carrier W /\ y IN group_carrier W
                             ==> f(group_mul W x y) =
                                 ring_add w (f x) (f y)) /\
                      (!x. x IN group_carrier W
                           ==> f(u x) = ring_mul w lam (f x)) /\
                      (!x. x IN group_carrier W
                           ==> ring_pow w (f(fb x)) (ring_char w) = f x)}
            EXP 2 <= CARD(group_carrier W)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "kill") (CONJUNCTS_THEN2 (LABEL_TAC "uin")
       (CONJUNCTS_THEN2 (LABEL_TAC "fbin") STRIP_ASSUME_TAC))))))) THEN
  ABBREV_TAC `p = ring_char(w:C ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(integer_mod_ring p) /\
    ring_homomorphism(integer_mod_ring p,w) (ring_of_int (w:C ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING;
                    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `w:C ring` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a b. a IN ring_carrier w /\ b IN ring_carrier w
           ==> ring_pow w (ring_add w a b) p =
               ring_add w (ring_pow w a p) (ring_pow w b p)) /\
    (!a. a IN ring_carrier w
         ==> ring_pow w (ring_neg w a) p = ring_neg w (ring_pow w a p)) /\
    (!a b. a IN ring_carrier w /\ b IN ring_carrier w
           ==> ring_pow w (ring_mul w a b) p =
               ring_mul w (ring_pow w a p) (ring_pow w b p)) /\
    ring_pow w (ring_0 w) p = ring_0 (w:C ring) /\
    (!n. ring_pow w (ring_of_int w n) p = ring_of_int w n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)) THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* W as a vector space over F_p, with a basis N *)
  SUBGOAL_THEN
   `module (integer_mod_ring p) (W:B group,(\n x. group_zpow W x n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_MOD_RING_KILLED THEN
    ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW; FST; SND; GROUP_NPOW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `W:B group`;
                 `\n x. group_zpow (W:B group) x n`] MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:B->bool`) THEN
  SUBGOAL_THEN `FINITE(N:B->bool) /\ N SUBSET group_carrier W`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier(W:B group)) = p EXP CARD(N:B->bool)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`;
                   `(W:B group,(\n x. group_zpow W x n))`]
      CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; FST] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[FST];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the maps, closed under sums, negatives and multiples *)
  ABBREV_TAC
   `Phi = {f:B->C | f IN EXTENSIONAL (group_carrier (W:B group)) /\
                    (!x. x IN group_carrier W ==> f x IN ring_carrier w) /\
                    (!x y. x IN group_carrier W /\ y IN group_carrier W
                           ==> f(group_mul W x y) =
                               ring_add w (f x) (f y)) /\
                    (!x. x IN group_carrier W
                         ==> f(u x) = ring_mul w lam (f x)) /\
                    (!x. x IN group_carrier W
                         ==> ring_pow w (f(fb x)) p = f x)}` THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier W) (\i:B. ring_0 (w:C ring)) IN
    (Phi:(B->C)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; RING_0; RING_ADD_LZERO;
                 RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN Phi /\ g IN Phi
          ==> RESTRICTION (group_carrier W)
                (\i:B. ring_add (w:C ring) (f i) (g i)) IN Phi`
  ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_ADD; GROUP_MUL] THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB] THEN
    ASM_SIMP_TAC[RING_ADD_AC; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN Phi
        ==> RESTRICTION (group_carrier W)
              (\i:B. ring_neg (w:C ring) (f i)) IN Phi`
  ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_NEG; GROUP_MUL] THEN
    ASM_SIMP_TAC[RING_NEG_ADD; RING_MUL_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a f. f IN Phi
          ==> RESTRICTION (group_carrier W)
                (\i:B. ring_mul (w:C ring) (ring_of_int w a) (f i)) IN Phi`
  ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_MUL; RING_OF_INT; GROUP_MUL] THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_OF_INT] THEN
    ASM_SIMP_TAC[RING_MUL_AC; RING_OF_INT; RING_MUL];
    ALL_TAC] THEN
  (* the F_p-module of functions W -> w, and Phi as a submodule *)
  ABBREV_TAC `FM = free_module (w:C ring) (group_carrier(W:B group))` THEN
  ABBREV_TAC
   `ef = \a. SND(FM:(B->C)group#(C->(B->C)->(B->C)))
    (ring_of_int (w:C ring) a)` THEN
  SUBGOAL_THEN
   `module (integer_mod_ring p)
     (FST(FM:(B->C)group#(C->(B->C)->(B->C))),(ef:int->(B->C)->(B->C)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "ef" THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `w:C ring` THEN REWRITE_TAC[PAIR; ETA_AX] THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "FM" THEN REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->C. f IN group_carrier(FST(FM:(B->C)group#(C->(B->C)->(B->C)))) <=>
             f IN EXTENSIONAL (group_carrier W) /\
             (!x. x IN group_carrier W ==> f x IN ring_carrier w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "FM" THEN REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[IN] THEN GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(W:B group)` THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(FST(FM:(B->C)group#(C->(B->C)->(B->C)))) =
    RESTRICTION (group_carrier W) (\i. ring_0 w) /\
    (!f g. group_mul(FST FM) f g =
           RESTRICTION (group_carrier W) (\i. ring_add w (f i) (g i))) /\
    (!f. group_inv(FST FM) f =
         RESTRICTION (group_carrier W) (\i. ring_neg w (f i))) /\
    (!a f. (ef:int->(B->C)->(B->C)) a f =
           RESTRICTION (group_carrier W)
             (\i. ring_mul w (ring_of_int w a) (f i)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ef" THEN EXPAND_TAC "FM" THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (integer_mod_ring p)
      (FST(FM:(B->C)group#(C->(B->C)->(B->C))),(ef:int->(B->C)->(B->C))) Phi`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[SUBSET] THEN EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the module on Phi, a basis bs, and |Phi| = p^|bs| *)
  SUBGOAL_THEN `(Phi:(B->C)->bool) subgroup_of
                FST(FM:(B->C)group#(C->(B->C)->(B->C)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module (integer_mod_ring p)
      (subgroup_generated (FST(FM:(B->C)group#(C->(B->C)->(B->C)))) Phi,
       (ef:int->(B->C)->(B->C)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(Phi:(B->C)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(FM:(B->C)group#(C->(B->C)->(B->C))))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "FM" THEN MATCH_MP_TAC FINITE_FREE_MODULE THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[subgroup_of]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`;
    `subgroup_generated (FST(FM:(B->C)group#(C->(B->C)->(B->C)))) Phi`;
    `ef:int->(B->C)->(B->C)`] MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bs:(B->C)->bool`) THEN
  SUBGOAL_THEN `(bs:(B->C)->bool) SUBSET Phi /\ FINITE bs`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(Phi:(B->C)->bool) = p EXP CARD(bs:(B->C)->bool)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`;
                   `(subgroup_generated
                     (FST(FM:(B->C)group#(C->(B->C)->(B->C)))) Phi,
                     (ef:int->(B->C)->(B->C)))`]
      CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; FST;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXP_EXP] THEN ASM_SIMP_TAC[LE_EXP; PRIME_IMP_NZ] THEN
  DISJ2_TAC THEN GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
  (* the elements of bs *)
  SUBGOAL_THEN
   `!i:B->C. i IN bs
       ==> (!x. x IN group_carrier W ==> i x IN ring_carrier w) /\
           (!x y. x IN group_carrier W /\ y IN group_carrier W
                  ==> i(group_mul W x y) = ring_add w (i x) (i y)) /\
           (!x. x IN group_carrier W ==> i(u x) = ring_mul w lam (i x)) /\
           (!x. x IN group_carrier W ==> ring_pow w (i(fb x)) p = i x)`
  (LABEL_TAC "bs") THENL
   [X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:B->C) IN Phi` MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "Phi" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* independence of bs over F_p, as a statement on sums *)
  SUBGOAL_THEN
   `!c':(B->C)->C.
        (!i. i IN bs ==> c' i IN {ring_of_int w n | n IN (:int)}) /\
        (!x. x IN group_carrier W
             ==> ring_sum w bs (\i. ring_mul w (c' i) (i x)) = ring_0 w)
        ==> !i. i IN bs ==> c' i = ring_0 w`
  (LABEL_TAC "fp") THENL
   [X_GEN_TAC `c':(B->C)->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i:B->C. i IN bs
               ==> c' i = ring_of_int w (@n. c' i = ring_of_int (w:C ring) n)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:B->C` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `(:int)`)) (concl th))) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
      DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
      ALL_TAC] THEN
    ABBREV_TAC
     `a = \i:B->C. (@n. c' i = ring_of_int (w:C ring) n) rem &p` THEN
    SUBGOAL_THEN
     `!i:B->C. i IN bs ==> ring_of_int (w:C ring) ((a:(B->C)->int) i) = c' i`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`w:C ring`; `@n. c' (i:B->C) = ring_of_int (w:C ring) n`]
        RING_OF_INT_REM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term is_select) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_independent (integer_mod_ring p)
        (FST(FM:(B->C)group#(C->(B->C)->(B->C))),(ef:int->(B->C)->(B->C))) bs`
    MP_TAC THENL
     [MP_TAC(ISPECL [`integer_mod_ring p`;
                     `FST(FM:(B->C)group#(C->(B->C)->(B->C)))`;
                     `ef:int->(B->C)->(B->C)`; `Phi:(B->C)->bool`;
                     `bs:(B->C)->bool`]
                       MODULE_INDEPENDENT_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[module_basis];
      ALL_TAC] THEN
    REWRITE_TAC[module_independent] THEN
    DISCH_THEN(MP_TAC o SPECL [`bs:(B->C)->bool`; `a:(B->C)->int`] o
               CONJUNCT2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; PRIME_IMP_NZ; IN_ELIM_THM] THEN
        X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
        REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
          MATCH_MP_TAC INT_LT_REM THEN ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
          ASM_SIMP_TAC[LE_1; PRIME_IMP_NZ]];
        ALL_TAC] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(W:B group)` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`FST(FM:(B->C)group#(C->(B->C)->(B->C)))`;
                       `bs:(B->C)->bool`;
                       `\x:B->C. RESTRICTION (group_carrier W)
                                  (\i. ring_mul (w:C ring)
                                   (ring_of_int w (a x)) (x i))`]
          GROUP_SUM) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `FM:(B->C)group#(C->(B->C)->(B->C))`)) THEN
      MP_TAC(ISPECL [`w:C ring`; `group_carrier(W:B group)`; `bs:(B->C)->bool`;
                     `\x:B->C. RESTRICTION (group_carrier W)
                                (\i. ring_mul w (ring_of_int w (a x)) (x i))`;
                     `y:B`] FREE_MODULE_GROUP_SUM_APPLY) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
        REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `z:B` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[RING_OF_INT] THEN
        USE_THEN "bs" (MP_TAC o SPEC `i:B->C`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w bs (\i:B->C. ring_mul (w:C ring) (c' i) (i y))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
        BETA_TAC THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING] THEN DISCH_TAC THEN
    X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:B->C` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ring_of_int (w:C ring)`)) (concl th) &&
      can (find_term (fun t -> t = `a:(B->C)->int`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* independence over w of bs and of the p-th powers of its elements *)
  MP_TAC(ISPECL [`w:C ring`; `\(i:B->C) (x:B). i x`; `bs:(B->C)->bool`;
                 `group_carrier(W:B group)`; `fb:B->B`]
    FROBENIUS_TWISTED_INDEPENDENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`i:B->C`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "bs" (MP_TAC o SPEC `i:B->C`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THENL
     [DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th ->
        MATCH_MP_TAC(GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "ind1")] THEN
  MP_TAC(ISPECL [`w:C ring`; `\(i:B->C) (x:B). ring_pow w (i x) p`;
                 `bs:(B->C)->bool`; `group_carrier(W:B group)`; `fb:B->B`]
    FROBENIUS_TWISTED_INDEPENDENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:B->C`; `x:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_POW THEN
      USE_THEN "bs" (MP_TAC o SPEC `i:B->C`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`i:B->C`; `x:B`] THEN STRIP_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "bs" (MP_TAC o SPEC `i:B->C`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(fun th ->
        MATCH_MP_TAC(GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `c:(B->C)->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cint") (LABEL_TAC "crel")) THEN
    USE_THEN "fp" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "cint" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i:B->C. i IN bs
               ==> c i IN ring_carrier w /\ ring_pow w (c i) p = (c i:C)`
    (LABEL_TAC "cw") THENL
     [X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
      USE_THEN "cint" (MP_TAC o SPEC `i:B->C`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
      ASM_REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w:C ring`;
                   `ring_sum w bs (\i:B->C. ring_mul w (c i) (i (x:B)))`;
                   `p:num`] FIELD_POW_EQ_0) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "crel" (MP_TAC o SPEC `x:B`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(ISPECL [`\i:B->C. ring_mul w (c i) (i (x:B))`;
                     `bs:(B->C)->bool`]
        (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
    ASM_REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN
     `!i:B->C. i IN bs
               ==> c i IN ring_carrier w /\ i (x:B) IN ring_carrier w /\
                   ring_pow w (c i) p = (c i:C)`
    (LABEL_TAC "ci") THENL
     [X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
      USE_THEN "cw" (MP_TAC o SPEC `i:B->C`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "bs" (MP_TAC o SPEC `i:B->C`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      USE_THEN "ci" (MP_TAC o SPEC `i:B->C`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "ci" (MP_TAC o SPEC `i:B->C`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(c:(B->C)->C) i`; `(i:B->C) x`] o
      check (fun th ->
        can (find_term (fun t -> t = `ring_mul (w:C ring)`)) (concl th) &&
        can (find_term (fun t -> t = `ring_pow (w:C ring)`)) (concl th) &&
        is_forall(concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "ind2")] THEN
  (* what the two families do under u and under the group operation *)
  SUBGOAL_THEN
   `ring_pow w lam p IN ring_carrier w /\ ~(lam = ring_pow w lam p:C) /\
    (!i x. i IN bs /\ x IN group_carrier W
           ==> (i:B->C) x IN ring_carrier w /\
               ring_pow w (i x) p IN ring_carrier w) /\
    (!i x. i IN bs /\ x IN group_carrier W
           ==> (i:B->C) x IN ring_carrier w) /\
    (!i x. i IN bs /\ x IN group_carrier W
           ==> ring_pow w ((i:B->C) x) p IN ring_carrier w) /\
    (!i x. i IN bs /\ x IN group_carrier W
           ==> (i:B->C) (u x) = ring_mul w lam (i x)) /\
    (!i x. i IN bs /\ x IN group_carrier W
           ==> ring_pow w ((i:B->C) (u x)) p =
               ring_mul w (ring_pow w lam p) (ring_pow w (i x) p)) /\
    (!i x y. i IN bs /\ x IN group_carrier W /\ y IN group_carrier W
             ==> (i:B->C) (group_mul W x y) = ring_add w (i x) (i y)) /\
    (!i x y. i IN bs /\ x IN group_carrier W /\ y IN group_carrier W
             ==> ring_pow w ((i:B->C) (group_mul W x y)) p =
                 ring_add w (ring_pow w (i x) p) (ring_pow w (i y) p))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW];
      GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "bs" (MP_TAC o SPEC `i:B->C`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN N ==> x IN group_carrier W`
  (LABEL_TAC "nsub") THENL
   [REWRITE_TAC[GSYM SUBSET] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* the two families together are independent on the basis of W *)
  MP_TAC(ISPECL
   [`w:C ring`; `\(i:B->C) (x:B). i x`;
    `\(i:B->C) (x:B). ring_pow w (i x) p`; `bs:(B->C)->bool`;
    `N:B->bool`] FUNCTIONS_INDEPENDENT_PAIR_CARD_LE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:B->C`; `x:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "nsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:(B->C)->C`; `c':(B->C)->C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "rel")) THEN
  MP_TAC(ISPECL
   [`w:C ring`; `\(i:B->C) (x:B). i x`;
    `\(i:B->C) (x:B). ring_pow w (i x) p`; `bs:(B->C)->bool`;
    `group_carrier(W:B group)`; `u:B->B`; `lam:C`; `ring_pow w lam p:C`]
   FUNCTIONS_INDEPENDENT_EIGEN_PAIR) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC]) THEN
  CONJ_TAC THENL [USE_THEN "cc" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN bs ==> (c:(B->C)->C) i IN ring_carrier w) /\
    (!i. i IN bs ==> (c':(B->C)->C) i IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `i:B->C` THEN DISCH_TAC THEN
    USE_THEN "cc" (MP_TAC o SPEC `i:B->C`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* a combination that vanishes on the basis of W vanishes on W *)
  ABBREV_TAC
   `L = \x:B. ring_add w
               (ring_sum w bs (\i:B->C. ring_mul w (c i) (i x)))
               (ring_sum w bs
                 (\i:B->C. ring_mul w (c' i) (ring_pow w (i x) p)))` THEN
  SUBGOAL_THEN
   `group_homomorphism (W:B group,ring_additive_group (w:C ring)) (L:B->C)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    EXPAND_TAC "L" THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [SIMP_TAC[RING_ADD; RING_SUM]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`W:B group`; `w:C ring`; `\(i:B->C) (x:B). i x`; `c:(B->C)->C`;
      `bs:(B->C)->bool`; `x:B`; `y:B`] RING_SUM_COMBINATION_ADDITIVE) THEN
    MP_TAC(ISPECL
     [`W:B group`; `w:C ring`; `\(i:B->C) (x:B). ring_pow w (i x) p`;
      `c':(B->C)->C`; `bs:(B->C)->bool`; `x:B`; `y:B`]
     RING_SUM_COMBINATION_ADDITIVE) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(prove
     (`!r a b c d:A.
          a IN ring_carrier r /\ b IN ring_carrier r /\
          c IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_add r (ring_add r a b) (ring_add r c d) =
              ring_add r (ring_add r a c) (ring_add r b d)`,
      RING_TAC)) THEN
    REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_GROUP_KERNEL) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `W:B group`;
                 `\n x. group_zpow (W:B group) x n`; `N:B->bool`;
                 `group_kernel (W:B group,ring_additive_group (w:C ring))
                               (L:B->C)`] MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[submodule] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; group_kernel; IN_ELIM_THM;
                  RING_ADDITIVE_GROUP] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "L" THEN REWRITE_TAC[] THEN
      USE_THEN "rel" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC
   `module_basis (integer_mod_ring p)
      (W:B group,(\n x. group_zpow W x n)) N` THEN
  REWRITE_TAC[module_basis] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
  EXPAND_TAC "L" THEN REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The count against a finite field k of characteristic p, for a group of    *)
(* order at most the square of the order of k.                               *)
(* ------------------------------------------------------------------------- *)

the_interface := frobenius_twisted_eigen_saved_interface;;
type_invention_error := frobenius_twisted_eigen_saved_tie;;
