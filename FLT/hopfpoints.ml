(* ========================================================================= *)
(* Dual bases of finite free algebras and points of Cartier duals            *)
(* (pdivisibleheight.ml can use them without loading flatcases.ml).          *)
(*                                                                           *)
(* A finite basis b of s over r makes s finite and flat                      *)
(* (FINITE_FLAT_ALGEBRA_MODULE_BASIS) and has a dual basis l in the dual     *)
(* module (ALGEBRA_MODULE_DUAL_BASIS), with the r-linear maps commuting with *)
(* finite sums (DUAL_MODULE_RING_SUM, an alias). For s cocommutative, sums   *)
(* in the Cartier dual s* = cartier_ring (r,s) h (d,e) are taken pointwise   *)
(* (CARTIER_RING_SUM_APPLY), every element of s* expands along the dual      *)
(* basis (CARTIER_RING_DUAL_BASIS_EXPANSION), and evaluation at a y in s is  *)
(* r-linear on s* (CARTIER_RING_EVALUATION_DUAL). So a point ph of s* in w   *)
(* is determined by the values ph(l y) (CARTIER_POINTS_DUAL_BASIS, by        *)
(* finflat.ml's HOPF_POINTS_RING_SUM), and so is the convolution of two      *)
(* points of s (HOPF_CONV_POINTS_DUAL_BASIS, using                           *)
(* MODULE_HOMOMORPHISM_ALGEBRA_RING_SUM and                                  *)
(* MODULE_HOMOMORPHISM_DUAL_ALGEBRA_SCALE). RING_SUM_DOUBLE_SWAP_FACTOR      *)
(* rearranges double sums in a ring, as flatcases.ml's Cartier pairing       *)
(* needs.                                                                    *)
(* ========================================================================= *)

needs "FLT/finflat.ml";;
needs "Algebra/hopf.ml";;

let FINITE_FLAT_ALGEBRA_MODULE_BASIS = prove
 (`!r s (h:A->B) b.
        ring_homomorphism(r,s) h /\ FINITE b /\
        module_basis r (algebra_module (r,s) h) b
        ==> finite_algebra (r,s) h /\ flat_algebra (r,s) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[finite_algebra; flat_algebra] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module; module_basis; finitely_generated_module] THEN
    STRIP_TAC THEN EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `algebra_module (r,s) (h:A->B)`] FLAT_MODULE_ISOMORPHIC) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ALGEBRA_MODULE;
               FLAT_MODULE_FREE_MODULE] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  EXISTS_TAC `\c. group_sum (FST(algebra_module (r,s) (h:A->B))) b
                    (\x. SND(algebra_module (r,s) h) (c x) x)` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_FREE_MODULE_BASIS THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]);;

let ALGEBRA_MODULE_DUAL_BASIS = prove
 (`!r s (h:A->B) b.
        ring_homomorphism(r,s) h /\ FINITE b /\
        module_basis r (algebra_module (r,s) h) b
        ==> ?l. (!y. y IN b
                     ==> l y IN
                         group_carrier(FST(dual_module r
                                             (algebra_module (r,s) h)))) /\
                (!y z. y IN b /\ z IN b
                       ==> l y z = if y = z then ring_1 r else ring_0 r) /\
                (!x. x IN ring_carrier s
                     ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `algebra_module (r,s) (h:A->B)`;
                 `\c. group_sum (FST(algebra_module (r,s) (h:A->B))) b
                        (\x. SND(algebra_module (r,s) h) (c x) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->B->A` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  RULE_ASSUM_TAC(SIMP_RULE[GROUP_SUM_RING_ADDITIVE_GROUP;
                           ASSUME `FINITE(b:B->bool)`]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> is_comb(concl th) &&
           can (find_term ((=) `v:B->B->A`)) (concl th) &&
           not(is_forall(concl th)))) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
              FREE_MODULE_OPERATIONS] THEN
  STRIP_TAC THEN
  EXISTS_TAC `\y. RESTRICTION (ring_carrier s) (\x. (v:B->B->A) x y)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                RESTRICTION_IN_EXTENSIONAL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CARRIER_FREE_MODULE; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RESTRICTION; RING_ADD; RING_MUL] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[RING_MUL]];
    MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[RESTRICTION]] THEN
    SUBGOAL_THEN `(v:B->B->A) z = free_module_basis (r:A ring) b z`
     (fun th -> ASM_REWRITE_TAC[th; free_module_basis; RESTRICTION]) THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `free_module_basis (r:A ring) (b:B->bool) z` o
      check (fun th -> is_forall(concl th) &&
        let c = snd(dest_imp(snd(dest_forall(concl th)))) in
        is_eq c && is_comb(lhs c) && rator(lhs c) = `v:B->B->A`)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[free_module_basis] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s b (\x. if x = z then (z:B) else ring_0 s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:A->B)(ring_1 r) = ring_1 s /\ (h:A->B)(ring_0 r) = ring_0 s`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
      ASM_REWRITE_TAC[RING_SUM_DELTA]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      let c = snd(dest_imp(snd(dest_forall(concl th)))) in
      is_eq c && is_var(rhs c))) THEN
    ASM_REWRITE_TAC[]]);;

(* An alias of DUAL_MODULE_ALGEBRA_RING_SUM of Library/modules.ml (an        *)
(* alpha-equivalent statement).                                              *)

let DUAL_MODULE_RING_SUM = DUAL_MODULE_ALGEBRA_RING_SUM;;

let CARTIER_RING_SUM_APPLY = prove
 (`!r s (h:A->B) d e i k (fa:K->B->A) x.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE k /\
        (!j. j IN k
             ==> fa j IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        x IN ring_carrier s
        ==> ring_sum (cartier_ring (r,s) h (d,e)) k fa x =
            ring_sum r k (\j. fa j x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] RING_ADDITIVE_GROUP_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM(MATCH_MP GROUP_SUM_RING_ADDITIVE_GROUP
    (ASSUME `FINITE(k:K->bool)`))] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`FST(dual_module r (algebra_module (r,s) (h:A->B)))`;
    `ring_additive_group r:A group`; `\f:B->A. f x`; `k:K->bool`;
    `fa:K->B->A`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_const(rator(lhs(concl th))) &&
      fst(dest_const(rator(lhs(concl th)))) = "ring_additive_group")) THEN
    REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP];
    REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP];
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; DUAL_MODULE; SUBSET; FORALL_IN_IMAGE;
                 RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    X_GEN_TAC `f:B->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:B->A) IN
      group_carrier(FST(dual_module r (algebra_module (r,s) (h:A->B))))`
    MP_TAC THENL
     [ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ASM_SIMP_TAC[FINITE_RESTRICT];
    ASM_REWRITE_TAC[]]);;

let CARTIER_RING_DUAL_BASIS_EXPANSION = prove
 (`!r s (h:A->B) d e i b l fm.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        fm IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> fm = ring_sum (cartier_ring (r,s) h (d,e)) b
                  (\y. ring_mul (cartier_ring (r,s) h (d,e))
                        (RESTRICTION (ring_carrier s)
                           (\x. ring_mul r (fm y) (e x))) (l y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN b ==> (fm:B->A) y IN ring_carrier r /\
                   (!x. x IN ring_carrier s
                        ==> (l:B->B->A) y x IN ring_carrier r)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `fm IN group_carrier(FST(dual_module r (algebra_module (r,s) (h:A->B))))`
    THEN ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `l:B->B->A`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "dual_module")) (concl th))) THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN b
        ==> SND (dual_module r (algebra_module (r,s) (h:A->B)))
              ((fm:B->A) y) (l y) IN
            group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `FST(dual_module r (algebra_module (r,s) (h:A->B)))`;
                   `SND(dual_module r (algebra_module (r,s) (h:A->B)))`]
      MODULE_SMUL) THEN
    REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_DUAL_MODULE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (cartier_ring (r,s) h (d,e)) b
      (\y. SND (dual_module r (algebra_module (r,s) (h:A->B)))
               ((fm:B->A) y) (l y))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hopf_conv")) (concl th))) THEN
    ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(s:B ring)` THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `fm IN group_carrier(FST(dual_module r (algebra_module (r,s) (h:A->B))))`
    THEN ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    SUBGOAL_THEN
     `ring_sum (cartier_ring (r,s) h (d,e)) b
        (\y. SND (dual_module r (algebra_module (r,s) (h:A->B)))
                 ((fm:B->A) y) (l y)) IN
      group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        is_const(rator(lhs(concl th))) &&
        fst(dest_const(rator(lhs(concl th)))) = "ring_carrier")) THEN
      REWRITE_TAC[RING_SUM];
      ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `b:B->bool`;
                   `\y. SND (dual_module r (algebra_module (r,s) (h:A->B)))
                          ((fm:B->A) y) (l y)`; `x:B`]
      CARTIER_RING_SUM_APPLY) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [MATCH_MP th (ASSUME `(x:B) IN ring_carrier s`)]) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `fm:B->A`;
                   `\y:B. (l:B->B->A) y x`; `\y:B. y`; `b:B->bool`]
      DUAL_MODULE_RING_SUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]]);;

let CARTIER_POINTS_DUAL_BASIS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph fm.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        fm IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> ph fm = ring_sum w b (\y. ring_mul w (u(fm y)) (ph(l y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`; `l:B->B->A`; `fm:B->A`]
    CARTIER_RING_DUAL_BASIS_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
    `\a. RESTRICTION (ring_carrier s) (\x:B. ring_mul r a ((e:B->A) x))`;
    `u:A->W`; `ph:(B->A)->W`; `fm:B->A`; `l:B->B->A`; `b:B->bool`]
    HOPF_POINTS_RING_SUM)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  UNDISCH_TAC
   `fm IN group_carrier(FST(dual_module r (algebra_module (r,s) (h:A->B))))`
  THEN ASM_SIMP_TAC[IN_DUAL_MODULE; MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                    RING_ADDITIVE_GROUP] THEN
  ASM SET_TAC[]);;

let MODULE_HOMOMORPHISM_ALGEBRA_RING_SUM = prove
 (`!r w (u:A->W) (M:C group#(A->C->C)) (f:K->C->W) k.
        ring_homomorphism(r,w) u /\ FINITE k /\
        (!i. i IN k ==> module_homomorphism r (M,algebra_module (r,w) u) (f i))
        ==> module_homomorphism r (M,algebra_module (r,w) u)
              (\z. ring_sum w k (\i. f i z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w k (\i. ring_add w ((f:K->C->W) i x) (f i y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:C`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w k (\i. ring_mul w ((u:A->W) a) ((f:K->C->W) i x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]]);;

let MODULE_HOMOMORPHISM_DUAL_ALGEBRA_SCALE = prove
 (`!r w (u:A->W) (M:C group#(A->C->C)) L c.
        ring_homomorphism(r,w) u /\
        module_homomorphism r (M,ring_module r) L /\ c IN ring_carrier w
        ==> module_homomorphism r (M,algebra_module (r,w) u)
              (\z. ring_mul w (u(L z)) c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; ring_module] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN group_carrier(FST(M:C group#(A->C->C)))
                    ==> (u:A->W)(L z) IN ring_carrier w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`] RING_HOMOMORPHISM_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB];
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let HOPF_CONV_POINTS_DUAL_BASIS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l q q' x.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        q IN hopf_points (r,s,w) (h,u) /\ q' IN hopf_points (r,s,w) (h,u) /\
        x IN ring_carrier s
        ==> hopf_conv (r,s,w) (h,u) d q q' x =
            ring_sum w b
             (\y1. ring_sum w b
                    (\y2. ring_mul w
                           (u(hopf_conv (r,s,r) (h,(\x. x)) d (l y1) (l y2) x))
                           (ring_mul w (q y1) (q' y2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ASM_REWRITE_TAC[hopf_conv; RESTRICTION; o_THM] THEN
  SUBGOAL_THEN
   `(d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (r,s,s) (h,h))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                  (h,tensor_ring_inl (r,s,s) (h,h) o h)
                  (d:B->(B#B->A)->bool)` THEN
    REWRITE_TAC[algebra_homomorphism] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (r,s,s) (h,h))` THEN
  SPEC_TAC(`(d:B->(B#B->A)->bool) x`,`z:(B#B->A)->bool`) THEN
  MATCH_MP_TAC TENSOR_RING_LINEAR_EQ THEN
  EXISTS_TAC `algebra_module (r,w) (u:A->W)` THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,w) (h:A->B,u:A->W) q /\
    algebra_homomorphism (r,s,w) (h:A->B,u:A->W) q'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `q IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
    UNDISCH_TAC `q' IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
    SIMP_TAC[IN_HOPF_POINTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `w:W ring`; `h:A->B`;
                 `h:A->B`; `u:A->W`; `q:B->W`; `q':B->W`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,s) (h,h))
      (tensor_ring_inl (r,s,s) (h:A->B,h) o h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2. y1 IN b /\ y2 IN b
            ==> tensor_ring_lift (r,s,s,r) (h:A->B,h,(\x. x))
                  ((l:B->B->A) y1,l y2) IN
                group_carrier(FST(dual_module r
                  (algebra_module (r,tensor_ring (r,s,s) (h,h))
                                  (tensor_ring_inl (r,s,s) (h,h) o h)))) /\
                !x y. x IN ring_carrier s /\ y IN ring_carrier s
                      ==> tensor_ring_lift (r,s,s,r) (h,h,(\x. x))
                            (l y1,l y2)
                            (module_tensor r
                              (algebra_module (r,s) h,algebra_module (r,s) h)
                              x y) =
                          ring_mul r (l y1 x) (l y2 y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_LIFT_DUAL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_RING_SUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y1:B` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_RING_SUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_ALGEBRA_SCALE THEN
    ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`y1:B`; `y2:B`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "module_tensor")) (concl th) &&
        can (find_term ((=) `l:B->B->A`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      SUBGOAL_THEN
       `module r (algebra_module (r,tensor_ring (r,s,s) (h,h))
                    (tensor_ring_inl (r,s,s) (h:A->B,h) o h))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP DUAL_MODULE th))]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SMT_TAC[algebra_homomorphism; SUBSET]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN b ==> (q:B->W) y IN ring_carrier w /\
                   (q':B->W) y IN ring_carrier w /\
                   (l:B->B->A) y x1 IN ring_carrier r /\
                   l y x2 IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[algebra_homomorphism; RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[algebra_homomorphism; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "dual_module")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "tensor_ring")) (concl th)))) THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(q:B->W) x1 =
    ring_sum w b (\y. ring_mul w ((u:A->W)((l:B->B->A) y x1)) (q y)) /\
    (q':B->W) x2 = ring_sum w b (\y. ring_mul w (u(l y x2)) (q' y))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [MATCH_MP th (ASSUME `(x1:B) IN ring_carrier s`)]) THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                     `q:B->W`; `\y:B. (l:B->B->A) y x1`; `\y:B. y`;
                     `b:B->bool`] HOPF_POINTS_RING_SUM);
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [MATCH_MP th (ASSUME `(x2:B) IN ring_carrier s`)]) THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                     `q':B->W`; `\y:B. (l:B->B->A) y x2`; `\y:B. y`;
                     `b:B->bool`] HOPF_POINTS_RING_SUM)] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN b
        ==> (u:A->W)((l:B->B->A) y x1) IN ring_carrier w /\
            u(l y x2) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w b
     (\y1. ring_mul w
            (ring_mul w ((u:A->W)((l:B->B->A) y1 x1)) ((q:B->W) y1))
            (ring_sum w b (\y. ring_mul w (u(l y x2)) ((q':B->W) y))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[RING_SUM; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w b
     (\y2. ring_mul w
            (ring_mul w ((u:A->W)((l:B->B->A) y1 x1)) ((q:B->W) y1))
            (ring_mul w (u(l y2 x2)) ((q':B->W) y2)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`y1:B`; `y2:B`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "module_tensor")) (concl th) &&
      can (find_term ((=) `l:B->B->A`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b c d:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r /\ d IN ring_carrier r
                  ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
                      ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
  ASM_SIMP_TAC[]);;

let RING_SUM_DOUBLE_SWAP_FACTOR = prove
 (`!r (U:K->K->L->A) Q P k t.
        FINITE k /\ FINITE t /\
        (!i j y. i IN k /\ j IN k /\ y IN t ==> U i j y IN ring_carrier r) /\
        (!i j. i IN k /\ j IN k ==> Q i j IN ring_carrier r) /\
        (!y. y IN t ==> P y IN ring_carrier r)
        ==> ring_sum r t
             (\y. ring_mul r
                   (ring_sum r k (\i. ring_sum r k
                     (\j. ring_mul r (U i j y) (Q i j))))
                   (P y)) =
            ring_sum r k (\i. ring_sum r k
             (\j. ring_mul r (Q i j)
                   (ring_sum r t (\y. ring_mul r (U i j y) (P y)))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r t (\y. ring_sum r k (\i. ring_sum r k
      (\j. ring_mul r (ring_mul r ((U:K->K->L->A) i j y) (Q i j)) (P y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:L` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r k (\i. ring_mul r (ring_sum r k
        (\j. ring_mul r ((U:K->K->L->A) i j y) (Q i j))) (P y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL; RING_SUM]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r t (\y. ring_mul r ((Q:K->K->A) i j)
      (ring_mul r ((U:K->K->L->A) i j y) (P y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:L` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r
                  ==> ring_mul r (ring_mul r a b) c =
                      ring_mul r b (ring_mul r a c)`) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]]);;

let CARTIER_RING_EVALUATION_DUAL = prove
 (`!r s (h:A->B) d e i y.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        y IN ring_carrier s
        ==> RESTRICTION (ring_carrier(cartier_ring (r,s) h (d,e))) (\f. f y) IN
            group_carrier(FST(dual_module r
              (algebra_module (r,cartier_ring (r,s) h (d,e))
                (\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  ASM_SIMP_TAC[IN_DUAL_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
              RESTRICTION_IN_EXTENSIONAL] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  ASM_SIMP_TAC[RESTRICTION; RING_ADD; RING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`; `f:B->A`]
      IN_DUAL_MODULE) THEN
    ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    MAP_EVERY X_GEN_TAC [`f:B->A`; `g:B->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`] CARTIER_RING_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `f:B->A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `SND(dual_module r (algebra_module (r,s) (h:A->B))) a f IN
      group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(ISPECL [`r:A ring`;
                     `FST(dual_module r (algebra_module (r,s) (h:A->B)))`;
                     `SND(dual_module r (algebra_module (r,s) (h:A->B)))`]
        MODULE_SMUL) THEN
      REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_DUAL_MODULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RESTRICTION]]);;
