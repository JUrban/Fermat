(* ========================================================================= *)
(* The local Hecke algebra T_m is reduced, without Multivariate. The file    *)
(* needs FLT/heckelocal.ml and Library/ring_det.ml.                          *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_REDUCED: if the abstract Hecke algebra HA has a     *)
(*   free Z-basis with nonzero discriminant (for a finite free Z-algebra,    *)
(*   equivalent to HA reduced) and O is a domain of characteristic 0 with    *)
(*   a residue map pl, then T_m = hecke_local_algebra O HA k pl theta has    *)
(*   no nonzero nilpotents.                                                  *)
(*                                                                           *)
(*   TENSOR_RING_FREE_BASIS (generic): the base change of a free basis is    *)
(*   a free basis of the tensor ring over the new base.                      *)
(*                                                                           *)
(*   HECKE_BASE_ALGEBRA_FREE_BASIS, HECKE_BASE_ALGEBRA_DISCRIMINANT,         *)
(*   HECKE_BASE_ALGEBRA_REDUCED.                                             *)
(*                                                                           *)
(* Proofs. The discriminant of O (x) HA in the base-changed basis is the     *)
(* image of that of HA, nonzero in characteristic 0; a nonzero nilpotent     *)
(* would make it 0 (BASIS_DISCRIMINANT_NILPOTENT), and the nilradical of a   *)
(* localization is the localization of the nilradical.                       *)
(* ========================================================================= *)

needs "FLT/heckelocal.ml";;
needs "Library/ring_det.ml";;

(* ------------------------------------------------------------------------- *)
(* Free bases under base change (TENSOR_RING_FREE_BASIS): for r-algebras s   *)
(* and t and a free basis w of t over r (free_basis of Library/ring_det.ml), *)
(* the images inr o w form a free basis of s (x)_r t over s. Spanning: the   *)
(* s-combinations of the inr(w                                               *)
(* i) form an r-submodule of the tensor module containing the pure tensors,  *)
(* x (x) y = sum_i inl(x h(c_i)) inr(w i) for y = sum_i k(c_i) w i           *)
(* (MODULE_SPAN_MODULE_TENSOR, MODULE_SPAN_MINIMAL). Independence: for each  *)
(* j the coordinate functional of w gives the r-bilinear map (x,y) -> x      *)
(* h(c_j(y)), whose lift through the tensor product (TENSOR_LIFT_GEN) reads  *)
(* off the j-th coefficient.                                                 *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_FREE_BASIS = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) n (w:num->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        free_basis (r,t) k n w
        ==> free_basis (s,tensor_ring (r,s,t) (h,k))
                       (tensor_ring_inl (r,s,t) (h,k)) n
                       (tensor_ring_inr (r,s,t) (h,k) o w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(s:B ring,tensor_ring (r:A ring,s,t:C ring) (h,k))
                     (tensor_ring_inl (r,s,t) (h:A->B,k:A->C)) /\
    ring_homomorphism(t:C ring,tensor_ring (r:A ring,s:B ring,t) (h,k))
                     (tensor_ring_inr (r,s,t) (h:A->B,k:A->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  REWRITE_TAC[free_basis; o_THM] THEN
  MATCH_MP_TAC(TAUT `a /\ c /\ b ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:num->B` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN
     DISCH_TAC THEN
     ABBREV_TAC
      `bj = \(x:B) (y:C). ring_mul s x
                            ((h:A->B) (basis_coordinates (r,t) (k:A->C) n w y
                              j))` THEN
     SUBGOAL_THEN
      `module_bilinear (r:A ring)
         (algebra_module (r,s:B ring) (h:A->B),
          algebra_module (r,t:C ring) (k:A->C),
          algebra_module (r,s) h) (bj:B->C->B)`
     ASSUME_TAC THENL
      [EXPAND_TAC "bj" THEN
       REWRITE_TAC[algebra_module; MODULE_BILINEAR; RING_ADDITIVE_GROUP] THEN
       SUBGOAL_THEN
        `!y. y IN ring_carrier t
             ==> (h:A->B) (basis_coordinates (r,t) (k:A->C) n w y j) IN
                 ring_carrier s`
       ASSUME_TAC THENL
        [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
          BASIS_COORDINATES_IN_CARRIER];
         ALL_TAC] THEN
       REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
       ASM_SIMP_TAC[RING_MUL; RING_ADD_RDISTRIB; BASIS_COORDINATES_ADD;
                    BASIS_COORDINATES_LMUL; BASIS_COORDINATES_IN_CARRIER] THEN
       ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
                     RING_HOMOMORPHISM_IN_CARRIER;
                       BASIS_COORDINATES_IN_CARRIER;
                     RING_ADD_LDISTRIB; RING_MUL_ASSOC; RING_MUL_SYM;
                       RING_MUL];
       ALL_TAC] THEN
     MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s:B ring) (h:A->B)`;
                    `algebra_module (r,t:C ring) (k:A->C)`;
                    `algebra_module (r,s:B ring) (h:A->B)`; `bj:B->C->B`]
       TENSOR_LIFT_GEN) THEN
     ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
     ABBREV_TAC
      `L = tensor_lift (r:A ring)
             (algebra_module (r,s:B ring) (h:A->B),
              algebra_module (r,t:C ring) (k:A->C))
             (algebra_module (r,s) h) (bj:B->C->B)` THEN
     DISCH_THEN(CONJUNCTS_THEN2
       (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
       ASSUME_TAC) THEN
     ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING] THEN
     REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
     RULE_ASSUM_TAC(REWRITE_RULE[algebra_module; RING_ADDITIVE_GROUP]) THEN
     SUBGOAL_THEN
      `!i. i < n
           ==> (L:((B#C->A)->bool)->B)
                 (ring_mul (tensor_ring (r,s,t) (h,k))
                    (tensor_ring_inl (r,s:B ring,t:C ring) (h:A->B,k:A->C)
                       ((c:num->B) i))
                    (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i))) =
               if i = j then c j else ring_0 s`
     ASSUME_TAC THENL
      [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[TENSOR_RING_MUL_INL_INR] THEN
       REWRITE_TAC[algebra_module] THEN ASM_SIMP_TAC[] THEN
       EXPAND_TAC "bj" THEN ASM_SIMP_TAC[BASIS_COORDINATES_BASIS] THEN
       ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THENL
        [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_1) THEN
         ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
         MATCH_MP_TAC RING_MUL_RID THEN ASM_SIMP_TAC[];
         MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
           RING_HOMOMORPHISM_0) THEN
         ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
         MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[]];
       ALL_TAC] THEN
     TRANS_TAC EQ_TRANS
      `ring_sum s {i | i < n} (\i. if i = j then (c:num->B) j else ring_0
        s)` THEN
     CONJ_TAC THENL
      [REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
       ALL_TAC] THEN
     TRANS_TAC EQ_TRANS
      `ring_sum s {i | i < n}
         (\i. (L:((B#C->A)->bool)->B)
                 (ring_mul (tensor_ring (r,s,t) (h,k))
                    (tensor_ring_inl (r,s:B ring,t:C ring) (h:A->B,k:A->C)
                       ((c:num->B) i))
                    (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i))))` THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
     MP_TAC(ISPECL
      [`ring_additive_group (tensor_ring (r:A ring,s:B ring,t:C ring)
                                         (h:A->B,k:A->C))`;
       `ring_additive_group (s:B ring)`; `L:((B#C->A)->bool)->B`;
       `{i:num | i < n}`;
       `\i. ring_mul (tensor_ring (r,s,t) (h,k))
              (tensor_ring_inl (r,s:B ring,t:C ring) (h:A->B,k:A->C)
                 ((c:num->B) i))
              (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i))`]
       GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
     ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                  GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_NUMSEG_LT;
                  FINITE_RESTRICT; o_DEF] THEN
     ANTS_TAC THENL
      [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
       MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
       DISCH_THEN(SUBST1_TAC o SYM)] THEN
     ASM_REWRITE_TAC[] THEN
     FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
       GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
         can (term_match [] `group_homomorphism (G,H) (f:X->Y)`) (concl
           th))) THEN
     REWRITE_TAC[RING_ADDITIVE_GROUP];
    SUBGOAL_THEN
      `group_carrier(FST(tensor_module (r:A ring)
          (algebra_module (r,s:B ring) (h:A->B),
           algebra_module (r,t:C ring) (k:A->C)))) SUBSET
       {x | ?c. (!i. i < n ==> c i IN ring_carrier s) /\
                x = ring_sum (tensor_ring (r,s,t) (h,k)) {i | i < n}
                      (\i. ring_mul (tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k) (c i))
                             (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i)))}`
     MP_TAC THENL
      [ALL_TAC;
       ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING;
         RING_ADDITIVE_GROUP] THEN
       REWRITE_TAC[SUBSET; IN_ELIM_THM]] THEN
     MP_TAC(REWRITE_RULE[GSYM(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
                                      algebra_module);
                         GSYM(ISPECL [`r:A ring`; `t:C ring`; `k:A->C`]
                                      algebra_module);
                         RING_ADDITIVE_GROUP]
      (ISPECL [`r:A ring`; `ring_additive_group (s:B ring)`;
               `\a x. ring_mul (s:B ring) ((h:A->B) a) x`;
               `ring_additive_group (t:C ring)`;
               `\a y. ring_mul (t:C ring) ((k:A->C) a) y`]
        MODULE_SPAN_MODULE_TENSOR)) THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     MATCH_MP_TAC(REWRITE_RULE[submodule; PAIR] (ISPECL
      [`r:A ring`;
       `FST(tensor_module (r:A ring)
          (algebra_module (r,s:B ring) (h:A->B),
           algebra_module (r,t:C ring) (k:A->C)))`;
       `SND(tensor_module (r:A ring)
          (algebra_module (r,s:B ring) (h:A->B),
           algebra_module (r,t:C ring) (k:A->C)))`]
       MODULE_SPAN_MINIMAL)) THEN
     REPEAT CONJ_TAC THENL
      [ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING] THEN
        REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
        SUBGOAL_THEN
         `!c. (!i. i < n ==> c i IN ring_carrier s)
              ==> !i. i < n
                      ==> ring_mul (tensor_ring (r,s,t) (h,k))
                            (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                               (h:A->B,k:A->C) (c i))
                            (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i)) IN
                          ring_carrier (tensor_ring (r,s,t) (h,k))`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [SMT_TAC[RING_SUM];
          EXISTS_TAC `\i:num. ring_0 (s:B ring)` THEN REWRITE_TAC[RING_0] THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
          REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
                                        (h:A->B,k:A->C)`;
                         `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                            (h:A->B,k:A->C)`] RING_HOMOMORPHISM_0) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC RING_MUL_LZERO THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          X_GEN_TAC `z:(B#C->A)->bool` THEN
          DISCH_THEN(X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC) THEN
          EXISTS_TAC `\i. ring_neg s ((c:num->B) i)` THEN
          ASM_SIMP_TAC[RING_NEG] THEN
          W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o lhand o snd) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
             DISCH_THEN(SUBST1_TAC o SYM)] THEN
          MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
                                        (h:A->B,k:A->C)`;
                         `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                            (h:A->B,k:A->C)`] RING_HOMOMORPHISM_NEG) THEN
          ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LNEG THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          MAP_EVERY X_GEN_TAC [`z1:(B#C->A)->bool`; `z2:(B#C->A)->bool`] THEN
          DISCH_THEN(CONJUNCTS_THEN2
           (X_CHOOSE_THEN `c1:num->B` STRIP_ASSUME_TAC)
           (X_CHOOSE_THEN `c2:num->B` STRIP_ASSUME_TAC)) THEN
          EXISTS_TAC `\i. ring_add s ((c1:num->B) i) ((c2:num->B) i)` THEN
          ASM_SIMP_TAC[RING_ADD] THEN
          W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
             DISCH_THEN(SUBST1_TAC o SYM)] THEN
          MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
                                        (h:A->B,k:A->C)`;
                         `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                            (h:A->B,k:A->C)`] RING_HOMOMORPHISM_ADD) THEN
          ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_RDISTRIB THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
       REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`a:A`;
         `z:(B#C->A)->bool`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
           EXISTS_TAC `r:A ring` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!x. x IN ring_carrier s
              ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                (h:A->B,k:A->C) x IN
                  ring_carrier (tensor_ring (r,s,t) (h,k))`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!i. i < n
              ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
                    ((w:num->C) i) IN ring_carrier (tensor_ring (r,s,t) (h,k))`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `t:C ring` THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        EXISTS_TAC `\i. ring_mul s ((h:A->B) a) ((c:num->B) i)` THEN
        ASM_SIMP_TAC[RING_MUL] THEN
        MP_TAC(ISPECL
         [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`; `a:A`;
          `ring_sum (tensor_ring (r,s,t) (h,k)) {i | i < n}
            (\i. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
              (h:A->B,k:A->C))
                   (tensor_ring_inl (r,s,t) (h,k) ((c:num->B) i))
                   (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i)))`]
          TENSOR_RING_SMUL) THEN
        ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
                                      (h:A->B,k:A->C)`;
                       `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                          (h:A->B,k:A->C)`] RING_HOMOMORPHISM_MUL) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
        MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
       REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `z:(B#C->A)->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))) THEN
        SUBGOAL_THEN
         `(!x. x IN ring_carrier s
               ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                 (h:A->B,k:A->C) x IN
                   ring_carrier (tensor_ring (r,s,t) (h,k))) /\
          (!y. y IN ring_carrier t
               ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring)
                 (h:A->B,k:A->C) y IN
                   ring_carrier (tensor_ring (r,s,t) (h,k))) /\
          (!i. (h:A->B) (basis_coordinates (r,t) (k:A->C) n (w:num->C) y i) IN
               ring_carrier s) /\
          (!i. basis_coordinates (r,t) (k:A->C) n (w:num->C) y i IN
            ring_carrier r)`
        STRIP_ASSUME_TAC THENL
         [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
           [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
             EXISTS_TAC `s:B ring` THEN
            ASM_REWRITE_TAC[];
            MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
              EXISTS_TAC `t:C ring` THEN
            ASM_REWRITE_TAC[];
            MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
              EXISTS_TAC `r:A ring` THEN
            ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER];
            ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER]];
          ALL_TAC] THEN
        EXISTS_TAC `\i. ring_mul s (x:B)
                          ((h:A->B) (basis_coordinates (r,t) (k:A->C) n
                                       (w:num->C) y i))` THEN
        ASM_SIMP_TAC[RING_MUL] THEN
        MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                       `x:B`; `y:C`] TENSOR_RING_MUL_INL_INR) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN
         `!i. (k:A->C) (basis_coordinates (r,t) k n (w:num->C) y i) IN
           ring_carrier t`
        ASSUME_TAC THENL
         [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) (y:C) =
          ring_sum (tensor_ring (r,s,t) (h,k)) {i | i < n}
            (\i. ring_mul (tensor_ring (r,s,t) (h,k))
                   (tensor_ring_inl (r,s,t) (h,k)
                      (h (basis_coordinates (r,t) k n (w:num->C) y i)))
                   (tensor_ring_inr (r,s,t) (h,k) (w i)))`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`k:A->C`; `r:A ring`; `t:C ring`; `n:num`; `w:num->C`;
                         `y:C`] BASIS_COORDINATES_EXPAND) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM
            th]) THEN
          MP_TAC(ISPECL
             [`\i. ring_mul (t:C ring)
                     ((k:A->C) (basis_coordinates (r,t) k n (w:num->C) y
                       i)) (w i)`;
              `{i:num | i < n}`]
             (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
               `ring_homomorphism(t:C ring,
                                  tensor_ring (r:A ring,s:B ring,t)
                                    (h:A->B,k:A->C))
                                 (tensor_ring_inr (r,s,t) (h,k))`))) THEN
            ANTS_TAC THENL
             [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
               REPEAT STRIP_TAC THEN
              MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
              DISCH_THEN SUBST1_TAC] THEN
            REWRITE_TAC[o_DEF] THEN
            MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN
            MP_TAC(ISPECL [`t:C ring`;
                           `tensor_ring (r:A ring,s:B ring,t:C ring)
                             (h:A->B,k:A->C)`;
                           `tensor_ring_inr (r:A ring,s:B ring,t:C ring)
                              (h:A->B,k:A->C)`] RING_HOMOMORPHISM_MUL) THEN
            ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
            MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`;
              `k:A->C`;
                           `basis_coordinates (r,t) (k:A->C) n (w:num->C) y i`]
              TENSOR_RING_INL_INR) THEN
            ASM_SIMP_TAC[];
          ALL_TAC] THEN
        W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`s:B ring`;
                       `tensor_ring (r:A ring,s:B ring,t:C ring)
                         (h:A->B,k:A->C)`;
                       `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                          (h:A->B,k:A->C)`] RING_HOMOMORPHISM_MUL) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
        MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* T_m is reduced. A finite Z-basis w of the abstract Hecke algebra HA       *)
(* base-changes to an O-basis of O (x) HA (HECKE_BASE_ALGEBRA_FREE_BASIS)    *)
(* whose discriminant is the image of that of HA                             *)
(* (HECKE_BASE_ALGEBRA_DISCRIMINANT, by                                      *)
(* BASIS_DISCRIMINANT_HOMOMORPHIC_IMAGE). If the discriminant of HA is       *)
(* nonzero (for a finite free Z-algebra, equivalent to HA reduced) and O     *)
(* is a domain of characteristic 0, then O (x) HA has no nonzero             *)
(* nilpotents (HECKE_BASE_ALGEBRA_REDUCED, by                                *)
(* BASIS_DISCRIMINANT_NILPOTENT), and neither has its localization T_m       *)
(* (HECKE_LOCAL_ALGEBRA_REDUCED, by NILRADICAL_LOCALIZATION).                *)
(* ------------------------------------------------------------------------- *)

let HECKE_BASE_ALGEBRA_FREE_BASIS = prove
 (`!(O:B ring) (HA:A ring) n (w:num->A).
        free_basis (integer_ring,HA) (ring_of_int HA) n w
        ==> free_basis (O,hecke_base_algebra O HA)
              (tensor_ring_inl (integer_ring,O,HA)
                               (ring_of_int O,ring_of_int HA)) n
              (tensor_ring_inr (integer_ring,O,HA)
                               (ring_of_int O,ring_of_int HA) o w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_base_algebra] THEN
  MATCH_MP_TAC TENSOR_RING_FREE_BASIS THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let HECKE_BASE_ALGEBRA_DISCRIMINANT = prove
 (`!(O:B ring) (HA:A ring) n (w:num->A).
        free_basis (integer_ring,HA) (ring_of_int HA) n w
        ==> basis_discriminant (O,hecke_base_algebra O HA)
              (tensor_ring_inl (integer_ring,O,HA)
                               (ring_of_int O,ring_of_int HA)) n
              (tensor_ring_inr (integer_ring,O,HA)
                               (ring_of_int O,ring_of_int HA) o w) =
            ring_of_int O
              (basis_discriminant (integer_ring,HA) (ring_of_int HA) n w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPEC `O:B ring` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[SWAP_FORALL_THM] HECKE_BASE_ALGEBRA_FREE_BASIS))) THEN
  REWRITE_TAC[hecke_base_algebra] THEN DISCH_TAC THEN
  MATCH_MP_TAC BASIS_DISCRIMINANT_HOMOMORPHIC_IMAGE THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
               RING_HOMOMORPHISM_TENSOR_RING_INL;
               RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
  X_GEN_TAC `a:int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `HA:A ring`;
                 `ring_of_int (O:B ring)`; `ring_of_int (HA:A ring)`; `a:int`]
    TENSOR_RING_INL_INR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT;
            RING_HOMOMORPHISM_TENSOR_RING_INL;
            RING_HOMOMORPHISM_TENSOR_RING_INR;
            RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let HECKE_BASE_ALGEBRA_REDUCED = prove
 (`!(O:B ring) (HA:A ring) n (w:num->A).
        integral_domain O /\ ring_char O = 0 /\
        free_basis (integer_ring,HA) (ring_of_int HA) n w /\
        ~(basis_discriminant (integer_ring,HA) (ring_of_int HA) n w = &0)
        ==> !x. ring_nilpotent (hecke_base_algebra O HA) x
                ==> x = ring_0 (hecke_base_algebra O HA)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = ring_0 (hecke_base_algebra (O:B ring) (HA:A ring))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`tensor_ring_inl (integer_ring,O:B ring,HA:A ring)
       (ring_of_int O,ring_of_int HA)`;
    `O:B ring`; `hecke_base_algebra (O:B ring) (HA:A ring)`; `n:num`;
    `tensor_ring_inr (integer_ring,O:B ring,HA:A ring)
       (ring_of_int O,ring_of_int HA) o (w:num->A)`; `x:(B#A->int)->bool`]
    BASIS_DISCRIMINANT_NILPOTENT) THEN
  ASM_SIMP_TAC[HECKE_BASE_ALGEBRA_FREE_BASIS; HECKE_BASE_ALGEBRA_DISCRIMINANT;
               RING_OF_INT_EQ_0_CHAR_0] THEN
  REWRITE_TAC[hecke_base_algebra] THEN
  SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
           RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let HECKE_LOCAL_ALGEBRA_REDUCED = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K) n (w:num->A).
        residue_map (O,k) pl /\ ring_homomorphism(HA,k) theta /\
        integral_domain O /\ ring_char O = 0 /\
        free_basis (integer_ring,HA) (ring_of_int HA) n w /\
        ~(basis_discriminant (integer_ring,HA) (ring_of_int HA) n w = &0)
        ==> radical (hecke_local_algebra O HA k pl theta)
                    {ring_0 (hecke_local_algebra O HA k pl theta)} =
            {ring_0 (hecke_local_algebra O HA k pl theta)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`; `theta:A->K`]
    HECKE_CHAR_KERNEL_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `S = ring_carrier (hecke_base_algebra (O:B ring) (HA:A ring)) DIFF
        hecke_char_kernel O HA (k:K ring) (pl:B->K) (theta:A->K)` THEN
  SUBGOAL_THEN `ring_multsys (hecke_base_algebra (O:B ring) (HA:A ring))
                             (S:((B#A->int)->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_local_algebra] THEN
  ASM_SIMP_TAC[NILRADICAL_LOCALIZATION] THEN
  SUBGOAL_THEN
   `radical (hecke_base_algebra (O:B ring) (HA:A ring))
            {ring_0 (hecke_base_algebra O HA)} =
    {ring_0 (hecke_base_algebra O HA)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[RADICAL_0] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:(B#A->int)->bool` THEN EQ_TAC THENL
     [ASM_MESON_TAC[HECKE_BASE_ALGEBRA_REDUCED];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_NILPOTENT_0]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_multsys]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `z:((B#A->int)->bool)#((B#A->int)->bool)->bool` THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:(B#A->int)->bool`; `b:(B#A->int)->bool`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`hecke_base_algebra (O:B ring) (HA:A ring)`;
                   `S:((B#A->int)->bool)->bool`;
                   `ring_0 (hecke_base_algebra (O:B ring) (HA:A ring))`;
                   `b:(B#A->int)->bool`] RING_LOCALEQUIV_EQ_0_GEN) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ring_1 (hecke_base_algebra (O:B ring) (HA:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_1];
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 (hecke_base_algebra (O:B ring) (HA:A ring))`;
      `ring_1 (hecke_base_algebra (O:B ring) (HA:A ring))`] THEN
    ASM_SIMP_TAC[RING_LOCALIZATION_0]]);;
