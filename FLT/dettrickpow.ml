(* ========================================================================= *)
(* The determinant trick with a power.                                       *)
(* MODULE_DETERMINANT_TRICK_POWER: if b is a finite subset of an R-module    *)
(* and d b lies in j (span b) for an ideal j, then some a in j makes         *)
(* d^CARD b - a kill span b (a relation matrix d I - C with C in j and its   *)
(* adjugate; the case d = 1 is MODULE_DETERMINANT_TRICK_RELATIVE).           *)
(* MODULE_DETERMINANT_TRICK_POWER_FAITHFUL: for a faithful module generated  *)
(* by b, d^CARD b lies in j.                                                 *)
(* ========================================================================= *)

needs "Library/linear_algebra.ml";;

let MODULE_DETERMINANT_TRICK_POWER = prove
 (`!r G (e:A->B->B) b j d.
        module r (G,e) /\ ring_ideal r j /\ FINITE b /\
        b SUBSET group_carrier G /\ d IN ring_carrier r /\
        (!x. x IN b
             ==> e d x IN
                 module_ideal_product r (G,e) j (module_span r (G,e) b))
        ==> ?a. a IN j /\
                !y. y IN module_span r (G,e) b
                    ==> e (ring_sub r (ring_pow r d (CARD b)) a) y =
                        group_id G`,
  let dtp_detkill = prove
   (`!r G (e:A->B->B) b (f:B->B->A) l.
          module r (G,e) /\ FINITE b /\ b SUBSET group_carrier G /\
          l IN b /\
          (!i j. i IN b /\ j IN b ==> f i j IN ring_carrier r) /\
          (!i. i IN b ==> group_sum G b (\j. e (f i j) j) = group_id G)
          ==> e (ring_det r b f) l = group_id G`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!w:B. w IN b ==> w IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_det r b (f:B->B->A)) l IN group_carrier G`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL; RING_DET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                   `b:B->bool`; `\y:B. ring_cofactor r b (f:B->B->A) y l`;
                   `f:B->B->A`; `\w:B. w`] MODULE_GROUP_SUM_SMUL_EXPAND) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_SIMP_TAC[RING_COFACTOR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G b (\y. (e:A->B->B) (ring_cofactor r b (f:B->B->A) y l)
         (group_sum G b (\w. e (f y w) w))) = group_id G`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
      ASM_SMT_TAC[MODULE_SMUL_ID; RING_COFACTOR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G b (\w. (e:A->B->B) (ring_sum r b
         (\y. ring_mul r (ring_cofactor r b (f:B->B->A) y l) (f y w))) w) =
      group_sum G b (\w. if w = l then e (ring_det r b f) l else group_id G)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_DET_ADJUGATE_COLUMNS] THEN
      ASM_CASES_TAC `w:B = l` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(l:B = w)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[MODULE_0_SMUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_SUM_DELTA] THEN MESON_TAC[]) in
  let dtp_rel = prove
   (`!r G (e:A->B->B) b j d.
          module r (G,e) /\ ring_ideal r j /\ FINITE b /\
          b SUBSET group_carrier G /\ d IN ring_carrier r /\
          (!x. x IN b
               ==> e d x IN
                   module_ideal_product r (G,e) j (module_span r (G,e) b))
          ==> ?f. (!z w. z IN b /\ w IN b
                         ==> f z w IN ring_carrier r /\
                             ring_sub r (f z w)
                               (if z = w then d else ring_0 r) IN j) /\
                  (!z. z IN b
                       ==> group_sum G b (\w. e (f z w) w) = group_id G)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!w:B. w IN b ==> w IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:B. z IN b ==> ?c. (!w. c w IN j) /\
                           (e:A->B->B) d z = group_sum G b (\w. e (c w) w)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `C:B->B->A`) THEN
    SUBGOAL_THEN `!z w:B. z IN b ==> (C:B->B->A) z w IN j` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!z w:B. z IN b ==> (C:B->B->A) z w IN ring_carrier r`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    EXISTS_TAC
     `\z w:B. ring_sub r (if z = w then d else ring_0 r) ((C:B->B->A) z w)` THEN
    BETA_TAC THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(if (z:B) = w then d else ring_0 r) IN ring_carrier (r:A ring)`
      ASSUME_TAC THENL
       [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB; RING_RULE
       `ring_sub (r:A ring) (ring_sub r x y) x = ring_neg r y`] THEN
      ASM_SMT_TAC[IN_RING_IDEAL_NEG];
      ALL_TAC] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(e:A->B->B) d z = group_sum G b (\w. e ((C:B->B->A) z w) w)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G b (\w. (e:A->B->B) (if z = w then d else ring_0 r) w) =
      e d z`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(e:A->B->B) d z IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `group_sum G b
          (\w:B. if w = z then (e:A->B->B) d z else group_id G)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
        ASM_CASES_TAC `w:B = z` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `~(z:B = w)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_MESON_TAC[]; ASM_SMT_TAC[MODULE_0_SMUL]];
        ASM_SIMP_TAC[GROUP_SUM_DELTA]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
       `\w:B. ring_sub r (if z = w then d else ring_0 r) ((C:B->B->A) z w)`;
       `(C:B->B->A) z`] MODULE_GROUP_SUM_SMUL_ADD) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w:B. w IN b
            ==> ring_add r (ring_sub r (if z = w then d else ring_0 r)
                                       ((C:B->B->A) z w))
                           (C z w) = (if z = w then d else ring_0 r)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(if (z:B) = w then d else ring_0 r) IN ring_carrier (r:A ring)`
      ASSUME_TAC THENL
       [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE `ring_add (r:A ring) (ring_sub r x y) y = x`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G b (\w. (e:A->B->B) (ring_add r (ring_sub r
         (if z = w then d else ring_0 r) ((C:B->B->A) z w)) (C z w)) w) =
      group_sum G b (\w. e (if z = w then d else ring_0 r) w)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[GROUP_MUL_RCANCEL; GROUP_MUL_LID; GROUP_ID]
     `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
                ==> y = group_mul G x y ==> x = group_id G`) THEN
    REWRITE_TAC[GROUP_SUM]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `j:A->bool`; `d:A`] dtp_rel) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ring_sub r (ring_pow r d (CARD(b:B->bool))) (ring_det r b (f:B->B->A))` THEN
  SUBGOAL_THEN `ring_det r b (f:B->B->A) IN ring_carrier r` ASSUME_TAC THENL
   [REWRITE_TAC[RING_DET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (r:A ring) d (CARD(b:B->bool)) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `b:B->bool`; `f:B->B->A`; `d:A`]
      RING_DET_DIAGONAL_CONGRUENCE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP IN_RING_IDEAL_NEG o
      CONJ (ASSUME `ring_ideal r (j:A->bool)`)) THEN
    ASM_SIMP_TAC[RING_NEG_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e) b SUBSET
    {m | m IN group_carrier G /\
         !a. a IN {ring_det r b (f:B->B->A)}
             ==> (e:A->B->B) a m = group_id G}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TORSION_BY_SET; SING_SUBSET] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `l:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:A` THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC dtp_detkill THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
  DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_RULE `ring_sub (r:A ring) x (ring_sub r x y) = y`] THEN
  ASM_MESON_TAC[]);;

let MODULE_DETERMINANT_TRICK_POWER_FAITHFUL = prove
 (`!r G (e:A->B->B) b j d.
        module r (G,e) /\ ring_ideal r j /\ FINITE b /\
        b SUBSET group_carrier G /\
        module_span r (G,e) b = group_carrier G /\
        module_annihilator r (G,e) = {ring_0 r} /\ d IN ring_carrier r /\
        (!x. x IN b
             ==> e d x IN module_ideal_product r (G,e) j (group_carrier G))
        ==> ring_pow r d (CARD b) IN j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `j:A->bool`; `d:A`] MODULE_DETERMINANT_TRICK_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_pow r d (CARD(b:B->bool))) (a:A) IN
    module_annihilator r (G:B group,e:A->B->B)`
  MP_TAC THENL
   [REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SING; RING_SUB_EQ_0; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;
