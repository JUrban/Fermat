(* ========================================================================= *)
(* Hecke data, the module ML is finite and free.                             *)
(* For a Noetherian complete local ring (r,m), a finitely generated r-module *)
(* V with commuting r-linear operators op g (g IN gens), and an r-algebra    *)
(* map alg from r onto a field k with values thetabar g, let mtheta be the   *)
(* kernel of the evaluation poly_extend (r,k) alg thetabar on the            *)
(* polynomial ring P = poly_ring r gens (a maximal ideal) and let ML be the  *)
(* localization of V, as a P-module through the operators, at the            *)
(* complement of mtheta, seen as an r-module through the constants. Then ML  *)
(* is finitely generated over r, and free when V has a finite basis.         *)
(*                                                                           *)
(* The main statement is COHCARRIER_HECKEDATA_ML_FINITE_FREE (free = a       *)
(* finite module basis).                                                     *)
(*                                                                           *)
(* Route: the operator subalgebra T of the bicommutant is a finite r-algebra *)
(* (V is Noetherian), so T has an idempotent splitting with maximal ideals   *)
(* mb i. If 1 is in the image of mtheta in T, some q outside mtheta kills    *)
(* V and ML is trivial. Otherwise that image is a maximal ideal mb i of T,   *)
(* the corner e_i V is the localization of V at the complement of mtheta,    *)
(* so it is r-isomorphic to ML, and e_i V is a direct summand of V.          *)
(* The helpers are local lets.                                               *)
(* ========================================================================= *)

needs "FLT/iharalocal.ml";;
needs "FLT/heckedata.ml";;
needs "FLT/iharasplit.ml";;
needs "FLT/iharacornerring.ml";;

let COHCARRIER_HECKEDATA_ML_FINITE_FREE =
  let HML_MODULE_UNIT_SMUL_BIJECTIVE = prove
   (`!(l:L ring) (H:C group) (t:L->C->C) u.
          module l (H,t) /\ ring_unit l u
          ==> !y. y IN group_carrier H
                  ==> ?!z. z IN group_carrier H /\ t u z = y`,
    (* Library/modules.ml *)
    ACCEPT_TAC MODULE_UNIT_SMUL_BIJECTIVE) in

  let HML_MODULE_FRACTIONATE_IS_LOCALIZED_MODULE = prove
   (`!(r:A ring) s (G:B group) (e:A->B->B).
          ring_multsys r s /\ module r (G,e)
          ==> is_localized_module r s (G,e)
               (FST(module_localization r s (G,e)),
                \c. SND(module_localization r s (G,e)) (ring_fractionate r s c))
               (module_fractionate r s (G,e))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[is_localized_module] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ring_multsys];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_localization (r:A ring) s`;
                     `FST(module_localization r s (G:B group,e:A->B->B))`;
                     `SND(module_localization r s (G:B group,e:A->B->B))`;
                     `ring_fractionate (r:A ring) s a`]
        HML_MODULE_UNIT_SMUL_BIJECTIVE) THEN
      ASM_SIMP_TAC[PAIR; MODULE_MODULE_LOCALIZATION; RING_UNIT_FRACTIONATE];
      X_GEN_TAC `w:(B#A->bool)` THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `b:A`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `b:A`] THEN
      ASM_SIMP_TAC[ring_fractionate; module_fractionate] THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION; RING_MULTSYS; RING_1] THEN
      MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
      ASM_SIMP_TAC[RING_MULTSYS; MODULE_SMUL; RING_MUL; RING_1; SND] THEN
      ASM_SIMP_TAC[RING_MUL_LID] THEN ASM_SMT_TAC[module_def];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `(y:B,ring_1 r:A)` o
        REWRITE_RULE[module_fractionate]) THEN
      ASM_SIMP_TAC[MODULE_LOCALEQUIV_REFL; RING_MULTSYS] THEN
      REWRITE_TAC[module_localequiv; SND] THEN
      STRIP_TAC THEN EXISTS_TAC `u:A` THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
      UNDISCH_TAC `(e:A->B->B) (ring_mul r u (ring_1 r)) x =
                   e (ring_mul r u (ring_1 r)) y` THEN
      ASM_SIMP_TAC[RING_MUL_RID]]) in

  let HML_IS_LOCALIZED_MODULE_LIFT_WD = prove
   (`!(r:A ring) S (G:B group) s (H:C group) t (N:D group) u f k
      y x a x' a' w w'.
          ring_multsys r S /\ module r (G,s) /\ module r (H,t) /\
          module r (N,u) /\
          module_homomorphism r ((G,s),(H,t)) f /\
          module_homomorphism r ((G,s),(N,u)) k /\
          (!x y. x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
                 ==> ?c. c IN S /\ s c x = s c y) /\
          (!a z1 z2. a IN S /\ z1 IN group_carrier N /\
                     z2 IN group_carrier N /\ u a z1 = u a z2 ==> z1 = z2) /\
          y IN group_carrier H /\ x IN group_carrier G /\
          x' IN group_carrier G /\ a IN S /\ a' IN S /\
          t a y = f x /\ t a' y = f x' /\
          w IN group_carrier N /\ w' IN group_carrier N /\
          u a w = k x /\ u a' w' = k x'
          ==> w = w'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (a':A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT]) THEN
    SUBGOAL_THEN `(f:B->C) ((s:A->B->B) a' (x:B)) = f (s a (x':B))` MP_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [SYM th] THEN ASSUME_TAC th) THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th] THEN ASSUME_TAC th) THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL; RING_MUL_SYM];
      DISCH_TAC] THEN
    SUBGOAL_THEN `?c:A. c IN S /\ (s:A->B->B) c (s a' x) = s c (s a x')`
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASSUME_TAC th) THEN
      ASM_SMT_TAC[MODULE_SMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `k:B->D`) THEN
    MAP_EVERY (fun tm -> ASSUME_TAC(MATCH_MP MODULE_SMUL (ASSUME tm)) THEN
                         ASSUME_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME tm)))
     [`module r (G:B group,s:A->B->B)`; `module r (N:D group,u:A->D->D)`] THEN
    SUBGOAL_THEN `!b z. b IN ring_carrier r /\ z IN group_carrier G
                        ==> (u:A->D->D) b ((k:B->D) z) = k (s b z)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r (a':A) a = ring_mul r a a'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->D->D) (ring_mul r c (ring_mul r a' a)) w =
                  u (ring_mul r c (ring_mul r a' a)) w'` ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV)
        [ASSUME `ring_mul r (a':A) a = ring_mul r a a'`] THEN
      SIMP_TAC[MATCH_MP MODULE_MUL_SMUL (ASSUME
          `module r (N:D group,u:A->D->D)`);
               RING_MUL; ASSUME `(a:A) IN ring_carrier r`;
               ASSUME `(a':A) IN ring_carrier r`; ASSUME
                   `(c:A) IN ring_carrier r`;
               ASSUME `(w:D) IN group_carrier N`;
               ASSUME `(w':D) IN group_carrier N`] THEN
      REWRITE_TAC[ASSUME `(u:A->D->D) a w = k (x:B)`;
                  ASSUME `(u:A->D->D) a' w' = k (x':B)`] THEN
      SIMP_TAC[ASSUME `!b z. b IN ring_carrier r /\ z IN group_carrier G
                             ==> (u:A->D->D) b ((k:B->D) z) = k (s b z)`;
               MATCH_MP MODULE_SMUL (ASSUME `module r (G:B group,s:A->B->B)`);
               ASSUME `(a:A) IN ring_carrier r`;
               ASSUME `(a':A) IN ring_carrier r`; ASSUME
                   `(c:A) IN ring_carrier r`;
               ASSUME `(x:B) IN group_carrier G`;
               ASSUME `(x':B) IN group_carrier G`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r (c:A) (ring_mul r a' a) IN S` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ASM_SMT_TAC[]]) in

  let HML_LOCALIZED_LIFT_ALGEBRA = prove
   (`!(r:A ring) (G:B group) s (M:C group) v h a1 a2 m1 m2 x1 x2 c.
          module r (G,s) /\ module r (M,v) /\
          module_homomorphism r ((G,s),(M,v)) h /\
          a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ c IN ring_carrier r /\
          m1 IN group_carrier M /\ m2 IN group_carrier M /\
          x1 IN group_carrier G /\ x2 IN group_carrier G /\
          v a1 m1 = h x1 /\ v a2 m2 = h x2
          ==> v (ring_mul r a1 a2) (group_mul M m1 m2) =
              h (group_mul G (s a2 x1) (s a1 x2)) /\
              v a1 (v c m1) = h (s c x1) /\
              v (ring_1 r) m1 = m1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT]) THEN
    SUBGOAL_THEN `!z. z IN group_carrier M ==> (v:A->C->C) (ring_1 r) z = z`
    ASSUME_TAC THENL [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    MP_TAC(MATCH_MP MODULE_SMUL_MUL (ASSUME
        `module r (M:C group,v:A->C->C)`)) THEN
    MP_TAC(MATCH_MP MODULE_SMUL (ASSUME `module r (G:B group,s:A->B->B)`)) THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME
        `module r (M:C group,v:A->C->C)`)) THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(v:A->C->C) (ring_mul r a1 a2) m1 = v a2 (v a1 m1) /\
                    v (ring_mul r a1 a2) m2 = v a1 (v a2 m2)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        can (find_term ((=) `ring_mul (r:A ring)`)) (concl th) &&
        is_forall (concl th))) THEN
      ASM_SIMP_TAC[RING_MUL];
      ASM_SMT_TAC[RING_MUL_SYM]]) in

  let HML_IS_LOCALIZED_MODULE_LIFT = prove
   (`!(r:A ring) S (G:B group) s (H:C group) t (N:D group) u f k.
          ring_multsys r S /\ module r (G,s) /\ module r (H,t) /\
          module r (N,u) /\
          module_homomorphism r ((G,s),(H,t)) f /\
          module_homomorphism r ((G,s),(N,u)) k /\
          is_localized_module r S (G,s) (H,t) f /\
          (!a z. a IN S /\ z IN group_carrier N
                 ==> ?!w. w IN group_carrier N /\ u a w = z)
          ==> ?g. module_homomorphism r ((H,t),(N,u)) g /\
                  !x. x IN group_carrier G ==> g (f x) = k x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(DESTRUCT_TAC "Ssub units surj eqv" o
      REWRITE_RULE[is_localized_module]) THEN
    SUBGOAL_THEN `!a:A. a IN S ==> a IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    SUBGOAL_THEN
        `(!x:B. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
                  (!x:B. x IN group_carrier G ==> (k:B->D) x IN
                      group_carrier N)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_ALT]; ALL_TAC] THEN
    SUBGOAL_THEN `!a z1 z2. a IN S /\ z1 IN group_carrier N /\
                            z2 IN group_carrier N /\ (u:A->D->D) a z1 = u a z2
                            ==> z1 = z2` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`a:A`; `(u:A->D->D) a z1`] (ASSUME
       `!a z. a IN S /\ z IN group_carrier N
              ==> ?!w. w IN group_carrier N /\ (u:A->D->D) a w = z`)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
          (ASSUME `module r (N:D group,u:A->D->D)`)];
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(MP_TAC o SPECL [`z1:D`; `z2:D`] o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `g = \y:C. @w:D. w IN group_carrier N /\
                      ?x a. x IN group_carrier G /\ a IN S /\
                            (t:A->C->C) a y = (f:B->C) x /\ (u:A->D->D) a w =
                                (k:B->D) x` THEN
    SUBGOAL_THEN `!y w x a. y IN group_carrier H /\ w IN group_carrier N /\
                            x IN group_carrier G /\ a IN S /\
                            (t:A->C->C) a y = (f:B->C) x /\
                                (u:A->D->D) a w = k x
                            ==> (g:C->D) y = w` (LABEL_TAC "char") THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `w':D` THEN BETA_TAC THEN
      EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `x':B` (X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC))) THEN
        MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                       `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                       `f:B->C`; `k:B->D`; `y:C`; `x':B`; `a':A`; `x:B`; `a:A`;
                       `w':D`; `w:D`] HML_IS_LOCALIZED_MODULE_LIFT_WD) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXISTS_TAC [`x:B`; `a:A`] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN group_carrier H
                      ==> ?x a. x IN group_carrier G /\ a IN S /\
                                (t:A->C->C) a y = (f:B->C) x /\
                                (g:C->D) y IN group_carrier N /\
                                (u:A->D->D) a (g y) = (k:B->D)
                                    x` (LABEL_TAC "rep") THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?x a. x IN group_carrier G /\ a IN S /\
                          (t:A->C->C) a y = (f:B->C) x` STRIP_ASSUME_TAC THENL
       [USE_THEN "surj" (fun th -> ACCEPT_TAC (MP (SPEC `y:C` th)
          (ASSUME `(y:C) IN group_carrier H`)));
        ALL_TAC] THEN
      SUBGOAL_THEN `?w. w IN group_carrier N /\ (u:A->D->D) a w = k (x:B)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL [`a:A`; `(k:B->D) x`] (ASSUME
         `!a z. a IN S /\ z IN group_carrier N
                ==> ?!w. w IN group_carrier N /\ (u:A->D->D) a w = z`)) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[]; REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `a:A`] THEN
      USE_THEN "char" (MP_TAC o SPECL [`y:C`; `w:D`; `x:B`; `a:A`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `g:C->D` THEN REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y:C` th)
      (ASSUME `(y:C) IN group_carrier H`))) THEN
      MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`y1:C`; `y2:C`] THEN STRIP_TAC THEN
      USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y1:C` th)
      (ASSUME `(y1:C) IN group_carrier H`))) THEN
      USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y2:C` th)
      (ASSUME `(y2:C) IN group_carrier H`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `x2:B` (X_CHOOSE_THEN `a2:A`
          STRIP_ASSUME_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `a1:A`
          STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "char" MATCH_MP_TAC THEN REMOVE_THEN "rep" (K ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`group_mul G ((s:A->B->B) a2 x1) (s a1 x2)`;
      `ring_mul r (a1:A) a2`] THEN
      SUBGOAL_THEN `(a1:A) IN ring_carrier r /\ (a2:A) IN ring_carrier r`
          STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC(ASSUME
          `!a:A. a IN S ==> a IN ring_carrier r`) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
      `t:A->C->C`; `f:B->C`; `a1:A`; `a2:A`; `y1:C`; `y2:C`;
      `x1:B`; `x2:B`; `ring_1 r:A`] HML_LOCALIZED_LIFT_ALGEBRA) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `N:D group`;
      `u:A->D->D`; `k:B->D`; `a1:A`; `a2:A`;
      `(g:C->D) y1`; `(g:C->D) y2`; `x1:B`; `x2:B`; `ring_1 r:A`]
      HML_LOCALIZED_LIFT_ALGEBRA) THEN
      ASM_REWRITE_TAC[RING_1] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC GROUP_MUL THEN REPEAT CONJ_TAC) THEN
      TRY(MATCH_MP_TAC(MATCH_MP MODULE_SMUL
      (ASSUME `module r (G:B group,s:A->B->B)`)) THEN CONJ_TAC) THEN
      FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
      MESON_TAC[RING_MULTSYS; ASSUME `ring_multsys r (S:A->bool)`;
      ASSUME `(a1:A) IN S`; ASSUME `(a2:A) IN S`]];
      MAP_EVERY X_GEN_TAC [`c:A`; `y:C`] THEN STRIP_TAC THEN
      USE_THEN "rep" (fun th -> MP_TAC (MP (SPEC `y:C` th)
      (ASSUME `(y:C) IN group_carrier H`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A`
          STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "char" MATCH_MP_TAC THEN REMOVE_THEN "rep" (K ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`(s:A->B->B) c x`; `a:A`] THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
      [MATCH_MP_TAC(ASSUME `!a:A. a IN S ==> a IN ring_carrier r`) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `H:C group`;
      `t:A->C->C`; `f:B->C`; `a:A`; `a:A`; `y:C`; `y:C`;
      `x:B`; `x:B`; `c:A`] HML_LOCALIZED_LIFT_ALGEBRA) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `s:A->B->B`; `N:D group`;
      `u:A->D->D`; `k:B->D`; `a:A`; `a:A`;
      `(g:C->D) y`; `(g:C->D) y`; `x:B`; `x:B`; `c:A`]
      HML_LOCALIZED_LIFT_ALGEBRA) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      REPEAT CONJ_TAC THEN
      FIRST (map (fun tm -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME tm)) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC)
      [`module r (G:B group,s:A->B->B)`; `module r (H:C group,t:A->C->C)`;
      `module r (N:D group,u:A->D->D)`] @ [ASM_REWRITE_TAC[] THEN NO_TAC]);
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REMOVE_THEN "char" MATCH_MP_TAC THEN REMOVE_THEN "rep" (K ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `ring_1 r:A`] THEN
      SUBGOAL_THEN
          `(f:B->C) x IN group_carrier H /\ (k:B->D) x IN group_carrier N`
      STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL (ASSUME
          `module r (H:C group,t:A->C->C)`);
      MATCH_MP MODULE_1_SMUL (ASSUME `module r (N:D group,u:A->D->D)`);
      MATCH_MP (CONJUNCT1(CONJUNCT2 RING_MULTSYS))
      (ASSUME `ring_multsys r (S:A->bool)`)]]) in

  let HML_LOCALIZED_ROUNDTRIP = prove
   (`!(r:A ring) S (G:B group) s (H:C group) t (N:D group) u f k g h.
          ring_multsys r S /\ module r (H,t) /\ module r (N,u) /\
          is_localized_module r S (G,s) (H,t) f /\
          module_homomorphism r ((H,t),(N,u)) g /\
          module_homomorphism r ((N,u),(H,t)) h /\
          (!x. x IN group_carrier G ==> g (f x) = k x) /\
          (!x. x IN group_carrier G ==> h (k x) = f x)
          ==> !y. y IN group_carrier H ==> h (g y) = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(DESTRUCT_TAC "Ssub units surj eqv" o
      REWRITE_RULE[is_localized_module]) THEN
    USE_THEN "surj" (fun th -> MP_TAC (MP (SPEC `y:C` th)
      (ASSUME `(y:C) IN group_carrier H`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT] (ASSUME
      `module_homomorphism r ((H:C group,t:A->C->C),(N:D
          group,u:A->D->D)) g`)) THEN
    MP_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT] (ASSUME
      `module_homomorphism r ((N:D group,u:A->D->D),(H:C
          group,t:A->C->C)) h`)) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:C->D) y IN group_carrier N /\
                  (h:D->C) (g y) IN group_carrier H /\
                  (t:A->C->C) a y IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL
          (ASSUME `module r (H:C group,t:A->C->C)`)) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:A->C->C) a ((h:D->C) ((g:C->D) y)) = t a y`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(h:D->C) ((g:C->D) ((t:A->C->C) a y))` THEN
      CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS `(h:D->C) ((u:A->D->D) a ((g:C->D) y))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        SUBST1_TAC(ASSUME `(t:A->C->C) a y = (f:B->C) x`) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "units" (MP_TAC o SPECL [`a:A`; `(t:A->C->C) a y`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`(h:D->C) ((g:C->D) y)`; `y:C`] o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC]) in

  let HML_IS_LOCALIZED_MODULE_ISOMORPHISM = prove
   (`!(r:A ring) S (G:B group) s (H:C group) t (N:D group) u f k.
          ring_multsys r S /\ module r (G,s) /\ module r (H,t) /\
          module r (N,u) /\
          module_homomorphism r ((G,s),(H,t)) f /\
          module_homomorphism r ((G,s),(N,u)) k /\
          is_localized_module r S (G,s) (H,t) f /\
          is_localized_module r S (G,s) (N,u) k
          ==> ?g. module_isomorphism r ((H,t),(N,u)) g /\
                  !x. x IN group_carrier G ==> g (f x) = k x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                   `N:D group`; `u:A->D->D`; `H:C group`; `t:A->C->C`;
                   `k:B->D`; `f:B->C`] HML_IS_LOCALIZED_MODULE_LIFT) THEN
    MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                   `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                   `f:B->C`; `k:B->D`] HML_IS_LOCALIZED_MODULE_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ACCEPT_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[is_localized_module]
       (ASSUME `is_localized_module r S (G:B group,s:A->B->B)
                  (N:D group,u:A->D->D) k`))));
      DISCH_THEN(X_CHOOSE_THEN `g12:C->D` STRIP_ASSUME_TAC)] THEN
    ANTS_TAC THENL
     [ACCEPT_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[is_localized_module]
       (ASSUME `is_localized_module r S (G:B group,s:A->B->B)
                  (H:C group,t:A->C->C) f`))));
      DISCH_THEN(X_CHOOSE_THEN `g21:D->C` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `g12:C->D` THEN
    ASM_REWRITE_TAC[module_isomorphism; group_isomorphism] THEN
    EXISTS_TAC `g21:D->C` THEN REWRITE_TAC[group_isomorphisms] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `module_homomorphism r
        ((H:C group,t:A->C->C),(N:D group,u:A->D->D)) g12`) THEN
      SIMP_TAC[module_homomorphism];
      MP_TAC(ASSUME `module_homomorphism r
        ((N:D group,u:A->D->D),(H:C group,t:A->C->C)) g21`) THEN
      SIMP_TAC[module_homomorphism];
      MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                     `H:C group`; `t:A->C->C`; `N:D group`; `u:A->D->D`;
                     `f:B->C`; `k:B->D`; `g12:C->D`; `g21:D->C`]
        HML_LOCALIZED_ROUNDTRIP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL [`r:A ring`; `S:A->bool`; `G:B group`; `s:A->B->B`;
                     `N:D group`; `u:A->D->D`; `H:C group`; `t:A->C->C`;
                     `k:B->D`; `f:B->C`; `g21:D->C`; `g12:C->D`]
        HML_LOCALIZED_ROUNDTRIP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]) in

  let HML_TRIVIAL_MODULE_FG_FREE = prove
   (`!(r:A ring) (M:B group#(A->B->B)).
          module r M /\ trivial_group(FST M)
          ==> finitely_generated_module r M /\
              ?b. FINITE b /\ module_basis r M b`,
    GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
    REWRITE_TAC[trivial_group; FST] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[FINITE_SING; FST];
      EXISTS_TAC `{}:B->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; module_basis; module_independent;
                  EMPTY_SUBSET; SUBSET_EMPTY] THEN
      CONJ_TAC THENL [MESON_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
        ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
        REWRITE_TAC[SING_SUBSET] THEN
        FIRST_ASSUM(MP_TAC o SPEC `{}:B->bool` o
                    MATCH_MP SUBMODULE_MODULE_SPAN) THEN
        SIMP_TAC[submodule; subgroup_of]]]) in

  let HML_OP_SUBALGEBRA_SCALAR_HOM = prove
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

  let HML_OP_SUBALGEBRA_ELEMENTS = prove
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

  let HML_OP_SUBALGEBRA_FINITE = prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
          noetherian_ring r /\ module r (V,e) /\
          finitely_generated_module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x))
          ==> finite_algebra
                (r,cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
                (\a. RESTRICTION (group_carrier V) (e a))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] HML_OP_SUBALGEBRA_SCALAR_HOM) THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] HML_OP_SUBALGEBRA_ELEMENTS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `Ts = cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
                       (gens:G->bool) (op:G->B->B)` THEN
    STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[finite_algebra] THEN
    SUBGOAL_THEN `!f:B->B x. f IN ring_carrier Ts /\ x IN group_carrier V
                             ==> f x IN group_carrier V` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP
        (ASSUME `(f:B->B) IN ring_carrier Ts`)) THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`]
      NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `Ts:(B->B) ring`;
                   `\a. RESTRICTION (group_carrier V) ((e:A->B->B) a)`]
      MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
      `algebra_module (r,Ts)
         (\a. RESTRICTION (group_carrier V) ((e:A->B->B) a))`]
      NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finitely_generated_module]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`;
      `algebra_module (r,Ts)
         (\a. RESTRICTION (group_carrier V) ((e:A->B->B) a))`;
      `product_module b (\v:B. (V:B group,e:A->B->B))`;
      `\x:B->B. RESTRICTION b (\i. x i)`]
      NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
      ALL_TAC;
      MATCH_MP_TAC NOETHERIAN_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`r:A ring`;
      `algebra_module (r,Ts)
         (\a. RESTRICTION (group_carrier V) ((e:A->B->B) a))`;
      `\v:B. (V:B group,e:A->B->B)`; `\v:B (x:B->B). x v`; `b:B->bool`]
      MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(i:B) IN group_carrier V` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[algebra_module; MODULE_HOMOMORPHISM_ALT;
                  RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[algebra_module; product_module] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[module_monomorphism; group_monomorphism; th] THEN
      MP_TAC th) THEN
    REWRITE_TAC[module_homomorphism] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    MAP_EVERY X_GEN_TAC [`x:B->B`; `y:B->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!v:B. v IN b ==> (x:B->B) v = y v` ASSUME_TAC THENL
     [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `v:B`) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B->B) IN ring_carrier Ts`)) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(y:B->B) IN ring_carrier Ts`)) THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:B` THEN
    ASM_CASES_TAC `(z:B) IN group_carrier V` THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `V:B group`;
                     `e:A->B->B`; `x:B->B`; `y:B->B`; `b:B->bool`]
        MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `(x:B->B) IN EXTENSIONAL (group_carrier V) /\
                    (y:B->B) IN EXTENSIONAL (group_carrier V)` MP_TAC THENL
       [REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_EXTENSIONAL] THEN
      DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `z:B`)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) in

  let HML_EPIMORPHIC_IMAGE_MAXIMAL = prove
   (`!(P:A ring) (Tr:B ring) h mt.
          ring_epimorphism (P,Tr) h /\ maximal_ideal P mt /\
          ~(ring_1 Tr IN IMAGE h mt)
          ==> maximal_ideal Tr (IMAGE h mt) /\
              !c. c IN ring_carrier P ==> (h c IN IMAGE h mt <=> c IN mt)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
    UNDISCH_TAC `maximal_ideal (P:A ring) mt` THEN
    REWRITE_TAC[maximal_ideal; PROPER_IDEAL; NOT_EXISTS_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal Tr (IMAGE (h:A->B) mt)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
      EXISTS_TAC `P:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!K. ring_ideal Tr K /\ IMAGE (h:A->B) mt SUBSET K /\ ~(ring_1 Tr IN K)
          ==> {x | x IN ring_carrier P /\ h x IN K} = mt`
    ASSUME_TAC THENL
     [X_GEN_TAC `K:B->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `{x | x IN ring_carrier P /\ (h:A->B) x IN K}`) THEN
      REWRITE_TAC[PSUBSET; SUBSET; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`P:A ring`; `Tr:B ring`; `h:A->B`; `K:B->bool`]
        RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `!x. x IN mt ==> x IN ring_carrier P /\ (h:A->B) x IN K`
        (fun th -> REWRITE_TAC[th]) THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`P:A ring`; `mt:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
          ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
          MP_TAC(ISPECL [`h:A->B`; `mt:A->bool`; `x:A`] FUN_IN_IMAGE) THEN
          ASM SET_TAC[]];
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `{x | x IN ring_carrier P /\ (h:A->B) x IN IMAGE h mt} = mt`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `{x | x IN ring_carrier P /\ (h:A->B) x IN IMAGE h mt} = mt` THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[maximal_ideal; PROPER_IDEAL; NOT_EXISTS_THM; PSUBSET] THEN
    X_GEN_TAC `K:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `K:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(IMAGE (h:A->B) mt = K)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN IMAGE (h:A->B) (ring_carrier P)` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`Tr:B ring`; `K:B->bool`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `{x | x IN ring_carrier P /\ (h:A->B) x IN K} = mt` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `(y:B) IN K` THEN ASM_REWRITE_TAC[]]) in

  let HML_MODULE_MLR = prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
      thetabar.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k)
          ==> module r
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar)
                        (poly_const r a)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC
     `ring_localization (poly_ring (r:A ring) gens)
       (ring_carrier(poly_ring r gens) DIFF
        cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
          thetabar)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `poly_ring (r:A ring) (gens:G->bool)`;
        `ring_localization (poly_ring (r:A ring) gens)
          (ring_carrier(poly_ring r gens) DIFF
           cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
             thetabar)`;
        `poly_const r:A->(G->num)->A`;
        `ring_fractionate (poly_ring (r:A ring) gens)
          (ring_carrier(poly_ring r gens) DIFF
           cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
             thetabar)`] RING_HOMOMORPHISM_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
      MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PAIR] THEN
      MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_ML THEN ASM_REWRITE_TAC[]]) in

  let HML_ML_TRIVIAL_CASE = prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
      thetabar q.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
          q IN ring_carrier(poly_ring r gens) DIFF
               cohcarrier_heckedata_mtheta r gens k alg thetabar /\
          q IN module_annihilator (poly_ring r gens)
                 (cohcarrier_heckedata_module r (V,e) gens op)
          ==> finitely_generated_module r
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar)
                        (poly_const r a))) /\
              ?b. FINITE b /\
                  module_basis r
                   (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                    \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                             thetabar)
                          (ring_fractionate (poly_ring r gens)
                            (ring_carrier(poly_ring r gens) DIFF
                             cohcarrier_heckedata_mtheta r gens k alg thetabar)
                            (poly_const r a)))
                   b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC HML_TRIVIAL_MODULE_FG_FREE THEN CONJ_TAC THENL
     [MATCH_MP_TAC HML_MODULE_MLR THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[cohcarrier_heckedata_ml] THEN
      MATCH_MP_TAC TRIVIAL_MODULE_LOCALIZATION THEN
      EXISTS_TAC `q:(G->num)->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
        MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_MODULE THEN
        ASM_REWRITE_TAC[]]]) in

  let HML_CORNER_LOCALIZED = prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op n ee mb i.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          ihara_idempotent_splitting
            (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) n ee mb /\
          i < n
          ==> ring_homomorphism
                (poly_ring r gens,
                 cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
                (cohcarrier_heckedata_op_alg_hom r (V,e) gens op) /\
              module (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
                     (V,I) /\
              is_localized_module (poly_ring r gens)
                {c | c IN ring_carrier(poly_ring r gens) /\
                     ~(cohcarrier_heckedata_op_alg_hom r (V,e) gens op c IN
                       mb i)}
                (V,cohcarrier_heckedata_op_alg_hom r (V,e) gens op)
                (subgroup_generated V (ihara_corner_submodule (V,I) (ee i)),
                 cohcarrier_heckedata_op_alg_hom r (V,e) gens op)
                (ee i)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                   `IMAGE (op:G->B->B) gens`]
      MODULE_BICOMMUTANT_FAMILY_MODULE) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism
        (poly_ring r gens,
         cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
        (cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
          (gens:G->bool) op)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`poly_ring (r:A ring) (gens:G->bool)`;
        `module_bicommutant_family r (V:B group,e:A->B->B)
           (IMAGE (op:G->B->B) gens)`;
        `ring_carrier(cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
           (gens:G->bool) op)`;
        `cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
           (gens:G->bool) op`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
               (gens:G->bool) op)
             (V:B group,I:(B->B)->B->B)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
           (gens:G->bool) op`;
        `module_bicommutant_family r (V:B group,e:A->B->B)
           (IMAGE (op:G->B->B) gens)`;
        `\x:B->B. x`; `V:B group`; `I:(B->B)->B->B`]
       MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
       [REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                    RING_HOMOMORPHISM_INCLUSION];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
         (gens:G->bool) op`;
      `n:num`; `ee:num->B->B`; `mb:num->(B->B)->bool`; `V:B group`;
      `I:(B->B)->B->B`; `i:num`]
     IHARA_SPLITTING_CORNER_IS_LOCALIZED_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (gens:G->bool)`;
      `cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
         (gens:G->bool) op`;
      `cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
         (gens:G->bool) op`;
      `(mb:num->(B->B)->bool) i`; `V:B group`; `I:(B->B)->B->B`;
      `subgroup_generated V
         (ihara_corner_submodule (V:B group,I:(B->B)->B->B)
           ((ee:num->B->B) i))`;
      `I:(B->B)->B->B`; `I ((ee:num->B->B) i)`]
     IS_LOCALIZED_MODULE_RESTRICT_SCALARS_COMAP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_THM; ETA_AX]) in

  let HML_CORNER_ISO = prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
      thetabar n ee mb i h Ts P S ML.
          module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
          cohcarrier_heckedata_op_alg_hom r (V,e) gens op = h /\
          cohcarrier_heckedata_op_subalgebra r (V,e) gens op = Ts /\
          poly_ring r gens = P /\
          ring_carrier P DIFF cohcarrier_heckedata_mtheta r gens
              k alg thetabar =
            S /\
          cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar = ML /\
          ihara_idempotent_splitting Ts n ee mb /\ i < n /\
          (!c. c IN ring_carrier P
               ==> (h c IN mb i <=>
                    c IN cohcarrier_heckedata_mtheta r gens k alg thetabar))
          ==> ?g. module_isomorphism r
                    ((subgroup_generated V
                        (ihara_corner_submodule (V,I) (ee i)),
                      e),
                     (FST ML,\a. SND ML (ring_fractionate P S
                         (poly_const r a))))
                    g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`; `n:num`; `ee:num->B->B`;
                  `mb:num->(B->B)->bool`; `i:num`] HML_CORNER_LOCALIZED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{c | c IN ring_carrier P /\
           ~((h:((G->num)->A)->B->B) c IN (mb:num->(B->B)->bool) i)} = S`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF] THEN
      X_GEN_TAC `c:(G->num)->A` THEN
      ASM_CASES_TAC `(c:(G->num)->A) IN ring_carrier P` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ee:num->B->B) i IN ring_carrier Ts /\
                  ring_mul Ts (ee i) (ee i) = ee i` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ihara_idempotent_splitting (Ts:(B->B) ring) n ee mb` THEN
      REWRITE_TAC[ihara_idempotent_splitting] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_multsys P (S:((G->num)->A)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN EXPAND_TAC "P" THEN
      MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `module P (V:B group,h:((G->num)->A)->B->B)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                    `op:G->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_module];
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`; `k:K ring`; `alg:A->K`; `thetabar:G->K`]
      MODULE_COHCARRIER_HECKEDATA_ML) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module_localization P S (V:B group,h:((G->num)->A)->B->B) = ML`
    ASSUME_TAC THENL
     [EXPAND_TAC "ML" THEN
      REWRITE_TAC[cohcarrier_heckedata_ml; cohcarrier_heckedata_module] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`P:((G->num)->A) ring`; `S:((G->num)->A)->bool`;
                   `V:B group`; `h:((G->num)->A)->B->B`]
      HML_MODULE_FRACTIONATE_IS_LOCALIZED_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`P:((G->num)->A) ring`; `S:((G->num)->A)->bool`;
                   `(V:B group,h:((G->num)->A)->B->B)`]
      MODULE_HOMOMORPHISM_FRACTIONATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`P:((G->num)->A) ring`; `ring_localization (P:((G->num)->A) ring) S`;
      `ring_fractionate (P:((G->num)->A) ring) S`;
      `FST(cohcarrier_heckedata_ml r (V:B group,e:A->B->B) (gens:G->bool) op
             (k:K ring) (alg:A->K) thetabar)`;
      `SND(cohcarrier_heckedata_ml r (V:B group,e:A->B->B) (gens:G->bool) op
             (k:K ring) (alg:A->K) thetabar)`] MODULE_RESTRICT_SCALARS) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; PAIR] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`P:((G->num)->A) ring`; `Ts:(B->B) ring`;
                   `h:((G->num)->A)->B->B`; `V:B group`;
                   `h:((G->num)->A)->B->B`; `I:(B->B)->B->B`;
                   `(ee:num->B->B) i`] IHARA_CORNER_SUBMODULE_RETRACT) THEN
    ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [module_epimorphism]) THEN
    MP_TAC(ISPECL
     [`P:((G->num)->A) ring`; `S:((G->num)->A)->bool`; `V:B group`;
      `h:((G->num)->A)->B->B`;
      `subgroup_generated V (ihara_corner_submodule (V:B group,I:(B->B)->B->B)
         ((ee:num->B->B) i))`;
      `h:((G->num)->A)->B->B`;
      `FST(cohcarrier_heckedata_ml r (V:B group,e:A->B->B) (gens:G->bool) op
             (k:K ring) (alg:A->K) thetabar)`;
      `\c. SND(cohcarrier_heckedata_ml r (V:B group,e:A->B->B) (gens:G->bool) op
             (k:K ring) (alg:A->K) thetabar)
            (ring_fractionate (P:((G->num)->A) ring) S c)`;
      `(ee:num->B->B) i`;
      `module_fractionate (P:((G->num)->A) ring) S
         (V:B group,h:((G->num)->A)->B->B)`]
     HML_IS_LOCALIZED_MODULE_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[module_isomorphism] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_RESTRICT_SCALARS o
      CONJ (REWRITE_RULE[ASSUME `poly_ring (r:A ring) (gens:G->bool) = P`]
             (ISPECL [`r:A ring`; `gens:G->bool`]
                RING_HOMOMORPHISM_POLY_CONST))) THEN
    SUBGOAL_THEN
     `!a x. a IN ring_carrier r /\
            x IN group_carrier
                  (subgroup_generated V
                    (ihara_corner_submodule (V:B group,I:(B->B)->B->B)
                      ((ee:num->B->B) i)))
            ==> (h:((G->num)->A)->B->B) (poly_const r a) x = e a x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier V` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`V:B group`;
                       `ihara_corner_submodule (V:B group,I:(B->B)->B->B)
                          ((ee:num->B->B) i)`]
          GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      EXPAND_TAC "h" THEN
      MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                    `op:G->B->B`; `a:A`; `x:B`]
        COHCARRIER_HECKEDATA_SMUL_CONST) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_module];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN ASM_SIMP_TAC[]) in

  let HML_CORNER_CASE = prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
      thetabar n ee mb i.
          local_ring r /\ module r (V,e) /\ finitely_generated_module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k) /\
          ihara_idempotent_splitting
            (cohcarrier_heckedata_op_subalgebra r (V,e) gens op) n ee mb /\
          i < n /\
          (!c. c IN ring_carrier(poly_ring r gens)
               ==> (cohcarrier_heckedata_op_alg_hom r (V,e) gens
                   op c IN mb i <=>
                    c IN cohcarrier_heckedata_mtheta r gens k alg thetabar))
          ==> finitely_generated_module r
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar)
                        (poly_const r a))) /\
              ((?b. FINITE b /\ module_basis r (V,e) b)
               ==> ?b. FINITE b /\
                       module_basis r
                        (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                               thetabar),
                         \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                                  thetabar)
                              (ring_fractionate (poly_ring r gens)
                                (ring_carrier(poly_ring r gens) DIFF
                                 cohcarrier_heckedata_mtheta r gens k alg
                                   thetabar)
                                (poly_const r a)))
                        b)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`; `n:num`; `ee:num->B->B`;
                  `mb:num->(B->B)->bool`; `i:num`] HML_CORNER_LOCALIZED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] HML_OP_SUBALGEBRA_SCALAR_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o CONJUNCT1 o
      GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c x. c IN ring_carrier r /\ x IN group_carrier V
            ==> I (RESTRICTION (group_carrier V) ((e:A->B->B) c)) x = e c x`
    ASSUME_TAC THENL [SIMP_TAC[I_THM; RESTRICTION]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
         (gens:G->bool) op`;
      `\a. RESTRICTION (group_carrier V) ((e:A->B->B) a)`; `V:B group`;
      `e:A->B->B`; `I:(B->B)->B->B`; `(ee:num->B->B) i`]
     IHARA_CORNER_SUBMODULE_RETRACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
         (gens:G->bool) op`;
      `\a. RESTRICTION (group_carrier V) ((e:A->B->B) a)`; `V:B group`;
      `e:A->B->B`; `I:(B->B)->B->B`; `(ee:num->B->B) i`]
     IHARA_FINITE_CORNER_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`; `k:K ring`; `alg:A->K`; `thetabar:G->K`]
      HML_MODULE_MLR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`; `op:G->B->B`;
      `k:K ring`; `alg:A->K`; `thetabar:G->K`; `n:num`; `ee:num->B->B`;
      `mb:num->(B->B)->bool`; `i:num`;
      `cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
         (gens:G->bool) op`;
      `cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
         (gens:G->bool) op`;
      `poly_ring (r:A ring) (gens:G->bool)`;
      `ring_carrier(poly_ring (r:A ring) (gens:G->bool)) DIFF
       cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K) thetabar`;
      `cohcarrier_heckedata_ml r (V:B group,e:A->B->B) (gens:G->bool) op
         (k:K ring) (alg:A->K) thetabar`] HML_CORNER_ISO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CHOOSE_THEN (LABEL_TAC "iso")) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated V
           (ihara_corner_submodule (V:B group,I:(B->B)->B->B)
             ((ee:num->B->B) i)),(e:A->B->B))`;
        `(FST(cohcarrier_heckedata_ml r (V:B group,e:A->B->B) (gens:G->bool) op
                (k:K ring) (alg:A->K) thetabar),
          \a. SND(cohcarrier_heckedata_ml r (V:B group,e:A->B->B) gens op k alg
                   thetabar)
                (ring_fractionate (poly_ring r gens)
                  (ring_carrier(poly_ring r gens) DIFF
                   cohcarrier_heckedata_mtheta r gens k alg thetabar)
                  (poly_const r a)))`]
       FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
      ASM_REWRITE_TAC[isomorphic_module] THEN ANTS_TAC THENL
       [USE_THEN "iso" (fun th -> EXISTS_TAC (rand(concl th)) THEN
           ACCEPT_TAC th);
        REWRITE_TAC[]];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`;
        `cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
           (gens:G->bool) op`;
        `\a. RESTRICTION (group_carrier V) ((e:A->B->B) a)`; `V:B group`;
        `e:A->B->B`; `I:(B->B)->B->B`; `(ee:num->B->B) i`]
       IHARA_FREE_CORNER_SUBMODULE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
      USE_THEN "iso" (fun th ->
        let g = rand(concl th) in
        let ty = type_of g in
        let imc = mk_const("IMAGE",[fst(dest_fun_ty ty),`:A`;
                                    snd(dest_fun_ty ty),`:B`]) in
        EXISTS_TAC (mk_comb(mk_comb(imc,g),`b:B->bool`))) THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE THEN
      MAP_EVERY EXISTS_TAC
       [`subgroup_generated V
          (ihara_corner_submodule (V:B group,I:(B->B)->B->B)
            ((ee:num->B->B) i))`; `e:A->B->B`] THEN
      ASM_REWRITE_TAC[]]) in

  let HML_MTHETA_MAXIMAL = prove
   (`!r (gens:G->bool) (k:K ring) (alg:A->K) thetabar.
          field k /\ ring_homomorphism (r,k) alg /\
          IMAGE alg (ring_carrier r) = ring_carrier k /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k)
          ==> maximal_ideal (poly_ring r gens)
               (cohcarrier_heckedata_mtheta r gens k alg thetabar)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_heckedata_mtheta] THEN
    MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN
    ASM_REWRITE_TAC[ring_epimorphism] THEN
    SUBGOAL_THEN
     `ring_homomorphism (poly_ring r (gens:G->bool),k:K ring)
        (poly_extend (r,k) (alg:A->K) thetabar)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `poly_const r (a:A):(G->num)->A` THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST] THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`]
        RING_HOMOMORPHISM_POLY_CONST) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]) in

  prove
   (`!r (V:B group) (e:A->B->B) (gens:G->bool) op (k:K ring) (alg:A->K)
      thetabar m.
          noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
          adically_complete r m /\
          module r (V,e) /\ finitely_generated_module r (V,e) /\
          (!g. g IN gens ==> module_homomorphism r ((V,e),(V,e)) (op g)) /\
          (!g g' x. g IN gens /\ g' IN gens /\ x IN group_carrier V
                    ==> op g (op g' x) = op g' (op g x)) /\
          field k /\ ring_homomorphism (r,k) alg /\
          IMAGE alg (ring_carrier r) = ring_carrier k /\
          (!g. g IN gens ==> thetabar g IN ring_carrier k)
          ==> finitely_generated_module r
               (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar),
                \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg thetabar)
                      (ring_fractionate (poly_ring r gens)
                        (ring_carrier(poly_ring r gens) DIFF
                         cohcarrier_heckedata_mtheta r gens k alg thetabar)
                        (poly_const r a))) /\
              ((?b. FINITE b /\ module_basis r (V,e) b)
               ==> ?b. FINITE b /\
                       module_basis r
                        (FST(cohcarrier_heckedata_ml r (V,e) gens op k alg
                               thetabar),
                         \a. SND(cohcarrier_heckedata_ml r (V,e) gens op k alg
                                  thetabar)
                              (ring_fractionate (poly_ring r gens)
                                (ring_carrier(poly_ring r gens) DIFF
                                 cohcarrier_heckedata_mtheta r gens k alg
                                   thetabar)
                                (poly_const r a)))
                        b)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] HML_OP_SUBALGEBRA_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
         (gens:G->bool) (op:G->B->B)`;
      `\a:A. RESTRICTION (group_carrier (V:B group)) ((e:A->B->B) a)`;
      `m:A->bool`] IHARA_EXISTS_IDEMPOTENT_SPLITTING_OF_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `ee:num->B->B`
      (X_CHOOSE_TAC `mb:num->(B->B)->bool`))) THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    MP_TAC(SPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`;
                  `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism
        (poly_ring r gens,
         cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
        (cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
          (gens:G->bool) op)`
    (LABEL_TAC "hom") THENL
     [MP_TAC(ISPECL
       [`poly_ring (r:A ring) (gens:G->bool)`;
        `module_bicommutant_family r (V:B group,e:A->B->B)
           (IMAGE (op:G->B->B) gens)`;
        `ring_carrier(cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
           (gens:G->bool) op)`;
        `cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
           (gens:G->bool) op`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_epimorphism
        (poly_ring r gens,
         cohcarrier_heckedata_op_subalgebra r (V,e) gens op)
        (cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
          (gens:G->bool) op)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[ring_epimorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `gens:G->bool`; `k:K ring`; `alg:A->K`;
                   `thetabar:G->K`] HML_MTHETA_MAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `ring_1 (cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
               (gens:G->bool) (op:G->B->B)) IN
      IMAGE (cohcarrier_heckedata_op_alg_hom r (V,e) gens op)
            (cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
               (thetabar:G->K))` THENL
     [ALL_TAC;
      MP_TAC(ISPECL
       [`poly_ring (r:A ring) (gens:G->bool)`;
        `cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
           (gens:G->bool) (op:G->B->B)`;
        `cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
           (gens:G->bool) (op:G->B->B)`;
        `cohcarrier_heckedata_mtheta r (gens:G->bool) (k:K ring) (alg:A->K)
           (thetabar:G->K)`] HML_EPIMORPHIC_IMAGE_MAXIMAL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?i. i < n /\
            (mb:num->(B->B)->bool) i =
            IMAGE (cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B)
                     (gens:G->bool) (op:G->B->B))
                  (cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
                     (thetabar:G->K))`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `ihara_idempotent_splitting
            (cohcarrier_heckedata_op_subalgebra r (V:B group,e:A->B->B)
               (gens:G->bool) (op:G->B->B)) n (ee:num->B->B)
            (mb:num->(B->B)->bool)` THEN
        REWRITE_TAC[ihara_idempotent_splitting] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPECL
       [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`; `op:G->B->B`;
        `k:K ring`; `alg:A->K`; `thetabar:G->K`; `n:num`; `ee:num->B->B`;
        `mb:num->(B->B)->bool`; `i:num`] HML_CORNER_CASE) THEN
      ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `p:(G->num)->A`
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) o
      REWRITE_RULE[IN_IMAGE]) THEN
    SUBGOAL_THEN
     `ring_ideal (poly_ring r (gens:G->bool))
        (cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
           (thetabar:G->K)) /\
      ~(ring_1 (poly_ring r gens) IN
        cohcarrier_heckedata_mtheta r gens k alg thetabar)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `maximal_ideal (poly_ring r (gens:G->bool))
          (cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
             (thetabar:G->K))` THEN
      SIMP_TAC[maximal_ideal; PROPER_IDEAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:(G->num)->A) IN ring_carrier(poly_ring r (gens:G->bool))`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET;
        SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `cohcarrier_heckedata_op_alg_hom r (V:B group,e:A->B->B) (gens:G->bool)
        (op:G->B->B)
        (ring_sub (poly_ring r gens) (ring_1 (poly_ring r gens))
           (p:(G->num)->A)) =
      ring_0 (cohcarrier_heckedata_op_subalgebra r (V,e) gens op)`
    ASSUME_TAC THENL
     [USE_THEN "hom" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                     MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_SUB_REFL]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_sub (poly_ring r (gens:G->bool)) (ring_1 (poly_ring r gens))
          (p:(G->num)->A) IN
        cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
          (thetabar:G->K))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~(ring_1 (poly_ring r (gens:G->bool)) IN
          cohcarrier_heckedata_mtheta r gens (k:K ring) (alg:A->K)
            (thetabar:G->K))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_1 (poly_ring r (gens:G->bool)) =
        ring_add (poly_ring r gens)
          (ring_sub (poly_ring r gens) (ring_1 (poly_ring r gens))
             (p:(G->num)->A)) p`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r (x:Z). x IN ring_carrier r
                    ==> ring_1 r = ring_add r (ring_sub r (ring_1 r) x) x`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `V:B group`; `e:A->B->B`; `gens:G->bool`; `op:G->B->B`;
      `k:K ring`; `alg:A->K`; `thetabar:G->K`;
      `ring_sub (poly_ring r (gens:G->bool)) (ring_1 (poly_ring r gens))
         (p:(G->num)->A)`] HML_ML_TRIVIAL_CASE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_DIFF; RING_SUB; RING_1] THEN
      REWRITE_TAC[cohcarrier_heckedata_module; module_annihilator;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_SUB; RING_1] THEN
      REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; SUBRING_GENERATED] THEN
      MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                     `IMAGE (op:G->B->B) gens`] MODULE_BICOMMUTANT_FAMILY) THEN
      ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]);;
