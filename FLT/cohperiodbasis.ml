(* ======================================================================= *)
(* A Z-basis of the parabolic homs of a finite-index subgroup G of         *)
(* SL2(Z): there are integer parabolic homs b i (i < n) of G whose casts   *)
(* are a basis of the parabolic homs of G into any additively              *)
(* torsion-free ring R (unique coordinates c, zero for i >= n), from a     *)
(* generic helper on the homs of a finitely generated group H killing a    *)
(* subset k.                                                               *)
(* ======================================================================= *)

needs "FLT/cohparabolic.ml";;

(* ----------------------------------------------------------------------- *)
(* FINITELY_GENERATED_GROUP_HOMS_TORSION_FREE_BASIS: for a finitely        *)
(* generated group H and k SUBSET H there are homs b i (i < n) from H to   *)
(* Z killing k such that every hom from H to the additive                  *)
(* group of an additively torsion-free ring R killing k has unique         *)
(* coordinates. Local: pa (the abelianization of H modulo k), fgm and      *)
(* zp (Z-module facts), pb1 (a basis of the torsion-free quotient by       *)
(* PID_TORSION_FREE_FREE), pc (dual coordinates of a f.g. abelian group).  *)
(* ----------------------------------------------------------------------- *)
let FINITELY_GENERATED_GROUP_HOMS_TORSION_FREE_BASIS =
  let pa = prove
   (`!(H:A group) k n.
       k SUBSET group_carrier H /\
       n = group_carrier(subgroup_generated H
             ({group_div H (group_mul H x y) (group_mul H y x) | x,y |
               x IN group_carrier H /\ y IN group_carrier H} UNION k))
       ==> n normal_subgroup_of H /\ abelian_group(quotient_group H n) /\
           k SUBSET n /\
           !(B:B group) f. abelian_group B /\ group_homomorphism (H,B) f /\
                  (!x. x IN k ==> f x = group_id B)
                  ==> n SUBSET group_kernel (H,B) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
    ABBREV_TAC `c = {group_div (H:A group) (group_mul H x y) (group_mul H y x) |
        x,y |
                     x IN group_carrier H /\ y IN group_carrier H}` THEN
    SUBGOAL_THEN `(c:A->bool) UNION k SUBSET group_carrier H` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET] THEN EXPAND_TAC "c" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN SIMP_TAC[GROUP_DIV; GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) UNION k SUBSET n` ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(n:A->bool) subgroup_of H` ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. x IN group_carrier H /\ y IN group_carrier H
                        ==> group_div H (group_mul H x y) (group_mul H y x)
                            IN (n:A->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:A->bool) UNION k SUBSET n` THEN EXPAND_TAC "c" THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(n:A->bool) normal_subgroup_of H` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier H` ASSUME_TAC THENL
       [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_conjugation H a (x:A) =
        group_mul H (group_div H (group_mul H a x) (group_mul H x a)) x`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_conjugation; group_div; GROUP_INV_MUL;
                     GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID;
                     GROUP_INV; GROUP_MUL];
        ASM_MESON_TAC[subgroup_of]];
      ALL_TAC] THEN
    SUBGOAL_THEN `k SUBSET (n:A->bool)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group(quotient_group H (n:A->bool))` ASSUME_TAC THENL
     [MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP_DIV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
    EXPAND_TAC "c" THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_GSPEC; group_kernel;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism])
        THEN
    SUBGOAL_THEN `(f:A->B) x IN group_carrier B /\ f y IN group_carrier B`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[group_div; GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN `group_mul B ((f:A->B) y) (f x) = group_mul B (f x) (f y)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[abelian_group];
      ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL]]) in
  let fgm = prove
   (`!(G:B group) e.
          module integer_ring (G,e) /\ finitely_generated_group G
          ==> finitely_generated_module integer_ring (G,e)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_group] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:B->bool`
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[finitely_generated_module] THEN
    EXISTS_TAC `group_carrier G INTER (s:B->bool)` THEN
    ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET] THEN
    MP_TAC(ISPECL [`integer_ring`; `(G:B group,e:int->B->B)`;
                   `group_carrier G INTER (s:B->bool)`] SUBMODULE_MODULE_SPAN)
                       THEN
    ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN REWRITE_TAC[INTER_SUBSET]) in
  let zp = prove
   (`!(R:R ring) y a.
          y IN ring_carrier R
          ==> group_zpow (ring_additive_group R) y a =
              ring_mul R (ring_of_int R a) y`,
    SUBGOAL_THEN
     `!(R:R ring) y m.
          y IN ring_carrier R
          ==> group_pow (ring_additive_group R) y m =
              ring_mul R (ring_of_num R m) y`
    ASSUME_TAC THENL
     [GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[group_pow; RING_ADDITIVE_GROUP; ring_of_num;
                   RING_MUL_LZERO; RING_ADD_RDISTRIB;
                   RING_MUL_LID; RING_OF_NUM; RING_1] THEN
      ASM_MESON_TAC[RING_ADD_SYM; RING_MUL; RING_OF_NUM];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `a:int` INT_IMAGE) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_POW; GROUP_ZPOW_NEG; RING_OF_INT_OF_NUM;
                 RING_OF_INT_NEG; RING_ADDITIVE_GROUP; RING_MUL_LNEG;
                 RING_OF_NUM]) in
  let pb1 = prove
   (`!(Q:B group).
       abelian_group Q /\ finitely_generated_group Q
       ==> ?n (beta:num->B->bool) (lam:num->(B->bool)->int).
             module_torsion integer_ring (Q,(\a x. group_zpow Q x a))
             normal_subgroup_of Q /\
             (!j. j < n
                  ==> beta j IN group_carrier (quotient_group Q
                       (module_torsion integer_ring
                         (Q,(\a x. group_zpow Q x a))))) /\
             (!i. i < n
                  ==> group_homomorphism
                       (quotient_group Q
                         (module_torsion integer_ring
                           (Q,(\a x. group_zpow Q x a))),integer_group)
                       (lam i)) /\
             (!i j. i < n /\ j < n
                    ==> lam i (beta j) = if i = j then &1 else &0) /\
             (!(R:R ring) psi.
                group_homomorphism
                 (quotient_group Q
                   (module_torsion integer_ring (Q,(\a x. group_zpow Q x a))),
                  ring_additive_group R) psi /\
                (!j. j < n ==> psi (beta j) = ring_0 R)
                ==> !y. y IN group_carrier
                              (quotient_group Q
                                (module_torsion integer_ring
                                  (Q,(\a x. group_zpow Q x a))))
                        ==> psi y = ring_0 R)`,
    GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `t = module_torsion integer_ring (Q:B group,(\a x. group_zpow Q x a))` THEN
    SUBGOAL_THEN
     `?e2. quotient_module (Q:B group,(\a x. group_zpow Q x a)) t =
           (quotient_group Q t,e2)`
    (X_CHOOSE_TAC `e2:int->(B->bool)->(B->bool)`) THENL
     [REWRITE_TAC[quotient_module; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module integer_ring (Q:B group,(\a x. group_zpow Q x a))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule integer_ring (Q:B group,(\a x. group_zpow Q x a)) t`
    ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION; INTEGRAL_DOMAIN_INTEGER_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:B->bool) normal_subgroup_of Q` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
      ASM_SMT_TAC[submodule];
      ALL_TAC] THEN
    SUBGOAL_THEN `module integer_ring (quotient_group Q (t:B->bool),e2)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `(Q:B group,(\a x. group_zpow Q x a))`;
                     `t:B->bool`] MODULE_QUOTIENT_MODULE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `quotient_group Q (t:B->bool)`;
                   `e2:int->(B->bool)->(B->bool)`] PID_TORSION_FREE_FREE) THEN
    ASM_REWRITE_TAC[PID_INTEGER_RING] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC fgm THEN
        ASM_SIMP_TAC[FINITELY_GENERATED_GROUP_QUOTIENT_GROUP];
        MP_TAC(ISPECL [`integer_ring`; `(Q:B group,(\a x. group_zpow Q x a))`]
          MODULE_TORSION_QUOTIENT_MODULE_TORSION) THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_INTEGER_RING; QUOTIENT_GROUP_ID]];
      DISCH_THEN(X_CHOOSE_THEN `bb:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`bb:(B->bool)->bool`; `CARD(bb:(B->bool)->bool)`]
      HAS_SIZE_INDEX) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN
    DISCH_THEN(X_CHOOSE_THEN `beta:num->B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!i j. i < CARD(bb:(B->bool)->bool) /\ j < CARD bb /\
                        (beta:num->B->bool) i = beta j ==> i = j`
    ASSUME_TAC THENL
     [UNDISCH_TAC `!x. x IN bb ==> (?!m. m < CARD(bb:(B->bool)->bool) /\
                     (beta:num->B->bool) m = x)` THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. ?l. i < CARD(bb:(B->bool)->bool)
              ==> module_homomorphism integer_ring
                   ((quotient_group Q t,e2),ring_module integer_ring) l /\
                  !c. (!b. b IN bb ==> c b IN ring_carrier integer_ring)
                      ==> l(group_sum (quotient_group Q t) bb
                             (\b. e2 (c b) b)) = c ((beta:num->B->bool) i)`
    MP_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_BASIS_COORDINATE_FUNCTIONAL THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `lam:num->(B->bool)->int`)] THEN
    SUBGOAL_THEN `(bb:(B->bool)->bool) SUBSET group_carrier(quotient_group Q t)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[module_basis; MODULE_SPAN_SUPERSET; MODULE_SPAN_SUBSET;
                    module_independent; SUBSET];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`CARD(bb:(B->bool)->bool)`; `beta:num->B->bool`;
                          `lam:num->(B->bool)->int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP
        (ASSUME `i < CARD(bb:(B->bool)->bool)`)) THEN
      REWRITE_TAC[module_homomorphism; RING_MODULE_INTEGER_RING] THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP
        (ASSUME `i < CARD(bb:(B->bool)->bool)`)) THEN
      DISCH_THEN(MP_TAC o SPEC `\b:B->bool. if b = beta(j:num) then &1
                                            else (&0:int)` o CONJUNCT2) THEN
      REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
      SUBGOAL_THEN
       `group_sum (quotient_group Q t) bb
          (\b. (e2:int->(B->bool)->(B->bool))
                (if b = (beta:num->B->bool) j then &1 else &0) b) = beta j`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `group_sum (quotient_group Q t) bb
            (\b. if b = (beta:num->B->bool) j then beta j
                 else group_id(quotient_group Q t))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `b:B->bool` THEN
          DISCH_TAC THEN
          SUBGOAL_THEN `(b:B->bool) IN group_carrier(quotient_group Q t)`
          ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
          UNDISCH_TAC `module integer_ring (quotient_group Q (t:B->bool),e2)`
              THEN
          REWRITE_TAC[MODULE_INTEGER_RING] THEN
          DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th]) THEN
          COND_CASES_TAC THENL
           [POP_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_1];
            REWRITE_TAC[GROUP_ZPOW_0]];
          MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM SET_TAC[]];
        DISCH_THEN SUBST1_TAC THEN ASM_CASES_TAC `i:num = j` THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      MAP_EVERY X_GEN_TAC [`R:R ring`; `psi:(B->bool)->R`] THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "module_basis" with Failure _ -> false)) THEN
      SUBGOAL_THEN `!x. x IN (bb:(B->bool)->bool) ==> psi x = ring_0 (R:R ring)`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:B->bool` THEN DISCH_TAC THEN
        UNDISCH_TAC `!x. x IN bb ==> (?!m. m < CARD(bb:(B->bool)->bool) /\
                     (beta:num->B->bool) m = x)` THEN
        DISCH_THEN(MP_TAC o SPEC `x:B->bool`) THEN
        ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `submodule integer_ring (quotient_group Q t,e2)
          (group_kernel (quotient_group Q t,ring_additive_group R)
                        (psi:(B->bool)->R))`
      ASSUME_TAC THENL
       [REWRITE_TAC[submodule] THEN ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
        REWRITE_TAC[group_kernel; IN_ELIM_THM; INTEGER_RING; IN_UNIV] THEN
        MAP_EVERY X_GEN_TAC [`a:int`; `x:B->bool`] THEN STRIP_TAC THEN
        MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [MODULE_INTEGER_RING] (ASSUME
         `module integer_ring (quotient_group Q (t:B->bool),
                               (e2:int->(B->bool)->(B->bool)))`))) THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_ZPOW]) THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
        ASM_REWRITE_TAC[GROUP_ZPOW_ID];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`integer_ring`; `quotient_group Q (t:B->bool)`;
                     `e2:int->(B->bool)->(B->bool)`; `bb:(B->bool)->bool`;
                     `group_kernel (quotient_group Q t,ring_additive_group R)
                        (psi:(B->bool)->R)`] MODULE_SPAN_MINIMAL) THEN
      ASM_SIMP_TAC[IN_INTER; SUBSET; group_kernel; IN_ELIM_THM;
                   RING_ADDITIVE_GROUP] THEN
      MESON_TAC[]]) in
  let pc = prove
   (`!(Q:B group).
       abelian_group Q /\ finitely_generated_group Q
       ==> ?n (chi:num->B->int) (q:num->B).
             (!i. i < n ==> group_homomorphism (Q,integer_group) (chi i)) /\
             (!j. j < n ==> q j IN group_carrier Q) /\
             (!i j. i < n /\ j < n
                    ==> chi i (q j) = if i = j then &1 else &0) /\
             !(R:R ring) fh.
               (!m x. ~(m = 0) /\ x IN ring_carrier R /\
                      ring_mul R (ring_of_num R m) x = ring_0 R
                      ==> x = ring_0 R) /\
               group_homomorphism (Q,ring_additive_group R) fh
               ==> !x. x IN group_carrier Q
                       ==> fh x =
                           ring_sum R {i | i < n}
                            (\i. ring_mul R (fh (q i))
                                  (ring_of_int R (chi i x)))`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `Q:B group` pb1) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `t = module_torsion integer_ring (Q:B group,(\a x. group_zpow Q x a))` THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `beta:num->B->bool`
     (X_CHOOSE_THEN `lam:num->(B->bool)->int` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `!j. ?y. j < n ==> y IN group_carrier Q /\
                        right_coset Q t y = (beta:num->B->bool) j`
    MP_TAC THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `!j. j < n ==> (beta:num->B->bool) j IN
                         group_carrier (quotient_group Q t)` THEN
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `q:num->B`)] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `\i x. (lam:num->(B->bool)->int) i (right_coset Q t x)`;
      `q:num->B`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(\x. (lam:num->(B->bool)->int) i (right_coset Q t x)) =
                    lam i o right_coset Q t` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `quotient_group Q (t:B->bool)` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`R:R ring`; `fh:B->R`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `t SUBSET group_kernel (Q,ring_additive_group R) (fh:B->R)`
    ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN
      REWRITE_TAC[module_torsion; SUBSET; IN_ELIM_THM; group_kernel;
                  INTEGER_RING; IN_UNIV; RING_ADDITIVE_GROUP] THEN
      X_GEN_TAC `y:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(fh:B->R) y IN ring_carrier R` ASSUME_TAC THENL
       [UNDISCH_TAC `group_homomorphism (Q,ring_additive_group R) (fh:B->R)`
           THEN
        REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul R (ring_of_int R a) ((fh:B->R) y) = ring_0 R`
      MP_TAC THENL
       [MP_TAC(ISPECL [`Q:B group`; `ring_additive_group(R:R ring)`;
                       `fh:B->R`] GROUP_HOMOMORPHISM_ZPOW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:B`; `a:int`]) THEN
        ASM_SIMP_TAC[zp] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `group_homomorphism (Q,ring_additive_group R) (fh:B->R)`
            THEN
        REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP] THEN MESON_TAC[];
        ALL_TAC] THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
       (SPEC `a:int` INT_IMAGE) THEN
      ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; RING_MUL_LNEG;
                   RING_NEG_EQ_0; RING_MUL; RING_OF_NUM] THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[INT_OF_NUM_EQ; INT_NEG_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Q:B group`; `ring_additive_group(R:R ring)`; `t:B->bool`;
                   `fh:B->R`] QUOTIENT_GROUP_UNIVERSAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->R` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!z. z IN group_carrier(quotient_group Q t)
                      ==> (g:(B->bool)->R) z IN ring_carrier R`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (quotient_group Q t,ring_additive_group R)
                     (g:(B->bool)->R)` THEN
      REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP] THEN SET_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`R:R ring`;
      `\z. ring_sub R ((g:(B->bool)->R) z)
            (ring_sum R {i | i < n}
              (\i. ring_mul R (g((beta:num->B->bool) i))
                    (ring_of_int R ((lam:num->(B->bool)->int) i z))))`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                    FORALL_IN_IMAGE] THEN
        SUBGOAL_THEN `!k. k < n ==> (g:(B->bool)->R) ((beta:num->B->bool) k)
                                    IN ring_carrier R` ASSUME_TAC THENL
         [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
          UNDISCH_TAC `!z. z IN group_carrier(quotient_group Q t)
                           ==> (g:(B->bool)->R) z IN ring_carrier R` THEN
          DISCH_THEN MATCH_MP_TAC THEN
          UNDISCH_TAC `!j. j < n ==> (beta:num->B->bool) j IN
                             group_carrier (quotient_group Q t)` THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `z:B->bool` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUB THEN
          REWRITE_TAC[RING_SUM] THEN
          UNDISCH_TAC `!z. z IN group_carrier(quotient_group Q t)
                           ==> (g:(B->bool)->R) z IN ring_carrier R` THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`z1:B->bool`; `z2:B->bool`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `!i. i < n ==> (lam:num->(B->bool)->int) i
                          (group_mul (quotient_group Q t) z1 z2) =
                        lam i z1 + lam i z2`
        ASSUME_TAC THENL
         [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          UNDISCH_TAC `!i. i < n ==> group_homomorphism
            (quotient_group Q t,integer_group) ((lam:num->(B->bool)->int) i)`
                THEN
          DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(i:num) < n`)) THEN
          REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP] THEN
          DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC `group_homomorphism (quotient_group Q t,ring_additive_group
            R)
                     (g:(B->bool)->R)` THEN
        REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP] THEN
        DISCH_THEN(MP_TAC o SPECL [`z1:B->bool`; `z2:B->bool`] o CONJUNCT2) THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
        SUBGOAL_THEN
         `ring_sum R {i | i < n}
           (\i. ring_mul R ((g:(B->bool)->R)((beta:num->B->bool) i))
             (ring_of_int R ((lam:num->(B->bool)->int) i
                (group_mul (quotient_group Q t) z1 z2)))) =
          ring_add R
           (ring_sum R {i | i < n}
              (\i. ring_mul R (g(beta i)) (ring_of_int R (lam i z1))))
           (ring_sum R {i | i < n}
              (\i. ring_mul R (g(beta i)) (ring_of_int R (lam i z2))))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC EQ_TRANS THEN
          EXISTS_TAC
           `ring_sum R {i | i < n}
             (\i. ring_add R
               (ring_mul R ((g:(B->bool)->R)((beta:num->B->bool) i))
                 (ring_of_int R ((lam:num->(B->bool)->int) i z1)))
               (ring_mul R (g(beta i)) (ring_of_int R (lam i z2))))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN
            UNDISCH_TAC `!i. i < n ==> (lam:num->(B->bool)->int) i
                              (group_mul (quotient_group Q t) z1 z2) =
                            lam i z1 + lam i z2` THEN
            DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
              (ASSUME `(i:num) < n`)]) THEN
            REWRITE_TAC[RING_OF_INT_ADD] THEN MATCH_MP_TAC RING_ADD_LDISTRIB
                THEN
            REWRITE_TAC[RING_OF_INT];
            MATCH_MP_TAC RING_SUM_ADD THEN
            REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC
                THEN
            MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_INT]] THEN
          UNDISCH_TAC `!k. k < n ==> (g:(B->bool)->R) ((beta:num->B->bool) k)
                                     IN ring_carrier R` THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC(RING_RULE
         `ring_sub (r:R ring) (ring_add r a b) (ring_add r c d) =
          ring_add r (ring_sub r a c) (ring_sub r b d)`) THEN
        REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THEN
        UNDISCH_TAC `!z. z IN group_carrier(quotient_group Q t)
                         ==> (g:(B->bool)->R) z IN ring_carrier R` THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `!j. j < n ==> (g:(B->bool)->R) ((beta:num->B->bool) j)
                                    IN ring_carrier R` ASSUME_TAC THENL
         [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
          UNDISCH_TAC `!z. z IN group_carrier(quotient_group Q t)
                           ==> (g:(B->bool)->R) z IN ring_carrier R` THEN
          DISCH_THEN MATCH_MP_TAC THEN
          UNDISCH_TAC `!j. j < n ==> (beta:num->B->bool) j IN
                             group_carrier (quotient_group Q t)` THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_sum R {i | i < n}
           (\i. ring_mul R ((g:(B->bool)->R)((beta:num->B->bool) i))
                 (ring_of_int R ((lam:num->(B->bool)->int) i (beta j)))) =
          ring_sum R {i | i < n} (\i. if i = j then g(beta j) else ring_0 R)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
          REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
          UNDISCH_TAC `!i j. i < n /\ j < n
                         ==> (lam:num->(B->bool)->int) i ((beta:num->B->bool) j)
                             =
                             (if i = j then &1 else &0)` THEN
          DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
            (CONJ (ASSUME `(i:num) < n`) (ASSUME `(j:num) < n`))]) THEN
          COND_CASES_TAC THENL
           [POP_ASSUM SUBST1_TAC THEN
            REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
            MATCH_MP_TAC RING_MUL_RID;
            REWRITE_TAC[RING_OF_INT_OF_NUM; ring_of_num] THEN
            MATCH_MP_TAC RING_MUL_RZERO] THEN
          UNDISCH_TAC `!j. j < n ==> (g:(B->bool)->R) ((beta:num->B->bool) j)
                                     IN ring_carrier R` THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; ASSUME `(j:num) < n`] THEN
          REWRITE_TAC[MATCH_MP (ASSUME `!j. j < n
             ==> (g:(B->bool)->R) ((beta:num->B->bool) j) IN ring_carrier R`)
             (ASSUME `(j:num) < n`)] THEN
          MATCH_MP_TAC RING_SUB_REFL THEN
          UNDISCH_TAC `!j. j < n ==> (g:(B->bool)->R) ((beta:num->B->bool) j)
                                     IN ring_carrier R` THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
  DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `right_coset Q t (x:B)`) THEN
    ANTS_TAC THENL
     [MP_TAC(MATCH_MP (CONJUNCT1 QUOTIENT_GROUP)
        (ASSUME `t normal_subgroup_of (Q:B group)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:B` THEN
      REWRITE_TAC[ASSUME `(x:B) IN group_carrier Q`];
      ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP (ASSUME `!x. x IN group_carrier Q
         ==> (g:(B->bool)->R) (right_coset Q t x) = fh x`)
       (ASSUME `(x:B) IN group_carrier Q`)] THEN
    SUBGOAL_THEN
     `ring_sum R {i | i < n}
       (\i. ring_mul R ((g:(B->bool)->R)((beta:num->B->bool) i))
             (ring_of_int R ((lam:num->(B->bool)->int) i (right_coset Q t x))))
                 =
      ring_sum R {i | i < n}
       (\i. ring_mul R ((fh:B->R)((q:num->B) i))
             (ring_of_int R (lam i (right_coset Q t x))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP (ASSUME `!j. j < n ==> (q:num->B) j IN group_carrier Q /\
                         right_coset Q t (q j) = (beta:num->B->bool) j`)
                      (ASSUME `(i:num) < n`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[SYM(CONJUNCT2 th)] THEN
        REWRITE_TAC[MATCH_MP (ASSUME `!x. x IN group_carrier Q
           ==> (g:(B->bool)->R) (right_coset Q t x) = fh x`) (CONJUNCT1 th)]);
      ALL_TAC] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUB_EQ_0 (lhand w))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_SUM] THEN
      UNDISCH_TAC `group_homomorphism (Q,ring_additive_group R) (fh:B->R)` THEN
      REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]) in
  prove
   (`!(H:A group) k.
          finitely_generated_group H /\ k SUBSET group_carrier H
          ==> ?n (b:num->A->int).
                (!i. i < n
                     ==> group_homomorphism (H,FST(ring_module integer_ring))
                                            (b i) /\
                         !x. x IN k ==> b i x = &0) /\
                !(R:R ring).
                  (!m x. ~(m = 0) /\ x IN ring_carrier R /\
                         ring_mul R (ring_of_num R m) x = ring_0 R
                         ==> x = ring_0 R)
                  ==> !f. group_homomorphism (H,FST(ring_module R)) f /\
                          (!x. x IN k ==> f x = ring_0 R)
                          ==> ?!c. (!i. n <= i ==> c i = ring_0 R) /\
                                   (!i. c i IN ring_carrier R) /\
                                   !x. x IN group_carrier H
                                       ==> f x =
                                           ring_sum R {i | i < n}
                                            (\i. ring_mul R (c i)
                                                  (ring_of_int R (b i x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `kn = group_carrier(subgroup_generated (H:A group)
             ({group_div H (group_mul H x y) (group_mul H y x) | x,y |
               x IN group_carrier H /\ y IN group_carrier H} UNION k))` THEN
    MP_TAC(ISPECL [`H:A group`; `k:A->bool`; `kn:A->bool`]
      (INST_TYPE [`:R`,`:B`] pa)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `quotient_group H kn:(A->bool)group` pc) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC FINITELY_GENERATED_GROUP_QUOTIENT_GROUP THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `chi:num->(A->bool)->int`
      (X_CHOOSE_THEN `q:num->A->bool` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `n:num` THEN
    EXISTS_TAC `\i (x:A). (chi:num->(A->bool)->int) i (right_coset H kn x)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_module; FST] THEN
        SUBGOAL_THEN `group_homomorphism (H,integer_group)
                       ((chi:num->(A->bool)->int) i o right_coset H kn)`
        MP_TAC THENL
         [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `quotient_group H kn:(A->bool)group` THEN CONJ_TAC THENL
           [MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
            FIRST_ASSUM ACCEPT_TAC;
            UNDISCH_TAC `!i. i < n ==> group_homomorphism
              (quotient_group H kn,integer_group)
              ((chi:num->(A->bool)->int) i)` THEN
            DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
          REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; INTEGER_GROUP;
                      INTEGER_RING; o_DEF]];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `right_coset H kn (x:A) = group_id(quotient_group H kn)`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`H:A group`; `kn:A->bool`] QUOTIENT_GROUP_ID) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
          MP_TAC(ISPECL [`H:A group`; `kn:A->bool`; `x:A`]
            RIGHT_COSET_EQ_SUBGROUP) THEN
          ANTS_TAC THENL
           [CONJ_TAC THENL
             [MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
              FIRST_ASSUM ACCEPT_TAC;
              UNDISCH_TAC `(k:A->bool) SUBSET group_carrier H` THEN
              UNDISCH_TAC `(x:A) IN k` THEN SET_TAC[]];
            DISCH_THEN SUBST1_TAC THEN
            UNDISCH_TAC `(k:A->bool) SUBSET kn` THEN
            UNDISCH_TAC `(x:A) IN k` THEN SET_TAC[]];
          UNDISCH_TAC `!i. i < n ==> group_homomorphism
            (quotient_group H kn,integer_group)
            ((chi:num->(A->bool)->int) i)` THEN
          DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(i:num) < n`)) THEN
          REWRITE_TAC[group_homomorphism; INTEGER_GROUP] THEN MESON_TAC[]]];
      ALL_TAC] THEN
    X_GEN_TAC `R:R ring` THEN DISCH_TAC THEN X_GEN_TAC `f:A->R` THEN
    REWRITE_TAC[ring_module; FST] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`H:A group`; `ring_additive_group(R:R ring)`; `kn:A->bool`;
                   `f:A->R`] QUOTIENT_GROUP_UNIVERSAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `!(B:R group) (f:A->R).
          abelian_group B /\ group_homomorphism (H,B) f /\
          (!x. x IN k ==> f x = group_id B)
          ==> kn SUBSET group_kernel (H,B) f` THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(X_CHOOSE_THEN `fb:(A->bool)->R` STRIP_ASSUME_TAC)] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`R:R ring`; `fb:(A->bool)->R`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "pc")] THEN
    SUBGOAL_THEN `!x:A. x IN group_carrier H
                        ==> right_coset H kn x IN
                            group_carrier(quotient_group H kn)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP (CONJUNCT1 QUOTIENT_GROUP)
        (ASSUME `kn normal_subgroup_of (H:A group)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN
      REWRITE_TAC[ASSUME `(x:A) IN group_carrier H`];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `\i. if i < n then (fb:(A->bool)->R) ((q:num->A->bool) i)
                      else ring_0 R` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[] THEN UNDISCH_TAC `(i:num) < n` THEN
        UNDISCH_TAC `n <= (i:num)` THEN ARITH_TAC;
        X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
        UNDISCH_TAC `group_homomorphism
          (quotient_group H kn,ring_additive_group R) (fb:(A->bool)->R)` THEN
        REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                    FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        UNDISCH_TAC `!j. j < n ==> (q:num->A->bool) j IN
                           group_carrier (quotient_group H kn)` THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        UNDISCH_TAC `!x. x IN group_carrier H
                         ==> (fb:(A->bool)->R) (right_coset H kn x) = f x` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
          (ASSUME `(x:A) IN group_carrier H`))]) THEN
        USE_THEN "pc" (MP_TAC o SPEC `right_coset H kn (x:A)`) THEN
        ANTS_TAC THENL
         [UNDISCH_TAC `!x:A. x IN group_carrier H
                        ==> right_coset H kn x IN
                            group_carrier(quotient_group H kn)` THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[ASSUME `(i:num) < n`]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c1:num->R`; `c2:num->R`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `(j:num) < n` THENL
     [ALL_TAC;
      SUBGOAL_THEN `n <= (j:num)` ASSUME_TAC THENL
       [UNDISCH_TAC `~((j:num) < n)` THEN ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `!i. n <= i ==> (c1:num->R) i = ring_0 R` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `n <= (j:num)`)])
          THEN
      UNDISCH_TAC `!i. n <= i ==> (c2:num->R) i = ring_0 R` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `n <= (j:num)`)])]
          THEN
    SUBGOAL_THEN `?y:A. y IN group_carrier H /\
                        right_coset H kn y = (q:num->A->bool) j`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(MATCH_MP (ASSUME `!j. j < n ==> (q:num->A->bool) j IN
                           group_carrier (quotient_group H kn)`)
                      (ASSUME `(j:num) < n`)) THEN
      MP_TAC(MATCH_MP (CONJUNCT1 QUOTIENT_GROUP)
        (ASSUME `kn normal_subgroup_of (H:A group)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:num->R.
        (!i. c i IN ring_carrier R) /\
        (!x. x IN group_carrier H
             ==> f x = ring_sum R {i | i < n}
                        (\i. ring_mul R (c i)
                              (ring_of_int R ((chi:num->(A->bool)->int) i
                                 (right_coset H kn x)))))
        ==> c j = f(y:A)`
    (fun th -> MP_TAC(SPEC `c1:num->R` th) THEN MP_TAC(SPEC `c2:num->R` th))
    THENL
     [X_GEN_TAC `c:num->R` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN
      REWRITE_TAC[ASSUME `(y:A) IN group_carrier H`;
                  ASSUME `right_coset H kn (y:A) = (q:num->A->bool) j`] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `ring_sum R {i | i < n}
          (\i. ring_mul R ((c:num->R) i)
                (ring_of_int R ((chi:num->(A->bool)->int) i
                   ((q:num->A->bool) j)))) =
        ring_sum R {i | i < n} (\i. if i = j then c j else ring_0 R)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        UNDISCH_TAC `!i j. i < n /\ j < n
                           ==> (chi:num->(A->bool)->int) i ((q:num->A->bool) j)
                               =
                               (if i = j then &1 else &0)` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `(i:num) < n`) (ASSUME `(j:num) < n`))]) THEN
        COND_CASES_TAC THENL
         [POP_ASSUM SUBST1_TAC THEN
          REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
          MATCH_MP_TAC RING_MUL_RID;
          REWRITE_TAC[RING_OF_INT_OF_NUM; ring_of_num] THEN
          MATCH_MP_TAC RING_MUL_RZERO] THEN
        FIRST_ASSUM MATCH_ACCEPT_TAC;
        REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; ASSUME `(j:num) < n`] THEN
        REWRITE_TAC[ASSUME `!i. (c:num->R) i IN ring_carrier R`]];
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[]]);;

let EXISTS_BASIS_PERIOD_PARABOLIC_HOMS_TORSION_FREE = prove
 (`!G. G subgroup_of special_linear_group integer_ring /\
      FINITE {left_coset (special_linear_group integer_ring) g G |
              g IN group_carrier (special_linear_group integer_ring)}
      ==> ?n (b:num->int^2^2->int).
            (!i. i < n
                 ==> b i IN
                     period_parabolic_homs G (ring_module integer_ring)) /\
            !(R:R ring).
              (!m x. ~(m = 0) /\ x IN ring_carrier R /\
                     ring_mul R (ring_of_num R m) x = ring_0 R
                     ==> x = ring_0 R)
              ==> (!i. i < n
                       ==> RESTRICTION G (\g. ring_of_int R (b i g)) IN
                           period_parabolic_homs G (ring_module R)) /\
                  !f. f IN period_parabolic_homs G (ring_module R)
                      ==> ?!c. (!i. n <= i ==> c i = ring_0 R) /\
                               (!i. c i IN ring_carrier R) /\
                               f = RESTRICTION G
                                    (\g. ring_sum R {i | i < n}
                                          (\i. ring_mul R (c i)
                                                (ring_of_int R (b i g))))`,
  X_GEN_TAC `G:int^2^2->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring) G) =
    (G:int^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_group
     (subgroup_generated (special_linear_group integer_ring)
       (G:int^2^2->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITELY_GENERATED_GROUP_FINITE_INDEX THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[finitely_generated_group] THEN
      EXISTS_TAC `{sl2_s,sl2_t}` THEN
      REWRITE_TAC[SUBGROUP_GENERATED_SL2_S_T; FINITE_INSERT; FINITE_EMPTY];
      REWRITE_TAC[group_cosets] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP CARD_FINITE_CONG o
        MATCH_MP CARD_EQ_LEFT_RIGHT_COSETS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
      (G:int^2^2->bool)`;
    `{g | g IN (G:int^2^2->bool) /\
          ring_matrix_trace integer_ring g pow 2 = &4}`]
   FINITELY_GENERATED_GROUP_HOMS_TORSION_FREE_BASIS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ASSUME `group_carrier(subgroup_generated
        (special_linear_group integer_ring) G) = (G:int^2^2->bool)`] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->int^2^2->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "bh") (LABEL_TAC "bu")))) THEN
  EXISTS_TAC `n:num` THEN
  EXISTS_TAC `\i. RESTRICTION G ((b:num->int^2^2->int) i)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `(b:num->int^2^2->int) i` THEN CONJ_TAC THENL
       [USE_THEN "bh" (MP_TAC o C MATCH_MP (ASSUME `(i:num) < n`)) THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        REWRITE_TAC[ASSUME `group_carrier(subgroup_generated
          (special_linear_group integer_ring) G) = (G:int^2^2->bool)`] THEN
        REWRITE_TAC[RESTRICTION] THEN SIMP_TAC[]];
      X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION; ASSUME `(g:int^2^2) IN G`; ring_module; FST;
                  RING_ADDITIVE_GROUP; INTEGER_RING] THEN
      USE_THEN "bh" (MP_TAC o C MATCH_MP (ASSUME `(i:num) < n`)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `R:R ring` THEN DISCH_TAC THEN
  USE_THEN "bu" (MP_TAC o SPEC `R:R ring`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "bur")] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `ring_of_int (R:R ring) o (b:num->int^2^2->int) i` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `FST(ring_module integer_ring)` THEN CONJ_TAC THENL
         [USE_THEN "bh" (MP_TAC o C MATCH_MP (ASSUME `(i:num) < n`)) THEN
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
          REWRITE_TAC[ring_module; FST; GROUP_HOMOMORPHISM;
                      RING_ADDITIVE_GROUP; INTEGER_RING; SUBSET;
                      FORALL_IN_IMAGE; RING_OF_INT; RING_OF_INT_ADD]];
        REWRITE_TAC[ASSUME `group_carrier(subgroup_generated
          (special_linear_group integer_ring) G) = (G:int^2^2->bool)`] THEN
        REWRITE_TAC[RESTRICTION; o_THM] THEN SIMP_TAC[]];
      X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION; ASSUME `(g:int^2^2) IN G`; ring_module; FST;
                  RING_ADDITIVE_GROUP] THEN
      SUBGOAL_THEN `(b:num->int^2^2->int) i g = &0` SUBST1_TAC THENL
       [USE_THEN "bh" (MP_TAC o C MATCH_MP (ASSUME `(i:num) < n`)) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[RING_OF_INT_0]]];
    ALL_TAC] THEN
  X_GEN_TAC `f:int^2^2->R` THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  USE_THEN "bur" (MP_TAC o SPEC `f:int^2^2->R`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      UNDISCH_TAC `!g. g IN G /\ ring_matrix_trace integer_ring g pow 2 = &4
                       ==> (f:int^2^2->R) g =
                           group_id (FST (ring_module R))` THEN
      REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:num->R.
      f = RESTRICTION G
           (\g. ring_sum R {i | i < n}
                 (\i. ring_mul R (c i)
                       (ring_of_int R
                         (RESTRICTION G ((b:num->int^2^2->int) i) g)))) <=>
      !x. x IN group_carrier
                (subgroup_generated (special_linear_group integer_ring) G)
          ==> f x = ring_sum R {i | i < n}
                     (\i. ring_mul R (c i) (ring_of_int R (b i x)))`
  MP_TAC THENL
   [X_GEN_TAC `c:num->R` THEN
    REWRITE_TAC[ASSUME `group_carrier(subgroup_generated
      (special_linear_group integer_ring) G) = (G:int^2^2->bool)`] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2`) THEN
      REWRITE_TAC[ASSUME `(x:int^2^2) IN G`];
      DISCH_THEN(LABEL_TAC "eqc") THEN X_GEN_TAC `x:int^2^2` THEN
      COND_CASES_TAC THENL
       [USE_THEN "eqc" (MP_TAC o SPEC `x:int^2^2`) THEN
        REWRITE_TAC[ASSUME `(x:int^2^2) IN G`];
        UNDISCH_TAC `(f:int^2^2->R) IN EXTENSIONAL G` THEN
        REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;
