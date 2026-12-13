(* ========================================================================= *)
(* Base change of the coefficient map on the cohomology H1 of Gamma_H(M)     *)
(* (cohcarrier_h1, cohcarrier.ml). For a principal ideal domain O, a field F *)
(* and a ring monomorphism h from O to F, the coefficient map                *)
(* cohcarrier_coeff_map M H h from H1 with coefficients O to H1 with         *)
(* coefficients F (cohihara.ml) extends to an F-linear map U from the base   *)
(* change of H1(O) along h to H1(F) that is injective, sends 1 (x) f to the  *)
(* coefficient map of f, and intertwines the base change of each O-linear    *)
(* endomorphism of H1(O) with each F-linear endomorphism of H1(F) that it    *)
(* intertwines on coefficients (COHCARRIER_BASE_CHANGE_COEFF_MAP).           *)
(*                                                                           *)
(* The proof: H1(O) is finitely generated and torsion-free over O            *)
(* (COHCARRIER_H1_FINITELY_GENERATED, COHCARRIER_H1_TORSION), so it has a    *)
(* finite basis (PID_TORSION_FREE_FREE); every element of the base change of *)
(* a module with a finite basis b is an F-combination of the 1 (x) y, y in b *)
(* (by the coordinate functionals and BASE_CHANGE_MODULE_HOMOMORPHISM_EQ);   *)
(* and O-independent functions stay independent over F (over the field of    *)
(* fractions of O, then along h by FUNCTIONS_INDEPENDENT_MONOMORPHIC_IMAGE), *)
(* which gives the injectivity on evaluating at the elements of Gamma_H(M).  *)
(*                                                                           *)
(* The coordinate expansion in a base change along a ring homomorphism is    *)
(* the top-level BASE_CHANGE_MODULE_BASIS_EXPANSION. The last section drops  *)
(* the injectivity of h: for any ring homomorphism h from the PID r to the   *)
(* field k, the k-linear map from the base change of H1(r) to H1(k) is       *)
(* injective and commutes with the Hecke operators T_l                       *)
(* (EXISTS_INJECTIVE_LINEAR_MAP_BASE_CHANGE_H1_HECKE_TL).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

needs "Library/ring_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/tensor.ml";;
needs "Library/pidmodules.ml";;
needs "FLT/cohihara.ml";;
needs "FLT/cohh1fg.ml";;
needs "FLT/cohh1free.ml";;
needs "FLT/cohparabolic.ml";;
needs "FLT/heckeopcomm.ml";;

(* ========================================================================= *)
(* Coordinates in a base change: for a ring homomorphism h from r to s and a *)
(* finite basis b of the r-module (G,e), each 1 (x) x with x in G lies in    *)
(* the base change along h, and every element of the base change is an       *)
(* s-combination of the 1 (x) y, y in b.                                     *)
(* ========================================================================= *)

let BASE_CHANGE_MODULE_BASIS_EXPANSION = prove
 (`!(r:A ring) (s:C ring) (h:A->C) (G:B group) (e:A->B->B) (b:B->bool).
        ring_homomorphism(r,s) h /\ module r (G,e) /\
        FINITE b /\ module_basis r (G,e) b
        ==> (!x. x IN group_carrier G
                 ==> module_tensor r (algebra_module (r,s) h,G,e) (ring_1 s)
                     x IN
                     group_carrier(FST(base_change_module (r,s) h (G,e)))) /\
            !w. w IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> ?d. (!y. y IN b ==> d y IN ring_carrier s) /\
                        w = group_sum (FST(base_change_module (r,s) h (G,e)))
                            b
                             (\y. SND(base_change_module (r,s) h (G,e)) (d y)
                                   (module_tensor r (algebra_module (r,s)
                                       h,G,e)
                                                  (ring_1 s) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  SUBGOAL_THEN
   `ring_1(s:C ring) IN group_carrier(FST(algebra_module (r:A ring,s) h))`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP; RING_1; FST]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
                 `(G:B group,e:A->B->B)`] MODULE_HOMOMORPHISM_MODULE_TENSOR)
                     THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1(s:C ring)` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> module_tensor r (algebra_module (r:A ring,s:C ring) h,
                             (G:B group,e:A->B->B)) (ring_1 s) x IN
            group_carrier(FST(base_change_module (r,s) h (G,e)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[BASE_CHANGE_MODULE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?lam:B->B->A. !y. y IN b
       ==> module_homomorphism r ((G,e),ring_module r) (lam y) /\
           (!c. (!z. z IN b ==> c z IN ring_carrier r)
                ==> lam y (group_sum G b (\z. e (c z) z)) = c y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_BASIS_COORDINATE_FUNCTIONAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?lf:B->((C#B->A)->bool)->C. !y. y IN b
       ==> module_homomorphism s
             (base_change_module (r,s) h (G,e),ring_module s) (lf y) /\
           (!x. x IN group_carrier G
                ==> lf y (module_tensor r (algebra_module (r,s) h,G,e)
                                         (ring_1 s) x) =
                    h(lam y x))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
      `e:A->B->B`; `FST(ring_module(s:C ring))`; `SND(ring_module(s:C ring))`;
      `\x:B. (h:A->C)((lam:B->B->A) y x)`] BASE_CHANGE_MODULE_UNIVERSAL) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(fun th ->
        ASSUME_TAC(REWRITE_RULE[ring_module; RING_ADDITIVE_GROUP; FST]
                     (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)) THEN
        MP_TAC(REWRITE_RULE[module_homomorphism; ring_module] th)) THEN
      STRIP_TAC THEN REWRITE_TAC[module_homomorphism; ring_module; FST; SND]
          THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[o_DEF] GROUP_HOMOMORPHISM_COMPOSE) THEN
        EXISTS_TAC `ring_additive_group(r:A ring)` THEN
        ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; ETA_AX];
        RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
        ASM_SIMP_TAC[]];
      SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y w. y IN b /\
          w IN group_carrier(FST(base_change_module (r,s) h (G,e)))
          ==> (lf:B->((C#B->A)->bool)->C) y w IN ring_carrier s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `(y:B) IN b`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `FST(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
    `SND(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
    `\w:(C#B->A)->bool. w`;
    `\w:(C#B->A)->bool.
       group_sum (FST(base_change_module (r:A ring,s:C ring) h
                        (G:B group,e:A->B->B))) b
        (\y. SND(base_change_module (r,s) h (G,e))
               ((lf:B->((C#B->A)->bool)->C) y w)
               (module_tensor r (algebra_module (r,s) h,G,e) (ring_1 s) y))`]
    BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:C ring`;
        `FST(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
        `SND(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
        `FST(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
        `SND(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
        `\y w. SND(base_change_module (r:A ring,s:C ring) h
                    (G:B group,e:A->B->B))
                ((lf:B->((C#B->A)->bool)->C) y w)
                (module_tensor r (algebra_module (r,s) h,G,e) (ring_1 s) y)`;
        `b:B->bool`] MODULE_HOMOMORPHISM_POINTWISE_SUM) THEN
      REWRITE_TAC[PAIR] THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`s:C ring`;
        `FST(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
        `SND(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
        `FST(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
        `SND(base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B))`;
        `(lf:B->((C#B->A)->bool)->C) y`;
        `module_tensor r (algebra_module (r:A ring,s:C ring) h,
                          (G:B group,e:A->B->B)) (ring_1 s) y`]
        MODULE_HOMOMORPHISM_RANK_ONE) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[SUBSET; MODULE_BASE_CHANGE_MODULE];
      ALL_TAC] THEN
    BETA_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `x:B`]
      MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(base_change_module (r:A ring,s:C ring) h
                       (G:B group,e:A->B->B))) b
       (\y. SND(base_change_module (r,s) h (G,e)) (h((c:B->A) y))
             (module_tensor r (algebra_module (r,s) h,G,e) (ring_1 s) y))`
                 THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
        `FST(tensor_module r (algebra_module (r:A ring,s:C ring) h,
                              (G:B group,e:A->B->B)))`;
        `SND(tensor_module r (algebra_module (r:A ring,s:C ring) h,
                              (G:B group,e:A->B->B)))`;
        `module_tensor r (algebra_module (r:A ring,s:C ring) h,
                          (G:B group,e:A->B->B)) (ring_1 s)`;
        `b:B->bool`; `c:B->A`] MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
       [REWRITE_TAC[MODULE_TENSOR_MODULE];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[BASE_CHANGE_MODULE] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC BASE_CHANGE_MODULE_RESTRICT THEN
      ASM_SMT_TAC[SUBSET];
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_TAC THEN
  EXISTS_TAC `\y. (lf:B->((C#B->A)->bool)->C) y w` THEN BETA_TAC THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The theorem, with its helpers as local lets: independence of functions    *)
(* over a field of fractions and along a monomorphism, the coefficient map   *)
(* as an O-linear map, the universal map U, the intertwining, torsion and    *)
(* extensionality facts, and the injectivity of U.                           *)
(* ========================================================================= *)

let COHCARRIER_BASE_CHANGE_COEFF_MAP =
  let BCCM_KEY0 = prove
   (`!(r:R ring) (k:Q ring) (j:R->Q) (s:A->bool) (t:X->bool) (f:A->X->R).
          integral_domain r /\ field_of_fractions (r,k) j /\ FINITE s /\
          (!i x. i IN s /\ x IN t ==> f i x IN ring_carrier r) /\
          (!a. (!i. i IN s ==> a i IN ring_carrier r) /\
               (!x. x IN t
                    ==> ring_sum r s (\i. ring_mul r (a i) (f i x)) = ring_0 r)
               ==> !i. i IN s ==> a i = ring_0 r)
          ==> !a. (!i. i IN s ==> a i IN ring_carrier k) /\
                  (!x. x IN t
                       ==> ring_sum k s (\i. ring_mul k (a i) (j(f i x))) =
                           ring_0 k)
                  ==> !i. i IN s ==> a i = ring_0 k`,

    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:A->Q` THEN STRIP_TAC THEN
    MP_TAC(ASSUME `field_of_fractions (r:R ring,k:Q ring) j`) THEN
    REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `!u. FINITE u
          ==> u SUBSET s
              ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
                      !i. i IN u
                          ==> ?n. n IN ring_carrier r /\
                                  ring_mul k ((j:R->Q) d) ((a:A->Q) i) = j n`
    MP_TAC THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `ring_1 r:R` THEN
        REWRITE_TAC[NOT_IN_EMPTY; RING_1] THEN
        ASM_SMT_TAC[integral_domain];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `u:A->bool`] THEN
      REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        can (find_term ((=) `u:A->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:R` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(a:A->Q) x IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(MP (SPEC `(a:A->Q) x` (CONJUNCT2(CONJUNCT2(REWRITE_RULE
        [field_of_fractions]
        (ASSUME `field_of_fractions (r:R ring,k:Q ring) j`)))))
        (ASSUME `(a:A->Q) x IN ring_carrier k`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `n0:R` (X_CHOOSE_THEN `d0:R`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(j:R->Q) d IN ring_carrier k /\ j d0 IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      EXISTS_TAC `ring_mul r d d0:R` THEN
      ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FORALL_IN_INSERT;
                   RING_HOMOMORPHISM_MUL] THEN
      SUBGOAL_THEN `(j:R->Q)(ring_mul r d d0) = ring_mul k (j d) (j d0)`
      SUBST1_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `ring_mul r d n0:R` THEN
        SUBGOAL_THEN `(j:R->Q)(ring_mul r d n0) = ring_mul k (j d) (j n0)`
        SUBST1_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL; GSYM RING_MUL_ASSOC];
        X_GEN_TAC `i:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:A` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `u:A->bool`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:R` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `ring_mul r d0 n:R` THEN
        SUBGOAL_THEN `(a:A->Q) i IN ring_carrier k` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        SUBGOAL_THEN `(j:R->Q)(ring_mul r d0 n) = ring_mul k (j d0) (j n)`
        SUBST1_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL] THEN
        SUBST1_TAC(SYM(ASSUME `ring_mul k ((j:R->Q) d) ((a:A->Q) i) = j n`))
            THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->bool`) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:R` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:A->R`) THEN
    SUBGOAL_THEN `(j:R->Q) d IN ring_carrier k /\ ~(j d = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:A->R` o check (fun th ->
      can (find_term ((=) `ring_sum (r:R ring) (s:A->bool)`)) (concl th))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(j:R->Q)(ring_sum r s (\i. ring_mul r ((n:A->R) i) (f i (x:X)))) =
        ring_0 k`
      MP_TAC THENL
       [ALL_TAC; ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0; RING_SUM]] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM
        (ASSUME `ring_homomorphism (r:R ring,k:Q ring) j`)) o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:X` o check (fun th ->
        can (find_term ((=) `ring_sum (k:Q ring) (s:A->bool)`)) (concl th)))
            THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_mul k ((j:R->Q) d)
          (ring_sum k s (\i. ring_mul k ((a:A->Q) i) (j(f i (x:X)))))` THEN
      CONJ_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RZERO]] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN `(a:A->Q) i IN ring_carrier k /\ (n:A->R) i IN ring_carrier
          r /\
                    (f:A->X->R) i x IN ring_carrier r /\
                    (j:R->Q)(f (i:A) (x:X)) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `(j:R->Q)(ring_mul r ((n:A->R) i) (f i (x:X))) =
                    ring_mul k (j(n i)) (j(f i x))` SUBST1_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[];
      DISCH_TAC] THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul k ((j:R->Q) d) ((a:A->Q) i) = ring_0 k` MP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]) in
  let BCCM_KEY = prove
   (`!(r:R ring) (c:C ring) (h:R->C) (s:A->bool) (t:X->bool) (f:A->X->R).
          integral_domain r /\ field c /\ ring_monomorphism(r,c) h /\
          FINITE s /\
          (!i x. i IN s /\ x IN t ==> f i x IN ring_carrier r) /\
          (!a. (!i. i IN s ==> a i IN ring_carrier r) /\
               (!x. x IN t
                    ==> ring_sum r s (\i. ring_mul r (a i) (f i x)) = ring_0 r)
               ==> !i. i IN s ==> a i = ring_0 r)
          ==> !a. (!i. i IN s ==> a i IN ring_carrier c) /\
                  (!x. x IN t
                       ==> ring_sum c s (\i. ring_mul c (a i) (h(f i x))) =
                           ring_0 c)
                  ==> !i. i IN s ==> a i = ring_0 c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field_of_fractions (r:R ring,fraction_ring r)
        (ring_fractionate r {a | ring_regular r a})`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `fraction_ring (r:R ring)`;
      `ring_fractionate (r:R ring) {a | ring_regular r a}`; `c:C ring`;
      `h:R->C`] FRACTION_FIELD_MAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `fraction_ring (r:R ring)`;
      `ring_fractionate (r:R ring) {a | ring_regular r a}`; `s:A->bool`;
      `t:X->bool`; `f:A->X->R`] BCCM_KEY0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `a:A->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`fraction_ring (r:R ring)`; `c:C ring`;
      `fraction_field_map (r,fraction_ring r)
        (ring_fractionate (r:R ring) {a | ring_regular r a}) (c:C ring)
        (h:R->C)`; `s:A->bool`; `t:X->bool`;
      `\i x. ring_fractionate (r:R ring) {a | ring_regular r a}
               ((f:A->X->R) i x)`] FUNCTIONS_INDEPENDENT_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[FRACTION_FIELD] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_SMT_TAC[field_of_fractions];
      DISCH_THEN MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:X` o check (fun th ->
      can (find_term ((=) `ring_sum (c:C ring) (s:A->bool)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_SMT_TAC[]) in
  let BCCM_CM = prove
   (`!(ro:R ring) (kf:E ring) (h:R->E) M (H:int->bool).
          H subgroup_of unit_group(integer_mod_ring M) /\
          ring_homomorphism(ro,kf) h
          ==> module_homomorphism ro
               (cohcarrier_h1 M H (ring_module ro),
                cohcarrier_h1 M H (algebra_module (ro,kf) h))
               (cohcarrier_coeff_map M H h)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`;
      `FST(ring_module(ro:R ring))`; `SND(ring_module(ro:R ring))`;
      `FST(algebra_module (ro:R ring,kf:E ring) h)`;
      `SND(algebra_module (ro:R ring,kf:E ring) h)`; `h:R->E`]
      COHCARRIER_COEFF_MAP_HOMOMORPHISM) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_ALGEBRA_MODULE] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ring_module; algebra_module;
                group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[ring_homomorphism; RING_HOMOMORPHISM_ADD;
                  RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_0;
                  RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER]) in
  let BCCM_H1_ALG = prove
   (`!M (H:int->bool) (ro:R ring) (kf:E ring) (h:R->E).
          cohcarrier_h1 M H (algebra_module (ro,kf) h) =
          (FST(cohcarrier_h1 M H (ring_module kf)),
           \a. SND(cohcarrier_h1 M H (ring_module kf)) (h a))`,
    REWRITE_TAC[cohcarrier_h1; algebra_module; ring_module; product_module;
                FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[FUN_EQ_THM]) in
  let BCCM_U_EXISTS = prove
   (`!(ro:R ring) (kf:E ring) (h:R->E) M (H:int->bool).
          H subgroup_of unit_group(integer_mod_ring M) /\
          ring_homomorphism(ro,kf) h
          ==> ?U. module_homomorphism kf
                   (base_change_module (ro,kf) h
                     (cohcarrier_h1 M H (ring_module ro)),
                    cohcarrier_h1 M H (ring_module kf)) U /\
                  !f. f IN group_carrier(FST(cohcarrier_h1 M H (ring_module
                      ro)))
                      ==> U(module_tensor ro (algebra_module (ro,kf) h,
                                              cohcarrier_h1 M H (ring_module
                                                  ro))
                                          (ring_1 kf) f) =
                          cohcarrier_coeff_map M H h f`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `kf:E ring`; `h:R->E`;
      `FST(cohcarrier_h1 M H (ring_module(ro:R ring)))`;
      `SND(cohcarrier_h1 M H (ring_module(ro:R ring)))`;
      `FST(cohcarrier_h1 M H (ring_module(kf:E ring)))`;
      `SND(cohcarrier_h1 M H (ring_module(kf:E ring)))`;
      `cohcarrier_coeff_map M (H:int->bool) (h:R->E)`]
      BASE_CHANGE_MODULE_UNIVERSAL) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE] THEN
      MP_TAC(ISPECL [`ro:R ring`; `kf:E ring`; `h:R->E`; `M:num`;
                     `H:int->bool`] BCCM_CM) THEN
      ASM_REWRITE_TAC[BCCM_H1_ALG];
      SMT_TAC[]]) in
  let BCCM_INTW = prove
   (`!(ro:R ring) (kf:E ring) (h:R->E) M (H:int->bool)
      (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E))
      (ph:(int^2^2->R)->(int^2^2->R)) (ps:(int^2^2->E)->(int^2^2->E)).
       H subgroup_of unit_group(integer_mod_ring M) /\
       ring_homomorphism(ro,kf) h /\
       module_homomorphism kf
         (base_change_module (ro,kf) h (cohcarrier_h1 M H (ring_module ro)),
          cohcarrier_h1 M H (ring_module kf)) U /\
       (!f. f IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
            ==> U(module_tensor ro (algebra_module (ro,kf) h,
                                    cohcarrier_h1 M H (ring_module ro))
                                (ring_1 kf) f) =
                cohcarrier_coeff_map M H h f) /\
       module_homomorphism ro (cohcarrier_h1 M H (ring_module ro),
                               cohcarrier_h1 M H (ring_module ro)) ph /\
       module_homomorphism kf (cohcarrier_h1 M H (ring_module kf),
                               cohcarrier_h1 M H (ring_module kf)) ps /\
       (!f. f IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
            ==> ps(cohcarrier_coeff_map M H h f) =
                cohcarrier_coeff_map M H h (ph f))
       ==> !w. w IN group_carrier(FST(base_change_module (ro,kf) h
                                       (cohcarrier_h1 M H (ring_module ro))))
               ==> U(base_change_map (ro,kf) h
                      (cohcarrier_h1 M H (ring_module ro),
                       cohcarrier_h1 M H (ring_module ro)) ph w) =
                   ps(U w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(cohcarrier_h1 M H (ring_module(ro:R ring))))
          ==> (ph:(int^2^2->R)->(int^2^2->R)) x IN
              group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC]
        THEN
    MP_TAC(ISPECL [`ro:R ring`; `kf:E ring`; `h:R->E`;
      `FST(cohcarrier_h1 M H (ring_module(ro:R ring)))`;
      `SND(cohcarrier_h1 M H (ring_module(ro:R ring)))`;
      `FST(cohcarrier_h1 M H (ring_module(ro:R ring)))`;
      `SND(cohcarrier_h1 M H (ring_module(ro:R ring)))`;
      `ph:(int^2^2->R)->(int^2^2->R)`] BASE_CHANGE_MAP) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `kf:E ring`; `h:R->E`;
      `FST(cohcarrier_h1 M H (ring_module(ro:R ring)))`;
      `SND(cohcarrier_h1 M H (ring_module(ro:R ring)))`;
      `FST(cohcarrier_h1 M H (ring_module(kf:E ring)))`;
      `SND(cohcarrier_h1 M H (ring_module(kf:E ring)))`;
      `cohcarrier_coeff_map M (H:int->bool) (h:R->E) o
       (ph:(int^2^2->R)->(int^2^2->R))`]
      BASE_CHANGE_MODULE_UNIVERSAL) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `cohcarrier_h1 M H (ring_module(ro:R ring))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ro:R ring`; `kf:E ring`; `h:R->E`; `M:num`;
                     `H:int->bool`] BCCM_CM) THEN
      ASM_REWRITE_TAC[BCCM_H1_ALG];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `k:((E#(int^2^2->R)->R)->bool)->(int^2^2->E)`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    DISCH_THEN(fun th ->
      MP_TAC(ISPEC `(U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E)) o
                    base_change_map (ro:R ring,kf:E ring) h
                     (cohcarrier_h1 M H (ring_module ro),
                      cohcarrier_h1 M (H:int->bool) (ring_module ro))
                     (ph:(int^2^2->R)->(int^2^2->R))` th) THEN
      MP_TAC(ISPEC `(ps:(int^2^2->E)->(int^2^2->E)) o
                    (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E))` th)) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `cohcarrier_h1 M H (ring_module(kf:E ring))` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      DISCH_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `base_change_module (ro:R ring,kf:E ring) h
                      (cohcarrier_h1 M (H:int->bool) (ring_module ro))` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_1]];
      DISCH_TAC] THEN
    ASM_SMT_TAC[]) in
  let BCCM_TORS = prove
   (`!(r:R ring). integral_domain r
          ==> module_torsion r (FST(ring_module r),SND(ring_module r)) =
              {group_id(FST(ring_module r))}`,
    GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[ring_module; module_torsion; FST; SND; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:R` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
      EXISTS_TAC `ring_1(r:R ring)` THEN
      ASM_MESON_TAC[integral_domain; RING_1; RING_MUL_RZERO; RING_0]]) in
  let BCCM_EXT = prove
   (`!(r:R ring) M (H:int->bool) (V:B group) e f.
          H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
          f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
          (!g. g IN cohcarrier_gamma_h M H ==> f g = group_id V)
          ==> f = group_id(FST(cohcarrier_h1 M H (V,e)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `(V:B group,e:R->B->B)`]
      CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM; IN_EXTENSIONAL]) THEN
    REWRITE_TAC[COHCARRIER_H1_OPS; FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN ASM_MESON_TAC[]) in
  let BCCM_INJ = prove
   (`!(ro:R ring) (kf:E ring) (h:R->E) M (H:int->bool)
      (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E)).
       ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
       PID ro /\ field kf /\ ring_monomorphism(ro,kf) h /\
       module_homomorphism kf
         (base_change_module (ro,kf) h (cohcarrier_h1 M H (ring_module ro)),
          cohcarrier_h1 M H (ring_module kf)) U /\
       (!f. f IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
            ==> U(module_tensor ro (algebra_module (ro,kf) h,
                                    cohcarrier_h1 M H (ring_module ro))
                                (ring_1 kf) f) =
                cohcarrier_coeff_map M H h f)
       ==> !w. w IN group_carrier(FST(base_change_module (ro,kf) h
                                       (cohcarrier_h1 M H (ring_module ro)))) /\
               U w = group_id(FST(cohcarrier_h1 M H (ring_module kf)))
               ==> w = group_id(FST(base_change_module (ro,kf) h
                                     (cohcarrier_h1 M H (ring_module ro))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `module ro (cohcarrier_h1 M (H:int->bool) (ring_module(ro:R
        ring)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE]; ALL_TAC] THEN
    SUBGOAL_THEN `module kf (base_change_module (ro:R ring,kf:E ring) (h:R->E)
        (cohcarrier_h1 M (H:int->bool) (ring_module ro)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ro:R ring`; `FST(cohcarrier_h1 M (H:int->bool)
        (ring_module(ro:R ring)))`; `SND(cohcarrier_h1 M (H:int->bool)
            (ring_module(ro:R ring)))`]
      PID_TORSION_FREE_FREE) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_module] THEN
        MATCH_MP_TAC COHCARRIER_H1_FINITELY_GENERATED THEN
        ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING;
                     REWRITE_RULE[ring_module] MODULE_RING_MODULE;
                     REWRITE_RULE[ring_module] FINITELY_GENERATED_RING_MODULE];
        MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`;
          `FST(ring_module(ro:R ring))`; `SND(ring_module(ro:R ring))`]
          COHCARRIER_H1_TORSION) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[MODULE_RING_MODULE; REWRITE_RULE[PAIR]
          (MATCH_MP BCCM_TORS (ASSUME `integral_domain(ro:R ring)`))]];
      DISCH_THEN(X_CHOOSE_THEN `b:(int^2^2->R)->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`ro:R ring`; `FST(cohcarrier_h1 M (H:int->bool)
        (ring_module(ro:R ring)))`; `SND(cohcarrier_h1 M (H:int->bool)
            (ring_module(ro:R ring)))`;
                   `b:(int^2^2->R)->bool`] MODULE_BASIS_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
    X_GEN_TAC `w:(E#(int^2^2->R)->R)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `kf:E ring`; `h:R->E`;
      `FST(cohcarrier_h1 M (H:int->bool) (ring_module(ro:R ring)))`;
          `SND(cohcarrier_h1 M (H:int->bool) (ring_module(ro:R ring)))`;
              `b:(int^2^2->R)->bool`] BASE_CHANGE_MODULE_BASIS_EXPANSION) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `w:(E#(int^2^2->R)->R)->bool`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(int^2^2->R)->E` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `!y. y IN b ==> (d:(int^2^2->R)->E) y = ring_0 kf`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ro:R ring`; `kf:E ring`; `h:R->E`; `b:(int^2^2->R)->bool`;
                     `cohcarrier_gamma_h M (H:int->bool)`;
                     `\(y:int^2^2->R) (g:int^2^2). y g`] BCCM_KEY) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [MAP_EVERY X_GEN_TAC [`y:int^2^2->R`; `g:int^2^2`] THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`;
            `ring_additive_group(ro:R ring)`; `ring_mul(ro:R ring)`;
            `y:int^2^2->R`; `g:int^2^2`] COHCARRIER_H1_VALUES) THEN
          REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
          ASM SET_TAC[];
          X_GEN_TAC `a:(int^2^2->R)->R` THEN STRIP_TAC THEN
          SUBGOAL_THEN `module_basis ro (FST(cohcarrier_h1 M (H:int->bool)
              (ring_module(ro:R ring))),SND(cohcarrier_h1 M (H:int->bool)
                  (ring_module(ro:R ring)))) b` MP_TAC THENL
           [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
          REWRITE_TAC[module_basis; module_independent] THEN
          DISCH_THEN(MP_TAC o SPECL [`b:(int^2^2->R)->bool`;
              `a:(int^2^2->R)->R`] o
                     CONJUNCT2 o CONJUNCT1) THEN
          ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
          MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`;
            `FST(ring_module(ro:R ring))`; `SND(ring_module(ro:R ring))`;
            `group_sum (FST(cohcarrier_h1 M (H:int->bool) (ring_module(ro:R
                ring)))) b
               (\x. SND(cohcarrier_h1 M (H:int->bool) (ring_module(ro:R ring)))
                   ((a:(int^2^2->R)->R) x) x)`] BCCM_EXT) THEN
          REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN ASM_REWRITE_TAC[GROUP_SUM]
              THEN
          DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`ro:R ring`; `FST(cohcarrier_h1 M (H:int->bool)
              (ring_module(ro:R ring)))`; `SND(cohcarrier_h1 M (H:int->bool)
                  (ring_module(ro:R ring)))`;
            `FST(ring_module(ro:R ring))`; `SND(ring_module(ro:R ring))`;
            `\f:int^2^2->R. f g`; `b:(int^2^2->R)->bool`; `a:(int^2^2->R)->R`]
            MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
          REWRITE_TAC[PAIR] THEN BETA_TAC THEN ANTS_TAC THENL
           [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
            MP_TAC(ISPECL [`ro:R ring`; `M:num`; `H:int->bool`;
              `FST(ring_module(ro:R ring))`; `SND(ring_module(ro:R ring))`;
              `g:int^2^2`] COHCARRIER_H1_EVALUATION) THEN
            ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
            DISCH_THEN SUBST1_TAC] THEN
          REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN
          ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP]];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `d:(int^2^2->R)->E`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `module_homomorphism kf (base_change_module (ro:R ring,kf:E ring)
           (h:R->E) (cohcarrier_h1 M (H:int->bool) (ring_module
               ro)),ring_module kf)
          ((\f:int^2^2->E. f g) o
              (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E)))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `cohcarrier_h1 M (H:int->bool) (ring_module(kf:E ring))`
            THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`kf:E ring`; `M:num`; `H:int->bool`;
          `FST(ring_module(kf:E ring))`; `SND(ring_module(kf:E ring))`;
          `g:int^2^2`] COHCARRIER_H1_EVALUATION) THEN
        ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!a v. a IN ring_carrier kf /\ v IN group_carrier(FST(base_change_module
           (ro:R ring,kf:E ring) (h:R->E) (cohcarrier_h1 M (H:int->bool)
               (ring_module ro))))
              ==> (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E))
                  (SND(base_change_module (ro:R ring,kf:E ring) (h:R->E)
                      (cohcarrier_h1 M (H:int->bool) (ring_module ro))) a v) g
                          = ring_mul kf a
                              ((U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E)) v
                                  g)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`kf:E ring`; `FST(base_change_module (ro:R ring,kf:E
           ring) (h:R->E) (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`;
               `SND(base_change_module (ro:R ring,kf:E ring) (h:R->E)
                   (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`;
          `FST(ring_module(kf:E ring))`; `SND(ring_module(kf:E ring))`;
          `(\f:int^2^2->E. f g) o
              (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E))`]
                  MODULE_HOMOMORPHISM_SMUL) THEN
        ASM_REWRITE_TAC[PAIR] THEN REWRITE_TAC[o_THM; ring_module; SND] THEN
        BETA_TAC THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`FST(base_change_module (ro:R ring,kf:E ring) (h:R->E)
          (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`;
              `FST(ring_module(kf:E ring))`;
        `(\f:int^2^2->E. f g) o (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E))`;
            `b:(int^2^2->R)->bool`;
        `\y:int^2^2->R. SND(base_change_module (ro:R ring,kf:E ring) (h:R->E)
            (cohcarrier_h1 M (H:int->bool) (ring_module ro)))
                ((d:(int^2^2->R)->E) y) (module_tensor ro (algebra_module (ro:R
                    ring,kf:E ring) h,cohcarrier_h1 M (H:int->bool)
                        (ring_module ro)) (ring_1 kf) y)`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MP_TAC(ISPECL [`kf:E ring`; `FST(base_change_module (ro:R ring,kf:E
             ring) (h:R->E) (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`;
                 `SND(base_change_module (ro:R ring,kf:E ring) (h:R->E)
                     (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`]
            MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[PAIR];
          MP_TAC(ISPECL [`kf:E ring`; `FST(ring_module(kf:E ring))`;
            `SND(ring_module(kf:E ring))`] MODULE_IMP_ABELIAN_GROUP) THEN
          REWRITE_TAC[PAIR; MODULE_RING_MODULE];
          MP_TAC(ISPECL [`FST(ring_module(kf:E ring))`; `kf:E ring`;
            `FST(base_change_module (ro:R ring,kf:E ring) (h:R->E)
                (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`;
                    `SND(base_change_module (ro:R ring,kf:E ring) (h:R->E)
                        (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`;
                            `SND(ring_module(kf:E ring))`;
            `(\f:int^2^2->E. f g) o
                (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E))`]
                    module_homomorphism) THEN
          ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];
          ASM_SIMP_TAC[FINITE_RESTRICT];
          X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN BETA_TAC THEN
          MP_TAC(ISPECL [`kf:E ring`; `base_change_module (ro:R ring,kf:E ring)
              (h:R->E) (cohcarrier_h1 M (H:int->bool) (ring_module ro))`]
                  MODULE_SMUL_GEN) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_SMT_TAC[SUBSET]];
        ALL_TAC] THEN
      REWRITE_TAC[o_DEF] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_id(FST(cohcarrier_h1 M (H:int->bool)
          (ring_module(kf:E ring)))) g = ring_0 kf` SUBST1_TAC THENL
       [REWRITE_TAC[ring_module; COHCARRIER_H1_OPS; RESTRICTION;
                    RING_ADDITIVE_GROUP] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_sum (FST(ring_module(kf:E ring))) b
          (\x. (U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E))
              (SND(base_change_module (ro:R ring,kf:E ring) (h:R->E)
                  (cohcarrier_h1 M (H:int->bool) (ring_module ro)))
                      ((d:(int^2^2->R)->E) x) (module_tensor ro (algebra_module
                          (ro:R ring,kf:E ring) h,cohcarrier_h1 M (H:int->bool)
                              (ring_module ro)) (ring_1 kf) x)) g) =
        ring_sum kf b (\x. ring_mul kf (d x) (h((x:int^2^2->R) g)))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `FST(ring_module(kf:E ring)) = ring_additive_group kf`
        SUBST1_TAC THENL [REWRITE_TAC[ring_module]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:int^2^2->R` THEN
        DISCH_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `(x:int^2^2->R) IN group_carrier(FST(cohcarrier_h1 M
            (H:int->bool) (ring_module(ro:R ring))))`
        ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[cohcarrier_coeff_map; RESTRICTION; o_THM];
        MESON_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `y:int^2^2->R` THEN
    DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`kf:E ring`; `FST(base_change_module (ro:R ring,kf:E ring)
        (h:R->E) (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`;
            `SND(base_change_module (ro:R ring,kf:E ring) (h:R->E)
                (cohcarrier_h1 M (H:int->bool) (ring_module ro)))`]
                    MODULE_0_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET]) in
  prove
   (`!(ro:R ring) (kf:E ring) (h:R->E) (M:num) (H:int->bool).
       ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
       PID ro /\ field kf /\ ring_monomorphism(ro,kf) h
       ==> ?U. module_homomorphism kf
                 (base_change_module (ro,kf) h
                   (cohcarrier_h1 M H (ring_module ro)),
                  cohcarrier_h1 M H (ring_module kf)) U /\
               (!w. w IN group_carrier(FST(base_change_module (ro,kf) h
                                            (cohcarrier_h1 M H (ring_module
                                                ro)))) /\
                    U w = group_id(FST(cohcarrier_h1 M H (ring_module kf)))
                    ==> w = group_id(FST(base_change_module (ro,kf) h
                                          (cohcarrier_h1 M H (ring_module
                                              ro))))) /\
               (!f. f IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))
                    ==> U(module_tensor ro (algebra_module (ro,kf) h,
                                            cohcarrier_h1 M H (ring_module ro))
                                        (ring_1 kf) f) =
                        cohcarrier_coeff_map M H h f) /\
               (!ph ps.
                  module_homomorphism ro (cohcarrier_h1 M H (ring_module ro),
                                          cohcarrier_h1 M H (ring_module ro))
                                              ph /\
                  module_homomorphism kf (cohcarrier_h1 M H (ring_module kf),
                                          cohcarrier_h1 M H (ring_module kf))
                                              ps /\
                  (!f. f IN group_carrier(FST(cohcarrier_h1 M H (ring_module
                      ro)))
                       ==> ps(cohcarrier_coeff_map M H h f) =
                           cohcarrier_coeff_map M H h (ph f))
                  ==> !w. w IN group_carrier(FST(base_change_module (ro,kf) h
                                                  (cohcarrier_h1 M H
                                                      (ring_module ro))))
                          ==> U(base_change_map (ro,kf) h
                                 (cohcarrier_h1 M H (ring_module ro),
                                  cohcarrier_h1 M H (ring_module ro)) ph w) =
                              ps(U w))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`ro:R ring`; `kf:E ring`; `h:R->E`; `M:num`; `H:int->bool`]
      BCCM_U_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E)`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `U:((E#(int^2^2->R)->R)->bool)->(int^2^2->E)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BCCM_INJ THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC BCCM_INTW THEN
      ASM_REWRITE_TAC[]]);;
