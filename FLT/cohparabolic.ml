(* ========================================================================= *)
(* Parabolic homs on H1: period_parabolic_hom and period_parabolic_homs      *)
(* (homomorphisms on a subgroup of SL2(Z) vanishing on its elements of trace *)
(* squared 4), a submodule of H1 for Gamma_H(M); T_l maps parabolic homs to  *)
(* parabolic homs, and so does every operator of the Hecke data. The         *)
(* transfer is evaluated over the orbits of <g> on the cosets; the orbit     *)
(* sums are ABELIAN_GROUP_SUM_PERMUTATION_ORBITS_EQ_ID and                   *)
(* GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS. The file needs FLT/heckeinst.ml       *)
(* and FLT/cohh1fg.ml.                                                       *)
(*                                                                           *)
(*   period_parabolic_hom, period_parabolic_homs and                         *)
(*   SUBMODULE_PERIOD_PARABOLIC_HOMS: parabolic homs.                        *)
(*                                                                           *)
(*   ABELIAN_GROUP_SUM_PERMUTATION_ORBITS_EQ_ID and                          *)
(*   GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS: sums over orbits.                   *)
(*                                                                           *)
(*   RING_MATRIX_TRACE_SL2_CONJUGATE and                                     *)
(*   RING_MATRIX_TRACE_SL2_POW_PARABOLIC: traces.                            *)
(*                                                                           *)
(*   COHCARRIER_HECKE_T_MEM_PARABOLIC_HOMS,                                  *)
(*   COHCARRIER_DIAMOND_RAW_MEM_PARABOLIC_HOMS and                           *)
(*   COHCARRIER_OP_FAMILY_MEM_PARABOLIC_HOMS: the main statements.           *)
(* ========================================================================= *)

needs "FLT/heckeinst.ml";;
needs "FLT/cohh1fg.ml";;

(* ------------------------------------------------------------------------- *)
(* Parabolic homs. period_parabolic_hom G V f: f g is the identity of V for  *)
(* every g in G with trace(g)^2 = 4 (ring_matrix_trace integer_ring).        *)
(* period_parabolic_homs G A: the extensional homomorphisms from G (as a     *)
(* subgroup of SL2(Z)) to FST A that are parabolic; for G = Gamma_H(M) it is *)
(* a submodule of H1 (SUBMODULE_PERIOD_PARABOLIC_HOMS, by evaluation at each *)
(* element, COHCARRIER_H1_EVALUATION).                                       *)
(* ------------------------------------------------------------------------- *)

let period_parabolic_hom = new_definition
 `period_parabolic_hom (G:int^2^2->bool) (V:B group) (f:int^2^2->B) <=>
        !g. g IN G /\ ring_matrix_trace integer_ring g pow 2 = &4
            ==> f g = group_id V`;;

let period_parabolic_homs = new_definition
 `period_parabolic_homs (G:int^2^2->bool) (A:B group#(R->B->B)) =
        {f | f IN EXTENSIONAL G /\
             group_homomorphism
              (subgroup_generated (special_linear_group integer_ring) G,FST A)
              f /\
             period_parabolic_hom G (FST A) f}`;;

let SUBMODULE_PERIOD_PARABOLIC_HOMS = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B).
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e)
        ==> submodule r (cohcarrier_h1 M H (V,e))
             (period_parabolic_homs (cohcarrier_gamma_h M H) (V,e))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `period_parabolic_homs (cohcarrier_gamma_h M H) (V:B group,e:R->B->B) =
    {f | f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
         !g. g IN cohcarrier_gamma_h M H /\
             ring_matrix_trace integer_ring g pow 2 = &4
             ==> f g = group_id V}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; FST;
                EXTENSION; IN_ELIM_THM; CONJ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gamma_h M H
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),(V:B group,e:R->B->B))
             (\f:int^2^2->B. f g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_H1_EVALUATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[submodule; FST; SND] THEN
  REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o CONJUNCT1) THEN
    REWRITE_TAC[FST];
    X_GEN_TAC `x:int^2^2->B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    DISCH_THEN(MP_TAC o SPEC `x:int^2^2->B` o MATCH_MP GROUP_HOMOMORPHISM_INV o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[FST; GROUP_INV_ID];
    MAP_EVERY X_GEN_TAC [`x:int^2^2->B`; `y:int^2^2->B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:int^2^2->B`; `y:int^2^2->B`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL o CONJUNCT1) THEN
    ASM_SIMP_TAC[FST; GROUP_MUL_LID; GROUP_ID];
    MAP_EVERY X_GEN_TAC [`a:R`; `x:int^2^2->B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`;
        `FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
        `SND(cohcarrier_h1 M H (V:B group,e:R->B->B))`] MODULE_SMUL) THEN
      REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_COHCARRIER_H1];
      ALL_TAC] THEN
    X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; SND] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:R`; `x:int^2^2->B`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID
      (ASSUME `module r (V:B group,e:R->B->B)`)]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over orbits. ABELIAN_GROUP_SUM_PERMUTATION_ORBITS_EQ_ID: for an      *)
(* injective self-map p of a finite set K and w with values in an abelian    *)
(* group, if the sum of w over p^i x for i < m is the identity whenever p^m  *)
(* x = x with m > 0, then the sum of w over K is the identity (induction on  *)
(* the p-invariant subsets: a point x0 has a least m > 0 with p^m x0 = x0,   *)
(* its orbit has m distinct points and its complement is p-invariant).       *)
(* GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS: for a subgroup h of G of finite       *)
(* index, g in G and f multiplicative on h, the sum over the cosets X of     *)
(* f(transfer element of g at X) is the identity when f of the transfer      *)
(* element of g^n at X is the identity whenever g^n X = X with n > 0: over   *)
(* an orbit the transfer elements multiply to that of g^m                    *)
(* (GROUP_TRANSFER_ELEMENT_MUL).                                             *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUM_PERMUTATION_ORBITS_EQ_ID = prove
 (`!(V:B group) (K:C->bool) p w.
        abelian_group V /\ FINITE K /\
        (!x. x IN K ==> p x IN K) /\
        (!x y. x IN K /\ y IN K /\ p x = p y ==> x = y) /\
        (!x. x IN K ==> w x IN group_carrier V) /\
        (!x m. x IN K /\ 0 < m /\ ITER m p x = x
               ==> group_sum V {i | i < m} (\i. w(ITER i p x)) =
                   group_id V)
        ==> group_sum V K w = group_id V`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n K'. CARD K' = n /\ K' SUBSET (K:C->bool) /\
           (!x. x IN K' ==> p x IN K')
           ==> group_sum (V:B group) K' w = group_id V`
  (fun th -> MATCH_MP_TAC th THEN EXISTS_TAC `CARD(K:C->bool)` THEN
             ASM_REWRITE_TAC[SUBSET_REFL]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `K':C->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(K':C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `K':C->bool = {}` THENL
   [ASM_REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:C` o GEN_REWRITE_RULE I
    [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `!i. ITER i p (x0:C) IN K'` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i y z. y IN K' /\ z IN K' /\ ITER i p (y:C) = ITER i p z ==> y = z`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!j y. y IN K' ==> ITER j p (y:C) IN K'`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
      is_imp(snd(strip_forall(concl th))) &&
      can (find_term ((=) `K:C->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. 0 < m /\ ITER m p (x0:C) = x0` MP_TAC THENL
   [SUBGOAL_THEN
     `?i j. i < j /\ j <= CARD(K':C->bool) /\
            ITER i p (x0:C) = ITER j p x0`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
      SUBGOAL_THEN
       `CARD(IMAGE (\i. ITER i p (x0:C)) {i:num | i <= CARD(K':C->bool)}) =
        CARD K' + 1`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`\i. ITER i p (x0:C)`;
                       `{i:num | i <= CARD(K':C->bool)}`] CARD_IMAGE_INJ) THEN
        REWRITE_TAC[FINITE_NUMSEG_LE; CARD_NUMSEG_LE; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM LE_ANTISYM; GSYM NOT_LT] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`IMAGE (\i. ITER i p (x0:C))
                        {i:num | i <= CARD(K':C->bool)}`; `K':C->bool`]
        CARD_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `j - i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!a b y. ITER a p (ITER b p (y:C)) = ITER (a + b) p y`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; ADD_CLAUSES]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i + j - i:num = j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REFL_TAC];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `!a b y. ITER a p (ITER b p (y:C)) = ITER (a + b) p y`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < m /\ j < m /\ ITER i p (x0:C) = ITER j p x0 ==> i = j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC WLOG_LT THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j - i:num` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_neg(rand(snd(dest_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `b /\ c ==> ~(b /\ c) ==> d`) THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
      is_imp(snd(strip_forall(concl th))) &&
      can (find_term ((=) `K':C->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i + j - i:num = j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. ITER k p (x0:C) IN K` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. p (ITER k p (x0:C)) = ITER (SUC k) p x0` ASSUME_TAC THENL
   [REWRITE_TAC[ITER]; ALL_TAC] THEN
  ABBREV_TAC `O = IMAGE (\i. ITER i p (x0:C)) {i | i < m}` THEN
  SUBGOAL_THEN `(O:C->bool) SUBSET K' /\ x0 IN O /\ FINITE O` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "O" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `0` THEN
      ASM_REWRITE_TAC[ITER];
      MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN K' DIFF O ==> (p:C->C) x IN K' DIFF O` ASSUME_TAC
  THENL
   [X_GEN_TAC `x:C` THEN EXPAND_TAC "O" THEN
    REWRITE_TAC[IN_DIFF; IN_IMAGE; IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:C) IN K` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_exists(dest_neg(concl th)))) THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `i = 0` THENL
     [EXISTS_TAC `m - 1` THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC];
      EXISTS_TAC `i - 1` THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
      not(is_forall(snd(dest_forall(snd(dest_forall(concl th)))))) &&
      can (find_term ((=) `K:C->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `SUC(m - 1) = m` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[ITER]];
      SUBGOAL_THEN `SUC(i - 1) = i` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REFL_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `K' = (O:C->bool) UNION (K' DIFF O)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIFF] THEN CONJ_TAC THENL [SET_TAC[]; ASM SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `group_sum V O (w:C->B) = group_id V` SUBST1_TAC THENL
   [EXPAND_TAC "O" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_sum V (K' DIFF O) (w:C->B) = group_id V` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `CARD(K' DIFF O:C->bool)` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_forall(rand(snd(dest_forall(concl th)))))) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC CARD_PSUBSET THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]);;

let GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS = prove
 (`!G (h:K->bool) (V:B group) f g.
        h subgroup_of G /\ abelian_group V /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        g IN group_carrier G /\
        (!x. x IN h ==> f x IN group_carrier V) /\
        (!x y. x IN h /\ y IN h
               ==> f(group_mul G x y) = group_mul V (f x) (f y)) /\
        (!X n. X IN {left_coset G x h |x| x IN group_carrier G} /\ 0 < n /\
               left_coset G (group_pow G g n) X = X
               ==> f(group_transfer_element G (group_pow G g n) X) =
                   group_id V)
        ==> group_sum V {left_coset G x h |x| x IN group_carrier G}
                        (\X. f(group_transfer_element G g X)) = group_id V`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `cs = {left_coset G x h |x| x IN group_carrier (G:K group)}` THEN
  SUBGOAL_THEN
   `!X. X IN cs ==> (X:K->bool) SUBSET group_carrier G`
  ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LEFT_COSET THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g' X. g' IN group_carrier G /\ X IN cs
           ==> left_coset G g' X IN cs /\
               group_transfer_element G g' X IN (h:K->bool)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g':K`; `X:K->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `f(group_id G:K) = group_id (V:B group)` ASSUME_TAC THENL
   [SUBGOAL_THEN `group_id G IN (h:K->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_LID_UNIQUE THEN EXISTS_TAC `(f:K->B)(group_id G)` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`group_id G:K`; `group_id G:K`] o
      check (fun th -> is_forall(concl th) &&
        is_forall(snd(dest_forall(concl th))) &&
        can (find_term ((=) `group_mul (V:B group)`)) (concl th))) THEN
    REWRITE_TAC[ASSUME `group_id G IN (h:K->bool)`] THEN
    REWRITE_TAC[MATCH_MP GROUP_MUL_LID (ISPEC `G:K group` GROUP_ID)] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MATCH_MP_TAC ABELIAN_GROUP_SUM_PERMUTATION_ORBITS_EQ_ID THEN
  EXISTS_TAC `left_coset G (g:K)` THEN
  SUBGOAL_THEN
   `!n X. X IN cs ==> ITER n (left_coset G (g:K)) X =
                      left_coset G (group_pow G g n) X`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER; group_pow] THEN
    X_GEN_TAC `X:K->bool` THEN DISCH_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LEFT_COSET_ID THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`;
                     `group_pow G (g:K) n`; `X:K->bool`]
        GROUP_TRANSFER_ELEMENT_MUL) THEN
      ASM_SIMP_TAC[GROUP_POW] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`X:K->bool`; `Y:K->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`group_inv G (g:K)`; `g:K`; `X:K->bool`]
      LEFT_COSET_LEFT_COSET) THEN
    MP_TAC(ISPECL [`group_inv G (g:K)`; `g:K`; `Y:K->bool`]
      LEFT_COSET_LEFT_COSET) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; LEFT_COSET_ID] THEN
    MESON_TAC[];
    X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:K->bool`; `m:num`] THEN STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `!k. group_sum V {i | i < k}
          (\i. (f:K->B)(group_transfer_element G g
                          (left_coset G (group_pow G (g:K) i) X))) =
        f(group_transfer_element G (group_pow G g k) X)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[NUMSEG_CLAUSES_LT; GROUP_SUM_CLAUSES_EXISTS; group_pow] THEN
      SUBGOAL_THEN
       `group_transfer_element G (group_id G) X = group_id (G:K group)`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[group_transfer_element] THEN
      SUBGOAL_THEN `(@y. y IN X) IN group_carrier (G:K group)` ASSUME_TAC THENL
       [ASM_MESON_TAC[GROUP_TRANSFER_ELEMENT]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; LEFT_COSET_ID; GROUP_MUL_LINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow G (g:K) k IN group_carrier G /\
      left_coset G (group_pow G g k) X IN cs /\
      group_transfer_element G g (left_coset G (group_pow G g k) X) IN
      (h:K->bool) /\
      group_transfer_element G (group_pow G g k) X IN h`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT
       `p /\ (p ==> q /\ (q ==> r) /\ s) ==> p /\ q /\ r /\ s`) THEN
      ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i:num | i < k}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; LT_REFL] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_sum")) (lhs(concl th)))) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`;
                   `group_pow G (g:K) k`; `X:K->bool`]
      GROUP_TRANSFER_ELEMENT_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[group_pow] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
      can (find_term ((=) `group_mul (V:B group)`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum V {i | i < m}
      (\i. (f:K->B)(group_transfer_element G g
                      (left_coset G (group_pow G (g:K) i) X)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ITER m (left_coset G (g:K)) X = X` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Traces. In SL2(Z) the trace of r^-1 g r is that of g                      *)
(* (RING_MATRIX_TRACE_SL2_CONJUGATE), cohcarrier_conj_upper keeps the trace  *)
(* (RING_MATRIX_TRACE_COHCARRIER_CONJ_UPPER), and if trace(g)^2 = 4 then     *)
(* trace(g^n)^2 = 4 (RING_MATRIX_TRACE_SL2_POW_PARABOLIC: by Cayley-Hamilton *)
(* trace(g^(n+2)) = trace(g) trace(g^(n+1)) - trace(g^n), and with trace(g)  *)
(* = 2 u, u^2 = 1, trace(g^n) = 2 u^n).                                      *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_TRACE_INTEGER_MAT2 = prove
 (`!a b c d. ring_matrix_trace integer_ring (ring_mat2 a b c d) = a + d`,
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; INTEGER_RING; IN_UNIV]);;

let RING_MATRIX_TRACE_SL2_CONJUGATE = prove
 (`!r g:int^2^2.
        r IN group_carrier(special_linear_group integer_ring)
        ==> ring_matrix_trace integer_ring
             (group_mul (special_linear_group integer_ring)
               (group_inv (special_linear_group integer_ring) r)
               (group_mul (special_linear_group integer_ring) g r)) =
            ring_matrix_trace integer_ring g`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
           RING_MATRIX_TRACE_INTEGER_MAT2] THEN
  CONV_TAC INT_RING);;

let RING_MATRIX_TRACE_COHCARRIER_CONJ_UPPER = prove
 (`!l g:int^2^2.
        ring_matrix_trace integer_ring (cohcarrier_conj_upper l g) =
        ring_matrix_trace integer_ring g`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; COHCARRIER_CONJ_UPPER_MAT2;
                           RING_MATRIX_TRACE_INTEGER_MAT2]);;

let RING_MATRIX_TRACE_SL2_POW_PARABOLIC = prove
 (`!g:int^2^2 n.
        g IN group_carrier(special_linear_group integer_ring) /\
        ring_matrix_trace integer_ring g pow 2 = &4
        ==> ring_matrix_trace integer_ring
              (group_pow (special_linear_group integer_ring) g n) pow 2 =
            &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:int^2^2.
        ring_matrix_trace integer_ring
         (group_mul (special_linear_group integer_ring) g
           (group_mul (special_linear_group integer_ring) g x)) =
        ring_matrix_trace integer_ring g *
        ring_matrix_trace integer_ring
         (group_mul (special_linear_group integer_ring) g x) -
        ring_matrix_trace integer_ring x`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
    SPEC_TAC(`g:int^2^2`,`g:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                RING_MATRIX_TRACE_INTEGER_MAT2] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u. u pow 2 = &1 /\ ring_matrix_trace integer_ring (g:int^2^2) = &2 * u`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_matrix_trace integer_ring (g:int^2^2) = &2 \/
      ring_matrix_trace integer_ring g = -- &2`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(INT_RING
       `!x:int. x pow 2 = &4 ==> x = &2 \/ x = -- &2`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `&1:int` THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      EXISTS_TAC `-- &1:int` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_matrix_trace integer_ring
          (group_pow (special_linear_group integer_ring) (g:int^2^2) n) =
        &2 * u pow n /\
        ring_matrix_trace integer_ring
          (group_pow (special_linear_group integer_ring) g (SUC n)) =
        &2 * u pow (SUC n)`
  (fun th -> REWRITE_TAC[CONJUNCT1(SPEC_ALL th)]) THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[group_pow] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN
      REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  RING_MATRIX_TRACE_INTEGER_MAT2; INT_POW] THEN
      CONV_TAC INT_RING;
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [group_pow] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [group_pow] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `group_mul (special_linear_group integer_ring) (g:int^2^2)
          (group_pow (special_linear_group integer_ring) g n) =
        group_pow (special_linear_group integer_ring) g (SUC n)`
      SUBST1_TAC THENL [REWRITE_TAC[group_pow]; ALL_TAC] THEN
      ASM_REWRITE_TAC[INT_POW] THEN
      UNDISCH_TAC `u pow 2 = &1:int` THEN CONV_TAC INT_RING];
    REWRITE_TAC[INT_POW_MUL; INT_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[GSYM INT_POW_POW; INT_POW_ONE] THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* COHCARRIER_HECKE_T_MEM_PARABOLIC_HOMS: for l nonzero, T_l maps parabolic  *)
(* homs to parabolic homs. For gamma parabolic, T_l f gamma is the transfer  *)
(* sum of f o cohcarrier_conj_upper l over the cosets of Gamma_H(M) n        *)
(* Gamma^0(l); when gamma^n fixes X the transfer element is r^-1 gamma^n r   *)
(* for the representative r of X, cohcarrier_conj_upper l of it lies in      *)
(* Gamma_H(M) and has the trace of gamma^n, so f vanishes on it, and         *)
(* GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS applies. The diamonds:                 *)
(* cohcarrier_diamond_raw s for s in Gamma_0(M) evaluates f at s gamma s^-1, *)
(* of the same trace (COHCARRIER_DIAMOND_RAW_MEM_PARABOLIC_HOMS).            *)
(* COHCARRIER_OP_FAMILY_MEM_PARABOLIC_HOMS: every member of the operator     *)
(* family, M nonzero.                                                        *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_MEM_PARABOLIC_HOMS = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        f IN period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)
        ==> cohcarrier_hecke_t M H l (V,e) f IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:int^2^2->B) IN EXTENSIONAL (cohcarrier_gamma_h M H) /\
    group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H),V) f /\
    (!g. g IN cohcarrier_gamma_h M H /\
         ring_matrix_trace integer_ring g pow 2 = &4
         ==> f g = group_id V)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN period_parabolic_homs (cohcarrier_gamma_h M H)
             (V:B group,e:R->B->B)` THEN
    REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
                FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:int^2^2->B) IN group_carrier(FST(cohcarrier_h1 M H (V,e:R->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M H l (V,e) f IN
    group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                   `e:R->B->B`] COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; FST] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN cohcarrier_gamma_h M H ==> (f:int^2^2->B) x IN group_carrier V`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H),V) (f:int^2^2->B)` THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             ASSUME `H subgroup_of unit_group(integer_mod_ring M)`;
             COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN cohcarrier_gamma_h M H /\ y IN cohcarrier_gamma_h M H
          ==> (f:int^2^2->B)
                (group_mul (special_linear_group integer_ring) x y) =
              group_mul V (f x) (f y)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H),V) (f:int^2^2->B)` THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             ASSUME `H subgroup_of unit_group(integer_mod_ring M)`;
             COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
              FST] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H)`;
    `cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l`;
    `V:B group`; `\t. (f:int^2^2->B)(cohcarrier_conj_upper l t)`;
    `g:int^2^2`] GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               COHCARRIER_HECKE_T_COSETS] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_MUL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:int^2^2->bool`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H)`;
    `cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l`;
    `group_pow (special_linear_group integer_ring) (g:int^2^2) n`;
    `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP;
               COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               CONJUNCT2 SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN
   `group_pow (special_linear_group integer_ring) (g:int^2^2) n IN
    cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[GROUP_POW_SUBGROUP_GENERATED;
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
       (UNDISCH(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP))]
     (ISPECL [`subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H)`; `g:int^2^2`] GROUP_POW)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `t = group_transfer_element
                   (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h M H))
                   (group_pow (special_linear_group integer_ring) g n)
                   (X:int^2^2->bool)` THEN
  BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC
   `(t:int^2^2) IN cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l` THEN
  REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_IN_GAMMA_H;
               RING_MATRIX_TRACE_COHCARRIER_CONJ_UPPER] THEN
  ABBREV_TAC `y = @y. y IN (X:int^2^2->bool)` THEN
  SUBGOAL_THEN
   `(y:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (g:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (t:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:int^2^2) = group_mul (special_linear_group integer_ring)
          (group_inv (special_linear_group integer_ring) (y:int^2^2))
          (group_mul (special_linear_group integer_ring)
             (group_pow (special_linear_group integer_ring) (g:int^2^2) n) y)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) =
        `group_mul (special_linear_group integer_ring)
           (group_pow (special_linear_group integer_ring) (g:int^2^2) n)
           (y:int^2^2)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SL2_CONJUGATE; GROUP_POW;
                 RING_MATRIX_TRACE_SL2_POW_PARABOLIC]]);;

let COHCARRIER_DIAMOND_RAW_MEM_PARABOLIC_HOMS = prove
 (`!r M (H:int->bool) s (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        s IN congruence_subgroup_0 M /\
        f IN period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)
        ==> cohcarrier_diamond_raw M H s f IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:int^2^2->B) IN EXTENSIONAL (cohcarrier_gamma_h M H) /\
    group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H),V) f /\
    (!g. g IN cohcarrier_gamma_h M H /\
         ring_matrix_trace integer_ring g pow 2 = &4
         ==> f g = group_id V)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN period_parabolic_homs (cohcarrier_gamma_h M H)
             (V:B group,e:R->B->B)` THEN
    REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
                FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:int^2^2->B) IN group_carrier(FST(cohcarrier_h1 M H (V,e:R->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_diamond_raw M H s f IN
    group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                   `e:R->B->B`; `s:int^2^2`]
      COHCARRIER_DIAMOND_RAW_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; FST] THEN STRIP_TAC THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
              FST] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_diamond_raw; RESTRICTION] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_NORMAL] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 M` THEN
    REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`group_inv (special_linear_group integer_ring) (s:int^2^2)`;
                 `g:int^2^2`] RING_MATRIX_TRACE_SL2_CONJUGATE) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV]);;

let COHCARRIER_OP_FAMILY_MEM_PARABOLIC_HOMS = prove
 (`!r M (H:int->bool) S (V:B group) (e:R->B->B) g f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\ g IN cohcarrier_gens M S /\
        f IN period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)
        ==> cohcarrier_op_family M H (V,e) g f IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_MEM_PARABOLIC_HOMS THEN
    EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    MATCH_MP_TAC COHCARRIER_HECKE_T_MEM_PARABOLIC_HOMS THEN
    EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(f:int^2^2->B) IN group_carrier(FST(cohcarrier_h1 M H (V,e:R->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `f IN period_parabolic_homs (cohcarrier_gamma_h M H)
             (V:B group,e:R->B->B)` THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; FST] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `d:int`; `s:int^2^2`; `f:int^2^2->B`]
    COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_MEM_PARABOLIC_HOMS THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[]);;
