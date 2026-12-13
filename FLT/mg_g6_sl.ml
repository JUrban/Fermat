(* ========================================================================= *)
(* Torsion of an abelian group with finite p-torsion against the image of    *)
(* its Tate module (the statement (SL) of ML_G6).                            *)
(*                                                                           *)
(* Let G be an abelian group whose p-torsion G[p] is finite. Then every      *)
(* G[p^e] is finite, and CARD G[p^e] <= cb * CARD U^e for a constant cb and  *)
(* all e, where U is the image of the Tate module T_p(G) in G[p] (G6_SL).    *)
(*                                                                           *)
(* The proof. Raising to the power p^m maps G[p^(m+1)] onto a subset B m of  *)
(* G[p] with fibres of the size of G[p^m], so CARD G[p^(m+1)] <= CARD G[p^m] *)
(* * CARD (B m) (TORSION_POW_SUC_CARD_LE). The sets B m decrease, so they    *)
(* are one set V from some t on (DECREASING_FINITE_CHAIN), and CARD G[p^e]   *)
(* <= CARD G[p]^t * CARD V^e. An element of V is, for every i, the p^i-th    *)
(* power of an element of G[p^(1+i)]; such an element has a p-th root of the *)
(* same kind one level higher, by the pigeonhole principle on the finite     *)
(* G[p^(m+1)] (TORSION_DIVISIBLE_STEP), and these roots make an element of   *)
(* the Tate module (TORSION_DIVISIBLE_TATE): V lies in U.                    *)
(* ========================================================================= *)

let mg_g6_sl_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;

let mg_g6_sl_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let GROUP_POW_EXP_ADD = prove
 (`!G (x:A) p a b.
        x IN group_carrier G
        ==> group_pow G (group_pow G x (p EXP a)) (p EXP b) =
            group_pow G x (p EXP (a + b))`,
  SIMP_TAC[GSYM GROUP_POW_MUL; EXP_ADD]);;

let DECREASING_FINITE_CHAIN = prove
 (`!(b:num->A->bool).
        FINITE (b 0) /\ (!m. b (SUC m) SUBSET b m)
        ==> ?t. !m. t <= m ==> b m = b t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m n. m <= n ==> (b:num->A->bool) n SUBSET b m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. FINITE ((b:num->A->bool) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; LE_0]; ALL_TAC] THEN
  MP_TAC(SPEC `\n. ?m. CARD ((b:num->A->bool) m) = n` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `t:num`) ASSUME_TAC)) THEN
  EXISTS_TAC `t:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`(b:num->A->bool) m`; `(b:num->A->bool) t`] CARD_SUBSET) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CARD ((b:num->A->bool) m)`) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MONO_NOT o
    GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM] o
    SPEC `m:num` o GEN_REWRITE_RULE I [RIGHT_IMP_FORALL_THM]) THEN
  REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TORSION_POW_SUC_CARD_LE = prove
 (`!(G:A group) p m.
        abelian_group G /\
        FINITE {x | x IN group_carrier G /\
                    group_pow G x (p EXP m) = group_id G} /\
        FINITE (IMAGE (\x. group_pow G x (p EXP m))
                 {x | x IN group_carrier G /\
                      group_pow G x (p EXP (SUC m)) = group_id G})
        ==> FINITE {x | x IN group_carrier G /\
                        group_pow G x (p EXP (SUC m)) = group_id G} /\
            CARD {x | x IN group_carrier G /\
                      group_pow G x (p EXP (SUC m)) = group_id G} <=
            CARD {x | x IN group_carrier G /\
                      group_pow G x (p EXP m) = group_id G} *
            CARD (IMAGE (\x. group_pow G x (p EXP m))
                   {x | x IN group_carrier G /\
                        group_pow G x (p EXP (SUC m)) = group_id G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `a1 = {x:A | x IN group_carrier G /\
                group_pow G x (p EXP (SUC m)) = group_id G}` THEN
  ABBREV_TAC
   `a0 = {x:A | x IN group_carrier G /\
                group_pow G x (p EXP m) = group_id G}` THEN
  SUBGOAL_THEN `!x:A. x IN a1 ==> x IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?r. !x:A. x IN a1
              ==> (r x IN a1 /\
                   group_pow G (r x) (p EXP m) = group_pow G x (p EXP m)) /\
                  (!x'. x' IN a1 /\
                        group_pow G x' (p EXP m) = group_pow G x (p EXP m)
                        ==> r x' = r x)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\x:A. @y. y IN a1 /\
                group_pow G y (p EXP m) = group_pow G x (p EXP m)` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ph. !x:A. ph x = (group_mul G x (group_inv G (r x)),
                       group_pow G x (p EXP m))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\x:A. (group_mul G x (group_inv G (r x)),group_pow G x (p EXP m))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ph:A->A#A) a1 SUBSET
    a0 CROSS IMAGE (\x. group_pow G x (p EXP m)) a1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
      free_in `r:A->A` (concl th) &&
      not (free_in `ph:A->A#A` (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    EXPAND_TAC "a0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; ABELIAN_GROUP_MUL_POW;
                 GSYM GROUP_INV_POW; GROUP_MUL_RINV; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x':A. x IN a1 /\ x' IN a1 /\ (ph:A->A#A) x = ph x' ==> x = x'`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR_EQ] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(r:A->A) x' = r x` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `x':A`; `group_inv G ((r:A->A) x)`]
      GROUP_MUL_RCANCEL) THEN
    ASM_SMT_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (IMAGE (ph:A->A#A) a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(a0:A->bool) CROSS IMAGE (\x:A. group_pow G x (p EXP m)) a1` THEN
    ASM_SIMP_TAC[FINITE_CROSS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (a1:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ph:A->A#A`; `a1:A->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`a0:A->bool`; `IMAGE (\x:A. group_pow G x (p EXP m)) a1`] CARD_CROSS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_CROSS]);;

let TORSION_DIVISIBLE_STEP = prove
 (`!(G:A group) p m z.
        FINITE {x | x IN group_carrier G /\
                    group_pow G x (p EXP (SUC m)) = group_id G} /\
        (!i. ?w. w IN group_carrier G /\
                 group_pow G w (p EXP (m + i)) = group_id G /\
                 group_pow G w (p EXP i) = z)
        ==> ?z'. group_pow G z' p = z /\
                 !i. ?w. w IN group_carrier G /\
                         group_pow G w (p EXP (SUC m + i)) = group_id G /\
                         group_pow G w (p EXP i) = z'`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `wf:num->A` (LABEL_TAC "wf")) THEN
  SUBGOAL_THEN
   `!i. group_pow G ((wf:num->A) (SUC i)) (p EXP i) IN
        {x | x IN group_carrier G /\
             group_pow G x (p EXP (SUC m)) = group_id G} /\
        group_pow G (group_pow G (wf (SUC i)) (p EXP i)) p = z`
   (LABEL_TAC "c") THENL
   [X_GEN_TAC `i:num` THEN
    USE_THEN "wf" (STRIP_ASSUME_TAC o SPEC `SUC i`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_POW] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EXP_ADD] THEN
      SUBGOAL_THEN `i + SUC m = m + SUC i` SUBST1_TAC THENL
       [ARITH_TAC; ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
      SUBGOAL_THEN `p EXP i * p = p EXP (SUC i)` SUBST1_TAC THENL
       [REWRITE_TAC[EXP; MULT_SYM]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i:num. group_pow G ((wf:num->A) (SUC i)) (p EXP i)`; `(:num)`;
    `{x:A | x IN group_carrier G /\
            group_pow G x (p EXP (SUC m)) = group_id G}`]
   FINITE_FINITE_PREIMAGE_GENERAL) THEN
  ASM_REWRITE_TAC[IN_UNIV; SET_RULE `{x:B | T} = UNIV`;
                  REWRITE_RULE[INFINITE] num_INFINITE] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z':A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[num_FINITE; NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP;
              IN_ELIM_THM; NOT_LE] THEN
  DISCH_TAC THEN EXISTS_TAC `z':A` THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `0`) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (SUBST1_TAC o SYM o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `group_pow G ((wf:num->A) (SUC i)) (p EXP (i - j))` THEN
    USE_THEN "wf" (STRIP_ASSUME_TAC o SPEC `SUC i`) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_EXP_ADD] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(i - j) + (SUC m + j) = m + SUC i` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(i - j) + j = i` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]]);;

let TORSION_DIVISIBLE_MEM = prove
 (`!(G:A group) p m z.
        (!i. ?w. w IN group_carrier G /\
                 group_pow G w (p EXP (m + i)) = group_id G /\
                 group_pow G w (p EXP i) = z)
        ==> z IN group_carrier G /\ group_pow G z (p EXP m) = group_id G`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[ADD_CLAUSES; EXP] THEN MESON_TAC[GROUP_POW_1]);;

let TORSION_DIVISIBLE_TATE = prove
 (`!(G:A group) p x.
        abelian_group G /\
        (!m. FINITE {x | x IN group_carrier G /\
                         group_pow G x (p EXP m) = group_id G}) /\
        (!i. ?w. w IN group_carrier G /\
                 group_pow G w (p EXP (1 + i)) = group_id G /\
                 group_pow G w (p EXP i) = x)
        ==> ?y. y IN group_carrier (tate_module G p) /\ y 1 = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`x:A`;
    `\(zz:A) (n:num).
        @z':A. group_pow G z' p = zz /\
               !i. ?w. w IN group_carrier G /\
                       group_pow G w (p EXP (SUC (SUC n) + i)) = group_id G /\
                       group_pow G w (p EXP i) = z'`] num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. !i. ?w. w IN group_carrier G /\
                group_pow G w (p EXP (SUC n + i)) = group_id G /\
                group_pow G w (p EXP i) = (u:num->A) n`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `SUC 0 + i = 1 + i`]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `p:num`; `SUC n`; `(u:num->A) n`]
      TORSION_DIVISIBLE_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. group_pow G ((u:num->A) (SUC n)) p = u n` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `p:num`; `SUC n`; `(u:num->A) n`]
      TORSION_DIVISIBLE_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (u:num->A) n IN group_carrier G /\
        group_pow G (u n) (p EXP (SUC n)) = group_id G`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TORSION_DIVISIBLE_MEM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\n. if n = 0 then group_id G else (u:num->A) (n - 1)` THEN
  ASM_SIMP_TAC[IN_TATE_MODULE] THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1; ARITH_RULE `~(1 = 0) /\ 1 - 1 = 0`] THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1; GROUP_ID; GROUP_POW_ID] THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `1`; `x:A`] TORSION_DIVISIBLE_MEM) THEN
  ASM_REWRITE_TAC[EXP_1] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* (SL): the statement G6_SL of the interface of ML_G6.                      *)
(* ------------------------------------------------------------------------- *)

let G6_SL = prove
 (`!(G:A group) p.
     abelian_group G /\ prime p /\
     FINITE {x | x IN group_carrier G /\ group_pow G x p = group_id G}
     ==> ?cb. !e. FINITE {x | x IN group_carrier G /\
                              group_pow G x (p EXP e) = group_id G} /\
                  CARD {x | x IN group_carrier G /\
                            group_pow G x (p EXP e) = group_id G} <=
                  cb * CARD {y 1 | y IN group_carrier(tate_module G p)} EXP e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?a. !m. {x:A | x IN group_carrier G /\
                   group_pow G x (p EXP m) = group_id G} = a m`
   (X_CHOOSE_THEN `a:num->A->bool` (LABEL_TAC "adef")) THENL
   [EXISTS_TAC
     `\m. {x:A | x IN group_carrier G /\
                 group_pow G x (p EXP m) = group_id G}` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. !m. IMAGE (\x:A. group_pow G x (p EXP m)) (a (SUC m)) = b m`
   (X_CHOOSE_THEN `b:num->A->bool` (LABEL_TAC "bdef")) THENL
   [EXISTS_TAC `\m. IMAGE (\x:A. group_pow G x (p EXP m)) (a (SUC m))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "adef" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!m x:A. x IN a m <=>
            x IN group_carrier G /\ group_pow G x (p EXP m) = group_id G`
   (LABEL_TAC "ain") THENL
   [USE_THEN "adef" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]);
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE ((a:num->A->bool) 1)` ASSUME_TAC THENL
   [USE_THEN "adef" (fun th -> REWRITE_TAC[GSYM th; EXP_1]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (b:num->A->bool) m SUBSET a 1` ASSUME_TAC THENL
   [USE_THEN "bdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[GROUP_POW; GROUP_POW_EXP_ADD; ADD1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (b:num->A->bool) (SUC m) SUBSET b m` ASSUME_TAC THENL
   [USE_THEN "bdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `x:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `group_pow G (x:A) p` THEN
    ASM_SIMP_TAC[GROUP_POW; GSYM GROUP_POW_MUL; GSYM(CONJUNCT2 EXP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. FINITE ((b:num->A->bool) m) /\ CARD (b m) <= CARD ((a:num->A->bool) 1)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; CARD_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. FINITE ((a:num->A->bool) m)
        ==> FINITE (a (SUC m)) /\
            CARD (a (SUC m)) <= CARD (a m) * CARD ((b:num->A->bool) m)`
   (LABEL_TAC "step") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `p:num`; `m:num`]
      TORSION_POW_SUC_CARD_LE) THEN
    USE_THEN "adef" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "bdef" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. FINITE ((a:num->A->bool) m)` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{group_id G:A}` THEN
      ASM_REWRITE_TAC[FINITE_SING; SUBSET; IN_SING; EXP] THEN
      MESON_TAC[GROUP_POW_1];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!m. CARD ((a:num->A->bool) (SUC m)) <=
        CARD (a m) * CARD ((b:num->A->bool) m)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `b:num->A->bool` DECREASING_FINITE_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` (LABEL_TAC "t")) THEN
  SUBGOAL_THEN `!m n. m <= n ==> (b:num->A->bool) n SUBSET b m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_id G IN (a:num->A->bool) m /\ group_id G IN (b:num->A->bool) m`
  ASSUME_TAC THENL
   [USE_THEN "bdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[IN_IMAGE; GROUP_ID; GROUP_POW_ID] THEN GEN_TAC THEN
    EXISTS_TAC `group_id G:A` THEN ASM_REWRITE_TAC[GROUP_ID; GROUP_POW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(CARD ((a:num->A->bool) 1) = 0) /\ ~(CARD ((b:num->A->bool) t) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM_MESON_TAC[MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. CARD ((a:num->A->bool) m) <= CARD (a 1) EXP m`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[EXP] THENL
     [MP_TAC(ISPECL [`(a:num->A->bool) 0`; `{group_id G:A}`] CARD_SUBSET) THEN
      REWRITE_TAC[FINITE_SING; CARD_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[SUBSET; IN_SING; EXP] THEN MESON_TAC[GROUP_POW_1];
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `CARD ((a:num->A->bool) m) * CARD ((b:num->A->bool) m)` THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. CARD ((a:num->A->bool) (t + k)) <=
        CARD (a 1) EXP t * CARD ((b:num->A->bool) t) EXP k`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES; EXP; MULT_CLAUSES]; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; EXP] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD ((a:num->A->bool) (t + k)) * CARD ((b:num->A->bool) (t + k))` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "t" (MP_TAC o SPEC `t + k`) THEN REWRITE_TAC[LE_ADD] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `CARD ((a:num->A->bool) 1) EXP t *
      CARD ((b:num->A->bool) t) * CARD (b t) EXP k =
      (CARD (a 1) EXP t * CARD (b t) EXP k) * CARD (b t)`
    SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:num->A->bool) t SUBSET
    {y 1 | y IN group_carrier (tate_module (G:A group) p)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `p:num`; `x:A`] TORSION_DIVISIBLE_TATE) THEN
    USE_THEN "adef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN `(x:A) IN b (i:num)` MP_TAC THENL
     [DISJ_CASES_TAC(SPECL [`i:num`; `t:num`] LE_CASES) THENL
       [ASM_MESON_TAC[SUBSET]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    USE_THEN "bdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[IN_IMAGE; ARITH_RULE `1 + i = SUC i`] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y 1 | y IN group_carrier (tate_module (G:A group) p)} SUBSET
    (a:num->A->bool) 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_GSPEC; IN_TATE_MODULE] THEN
    X_GEN_TAC `y:num->A` THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {y 1 | y IN group_carrier (tate_module (G:A group) p)} /\
    CARD ((b:num->A->bool) t) <=
    CARD {y 1 | y IN group_carrier (tate_module (G:A group) p)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_SMT_TAC[FINITE_SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = CARD {y 1 | y IN group_carrier (tate_module (G:A group) p)}` THEN
  EXISTS_TAC `CARD ((a:num->A->bool) 1) EXP t` THEN X_GEN_TAC `e:num` THEN
  DISJ_CASES_TAC(SPECL [`e:num`; `t:num`] LE_CASES) THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD ((a:num->A->bool) 1) EXP e`
     THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD ((a:num->A->bool) 1) EXP t * 1` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; LE_EXP];
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0] THEN
      ASM_ARITH_TAC];
    FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD ((a:num->A->bool) 1) EXP t * CARD ((b:num->A->bool) t) EXP k` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD ((b:num->A->bool) t) EXP (t + k)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC;
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[]]]);;

the_interface := mg_g6_sl_saved_interface;;
type_invention_error := mg_g6_sl_saved_tie;;
