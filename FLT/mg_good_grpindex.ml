(* ========================================================================= *)
(* Two counting lemmas on finite groups, for the count of the places of a    *)
(* Galois cover of curves through a decomposition group and its image in     *)
(* an automorphism group.                                                    *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*                                                                           *)
(*   CARD_IMAGE_MUL_CARD_SUBGROUP   a map f on a finite subgroup d of G      *)
(*       whose fibres are the left cosets of a subgroup k of d (f x = f y    *)
(*       iff x^-1 y in k) has |f(d)| |k| = |d|;                              *)
(*   CARD_IMAGE_MUL_CARD_DIVIDES_OF_ANTIMONOMORPHISM   if moreover rho is an *)
(*       antihomomorphism of d into a finite group GG with trivial kernel,   *)
(*       a is a subgroup of GG with a rho(d) = GG, and k contains every g of *)
(*       d with rho(g) in a, then |f(d)| |a| divides |GG|: the product       *)
(*       formula for the subgroups a and rho(d) of GG (CARD_GROUP_SETMUL_    *)
(*       MUL) gives |GG| |n| = |a| |d| for n = d INTER rho^-1(a), and |n|    *)
(*       divides |k| (LAGRANGE_THEOREM).                                     *)
(* ========================================================================= *)

let mg_good_grpindex_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := true;;

let mg_good_grpindex_saved_interface = !the_interface;;
prioritize_num();;

let CARD_IMAGE_MUL_CARD_SUBGROUP = prove
 (`!G (d:A->bool) k (f:A->B).
        FINITE d /\ d subgroup_of G /\ k subgroup_of G /\ k SUBSET d /\
        (!x y. x IN d /\ y IN d
               ==> (f x = f y <=> group_mul G (group_inv G x) y IN k))
        ==> CARD(IMAGE f d) * CARD k = CARD d`,
  let lemma1 = GROUP_RULE
   `!G x z:A. x IN group_carrier G /\ z IN group_carrier G
              ==> group_mul G (group_inv G x) (group_mul G x z) = z`
  and lemma2 = GROUP_RULE
   `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
              ==> group_mul G x (group_mul G (group_inv G x) y) = y` in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(k:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN d ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(d:A->bool) =
    nsum (IMAGE (f:A->B) d) (\y. CARD {x | x IN d /\ f x = y})`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A->B`; `\x:A. 1`; `d:A->bool`] NSUM_IMAGE_GEN) THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `nsum (IMAGE (f:A->B) d) (\y. CARD(k:A->bool))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[NSUM_CONST; FINITE_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x0:A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN
   `{x:A | x IN d /\ (f:A->B) x = f x0} = IMAGE (\z. group_mul G x0 z) k`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `group_mul G (group_inv G x0) (x:A)` THEN
      ASM_SIMP_TAC[lemma2] THEN ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:A`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN `(z:A) IN d` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G x0 (z:A) IN d` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x0:A`; `group_mul G x0 (z:A)`]) THEN
      ASM_SIMP_TAC[lemma1]];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_MUL_LCANCEL_IMP THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `x0:A`] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

let CARD_IMAGE_MUL_CARD_DIVIDES_OF_ANTIMONOMORPHISM =
 let lemma3 = GROUP_RULE
  `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
             ==> (group_mul G x (group_inv G y) = group_id G <=> x = y)`
 and arith = prove
  (`!r nn u aa gg.
        gg * nn = aa * (r * (nn * u)) /\ ~(nn = 0) ==> (r * aa) divides gg`,
   REPEAT STRIP_TAC THEN REWRITE_TAC[divides] THEN EXISTS_TAC `u:num` THEN
   MATCH_MP_TAC(MESON[EQ_MULT_RCANCEL]
    `!a b n:num. ~(n = 0) /\ a * n = b * n ==> a = b`) THEN
   EXISTS_TAC `nn:num` THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC]) in
 prove
 (`!G (GG:B group) (d:A->bool) k (f:A->C) (rho:A->B) a.
        FINITE d /\ d subgroup_of G /\ k subgroup_of G /\ k SUBSET d /\
        (!x y. x IN d /\ y IN d
               ==> (f x = f y <=> group_mul G (group_inv G x) y IN k)) /\
        FINITE(group_carrier GG) /\
        (!g. g IN d ==> rho g IN group_carrier GG) /\
        (!g g'. g IN d /\ g' IN d
                ==> rho(group_mul G g g') = group_mul GG (rho g') (rho g)) /\
        (!g. g IN d /\ rho g = group_id GG ==> g = group_id G) /\
        a subgroup_of GG /\
        (!c. c IN group_carrier GG
             ==> ?x g. x IN a /\ g IN d /\ c = group_mul GG x (rho g)) /\
        (!g. g IN d /\ rho g IN a ==> g IN k)
        ==> (CARD(IMAGE f d) * CARD a) divides CARD(group_carrier GG)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "f") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "anti")
      (CONJUNCTS_THEN2 (LABEL_TAC "ker" o MATCH_MP (TAUT `p ==> ~ ~p`))
       (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "sur") (LABEL_TAC "pre")))))))))))) THEN
  SUBGOAL_THEN `!x:A. x IN d ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id G IN (d:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `(rho:A->B) (group_id G) = group_id GG` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `(rho:A->B) (group_id G)` THEN ASM_SIMP_TAC[] THEN
    USE_THEN "anti" (MP_TAC o SPECL [`group_id G:A`; `group_id G:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A. g IN d ==> (rho:A->B)(group_inv G g) = group_inv GG (rho g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
    SUBGOAL_THEN `group_inv G (g:A) IN d` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "anti" (MP_TAC o SPECL [`group_inv G (g:A)`; `g:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `group_mul G (group_inv G g) (g:A) = group_id G`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LINV]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q:A. p IN d /\ q IN d /\ (rho:A->B) p = rho q ==> p = q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_inv G (q:A) IN d` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G p (group_inv G (q:A)) IN d` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G p (group_inv G (q:A)) = group_id G`
    MP_TAC THENL
     [USE_THEN "ker" (MATCH_MP_TAC o REWRITE_RULE[]) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "anti" (MP_TAC o SPECL [`p:A`; `group_inv G (q:A)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LINV];
      ASM_SIMP_TAC[lemma3]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (rho:A->B) d subgroup_of GG` ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_IMAGE; FORALL_IN_IMAGE_2] THEN
    REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      EXISTS_TAC `group_id G:A` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `g:A` THEN DISCH_TAC THEN
      EXISTS_TAC `group_inv G (g:A)` THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[IN_SUBGROUP_INV];
      MAP_EVERY X_GEN_TAC [`g:A`; `g':A`] THEN STRIP_TAC THEN
      EXISTS_TAC `group_mul G g' (g:A)` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[IN_SUBGROUP_MUL]];
    ALL_TAC] THEN
  ABBREV_TAC `n = {g:A | g IN d /\ (rho:A->B) g IN a}` THEN
  SUBGOAL_THEN `(n:A->bool) subgroup_of G /\ n SUBSET k /\ n SUBSET d`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_SUBGROUP_ID];
      X_GEN_TAC `g:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[IN_SUBGROUP_INV];
      MAP_EVERY X_GEN_TAC [`g:A`; `g':A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_SUBGROUP_MUL];
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(k:A->bool) /\ FINITE(n:A->bool) /\ FINITE(a:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (f:A->C) d) * CARD(k:A->bool) = CARD(d:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_MUL_CARD_SUBGROUP THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(n:A->bool) divides CARD(k:A->bool)` MP_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (k:A->bool)`; `n:A->bool`]
      LAGRANGE_THEOREM) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    DISCH_THEN(X_CHOOSE_TAC `u:num` o REWRITE_RULE[divides])] THEN
  MATCH_MP_TAC arith THEN
  MAP_EVERY EXISTS_TAC [`CARD(n:A->bool)`; `u:num`] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[CARD_EQ_0] THEN ASM_SMT_TAC[SUBGROUP_OF_IMP_NONEMPTY]] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `CARD(k:A->bool)`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`GG:B group`; `a:B->bool`; `IMAGE (rho:A->B) d`]
    CARD_GROUP_SETMUL_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `group_setmul GG a (IMAGE (rho:A->B) d) = group_carrier GG`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SETMUL THEN ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET];
      REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      USE_THEN "sur" (MP_TAC o SPEC `c:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `g:A`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `(rho:A->B) g`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `a INTER IMAGE (rho:A->B) d = IMAGE rho n` SUBST1_TAC THENL
   [EXPAND_TAC "n" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (rho:A->B) d) = CARD d /\ CARD(IMAGE rho n) = CARD n`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    REWRITE_TAC[]]);;

the_interface := mg_good_grpindex_saved_interface;;
type_invention_error := mg_good_grpindex_saved_tie;;
