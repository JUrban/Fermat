(* ========================================================================= *)
(* Dickson's theorem on the finite subgroups of GL_2.                        *)
(*                                                                           *)
(* Dickson's classification of the finite subgroups of GL_2, in the two      *)
(* forms used for FLT: for G <= GL_2(F_p) finite of order prime to p, the    *)
(* image in PGL_2(F_p) has order 12, 24 or 60 or a subgroup of index at most *)
(* 2 has two independent common eigenvectors                                 *)
(* (DICKSON_PRIME_TO_CHARACTERISTIC, via Klein's KLEIN_FIXED_POINT_COUNT);   *)
(* when the characteristic p <> 2 of k divides the order of a finite         *)
(* irreducible G <= GL_2(k), either p = 3 and 9 does not divide |G|, or a    *)
(* conjugate of G contains SL_2(F) and lies in k^* GL_2(F) for a finite      *)
(* subfield F (DICKSON_GENERAL_LINEAR_SUBFIELD). References: Dickson, Linear *)
(* Groups (1901), ch. XII; Huppert, Endliche Gruppen I, II.8.                *)
(* ========================================================================= *)

needs "Library/matrix_groups.ml";;
needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Dickson's classification of the finite subgroups of GL_2, in the forms    *)
(* used for FLT. The prime-to-l case follows Klein's count of fixed points   *)
(* on P^1: a finite group acting on a set so that each non-identity element  *)
(* fixes exactly two points has order 1, 12, 24 or 60, or it preserves a     *)
(* pair of points. Over an algebraically closed field F, a non-scalar        *)
(* element of GL_2(F) of finite order n, with n nonzero in F, fixes exactly  *)
(* two lines of F^2. Hence for a finite G <= GL_2(F_p) with p not dividing   *)
(* |G|, either the image of G in PGL_2(F_p) has order 12, 24 or 60, or a     *)
(* subgroup of G of index at most 2 has two independent common eigenvectors  *)
(* over F (DICKSON_PRIME_TO_CHARACTERISTIC). When the characteristic p <> 2  *)
(* of a field k divides the order of a finite irreducible G <= GL_2(k),      *)
(* either p = 3 and 9 does not divide |G|, or some conjugate of G contains   *)
(* SL_2(F) and lies in k^* GL_2(F) for a finite subfield F                   *)
(* (DICKSON_GENERAL_LINEAR_SUBFIELD). References: Dickson, Linear Groups     *)
(* (1901), chapter XII; Huppert, Endliche Gruppen I, II.8.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Klein's count. Let G be finite, acting on s so that every g other than 1  *)
(* fixes exactly two points. The points t with a nontrivial stabilizer form  *)
(* a finite invariant set, and counting the pairs (g,x) with g x = x in two  *)
(* ways (NSUM_CARD_GROUP_STABILIZERS) gives |t| + 2(n - 1) = r n, where n =  *)
(* |G| and r is the number of orbits on t, each of size n/e with e >= 2. So  *)
(* r is 2 or 3: two orbits are two fixed points, and three give an orbit of  *)
(* size 2 or n = 12, 24 or 60 (KLEIN_ARITH).                                 *)
(* ------------------------------------------------------------------------- *)

let KLEIN_ARITH = prove
 (`!n a b c ea eb ec:num.
        a * ea = n /\ b * eb = n /\ c * ec = n /\
        2 <= ea /\ 2 <= eb /\ 2 <= ec /\ a + b + c = n + 2
        ==> a = 2 \/ b = 2 \/ c = 2 \/ n = 12 \/ n = 24 \/ n = 60`,
  let lemma = prove
   (`!m e k n:num. m * e = n /\ k <= e ==> m * k <= n`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]) in
  let core2 = prove
   (`!n a b c eb ec:num.
        a * 2 = n /\ b * eb = n /\ c * ec = n /\
        (eb = 2 \/ eb = 3) /\ 2 <= ec /\ a + b + c = n + 2
        ==> b = 2 \/ c = 2 \/ n = 12 \/ n = 24 \/ n = 60`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `6 <= ec` THENL
     [MP_TAC(SPECL [`c:num`; `ec:num`; `6`; `n:num`] lemma) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `ec = 2 \/ ec = 3 \/ ec = 4 \/ ec = 5` MP_TAC THENL
       [ASM_ARITH_TAC;
        STRIP_TAC THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
        ASM_ARITH_TAC]]) in
  let core = prove
   (`!n a b c eb ec:num.
        a * 2 = n /\ b * eb = n /\ c * ec = n /\ 2 <= eb /\ 2 <= ec /\
        a + b + c = n + 2
        ==> b = 2 \/ c = 2 \/ n = 12 \/ n = 24 \/ n = 60`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `eb <= 3` THENL
     [MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `c:num`; `eb:num`; `ec:num`]
        core2) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; MESON_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `ec <= 3` THENL
     [MP_TAC(SPECL [`n:num`; `a:num`; `c:num`; `b:num`; `ec:num`; `eb:num`]
        core2) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`b:num`; `eb:num`; `4`; `n:num`] lemma) THEN
    MP_TAC(SPECL [`c:num`; `ec:num`; `4`; `n:num`] lemma) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ea = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`n:num`; `a:num`; `b:num`; `c:num`; `eb:num`; `ec:num`]
      core) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `eb = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`n:num`; `b:num`; `a:num`; `c:num`; `ea:num`; `ec:num`]
      core) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; MESON_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ec = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`n:num`; `c:num`; `a:num`; `b:num`; `ea:num`; `eb:num`]
      core) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `ea:num`; `3`; `n:num`] lemma) THEN
  MP_TAC(SPECL [`b:num`; `eb:num`; `3`; `n:num`] lemma) THEN
  MP_TAC(SPECL [`c:num`; `ec:num`; `3`; `n:num`] lemma) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NSUM_CARD_GROUP_STABILIZERS = prove
 (`!G s (a:A->X->X).
        group_action G s a /\ FINITE(group_carrier G) /\ FINITE s
        ==> nsum s (\x. CARD(group_stabilizer G a x)) =
            CARD(group_carrier G) * CARD {group_orbit G s a x | x | x IN s}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
  MP_TAC(ISPECL [`group_orbit G s (a:A->X->X)`;
                 `\x. CARD(group_stabilizer G (a:A->X->X) x)`;
                 `s:X->bool`] NSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM NSUM_CONST; FINITE_IMAGE] THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{y | y IN s /\ group_orbit G s (a:A->X->X) y = group_orbit G s a x} =
    group_orbit G s a x`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `y:X` THEN
    ASM_CASES_TAC `(y:X) IN s` THEN ASM_SIMP_TAC[GROUP_ORBIT_EQ] THENL
     [GEN_REWRITE_TAC RAND_CONV [IN] THEN ASM_MESON_TAC[GROUP_ORBIT_SYM_EQ];
      REWRITE_TAC[IN] THEN ASM_MESON_TAC[GROUP_ORBIT_IN_SET]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `nsum (group_orbit G s (a:A->X->X) x)
         (\y. CARD(group_stabilizer G a x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `y:X` THEN
    REWRITE_TAC[IN] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_EQ_CARD_IMP THEN
    ASM_SIMP_TAC[FINITE_GROUP_STABILIZER] THEN
    MATCH_MP_TAC CARD_EQ_GROUP_ORBIT_STABILIZERS THEN
    EXISTS_TAC `s:X->bool` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[NSUM_CONST; FINITE_GROUP_ORBIT; ORBIT_STABILIZER_MUL]]);;

let GROUP_ORBIT_HAS_SIZE_2 = prove
 (`!G s (a:A->X->X) z.
        group_action G s a /\ group_orbit G s a z HAS_SIZE 2
        ==> ?x y. x IN s /\ y IN s /\ ~(x = y) /\
                  !g. g IN group_carrier G
                      ==> a g x = x /\ a g y = y \/ a g x = y /\ a g y = x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONV_RULE HAS_SIZE_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:X` (X_CHOOSE_THEN `y:X`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x:X) IN s /\ (y:X) IN s` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `z:X`]
      GROUP_ORBIT_SUBSET) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:X`; `y:X`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `z:X`; `g:A`]
    CLOSED_GROUP_ORBIT) THEN
  ASM_REWRITE_TAC[IMAGE_CLAUSES; INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT;
                  NOT_IN_EMPTY] THEN
  MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`]
    GROUP_ACTION_INJECTIVE) THEN
  ASM_SMT_TAC[]);;

let KLEIN_FIXED_POINT_COUNT = prove
 (`!G s (a:A->X->X).
        group_action G s a /\ FINITE(group_carrier G) /\
        (!g. g IN group_carrier G /\ ~(g = group_id G)
             ==> {x | x IN s /\ a g x = x} HAS_SIZE 2)
        ==> CARD(group_carrier G) IN {1,12,24,60} \/
            ?x y. x IN s /\ y IN s /\ ~(x = y) /\
                  !g. g IN group_carrier G
                      ==> a g x = x /\ a g y = y \/ a g x = y /\ a g y = x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = CARD(group_carrier(G:A group))` THEN
  ASM_CASES_TAC `n = 1` THEN ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  SUBGOAL_THEN `2 <= n` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) /\ ~(n = 1) ==> 2 <= n`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "n" THEN
    ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {x | x IN s /\
             ?g. g IN group_carrier G /\ ~(g = group_id G) /\
                 (a:A->X->X) g x = x}` THEN
  SUBGOAL_THEN `(t:X->bool) SUBSET s` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G /\ ~(g = group_id G)
        ==> {x | x IN t /\ (a:A->X->X) g x = x} = {x | x IN s /\ a g x = x}`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(t:X->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\g. {x | x IN s /\ (a:A->X->X) g x = x})
                    (group_carrier G DELETE group_id G))` THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FINITE_DELETE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_DELETE] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_DELETE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN `group_action G t (a:A->X->X)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN EXISTS_TAC `s:X->bool` THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`g:A`; `x:X`] THEN
    STRIP_TAC THEN UNDISCH_TAC `(x:X) IN t` THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:A` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    EXISTS_TAC `group_conjugation G g (h:A)` THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_CONJUGATION_EQ_ID] THEN
    MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `g:A`; `x:X`]
      GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[group_conjugation] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(t:X->bool) + 2 * (n - 1) =
    n * CARD {group_orbit G t (a:A->X->X) x | x | x IN t}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `t:X->bool`; `a:A->X->X`]
      NSUM_CARD_GROUP_STABILIZERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[group_stabilizer] THEN
    MP_TAC(ISPECL [`\(g:A) (x:X). a g x = x`; `\(g:A) (x:X). 1`;
                   `group_carrier G:A->bool`; `t:X->bool`]
      NSUM_NSUM_RESTRICT) THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`\g. CARD {x | x IN t /\ (a:A->X->X) g x = x}`;
                   `group_carrier G:A->bool`; `group_id G:A`] NSUM_DELETE) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[group_action];
      TRANS_TAC EQ_TRANS
       `nsum (group_carrier G DELETE group_id G) (\g:A. 2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_DELETE] THEN
        X_GEN_TAC `g:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[HAS_SIZE];
        ASM_SIMP_TAC[NSUM_CONST; FINITE_DELETE; CARD_DELETE; GROUP_ID] THEN
        ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `orbs = {group_orbit G t (a:A->X->X) x | x | x IN t}` THEN
  SUBGOAL_THEN `FINITE(orbs:(X->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "orbs" THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsum (orbs:(X->bool)->bool) CARD = CARD(t:X->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "orbs" THEN MATCH_MP_TAC NSUM_CARD_GROUP_ORBITS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN orbs ==> ?x:X. x IN t /\ k = group_orbit G t (a:A->X->X) x`
  (LABEL_TAC "orbs") THENL
   [EXPAND_TAC "orbs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:X. x IN t
          ==> 2 <= CARD(group_stabilizer G (a:A->X->X) x) /\
              CARD(group_orbit G t a x) * CARD(group_stabilizer G a x) = n`
  (LABEL_TAC "stab") THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(x:X) IN t` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`{g:A,group_id G}`;
                     `group_stabilizer G (a:A->X->X) x`] CARD_SUBSET) THEN
      ASM_SIMP_TAC[FINITE_GROUP_STABILIZER; INSERT_SUBSET; EMPTY_SUBSET] THEN
      REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_ID] THEN
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      EXPAND_TAC "n" THEN MATCH_MP_TAC ORBIT_STABILIZER_MUL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 * CARD(t:X->bool) <= n * CARD(orbs:(X->bool)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `nsum (orbs:(X->bool)->bool) CARD = CARD(t:X->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM NSUM_LMUL] THEN
    GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM NSUM_CONST] THEN
    MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:X->bool` THEN DISCH_TAC THEN
    USE_THEN "orbs" (MP_TAC o SPEC `k:X->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:X` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "stab" (MP_TAC o SPEC `x:X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(t:X->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `?g:A. g IN group_carrier G /\ ~(g = group_id G)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `~(s SUBSET {a:A}) ==> ?x. x IN s /\ ~(x = a)`) THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
      ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{x | x IN s /\ (a:A->X->X) g x = x}`; `t:X->bool`]
      CARD_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `m = 2 ==> m <= n ==> 2 <= n`) THEN
    ASM_SMT_TAC[HAS_SIZE];
    ALL_TAC] THEN
  ABBREV_TAC `r = CARD(orbs:(X->bool)->bool)` THEN
  SUBGOAL_THEN `r = 2 \/ r = 3` MP_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `2 <= r /\ r < 4 ==> r = 2 \/ r = 3`) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `n * 2 <= n * r` MP_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC];
      SUBGOAL_THEN `n * r < n * 4` MP_TAC THENL
       [ASM_ARITH_TAC;
        ASM_SIMP_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [DISJ2_TAC THEN
    SUBGOAL_THEN `CARD(t:X->bool) = 2` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(orbs:(X->bool)->bool) HAS_SIZE 2` MP_TAC THENL
     [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
    CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
    DISCH_THEN(X_CHOOSE_THEN `k1:X->bool` (X_CHOOSE_THEN `k2:X->bool`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "orbs" (MP_TAC o SPEC `k1:X->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:X`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    USE_THEN "orbs" (MP_TAC o SPEC `k2:X->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:X`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN
     `CARD(group_orbit G t (a:A->X->X) x1) + CARD(group_orbit G t a x2) = 2`
    ASSUME_TAC THENL
     [UNDISCH_TAC `nsum (orbs:(X->bool)->bool) CARD = CARD(t:X->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(CARD(group_orbit G t (a:A->X->X) x1) = 0) /\
      ~(CARD(group_orbit G t a x2) = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; FINITE_GROUP_ORBIT; GSYM MEMBER_NOT_EMPTY] THEN
      ASM_SMT_TAC[IN_GROUP_ORBIT_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(group_orbit G t (a:A->X->X) x1 HAS_SIZE 1) /\
      (group_orbit G t a x2 HAS_SIZE 1)`
    MP_TAC THENL
     [ASM_SIMP_TAC[HAS_SIZE; FINITE_GROUP_ORBIT] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[GROUP_ORBIT_HAS_SIZE_1] THEN STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC [`x1:X`; `x2:X`] THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `~(group_orbit G t (a:A->X->X) x1 = group_orbit G t a x2)` THEN
    UNDISCH_TAC `(t:X->bool) SUBSET s` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `x1:X = x2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(t:X->bool) = n + 2` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(orbs:(X->bool)->bool) HAS_SIZE 3` MP_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:X->bool` (X_CHOOSE_THEN `k2:X->bool`
    (X_CHOOSE_THEN `k3:X->bool` STRIP_ASSUME_TAC))) THEN
  USE_THEN "orbs" (MP_TAC o SPEC `k1:X->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:X`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  USE_THEN "orbs" (MP_TAC o SPEC `k2:X->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:X`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  USE_THEN "orbs" (MP_TAC o SPEC `k3:X->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:X`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `CARD(group_orbit G t (a:A->X->X) x1) + CARD(group_orbit G t a x2) +
    CARD(group_orbit G t a x3) = n + 2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `nsum (orbs:(X->bool)->bool) CARD = CARD(t:X->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "stab" (MP_TAC o SPEC `x1:X`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "stab" (MP_TAC o SPEC `x2:X`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "stab" (MP_TAC o SPEC `x3:X`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `CARD(group_orbit G t (a:A->X->X) x1)`;
    `CARD(group_orbit G t (a:A->X->X) x2)`;
    `CARD(group_orbit G t (a:A->X->X) x3)`;
    `CARD(group_stabilizer G (a:A->X->X) x1)`;
    `CARD(group_stabilizer G (a:A->X->X) x2)`;
    `CARD(group_stabilizer G (a:A->X->X) x3)`] KLEIN_ARITH) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z:X. z IN t /\ CARD(group_orbit G t (a:A->X->X) z) = 2
          ==> ?x y. x IN s /\ y IN s /\ ~(x = y) /\
                    !g. g IN group_carrier G
                        ==> a g x = x /\ a g y = y \/ a g x = y /\ a g y = x`
  (LABEL_TAC "pair") THENL
   [X_GEN_TAC `z:X` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `t:X->bool`; `a:A->X->X`; `z:X`]
      GROUP_ORBIT_HAS_SIZE_2) THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_GROUP_ORBIT] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    UNDISCH_TAC `(t:X->bool) SUBSET s` THEN REWRITE_TAC[SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  USE_THEN "pair" MATCH_MP_TAC THEN
  FIRST (map (fun x -> EXISTS_TAC x THEN ASM_REWRITE_TAC[] THEN NO_TAC)
             [`x1:X`; `x2:X`; `x3:X`]));;

(* ------------------------------------------------------------------------- *)
(* Lines and eigenvectors in F^2 over a field F. A line is fixed by an       *)
(* invertible matrix iff it is spanned by an eigenvector. Vectors v, w with  *)
(* v1 w2 <> v2 w1 (equivalently, nonzero with distinct lines) are            *)
(* independent and span F^2. When F is algebraically closed the              *)
(* characteristic polynomial has a root, and each root has an eigenvector. A *)
(* repeated eigenvalue a of a non-scalar m gives u and w <> 0 with m u = a u *)
(* + w and m w = a w, so m^k u = a^k u + k a^(k-1) w, which is impossible    *)
(* when m^n = 1 with n nonzero in F. Hence such an m has two eigenvalues and *)
(* fixes exactly two lines. A matrix that fixes three distinct lines is      *)
(* scalar (RING_MATRIX_2_THREE_FIXED_LINES). In three coordinates, if u is   *)
(* nonzero and w1 u2 = w2 u1, w1 u3 = w3 u1 and w2 u3 = w3 u2, then w is a   *)
(* multiple of u (RING_PARALLEL_3).                                          *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_2 = prove
 (`!f (v:A^2).
        ring_vector f v <=> v$1 IN ring_carrier f /\ v$2 IN ring_carrier f`,
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2]);;

let RING_VECTOR_2_EQ = prove
 (`!v w:A^2. v = w <=> v$1 = w$1 /\ v$2 = w$2`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2]);;

let RING_MATRIX_VECTOR_MUL_2 = prove
 (`!f (m:A^2^2) (v:A^2).
        ring_matrix f m /\ ring_vector f v
        ==> (ring_matrix_vector_mul f m v)$1 =
            ring_add f (ring_mul f (m$1$1) (v$1)) (ring_mul f (m$1$2) (v$2)) /\
            (ring_matrix_vector_mul f m v)$2 =
            ring_add f (ring_mul f (m$2$1) (v$1)) (ring_mul f (m$2$2) (v$2))`,
  REWRITE_TAC[ring_matrix; RING_VECTOR_2; DIMINDEX_2; FORALL_1_2_2] THEN
  REPEAT STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL]);;

let RING_VECTOR_LINE_EQ = prove
 (`!f (v:A^N) w.
        field f /\ ring_vector f v /\ ring_vector f w /\
        ~(v = lambda i. ring_0 f) /\ ~(w = lambda i. ring_0 f)
        ==> (ring_vector_line f v = ring_vector_line f w <=>
             ?c. c IN ring_carrier f /\ v = lambda i. ring_mul f c (w$i))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM IN_RING_VECTOR_LINE] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_VECTOR_LINE_SELF];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC RING_VECTOR_LINE_UNIT_MUL THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((lambda i. ring_mul f (ring_0 f) ((w:A^N)$i)):A^N =
                   lambda i. ring_0 f)` THEN
    REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO]]);;

let GENERAL_LINEAR_GROUP_FIXES_LINE = prove
 (`!f (m:A^N^N) v.
        field f /\ m IN group_carrier(general_linear_group f) /\
        ring_vector f v /\ ~(v = lambda i. ring_0 f)
        ==> (IMAGE (ring_matrix_vector_mul f m) (ring_vector_line f v) =
             ring_vector_line f v <=>
             ?c. c IN ring_carrier f /\
                 ring_matrix_vector_mul f m v = lambda i. ring_mul f c (v$i))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_IMAGE] THEN
  MATCH_MP_TAC RING_VECTOR_LINE_EQ THEN
  ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; RING_MATRIX_VECTOR_MUL_NONZERO]);;

let RING_VECTOR_2_CROSS_EQ = prove
 (`!f (v:A^2) (w:A^2).
        field f /\ ring_vector f v /\ ring_vector f w /\
        ~(w = lambda i. ring_0 f) /\
        ring_mul f (v$1) (w$2) = ring_mul f (v$2) (w$1)
        ==> ?c. c IN ring_carrier f /\ v = lambda i. ring_mul f c (w$i)`,
  REWRITE_TAC[RING_VECTOR_2] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((w:A^2)$1 = ring_0 f) \/ ~(w$2 = ring_0 f)` MP_TAC THENL
   [UNDISCH_TAC `~(w:A^2 = lambda i. ring_0 f)` THEN
    REWRITE_TAC[RING_VECTOR_2_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN MESON_TAC[];
    STRIP_TAC] THENL
   [EXISTS_TAC `ring_mul f ((v:A^2)$1) (ring_inv f ((w:A^2)$1))`;
    EXISTS_TAC `ring_mul f ((v:A^2)$2) (ring_inv f ((w:A^2)$2))`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_UNIT] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
     `ring_mul (f:A ring) i w1 = ring_1 f
      ==> v1 = ring_mul f (ring_mul f v1 i) w1`)));
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
     `ring_mul (f:A ring) i w1 = ring_1 f /\
      ring_mul f v1 w2 = ring_mul f v2 w1
      ==> v2 = ring_mul f (ring_mul f v1 i) w2`))) THEN
    EXISTS_TAC `(w:A^2)$1`;
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
     `ring_mul (f:A ring) i w2 = ring_1 f /\
      ring_mul f v1 w2 = ring_mul f v2 w1
      ==> v1 = ring_mul f (ring_mul f v2 i) w1`))) THEN
    EXISTS_TAC `(w:A^2)$2`;
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
     `ring_mul (f:A ring) i w2 = ring_1 f
      ==> v2 = ring_mul f (ring_mul f v2 i) w2`)))] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_UNIT; FIELD_MUL_LINV]);;

let RING_PARALLEL_3 = prove
 (`!(k:A ring) u1 u2 u3 w1 w2 w3.
        field k /\
        u1 IN ring_carrier k /\ u2 IN ring_carrier k /\ u3 IN ring_carrier k /\
        w1 IN ring_carrier k /\ w2 IN ring_carrier k /\ w3 IN ring_carrier k /\
        ~(u1 = ring_0 k /\ u2 = ring_0 k /\ u3 = ring_0 k) /\
        ring_mul k w1 u2 = ring_mul k w2 u1 /\
        ring_mul k w1 u3 = ring_mul k w3 u1 /\
        ring_mul k w2 u3 = ring_mul k w3 u2
        ==> ?c. c IN ring_carrier k /\
                w1 = ring_mul k c u1 /\ w2 = ring_mul k c u2 /\
                w3 = ring_mul k c u3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?u w. u IN ring_carrier k /\ w IN ring_carrier k /\ ~(u = ring_0 k) /\
          (!x y:A. x IN ring_carrier k /\ y IN ring_carrier k /\
                   (x = u1 /\ y = w1 \/ x = u2 /\ y = w2 \/ x = u3 /\ y = w3)
                   ==> ring_mul k y u = ring_mul k w x)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[DE_MORGAN_THM] o check (fun th ->
      is_neg(concl th) && is_conj(dest_neg(concl th)))) THEN
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`u1:A`; `w1:A`];
      MAP_EVERY EXISTS_TAC [`u2:A`; `w2:A`];
      MAP_EVERY EXISTS_TAC [`u3:A`; `w3:A`]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k w (ring_inv k (u:A))` THEN
  SUBGOAL_THEN `ring_mul k (ring_inv k u) (u:A) = ring_1 k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL_LINV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k /\
            ring_mul k y u = ring_mul k w x
            ==> y = ring_mul k (ring_mul k w (ring_inv k u)) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ring_mul k y (u:A) = ring_mul k w x` THEN
    UNDISCH_TAC `ring_mul k (ring_inv k u) (u:A) = ring_1 k` THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
     [`x:A`; `y:A`; `u:A`; `w:A`; `ring_inv k (u:A)`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    SPEC_TAC(`ring_inv k (u:A)`,`i:A`) THEN GEN_TAC THEN CONV_TAC RING_RULE;
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]]);;

let RING_VECTOR_2_SPAN = prove
 (`!f (v:A^2) (w:A^2) (u:A^2).
        field f /\ ring_vector f v /\ ring_vector f w /\ ring_vector f u /\
        ~(ring_mul f (v$1) (w$2) = ring_mul f (v$2) (w$1))
        ==> ?s t. s IN ring_carrier f /\ t IN ring_carrier f /\
                  u = lambda i. ring_add f (ring_mul f s (v$i))
                                           (ring_mul f t (w$i))`,
  REWRITE_TAC[RING_VECTOR_2] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `d = ring_sub f (ring_mul f ((v:A^2)$1) ((w:A^2)$2))
                   (ring_mul f (v$2) (w$1))` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f /\ ~(d = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f (ring_inv f d)
      (ring_sub f (ring_mul f ((u:A^2)$1) ((w:A^2)$2))
                  (ring_mul f (u$2) (w$1)))`;
    `ring_mul f (ring_inv f d)
      (ring_sub f (ring_mul f ((v:A^2)$1) ((u:A^2)$2))
                  (ring_mul f (v$2) (u$1)))`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV; FIELD_UNIT] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
   `ring_mul (f:A ring) e d = ring_1 f /\
    ring_sub f (ring_mul f v1 w2) (ring_mul f v2 w1) = d
    ==> u1 = ring_add f
              (ring_mul f (ring_mul f e
                 (ring_sub f (ring_mul f u1 w2) (ring_mul f u2 w1))) v1)
              (ring_mul f (ring_mul f e
                 (ring_sub f (ring_mul f v1 u2) (ring_mul f v2 u1))) w1) /\
        u2 = ring_add f
              (ring_mul f (ring_mul f e
                 (ring_sub f (ring_mul f u1 w2) (ring_mul f u2 w1))) v2)
              (ring_mul f (ring_mul f e
                 (ring_sub f (ring_mul f v1 u2) (ring_mul f v2 u1))) w2)`)))
  THEN EXISTS_TAC `d:A` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_UNIT; FIELD_MUL_LINV]);;

let RING_VECTOR_2_INDEPENDENT = prove
 (`!f (v:A^2) (w:A^2) a b.
        field f /\ ring_vector f v /\ ring_vector f w /\
        ~(ring_mul f (v$1) (w$2) = ring_mul f (v$2) (w$1)) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        (lambda i. ring_add f (ring_mul f a (v$i)) (ring_mul f b (w$i))):A^2 =
        (lambda i. ring_0 f)
        ==> a = ring_0 f /\ b = ring_0 f`,
  REWRITE_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ABBREV_TAC
   `d = ring_sub f (ring_mul f ((v:A^2)$1) ((w:A^2)$2))
                   (ring_mul f (v$2) (w$1))` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f /\ ~(d = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f (a:A) d = ring_0 f /\ ring_mul f (b:A) d = ring_0 f`
  MP_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
     `ring_add (f:A ring) (ring_mul f a v1) (ring_mul f b w1) = ring_0 f /\
      ring_add f (ring_mul f a v2) (ring_mul f b w2) = ring_0 f /\
      ring_sub f (ring_mul f v1 w2) (ring_mul f v2 w1) = d
      ==> ring_mul f a d = ring_0 f /\ ring_mul f b d = ring_0 f`))) THEN
    MAP_EVERY EXISTS_TAC
     [`(v:A^2)$1`; `(w:A^2)$2`; `(v:A^2)$2`; `(w:A^2)$1`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]]);;

let RING_VECTOR_LINE_2_CROSS_NE = prove
 (`!f (v:A^2) (w:A^2).
        field f /\ ring_vector f v /\ ring_vector f w /\
        ~(v = lambda i. ring_0 f) /\ ~(w = lambda i. ring_0 f) /\
        ~(ring_vector_line f v = ring_vector_line f w)
        ==> ~(ring_mul f (v$1) (w$2) = ring_mul f (v$2) (w$1))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~(ring_vector_line f (v:A^2) = ring_vector_line f w)` THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_VECTOR_LINE_EQ] THEN
  MATCH_MP_TAC RING_VECTOR_2_CROSS_EQ THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_2_THREE_FIXED_LINES = prove
 (`!(f:A ring) (m:A^2^2) u v w.
        field f /\ ring_matrix f m /\
        ring_vector f u /\ ~(u = lambda i. ring_0 f) /\
        ring_vector f v /\ ~(v = lambda i. ring_0 f) /\
        ring_vector f w /\ ~(w = lambda i. ring_0 f) /\
        ~(ring_vector_line f u = ring_vector_line f v) /\
        ~(ring_vector_line f u = ring_vector_line f w) /\
        ~(ring_vector_line f v = ring_vector_line f w) /\
        ring_matrix_vector_mul f m u IN ring_vector_line f u /\
        ring_matrix_vector_mul f m v IN ring_vector_line f v /\
        ring_matrix_vector_mul f m w IN ring_vector_line f w
        ==> m$1$2 = ring_0 f /\ m$2$1 = ring_0 f /\ m$1$1 = m$2$2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (fun (p,q) ->
    MP_TAC(ISPECL [`f:A ring`; p; q] RING_VECTOR_LINE_2_CROSS_NE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`u:A^2`,`v:A^2`; `u:A^2`,`w:A^2`; `v:A^2`,`w:A^2`] THEN
  MAP_EVERY (fun (p,c) ->
    UNDISCH_TAC (subst [p,`x:A^2`]
      `ring_matrix_vector_mul f (m:A^2^2) x IN ring_vector_line f x`) THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    DISCH_THEN(X_CHOOSE_THEN c (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA;
                 RING_MATRIX_VECTOR_MUL_2; ARITH] THEN
    STRIP_TAC)
   [`u:A^2`,`a:A`; `v:A^2`,`b:A`; `w:A^2`,`c:A`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix f (m:A^2^2)`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_2]) THEN
  MP_TAC(SPECL
   [`f:A ring`; `(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$1`;
    `(m:A^2^2)$2$2`; `a:A`; `b:A`; `c:A`; `(u:A^2)$1`; `(u:A^2)$2`;
    `(v:A^2)$1`; `(v:A^2)$2`; `(w:A^2)$1`; `(w:A^2)$2`]
   (RING_RULE
    `!(f:A ring) m11 m12 m21 m22 a b c u1 u2 v1 v2 w1 w2.
      m11 IN ring_carrier f /\ m12 IN ring_carrier f /\
      m21 IN ring_carrier f /\ m22 IN ring_carrier f /\
      a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
      u1 IN ring_carrier f /\ u2 IN ring_carrier f /\
      v1 IN ring_carrier f /\ v2 IN ring_carrier f /\
      w1 IN ring_carrier f /\ w2 IN ring_carrier f /\
      ring_add f (ring_mul f m11 u1) (ring_mul f m12 u2) = ring_mul f a u1 /\
      ring_add f (ring_mul f m21 u1) (ring_mul f m22 u2) = ring_mul f a u2 /\
      ring_add f (ring_mul f m11 v1) (ring_mul f m12 v2) = ring_mul f b v1 /\
      ring_add f (ring_mul f m21 v1) (ring_mul f m22 v2) = ring_mul f b v2 /\
      ring_add f (ring_mul f m11 w1) (ring_mul f m12 w2) = ring_mul f c w1 /\
      ring_add f (ring_mul f m21 w1) (ring_mul f m22 w2) = ring_mul f c w2
      ==> ring_mul f (ring_mul f (ring_mul f
            (ring_sub f (ring_mul f u1 v2) (ring_mul f u2 v1))
            (ring_sub f (ring_mul f u1 w2) (ring_mul f u2 w1)))
            (ring_sub f (ring_mul f v1 w2) (ring_mul f v2 w1))) m12 =
          ring_0 f /\
          ring_mul f (ring_mul f (ring_mul f
            (ring_sub f (ring_mul f u1 v2) (ring_mul f u2 v1))
            (ring_sub f (ring_mul f u1 w2) (ring_mul f u2 w1)))
            (ring_sub f (ring_mul f v1 w2) (ring_mul f v2 w1))) m21 =
          ring_0 f /\
          ring_mul f (ring_mul f (ring_mul f
            (ring_sub f (ring_mul f u1 v2) (ring_mul f u2 v1))
            (ring_sub f (ring_mul f u1 w2) (ring_mul f u2 w1)))
            (ring_sub f (ring_mul f v1 w2) (ring_mul f v2 w1)))
            (ring_sub f m11 m22) = ring_0 f`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DEEP_ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_SUB;
                    RING_SUB_EQ_0]);;

let ALGEBRAICALLY_CLOSED_FIELD_QUADRATIC_ROOT = prove
 (`!f b c:A.
        algebraically_closed_field f /\
        b IN ring_carrier f /\ c IN ring_carrier f
        ==> ?x. x IN ring_carrier f /\
                ring_add f (ring_pow f x 2) (ring_add f (ring_mul f b x) c) =
                ring_0 f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_polynomial f (poly_pow f (poly_var f one) 2:(1->num)->A) /\
    ring_polynomial f (poly_add f (poly_mul f (poly_const f b)
                                               (poly_var f one))
                                  (poly_const f c):(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_ADD;
                 RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (poly_add f (poly_mul f (poly_const f b) (poly_var f one))
                           (poly_const f c):(1->num)->A) <= 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `MAX (poly_deg f (poly_mul f (poly_const f b)
                                  (poly_var f one):(1->num)->A))
          (poly_deg f (poly_const f c:(1->num)->A))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_DEG_ADD_LE THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
                   RING_POLYNOMIAL_VAR];
      REWRITE_TAC[POLY_DEG_CONST; ARITH_RULE `MAX n 0 = n`] THEN
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `poly_deg f (poly_const f b:(1->num)->A) +
                  poly_deg f (poly_var f one:(1->num)->A)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POLY_DEG_MUL_LE THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
        REWRITE_TAC[POLY_DEG_CONST; POLY_DEG_VAR] THEN ARITH_TAC]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `poly_add f (poly_pow f (poly_var f one) 2)
      (poly_add f (poly_mul f (poly_const f b) (poly_var f one))
                  (poly_const f c)):(1->num)->A` o
    CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_ADD] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD o
      lhand o rand o snd) THEN
    ASM_SIMP_TAC[POLY_DEG_VAR_POW; FIELD_NONTRIVIAL] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ARITH_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[POLY_EVAL_ADD; POLY_EVAL_POW; POLY_EVAL_MUL;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_MUL;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST]]);;

let RING_MATRIX_2_EIGENVECTOR = prove
 (`!f (m:A^2^2) x.
        field f /\ ring_matrix f m /\ x IN ring_carrier f /\
        ring_mul f (ring_sub f x (m$1$1)) (ring_sub f x (m$2$2)) =
        ring_mul f (m$1$2) (m$2$1)
        ==> ?v. ring_vector f v /\ ~(v = lambda i. ring_0 f) /\
                ring_matrix_vector_mul f m v = lambda i. ring_mul f x (v$i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  ASM_CASES_TAC `~((m:A^2^2)$1$2 = ring_0 f) \/ ~(x = m$1$1)` THENL
   [EXISTS_TAC `(lambda i. if i = 1 then (m:A^2^2)$1$2
                           else ring_sub f x (m$1$1)):A^2` THEN
    ASM_SIMP_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2;
                 LAMBDA_BETA; DIMINDEX_2; ARITH; RING_SUB] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
      RING_TAC;
      UNDISCH_TAC `ring_mul f (ring_sub f x ((m:A^2^2)$1$1))
                     (ring_sub f x (m$2$2)) = ring_mul f (m$1$2) (m$2$1)` THEN
      RING_TAC];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM])] THEN
  ASM_CASES_TAC `~((m:A^2^2)$2$1 = ring_0 f) \/ ~(x = m$2$2)` THENL
   [EXISTS_TAC `(lambda i. if i = 1 then ring_sub f x ((m:A^2^2)$2$2)
                           else m$2$1):A^2` THEN
    ASM_SIMP_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2;
                 LAMBDA_BETA; DIMINDEX_2; ARITH; RING_SUB] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `ring_mul f (ring_sub f x ((m:A^2^2)$1$1))
                     (ring_sub f x (m$2$2)) = ring_mul f (m$1$2) (m$2$1)` THEN
      RING_TAC;
      RING_TAC];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
    EXISTS_TAC `(lambda i. if i = 1 then ring_1 f else ring_0 f):A^2` THEN
    ASM_SIMP_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2;
                 LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0; RING_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN RING_TAC]);;

let GENERAL_LINEAR_GROUP_2_POW_JORDAN = prove
 (`!f (m:A^2^2) x (u:A^2) (w:A^2).
        m IN group_carrier(general_linear_group f) /\ x IN ring_carrier f /\
        ring_vector f u /\ ring_vector f w /\
        ring_matrix_vector_mul f m u =
        (lambda i. ring_add f (ring_mul f x (u$i)) (w$i)) /\
        ring_matrix_vector_mul f m w = (lambda i. ring_mul f x (w$i))
        ==> !k. ring_matrix_vector_mul f
                  (group_pow (general_linear_group f) m k) u =
                lambda i. ring_add f (ring_mul f (ring_pow f x k) (u$i))
                            (ring_mul f (ring_mul f (ring_of_num f k)
                                                    (ring_pow f x (k - 1)))
                                        (w$i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_2]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_VECTOR_MUL_1;
                 RING_VECTOR_2] THEN
    REWRITE_TAC[ring_pow; ring_of_num] THEN RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN
   `ring_mul f (ring_of_num f k) (ring_mul f (ring_pow f x (k - 1)) x) =
    ring_mul f (ring_of_num f k) (ring_pow f (x:A) k)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `k = 0` THEN
    ASM_SIMP_TAC[ring_of_num; RING_MUL_LZERO; RING_MUL; RING_POW] THEN
    AP_TERM_TAC THEN
    MP_TAC(SPEC `k:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CHOOSE_THEN SUBST1_TAC) THEN
    REWRITE_TAC[SUC_SUB1; ring_pow] THEN ASM_SIMP_TAC[RING_MUL_SYM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix f (group_pow (general_linear_group f) (m:A^2^2) k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group f:(A^2^2)group`; `m:A^2^2`; `k:num`]
      GROUP_POW) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_vector_mul f (group_pow (general_linear_group f) (m:A^2^2) k)
      u)$1 IN ring_carrier f /\
    (ring_matrix_vector_mul f (group_pow (general_linear_group f) m k)
      u)$2 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_VECTOR_2; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_VECTOR_MUL_ASSOC;
               RING_VECTOR_2; RING_MATRIX_VECTOR_MUL_2;
               RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  REWRITE_TAC[ring_pow; ring_of_num; SUC_SUB1] THEN
  RING_TAC);;

let GENERAL_LINEAR_GROUP_2_JORDAN_BLOCK_ORDER = prove
 (`!f (m:A^2^2) a n (u:A^2) (w:A^2).
        field f /\ m IN group_carrier(general_linear_group f) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        ring_vector f u /\ ring_vector f w /\ ~(w = lambda i. ring_0 f) /\
        ring_matrix_vector_mul f m u =
        (lambda i. ring_add f (ring_mul f a (u$i)) (w$i)) /\
        ring_matrix_vector_mul f m w = (lambda i. ring_mul f a (w$i)) /\
        group_pow (general_linear_group f) m n = ring_matrix_1 f
        ==> ring_of_num f n = ring_0 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `a:A`; `u:A^2`; `w:A^2`]
    GENERAL_LINEAR_GROUP_2_POW_JORDAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
  UNDISCH_TAC `group_pow (general_linear_group f) (m:A^2^2) n =
               ring_matrix_1 f` THEN
  DISCH_THEN(K ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ASSUME `(m:A^2^2) IN group_carrier(general_linear_group f)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  UNDISCH_TAC
   `ring_matrix_vector_mul f (m:A^2^2) u =
    (lambda i. ring_add f (ring_mul f a ((u:A^2)$i)) ((w:A^2)$i))` THEN
  UNDISCH_TAC
   `ring_matrix_vector_mul f (m:A^2^2) w =
    (lambda i. ring_mul f a ((w:A^2)$i))` THEN
  UNDISCH_TAC `~(w:A^2 = lambda i. ring_0 f)` THEN
  ASM_SIMP_TAC[RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_2]) THEN
  SUBGOAL_THEN
   `~(ring_mul f ((u:A^2)$1) ((w:A^2)$2) = ring_mul f (u$2) (w$1))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A^2`; `w:A^2`] RING_VECTOR_2_CROSS_EQ) THEN
    ASM_REWRITE_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~((w:A^2)$1 = ring_0 f /\ w$2 = ring_0 f)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `u:A^2`; `w:A^2`;
    `ring_sub f (ring_pow f (a:A) n) (ring_1 f)`;
    `ring_mul f (ring_of_num f n) (ring_pow f (a:A) (n - 1))`]
   RING_VECTOR_2_INDEPENDENT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1; RING_MUL; RING_OF_NUM;
               RING_VECTOR_2] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_VECTOR_2_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN CONJ_TAC THEN RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0]]);;

let GENERAL_LINEAR_GROUP_2_EIGENVECTOR_LINES = prove
 (`!f (m:A^2^2) a b (v:A^2) (w:A^2).
        field f /\ m IN group_carrier(general_linear_group f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(a = b) /\
        ring_vector f v /\ ~(v = lambda i. ring_0 f) /\
        ring_vector f w /\ ~(w = lambda i. ring_0 f) /\
        ring_matrix_vector_mul f m v = (lambda i. ring_mul f a (v$i)) /\
        ring_matrix_vector_mul f m w = (lambda i. ring_mul f b (w$i))
        ==> ~(ring_vector_line f v = ring_vector_line f w) /\
            {L | L IN ring_lines f /\
                 IMAGE (ring_matrix_vector_mul f m) L = L} =
            {ring_vector_line f v, ring_vector_line f w}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ASSUME `(m:A^2^2) IN group_carrier(general_linear_group f)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN `~(ring_vector_line f (v:A^2) = ring_vector_line f w)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_VECTOR_LINE_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(v:A^2 = lambda i. ring_0 f)` THEN
    UNDISCH_TAC `~(a:A = b)` THEN
    UNDISCH_TAC
     `ring_matrix_vector_mul f (m:A^2^2) v =
      (lambda i. ring_mul f a (v$i))` THEN
    UNDISCH_TAC
     `ring_matrix_vector_mul f (m:A^2^2) w =
      (lambda i. ring_mul f b (w$i))` THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_2]) THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2; RING_VECTOR_2;
                 LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MUL] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_mul f (ring_sub f a b) (ring_mul f c ((w:A^2)$1)) = ring_0 f /\
      ring_mul f (ring_sub f a b) (ring_mul f c (w$2)) = ring_0 f`
    MP_TAC THENL
     [CONJ_TAC THEN RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL;
                   RING_SUB_EQ_0]];
    ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `L:A^2->bool` THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN EXISTS_TAC `v:A^2` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_FIXES_LINE] THEN
        EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]];
      CONJ_TAC THENL
       [REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN EXISTS_TAC `w:A^2` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_FIXES_LINE] THEN
        EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[]]]] THEN
  REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:A^2` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_FIXES_LINE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `v:A^2`; `w:A^2`; `u:A^2`] RING_VECTOR_2_SPAN) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_2_CROSS_NE] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_mul f s (ring_sub f a (g:A)) = ring_0 f /\
    ring_mul f t (ring_sub f b (g:A)) = ring_0 f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `v:A^2`; `w:A^2`;
                   `ring_mul f s (ring_sub f a (g:A))`;
                   `ring_mul f t (ring_sub f b (g:A))`]
      RING_VECTOR_2_INDEPENDENT) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_VECTOR_LINE_2_CROSS_NE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) = `:A^2`))) THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
       GEN_REWRITE_RULE I [RING_VECTOR_2] o check (fun th -> concl th = t)))
     [`ring_vector f (v:A^2)`; `ring_vector f (w:A^2)`;
      `ring_vector f (u:A^2)`] THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2; LAMBDA_BETA;
                 DIMINDEX_2; ARITH] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s = ring_0 f \/ t = ring_0 (f:A ring)` MP_TAC THENL
   [MP_TAC(ASSUME `ring_mul f s (ring_sub f a (g:A)) = ring_0 f`) THEN
    MP_TAC(ASSUME `ring_mul f t (ring_sub f b (g:A)) = ring_0 f`) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [RING_VECTOR_2] o check (fun th -> concl th = t)))
   [`ring_vector f (v:A^2)`; `ring_vector f (w:A^2)`] THEN
  STRIP_TAC THENL
   [DISJ2_TAC THEN ASM_SIMP_TAC[RING_VECTOR_LINE_EQ] THEN
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[RING_VECTOR_2_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL];
    DISJ1_TAC THEN ASM_SIMP_TAC[RING_VECTOR_LINE_EQ] THEN
    EXISTS_TAC `s:A` THEN ASM_REWRITE_TAC[RING_VECTOR_2_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL]]);;

let GENERAL_LINEAR_GROUP_2_REPEATED_EIGENVALUE = prove
 (`!f (m:A^2^2) a n.
        field f /\ m IN group_carrier(general_linear_group f) /\
        a IN ring_carrier f /\
        ring_mul f (ring_sub f a (m$1$1)) (ring_sub f a (m$2$2)) =
        ring_mul f (m$1$2) (m$2$1) /\
        ring_add f (m$1$1) (m$2$2) = ring_add f a a /\
        group_pow (general_linear_group f) m n = ring_matrix_1 f /\
        ~(ring_of_num f n = ring_0 f)
        ==> m$1$1 = a /\ m$1$2 = ring_0 f /\ m$2$1 = ring_0 f /\ m$2$2 = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ASSUME `(m:A^2^2) IN group_carrier(general_linear_group f)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN
   `!(u:A^2) (w:A^2).
        ring_vector f u /\ ring_vector f w /\ ~(w = lambda i. ring_0 f) /\
        ring_matrix_vector_mul f (m:A^2^2) u =
        (lambda i. ring_add f (ring_mul f a (u$i)) (w$i)) /\
        ring_matrix_vector_mul f m w = (lambda i. ring_mul f a (w$i))
        ==> a = ring_0 f`
  (LABEL_TAC "nj") THENL
   [REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num (f:A ring) n = ring_0 f)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_JORDAN_BLOCK_ORDER THEN
    MAP_EVERY EXISTS_TAC [`m:A^2^2`; `a:A`; `u:A^2`; `w:A^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `group_pow (general_linear_group f) (m:A^2^2) n =
               ring_matrix_1 f` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_det f (m:A^2^2) =
    ring_sub f (ring_mul f (m$1$1) (m$2$2)) (ring_mul f (m$1$2) (m$2$1))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_unit f (ring_matrix_det f (m:A^2^2))` THEN
    SUBGOAL_THEN `ring_matrix_det f (m:A^2^2) = ring_mul f a a` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0; RING_UNIT_0;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ASM_CASES_TAC `(m:A^2^2)$1$1 = a /\ m$2$1 = ring_0 f` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~ ~p ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(a:A = ring_0 f)` THEN REWRITE_TAC[] THEN
    REMOVE_THEN "nj" MATCH_MP_TAC THEN
    EXISTS_TAC `(lambda i. if i = 1 then ring_0 f else ring_1 f):A^2` THEN
    EXISTS_TAC `(lambda i. if i = 1 then (m:A^2^2)$1$2
                           else ring_sub f (m$2$2) a):A^2`;
    MATCH_MP_TAC(TAUT `~ ~p ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(a:A = ring_0 f)` THEN REWRITE_TAC[] THEN
    REMOVE_THEN "nj" MATCH_MP_TAC THEN
    EXISTS_TAC `(lambda i. if i = 1 then ring_1 f else ring_0 f):A^2` THEN
    EXISTS_TAC `(lambda i. if i = 1 then ring_sub f ((m:A^2^2)$1$1) a
                           else m$2$1):A^2`] THEN
  ASM_SIMP_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2;
               LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0; RING_1; RING_SUB] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let GENERAL_LINEAR_GROUP_2_FIXED_LINES = prove
 (`!f (m:A^2^2) n.
        algebraically_closed_field f /\
        m IN group_carrier(general_linear_group f) /\
        group_pow (general_linear_group f) m n = ring_matrix_1 f /\
        ~(ring_of_num f n = ring_0 f) /\
        ~(!L. L IN ring_lines f ==> IMAGE (ring_matrix_vector_mul f m) L = L)
        ==> ?x y. x IN ring_lines f /\ y IN ring_lines f /\ ~(x = y) /\
                  {L | L IN ring_lines f /\
                       IMAGE (ring_matrix_vector_mul f m) L = L} = {x,y}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier f /\
        ring_mul f (ring_sub f a ((m:A^2^2)$1$1)) (ring_sub f a (m$2$2)) =
        ring_mul f (m$1$2) (m$2$1) /\
        ring_add f (m$1$1) (m$2$2) = ring_add f a a
        ==> m$1$1 = a /\ m$1$2 = ring_0 f /\ m$2$1 = ring_0 f /\ m$2$2 = a`
  (LABEL_TAC "rep") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_REPEATED_EIGENVALUE THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `group_pow (general_linear_group f) (m:A^2^2) n =
               ring_matrix_1 f` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ASSUME `(m:A^2^2) IN group_carrier(general_linear_group f)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN
   `ring_matrix_det f (m:A^2^2) =
    ring_sub f (ring_mul f (m$1$1) (m$2$2)) (ring_mul f (m$1$2) (m$2$1))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_add f ((m:A^2^2)$1$1) (m$2$2))`;
                 `ring_matrix_det f (m:A^2^2)`]
    ALGEBRAICALLY_CLOSED_FIELD_QUADRATIC_ROOT) THEN
  ASM_SIMP_TAC[RING_NEG; RING_ADD] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `b = ring_sub f (ring_add f ((m:A^2^2)$1$1) (m$2$2)) a` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[RING_SUB; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f a ((m:A^2^2)$1$1)) (ring_sub f a (m$2$2)) =
    ring_mul f (m$1$2) (m$2$1) /\
    ring_mul f (ring_sub f b (m$1$1)) (ring_sub f b (m$2$2)) =
    ring_mul f (m$1$2) (m$2$1)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `a:A = b` THENL
   [USE_THEN "rep" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_TAC; STRIP_TAC] THEN
    UNDISCH_TAC
     `~(!L. L IN ring_lines f
            ==> IMAGE (ring_matrix_vector_mul f (m:A^2^2)) L = L)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    REWRITE_TAC[ring_lines; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `u:A^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_FIXES_LINE] THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2]) THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2; LAMBDA_BETA;
                 DIMINDEX_2; ARITH; RING_MUL_LZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `a:A`] RING_MATRIX_2_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `b:A`] RING_MATRIX_2_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `a:A`; `b:A`; `v:A^2`; `w:A^2`]
    GENERAL_LINEAR_GROUP_2_EIGENVECTOR_LINES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_vector_line f (v:A^2)`; `ring_vector_line f (w:A^2)`] THEN
  ASM_REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN
  CONJ_TAC THENL [EXISTS_TAC `v:A^2`; EXISTS_TAC `w:A^2`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime-to-l case. Let G be a finite subgroup of GL_2(k), h a ring      *)
(* homomorphism from the field k to an algebraically closed field f, and     *)
(* |G| nonzero in f. G acts on the lines of f^2 through ring_matrix_map h,   *)
(* with kernel the scalars of G, so its image in the symmetric group of the  *)
(* lines has the order of its image in PGL_2(k). Each non-identity element   *)
(* of that image fixes exactly two lines, so by Klein's count the order is   *)
(* 12, 24 or 60, or it is 1 (G is scalar), or some pair of lines is fixed    *)
(* or swapped by every element. In the last two cases the elements fixing    *)
(* both lines form a subgroup of index at most 2 with two independent        *)
(* common eigenvectors. The final theorem is the case k = Z/p with p not     *)
(* dividing |G|.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_GENERAL_LINEAR_GROUP_MAP_LINES = prove
 (`!k f (h:A->B).
        ring_homomorphism(k,f) h
        ==> group_action (general_linear_group k:(A^N^N)group) (ring_lines f)
              (\g. IMAGE (ring_matrix_vector_mul f (ring_matrix_map h g)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:N`,`:N`]
    GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  MP_TAC(ISPEC `f:B ring` (INST_TYPE [`:N`,`:N`]
    GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES)) THEN
  REWRITE_TAC[group_action; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SMT_TAC[]);;

let GENERAL_LINEAR_GROUP_MAP_LINES_KERNEL = prove
 (`!k f (h:A->B) (g:A^N^N).
        field k /\ field f /\ ring_homomorphism(k,f) h /\
        g IN group_carrier(general_linear_group k)
        ==> ((!L. L IN ring_lines f
                  ==> IMAGE (ring_matrix_vector_mul f (ring_matrix_map h g)) L =
                      L) <=>
             g IN {ring_matrix_scalar k c | c | ring_unit k c})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(k,f) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map (h:A->B) (g:A^N^N) IN
                group_carrier(general_linear_group f)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:A->B`]
      (INST_TYPE [`:N`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:B ring` (INST_TYPE [`:N`,`:N`]
    GENERAL_LINEAR_GROUP_LINES_KERNEL)) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_matrix_map (h:A->B) (g:A^N^N)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ASSUME `(g:A^N^N) IN group_carrier(general_linear_group k)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(g:A^N^N)$1$1` THEN
    SUBGOAL_THEN `(g:A^N^N)$1$1 IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix k (g:A^N^N)` THEN REWRITE_TAC[ring_matrix] THEN
      SIMP_TAC[LE_REFL; DIMINDEX_GE_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B)((g:A^N^N)$1$1) = c` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_matrix_map (h:A->B) (g:A^N^N) = ring_matrix_scalar f c` THEN
      DISCH_THEN(MP_TAC o AP_TERM `\m:B^N^N. m$1$1`) THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
               LE_REFL; DIMINDEX_GE_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:A^N^N) = ring_matrix_scalar k (g$1$1)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `f:B ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN
      SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT;
               RING_MATRIX_SCALAR_COMPONENT] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    UNDISCH_TAC `ring_unit k (ring_matrix_det k (g:A^N^N))` THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; RING_UNIT_POW_EQ; DIMINDEX_NONZERO];
    DISCH_THEN(X_CHOOSE_THEN `c:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    EXISTS_TAC `(h:A->B) c` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
      SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT;
               RING_MATRIX_SCALAR_COMPONENT] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
      ASM_REWRITE_TAC[]]]);;

let DICKSON_PRIME_TO_CHARACTERISTIC_GEN = prove
 (`!k f (h:A->B) G.
        field k /\ algebraically_closed_field f /\ ring_homomorphism(k,f) h /\
        G subgroup_of (general_linear_group k:(A^2^2)group) /\ FINITE G /\
        ~(ring_of_num f (CARD G) = ring_0 f)
        ==> CARD(IMAGE (right_coset (general_linear_group k)
                         {ring_matrix_scalar k c | c | ring_unit k c}) G)
            IN {12,24,60} \/
            ?H. H subgroup_of general_linear_group k /\ H SUBSET G /\
                CARD G <= 2 * CARD H /\
                ?(v:B^2) (w:B^2).
                  ring_vector f v /\ ring_vector f w /\
                  (!a b. a IN ring_carrier f /\ b IN ring_carrier f /\
                         (lambda i. ring_add f (ring_mul f a (v$i))
                                               (ring_mul f b (w$i))):B^2 =
                         (lambda i. ring_0 f)
                         ==> a = ring_0 f /\ b = ring_0 f) /\
                  !g. g IN H
                      ==> (?a. a IN ring_carrier f /\
                               ring_matrix_vector_mul f (ring_matrix_map h g)
                                 v = lambda i. ring_mul f a (v$i)) /\
                          (?b. b IN ring_carrier f /\
                               ring_matrix_vector_mul f (ring_matrix_map h g)
                                 w = lambda i. ring_mul f b (w$i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `act = \g:A^2^2. IMAGE (ring_matrix_vector_mul f
                             (ring_matrix_map (h:A->B) g))` THEN
  SUBGOAL_THEN
   `group_action (general_linear_group k:(A^2^2)group)
                 (ring_lines f:(B^2->bool)->bool) act`
  ASSUME_TAC THENL
   [EXPAND_TAC "act" THEN
    MATCH_MP_TAC GROUP_ACTION_GENERAL_LINEAR_GROUP_MAP_LINES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `rho = \(g:A^2^2) L. if L IN ring_lines f then act g L
                        else (L:B^2->bool)` THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group k:(A^2^2)group,
                        symmetric_group(ring_lines f:(B^2->bool)->bool)) rho`
  ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    MATCH_MP_TAC GROUP_ACTION_SYMMETRIC_GROUP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A^2^2. g IN G ==> g IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A^2^2. g IN G
              ==> ring_matrix_map (h:A->B) g IN
                  group_carrier(general_linear_group f) /\
                  group_pow (general_linear_group f) (ring_matrix_map h g)
                    (CARD G) = ring_matrix_1 f`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:A->B`]
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`g:A^2^2`; `CARD(G:(A^2^2)->bool)`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (general_linear_group k) (G:(A^2^2)->bool)`;
      `g:A^2^2`] GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A^2^2. g IN group_carrier(general_linear_group k)
              ==> (rho g = (I:(B^2->bool)->(B^2->bool)) <=>
                   g IN {ring_matrix_scalar k c | c | ring_unit k c})`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:A->B`; `g:A^2^2`]
      (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_MAP_LINES_KERNEL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MAP_EVERY EXPAND_TAC ["rho"; "act"] THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A^2^2. g IN G /\ ~(rho g = (I:(B^2->bool)->(B^2->bool)))
              ==> {L | L IN ring_lines f /\ rho g L = L} HAS_SIZE 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:B ring`; `ring_matrix_map (h:A->B) (g:A^2^2)`;
                   `CARD(G:(A^2^2)->bool)`]
      GENERAL_LINEAR_GROUP_2_FIXED_LINES) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(rho (g:A^2^2) =
                                    (I:(B^2->bool)->(B^2->bool)))` THEN
      REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["rho"; "act"] THEN
      REWRITE_TAC[FUN_EQ_THM; I_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B^2->bool` (X_CHOOSE_THEN `y:B^2->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `{L | L IN ring_lines f /\ rho (g:A^2^2) L = L} = {x:B^2->bool, y}`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MAP_EVERY EXPAND_TAC ["rho"; "act"] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      CONV_TAC HAS_SIZE_CONV THEN
      MAP_EVERY EXISTS_TAC [`x:B^2->bool`; `y:B^2->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (rho:(A^2^2)->(B^2->bool)->(B^2->bool)) G) =
    CARD(IMAGE (right_coset (general_linear_group k)
                 {ring_matrix_scalar k c | c | ring_unit k c}) G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC CARD_EQ_IMAGES THEN
    MAP_EVERY X_GEN_TAC [`g1:A^2^2`; `g2:A^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(g1:A^2^2) IN group_carrier(general_linear_group k) /\
      (g2:A^2^2) IN group_carrier(general_linear_group k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; NORMAL_SUBGROUP_IMP_SUBGROUP;
                 SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[GSYM(ASSUME
     `!g:A^2^2. g IN group_carrier(general_linear_group k)
                ==> (rho g = (I:(B^2->bool)->(B^2->bool)) <=>
                     g IN {ring_matrix_scalar k c | c | ring_unit k c})`);
             GROUP_DIV;
             ASSUME `(g1:A^2^2) IN group_carrier(general_linear_group k)`;
             ASSUME `(g2:A^2^2) IN group_carrier(general_linear_group k)`] THEN
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV (ASSUME
     `group_homomorphism (general_linear_group k:(A^2^2)group,
                          symmetric_group(ring_lines f:(B^2->bool)->bool))
                         rho`)] THEN
    MP_TAC(ISPECL [`symmetric_group(ring_lines f:(B^2->bool)->bool)`;
                   `rho (g1:A^2^2):(B^2->bool)->(B^2->bool)`;
                   `rho (g2:A^2^2):(B^2->bool)->(B^2->bool)`]
      GROUP_DIV_EQ_ID) THEN
    REWRITE_TAC[SYMMETRIC_GROUP_ID] THEN ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (rho:(A^2^2)->(B^2->bool)->(B^2->bool)) G subgroup_of
    symmetric_group(ring_lines f:(B^2->bool)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated (general_linear_group k)
                      (G:(A^2^2)->bool)`;
                   `symmetric_group(ring_lines f:(B^2->bool)->bool)`;
                   `rho:(A^2^2)->(B^2->bool)->(B^2->bool)`]
      SUBGROUP_GROUP_IMAGE) THEN
    ASM_SIMP_TAC[group_image; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (symmetric_group (ring_lines f:(B^2->bool)->bool))
       (IMAGE (rho:(A^2^2)->(B^2->bool)->(B^2->bool)) G)`;
    `ring_lines f:(B^2->bool)->bool`;
    `\(s:(B^2->bool)->(B^2->bool)) (L:B^2->bool). s L`]
   KLEIN_FIXED_POINT_COUNT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_IMAGE;
               CONJUNCT2 SUBGROUP_GENERATED; SYMMETRIC_GROUP_ID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
      ASM_REWRITE_TAC[SYMMETRIC_GROUP_ACTION];
      REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:A^2^2` THEN REPEAT DISCH_TAC THEN
      UNDISCH_TAC
       `!g:A^2^2. g IN G /\ ~(rho g = (I:(B^2->bool)->(B^2->bool)))
                  ==> {L | L IN ring_lines f /\ rho g L = L} HAS_SIZE 2` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN
     `!g:A^2^2. g IN G ==> rho g = (I:(B^2->bool)->(B^2->bool))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `IMAGE (rho:(A^2^2)->(B^2->bool)->(B^2->bool)) G HAS_SIZE 1`
      MP_TAC THENL [ASM_SIMP_TAC[HAS_SIZE; FINITE_IMAGE]; ALL_TAC] THEN
      CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
      DISCH_THEN(X_CHOOSE_TAC `s0:(B^2->bool)->(B^2->bool)`) THEN
      SUBGOAL_THEN
       `(rho:(A^2^2)->(B^2->bool)->(B^2->bool))
          (group_id(general_linear_group k)) = I`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[group_homomorphism; SYMMETRIC_GROUP_ID]; ALL_TAC] THEN
      SUBGOAL_THEN `group_id(general_linear_group k:(A^2^2)group) IN G`
      ASSUME_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
      UNDISCH_TAC
       `IMAGE (rho:(A^2^2)->(B^2->bool)->(B^2->bool)) G = {s0}` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `G:(A^2^2)->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `ring_vector_basis f 1:B^2` THEN
    EXISTS_TAC `ring_vector_basis f 2:B^2` THEN
    REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_VECTOR_2_EQ] THEN
      SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) = `:B`))) THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                   RING_ADD_LZERO; RING_MUL];
      ALL_TAC] THEN
    X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. 1 <= j /\ j <= 2
          ==> IMAGE (ring_matrix_vector_mul f
                      (ring_matrix_map (h:A->B) (g:A^2^2)))
                (ring_vector_line f (ring_vector_basis f j:B^2)) =
              ring_vector_line f (ring_vector_basis f j)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC
       `!g:A^2^2. g IN G ==> rho g = (I:(B^2->bool)->(B^2->bool))` THEN
      DISCH_THEN(MP_TAC o SPEC `g:A^2^2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM
        `ring_vector_line f (ring_vector_basis f j:B^2)`) THEN
      MAP_EVERY EXPAND_TAC ["rho"; "act"] THEN
      REWRITE_TAC[I_THM] THEN
      MP_TAC(ISPECL [`f:B ring`; `j:num`]
        (INST_TYPE [`:2`,`:N`] RING_VECTOR_LINE_BASIS_IN_LINES)) THEN
      ASM_REWRITE_TAC[DIMINDEX_2] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_1_2] THEN
    SUBGOAL_THEN
     `ring_matrix_map (h:A->B) (g:A^2^2) IN
      group_carrier(general_linear_group f)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_vector_basis f 1:B^2 = lambda i. ring_0 f) /\
      ~(ring_vector_basis f 2:B^2 = lambda i. ring_0 f)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_VECTOR_2_EQ] THEN
      SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_FIXES_LINE;
                 RING_VECTOR_RING_VECTOR_BASIS];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B^2->bool` (X_CHOOSE_THEN `y:B^2->bool`
    STRIP_ASSUME_TAC)) THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN
   `!g:A^2^2. g IN G
              ==> act g x = (x:B^2->bool) /\ act g y = y \/
                  act g x = y /\ act g y = x`
  (LABEL_TAC "pr") THENL
   [X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!g:A^2^2. g IN G
                ==> rho g (x:B^2->bool) = x /\ rho g y = y \/
                    rho g x = y /\ rho g y = x` THEN
    DISCH_THEN(MP_TAC o SPEC `g:A^2^2`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "rho" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{g:A^2^2 | g IN G /\ act g x = (x:B^2->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{g:A^2^2 | g IN G /\ act g x = (x:B^2->bool)} =
      G INTER group_stabilizer (general_linear_group k)
                (act:(A^2^2)->(B^2->bool)->(B^2->bool)) x`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_stabilizer; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
      EXISTS_TAC `ring_lines f:(B^2->bool)->bool` THEN ASM_REWRITE_TAC[]];
    SET_TAC[];
    SUBGOAL_THEN
     `group_action (subgroup_generated (general_linear_group k)
                     (G:(A^2^2)->bool))
                   (ring_lines f:(B^2->bool)->bool) act`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated (general_linear_group k)
                     (G:(A^2^2)->bool)`;
                   `ring_lines f:(B^2->bool)->bool`;
                   `act:(A^2^2)->(B^2->bool)->(B^2->bool)`; `x:B^2->bool`]
      ORBIT_STABILIZER_MUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[group_stabilizer] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[LE_MULT_LCANCEL] THEN
    DISJ2_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD {x:B^2->bool,y}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_INSERT;
                  NOT_IN_EMPTY] THEN
      X_GEN_TAC `z:B^2->bool` THEN REWRITE_TAC[IN] THEN
      REWRITE_TAC[group_orbit] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      STRIP_TAC THEN USE_THEN "pr" (MP_TAC o SPEC `g:A^2^2`) THEN
      ASM_SMT_TAC[];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `(y:B^2->bool) IN ring_lines f` THEN
  UNDISCH_TAC `(x:B^2->bool) IN ring_lines f` THEN
  REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B^2` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B^2` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  EXISTS_TAC `v:B^2` THEN EXISTS_TAC `w:B^2` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_VECTOR_2_INDEPENDENT THEN
    MAP_EVERY EXISTS_TAC [`v:B^2`; `w:B^2`] THEN
    ASM_SIMP_TAC[RING_VECTOR_LINE_2_CROSS_NE];
    ALL_TAC] THEN
  X_GEN_TAC `g:A^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `act (g:A^2^2) (ring_vector_line f (w:B^2)) = ring_vector_line f w`
  ASSUME_TAC THENL
   [USE_THEN "pr" (MP_TAC o C MP (ASSUME `(g:A^2^2) IN G`) o
      SPEC `g:A^2^2`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:A->B) (g:A^2^2) IN
    group_carrier(general_linear_group f)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `act (g:A^2^2) (ring_vector_line f (w:B^2)) = ring_vector_line f w` THEN
  UNDISCH_TAC
   `act (g:A^2^2) (ring_vector_line f (v:B^2)) = ring_vector_line f v` THEN
  EXPAND_TAC "act" THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_FIXES_LINE]);;

let DICKSON_PRIME_TO_CHARACTERISTIC = prove
 (`!p f (h:int->B) G.
        prime p /\ algebraically_closed_field f /\
        ring_homomorphism(integer_mod_ring p,f) h /\
        G subgroup_of
          (general_linear_group (integer_mod_ring p):(int^2^2)group) /\
        ~(p divides CARD G)
        ==> CARD(IMAGE (right_coset
                         (general_linear_group (integer_mod_ring p))
                         {ring_matrix_scalar (integer_mod_ring p) c | c |
                          ring_unit (integer_mod_ring p) c}) G)
            IN {12,24,60} \/
            ?H. H subgroup_of general_linear_group (integer_mod_ring p) /\
                H SUBSET G /\
                CARD G <= 2 * CARD H /\
                ?(v:B^2) (w:B^2).
                  ring_vector f v /\ ring_vector f w /\
                  (!a b. a IN ring_carrier f /\ b IN ring_carrier f /\
                         (lambda i. ring_add f (ring_mul f a (v$i))
                                               (ring_mul f b (w$i))):B^2 =
                         (lambda i. ring_0 f)
                         ==> a = ring_0 f /\ b = ring_0 f) /\
                  !g. g IN H
                      ==> (?a. a IN ring_carrier f /\
                               ring_matrix_vector_mul f (ring_matrix_map h g)
                                 v = lambda i. ring_mul f a (v$i)) /\
                          (?b. b IN ring_carrier f /\
                               ring_matrix_vector_mul f (ring_matrix_map h g)
                                 w = lambda i. ring_mul f b (w$i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DICKSON_PRIME_TO_CHARACTERISTIC_GEN THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group (integer_mod_ring p):
                                (int^2^2)group)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
    MP_TAC(ISPEC `integer_mod_ring p`
      (INST_TYPE [`:2`,`:N`] HAS_SIZE_GENERAL_LINEAR_GROUP)) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 PRIME_IMP_NZ; HAS_SIZE];
    MP_TAC(ISPECL [`integer_mod_ring p`; `f:B ring`; `h:int->B`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `f:B ring`; `h:int->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FIELD_IMP_NONTRIVIAL_RING;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `f:B ring`; `h:int->B`;
                   `ring_of_num (integer_mod_ring p)
                                (CARD(G:(int^2^2)->bool))`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; INTEGER_MOD_RING_CHAR]]);;

(* ------------------------------------------------------------------------- *)
(* Elements of order a power of the characteristic, the first step of the    *)
(* case where l divides |G|. Let k be a field of prime characteristic p and  *)
(* m in GL_2(k) with m^(p^e) = 1. Over an algebraically closed field, each   *)
(* eigenvalue a of m has a^(p^e) = 1, so (a - 1)^(p^e) = 0 by the Frobenius  *)
(* and a = 1. Hence both roots of the characteristic polynomial are 1: the   *)
(* trace of m is 2 and its determinant is 1. A general field is embedded in  *)
(* an algebraic closure (ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH).                *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_POW_EIGENVECTOR = prove
 (`!f (m:A^N^N) v c.
        m IN group_carrier(general_linear_group f) /\ c IN ring_carrier f /\
        ring_vector f v /\
        ring_matrix_vector_mul f m v = (lambda i. ring_mul f c (v$i))
        ==> !n. ring_matrix_vector_mul f
                  (group_pow (general_linear_group f) m n) v =
                lambda i. ring_mul f (ring_pow f c n) (v$i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix f (m:A^N^N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_VECTOR_MUL_1;
                 ring_pow] THEN
    UNDISCH_TAC `ring_vector f (v:A^N)` THEN
    SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix f (group_pow (general_linear_group f) (m:A^N^N) n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group f:(A^N^N)group`; `m:A^N^N`; `n:num`]
      GROUP_POW) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_VECTOR_MUL_ASSOC;
               RING_MATRIX_VECTOR_MUL_LMUL; RING_POW] THEN
  UNDISCH_TAC `ring_vector f (v:A^N)` THEN
  SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA] THEN
  ASM_SIMP_TAC[ring_pow; RING_MUL_ASSOC; RING_POW] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MUL_SYM; RING_POW]);;

let FIELD_POW_CHAR_EQ_1 = prove
 (`!f (x:A) k.
        field f /\ prime(ring_char f) /\ x IN ring_carrier f /\
        ring_pow f x (ring_char f EXP k) = ring_1 f
        ==> x = ring_1 f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(ring_char(f:A ring) EXP k = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow f (ring_neg f (ring_1 f)) (ring_char f EXP k) =
    ring_neg f (ring_1 (f:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:num`; `ring_1 f:A`;
                   `ring_neg f (ring_1 f):A`] FROBENIUS_ADD_POWER) THEN
    ASM_SIMP_TAC[RING_1; RING_NEG; RING_ADD_RNEG; RING_POW_ZERO;
                 RING_POW_ONE] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_1 f):A`;
                   `ring_char(f:A ring) EXP k`] RING_POW) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1] THEN
    SPEC_TAC(`ring_pow f (ring_neg f (ring_1 f)) (ring_char f EXP k):A`,
             `y:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:num`; `x:A`; `ring_neg f (ring_1 f):A`]
    FROBENIUS_ADD_POWER) THEN
  ASM_SIMP_TAC[RING_1; RING_NEG; RING_ADD_RNEG] THEN
  REWRITE_TAC[GSYM ring_sub] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; RING_1; RING_SUB_EQ_0]);;

let GENERAL_LINEAR_GROUP_2_EIGENVALUE_POW = prove
 (`!f (m:A^2^2) v a n.
        field f /\ m IN group_carrier(general_linear_group f) /\
        a IN ring_carrier f /\ ring_vector f v /\ ~(v = lambda i. ring_0 f) /\
        ring_matrix_vector_mul f m v = (lambda i. ring_mul f a (v$i)) /\
        group_pow (general_linear_group f) m n = ring_matrix_1 f
        ==> ring_pow f a n = ring_1 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `v:A^2`; `a:A`]
    (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_POW_EIGENVECTOR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1] THEN
  UNDISCH_TAC `~(v:A^2 = lambda i. ring_0 f)` THEN
  UNDISCH_TAC `ring_vector f (v:A^2)` THEN
  REWRITE_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN EXISTS_TAC `f:A ring` THEN
  ASM_CASES_TAC `(v:A^2)$1 = ring_0 f` THENL
   [EXISTS_TAC `(v:A^2)$2`; EXISTS_TAC `(v:A^2)$1`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_LID] THEN
  ASM_SMT_TAC[]);;

let GENERAL_LINEAR_GROUP_2_CHAR_POWER_ORDER_ALGEBRAICALLY_CLOSED = prove
 (`!f (m:A^2^2) e.
        algebraically_closed_field f /\ prime(ring_char f) /\
        m IN group_carrier(general_linear_group f) /\
        group_pow (general_linear_group f) m (ring_char f EXP e) =
        ring_matrix_1 f
        ==> ring_add f (m$1$1) (m$2$2) = ring_add f (ring_1 f) (ring_1 f) /\
            ring_matrix_det f m = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!a v. a IN ring_carrier f /\ ring_vector f v /\
          ~(v = lambda i. ring_0 f) /\
          ring_matrix_vector_mul f (m:A^2^2) v =
          (lambda i. ring_mul f a (v$i))
          ==> a = ring_1 f`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_POW_CHAR_EQ_1 THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_EIGENVALUE_POW THEN
    MAP_EVERY EXISTS_TAC [`m:A^2^2`; `v:A^2`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `group_pow (general_linear_group f) (m:A^2^2)
                 (ring_char f EXP e) = ring_matrix_1 f` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ASSUME `(m:A^2^2) IN group_carrier(general_linear_group f)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN
   `ring_matrix_det f (m:A^2^2) =
    ring_sub f (ring_mul f (m$1$1) (m$2$2)) (ring_mul f (m$1$2) (m$2$1))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_add f ((m:A^2^2)$1$1) (m$2$2))`;
                 `ring_matrix_det f (m:A^2^2)`]
    ALGEBRAICALLY_CLOSED_FIELD_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_ADD]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `b = ring_sub f (ring_add f ((m:A^2^2)$1$1) (m$2$2)) a` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[RING_SUB; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f a ((m:A^2^2)$1$1)) (ring_sub f a (m$2$2)) =
    ring_mul f (m$1$2) (m$2$1) /\
    ring_mul f (ring_sub f b (m$1$1)) (ring_sub f b (m$2$2)) =
    ring_mul f (m$1$2) (m$2$1)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `a = ring_1 f /\ b = ring_1 (f:A ring)` MP_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `a:A`]
        RING_MATRIX_2_EIGENVECTOR);
      MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `b:A`]
        RING_MATRIX_2_EIGENVECTOR)] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    STRIP_TAC THEN CONJ_TAC THEN RING_TAC]);;

let GENERAL_LINEAR_GROUP_2_CHAR_POWER_ORDER = prove
 (`!k (m:A^2^2) e.
        field k /\ prime(ring_char k) /\
        m IN group_carrier(general_linear_group k) /\
        group_pow (general_linear_group k) m (ring_char k EXP e) =
        ring_matrix_1 k
        ==> ring_add k (m$1$1) (m$2$2) = ring_add k (ring_1 k) (ring_1 k) /\
            ring_matrix_det k m = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN `h:A->A#num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL
   [`l:(A#num)ring`; `ring_matrix_map (h:A->A#num) (m:A^2^2)`; `e:num`]
   GENERAL_LINEAR_GROUP_2_CHAR_POWER_ORDER_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:(A#num)ring`; `h:A->A#num`]
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_MESON_TAC[];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ASSUME `(m:A^2^2) IN group_carrier(general_linear_group k)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAP; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2;
               ARITH] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:(A#num)ring`; `h:A->A#num`; `m:A^2^2`]
    (INST_TYPE [`:2`,`:N`] RING_MATRIX_DET_MAP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_add l ((h:A->A#num)((m:A^2^2)$1$1)) (h (m$2$2)) =
    h (ring_add k (m$1$1) (m$2$2)) /\
    ring_add l (ring_1 l) (ring_1 l) = h (ring_add k (ring_1 k) (ring_1 k)) /\
    ring_1 l = h (ring_1 k)`
  (fun th -> REWRITE_TAC[th]) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_monomorphism]) THEN
  ASM_MESON_TAC[RING_ADD; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* p-subgroups of GL_2 in characteristic p, the start of the GL              *)
(* normalization. An element of GL_2(k) with trace 2 and determinant 1 has   *)
(* a nonzero fixed vector, and all its eigenvalues are 1. An element other   *)
(* than 1 that fixes two vectors fixes only their common line. So if P <=    *)
(* GL_2(k) has order p^e, where p is the characteristic of k, then a         *)
(* non-identity element z of the centre of P (PGROUP_NONTRIVIAL_CENTRE)      *)
(* fixes a unique line, every element of P preserves it, and P fixes a       *)
(* nonzero vector.                                                           *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_2_EIGENVALUE = prove
 (`!f (m:A^2^2) v x.
        field f /\ ring_matrix f m /\ x IN ring_carrier f /\
        ring_vector f v /\ ~(v = lambda i. ring_0 f) /\
        ring_matrix_vector_mul f m v = (lambda i. ring_mul f x (v$i))
        ==> ring_mul f (ring_sub f x (m$1$1)) (ring_sub f x (m$2$2)) =
            ring_mul f (m$1$2) (m$2$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2]) THEN
  UNDISCH_TAC
   `ring_matrix_vector_mul f (m:A^2^2) v = (lambda i. ring_mul f x (v$i))` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RING_VECTOR_2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f (ring_mul f (ring_sub f x ((m:A^2^2)$1$1))
                                       (ring_sub f x (m$2$2)))
                           (ring_mul f (m$1$2) (m$2$1)))
               ((v:A^2)$1) = ring_0 f /\
    ring_mul f (ring_sub f (ring_mul f (ring_sub f x (m$1$1))
                                       (ring_sub f x (m$2$2)))
                           (ring_mul f (m$1$2) (m$2$1)))
               (v$2) = ring_0 f`
  MP_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f x ((m:A^2^2)$1$1)) (ring_sub f x (m$2$2))
    IN ring_carrier f /\
    ring_mul f (m$1$2) (m$2$1) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  UNDISCH_TAC `~(v:A^2 = lambda i. ring_0 f)` THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
               RING_SUB_EQ_0] THEN
  CONV_TAC TAUT);;

let GENERAL_LINEAR_GROUP_2_UNIPOTENT = prove
 (`!f (m:A^2^2).
        field f /\ m IN group_carrier(general_linear_group f) /\
        ring_add f (m$1$1) (m$2$2) = ring_add f (ring_1 f) (ring_1 f) /\
        ring_matrix_det f m = ring_1 f
        ==> (?v. ring_vector f v /\ ~(v = lambda i. ring_0 f) /\
                 ring_matrix_vector_mul f m v = v) /\
            (!v x. x IN ring_carrier f /\ ring_vector f v /\
                   ~(v = lambda i. ring_0 f) /\
                   ring_matrix_vector_mul f m v =
                   (lambda i. ring_mul f x (v$i))
                   ==> x = ring_1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(m:A^2^2) IN group_carrier(general_linear_group f)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN
   `ring_matrix_det f (m:A^2^2) =
    ring_sub f (ring_mul f (m$1$1) (m$2$2)) (ring_mul f (m$1$2) (m$2$1))`
  SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `ring_1 f:A`]
      RING_MATRIX_2_EIGENVECTOR) THEN
    ASM_REWRITE_TAC[RING_1] THEN ANTS_TAC THENL [RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A^2` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_vector f (v:A^2)` THEN
    SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; RING_MUL_LID];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `m:A^2^2`; `v:A^2`; `x:A`]
      RING_MATRIX_2_EIGENVALUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_matrix_vector_mul f (m:A^2^2) v =
      (lambda i. ring_mul f x (v$i))` THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `ring_mul f (ring_sub f x (ring_1 f)) (ring_sub f x (ring_1 f)) =
      ring_0 (f:A ring)`
    MP_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
                 RING_1; RING_SUB_EQ_0]]);;

let GENERAL_LINEAR_GROUP_2_FIXED_VECTORS = prove
 (`!f (m:A^2^2) v w.
        field f /\ m IN group_carrier(general_linear_group f) /\
        ~(m = ring_matrix_1 f) /\
        ring_vector f v /\ ~(v = lambda i. ring_0 f) /\
        ring_matrix_vector_mul f m v = v /\
        ring_vector f w /\ ring_matrix_vector_mul f m w = w
        ==> ?c. c IN ring_carrier f /\ w = lambda i. ring_mul f c (v$i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_VECTOR_2_CROSS_EQ THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `ring_mul f ((w:A^2)$1) ((v:A^2)$2) = ring_mul f (w$2) (v$1)` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(m:A^2^2 = ring_matrix_1 f)` THEN REWRITE_TAC[] THEN
  MP_TAC(ASSUME `(m:A^2^2) IN group_carrier(general_linear_group f)`) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  MP_TAC(ISPECL [`f:A ring`; `v:A^2`] RING_VECTOR_2) THEN
  MP_TAC(ISPECL [`f:A ring`; `w:A^2`] RING_VECTOR_2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ring_matrix_vector_mul f (m:A^2^2) v = v` THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2_EQ]) THEN
  UNDISCH_TAC `ring_matrix_vector_mul f (m:A^2^2) w = w` THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2_EQ]) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `d = ring_sub f (ring_mul f ((w:A^2)$1) ((v:A^2)$2))
                   (ring_mul f (w$2) (v$1))` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f /\ ~(d = ring_0 f)` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f ((m:A^2^2)$1$1) (ring_1 f)) d = ring_0 f /\
    ring_mul f (m$1$2) d = ring_0 f /\
    ring_mul f (m$2$1) d = ring_0 f /\
    ring_mul f (ring_sub f (m$2$2) (ring_1 f)) d = ring_0 f`
  MP_TAC THENL [EXPAND_TAC "d" THEN REPEAT CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
               RING_1; RING_SUB_EQ_0] THEN
  STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MATRIX_1_COMPONENT; ARITH] THEN
  ASM_REWRITE_TAC[]);;

let GENERAL_LINEAR_GROUP_2_PGROUP_FIXED_VECTOR = prove
 (`!k (P:A^2^2->bool) e.
        field k /\ prime(ring_char k) /\
        P subgroup_of general_linear_group k /\
        P HAS_SIZE (ring_char k EXP e)
        ==> ?v. ring_vector k v /\ ~(v = lambda i. ring_0 k) /\
                !m. m IN P ==> ring_matrix_vector_mul k m v = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN
   `!m:A^2^2. m IN P
              ==> group_pow (general_linear_group k) m (ring_char k EXP e) =
                  ring_matrix_1 k`
  (LABEL_TAC "o") THENL
   [X_GEN_TAC `m:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (general_linear_group k) (P:A^2^2->bool)`;
      `m:A^2^2`] GROUP_POW_GROUP_ORDER) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED;
                    CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:A^2^2. m IN P
              ==> m IN group_carrier(general_linear_group k) /\
                  ring_add k (m$1$1) (m$2$2) =
                  ring_add k (ring_1 k) (ring_1 k) /\
                  ring_matrix_det k m = ring_1 k`
  (LABEL_TAC "u") THENL
   [X_GEN_TAC `m:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(m:A^2^2) IN group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CHAR_POWER_ORDER THEN
    EXISTS_TAC `e:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `e = 0` THENL
   [EXISTS_TAC `(lambda i. if i = 1 then ring_1 k else ring_0 k):A^2` THEN
    SUBGOAL_THEN
     `ring_vector k ((lambda i. if i = 1 then ring_1 k else ring_0 k):A^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_VECTOR_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0; RING_1];
      ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_VECTOR_2_EQ] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      X_GEN_TAC `m:A^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `m = ring_matrix_1 (k:A ring):A^2^2` SUBST1_TAC THENL
       [USE_THEN "o" (MP_TAC o C MP (ASSUME `(m:A^2^2) IN P`) o
                      SPEC `m:A^2^2`) THEN
        ASM_REWRITE_TAC[EXP] THEN
        USE_THEN "u" (MP_TAC o CONJUNCT1 o C MP (ASSUME `(m:A^2^2) IN P`) o
                      SPEC `m:A^2^2`) THEN
        SIMP_TAC[GROUP_POW_1];
        ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (general_linear_group k) (P:A^2^2->bool)`;
    `ring_char(k:A ring)`; `e:num`] PGROUP_NONTRIVIAL_CENTRE) THEN
  ASM_REWRITE_TAC[PSUBSET_ALT; IN_SING; group_centralizer; IN_ELIM_THM;
                  CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A^2^2` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  USE_THEN "u" (MP_TAC o C MP (ASSUME `(z:A^2^2) IN P`) o SPEC `z:A^2^2`) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A^2^2`] GENERAL_LINEAR_GROUP_2_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC `v:A^2` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:A^2^2` THEN DISCH_TAC THEN
  USE_THEN "u" (MP_TAC o C MP (ASSUME `(m:A^2^2) IN P`) o SPEC `m:A^2^2`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix k (z:A^2^2) /\ ring_matrix k (m:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A^2^2`; `v:A^2`;
                 `ring_matrix_vector_mul k (m:A^2^2) v`]
    GENERAL_LINEAR_GROUP_2_FIXED_VECTORS) THEN
  ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `ring_matrix_mul k (z:A^2^2) m = ring_matrix_mul k m z`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`] GENERAL_LINEAR_GROUP_2_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A^2`; `c:A`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ring_vector k (v:A^2)` THEN
  SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Conjugating a p-subgroup into the upper unitriangular group. If the first *)
(* column of g in GL_2(k) is a nonzero vector v, and m in GL_2(k) has        *)
(* determinant 1 and fixes v, then g^-1 m g is upper unitriangular: m g = g  *)
(* [1,t;0,1] for some t, with [1,t;0,1] = ring_matrix_transvection k 1 2 t.  *)
(* With the common fixed vector of the previous section, one g works for all *)
(* of a subgroup P of order p^e.                                             *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_2_PGROUP_UNIPOTENT = prove
 (`!k (P:A^2^2->bool) e m.
        field k /\ prime(ring_char k) /\
        P subgroup_of general_linear_group k /\
        P HAS_SIZE (ring_char k EXP e) /\ m IN P
        ==> m IN group_carrier(general_linear_group k) /\
            ring_add k (m$1$1) (m$2$2) = ring_add k (ring_1 k) (ring_1 k) /\
            ring_matrix_det k m = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(m:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CHAR_POWER_ORDER THEN
  EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (general_linear_group k) (P:A^2^2->bool)`;
    `m:A^2^2`] GROUP_POW_GROUP_ORDER) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
  ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED;
                  CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP]);;

let GENERAL_LINEAR_GROUP_2_FIXED_VECTOR_CONJ = prove
 (`!f (v:A^2).
        field f /\ ring_vector f v /\ ~(v = lambda i. ring_0 f)
        ==> ?g. g IN group_carrier(general_linear_group f) /\
                !m. m IN group_carrier(general_linear_group f) /\
                    ring_matrix_det f m = ring_1 f /\
                    ring_matrix_vector_mul f m v = v
                    ==> ?t. t IN ring_carrier f /\
                            ring_matrix_mul f m g =
                            ring_matrix_mul f g
                              (ring_matrix_transvection f 1 2 t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:A. ring_matrix_transvection f 1 2 t:A^2^2 =
          ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2]) THEN
  SUBGOAL_THEN
   `?b d. b IN ring_carrier f /\ d IN ring_carrier f /\
          ~(ring_sub f (ring_mul f ((v:A^2)$1) d) (ring_mul f b (v$2)) =
            ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(v:A^2)$1 = ring_0 f` THENL
     [MAP_EVERY EXISTS_TAC [`ring_1 f:A`; `ring_0 f:A`];
      MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `ring_1 f:A`]] THEN
    UNDISCH_TAC `~(v:A^2 = lambda i. ring_0 f)` THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0;
                 RING_1; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
                 RING_MUL_RID; RING_SUB_LZERO; RING_SUB_RZERO;
                 RING_NEG_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_sub f (ring_mul f ((v:A^2)$1) d) (ring_mul f b (v$2))` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f (c:A) IN ring_carrier f /\
    ring_mul f c (ring_inv f c) = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 ((v:A^2)$1) b (v$2) d:A^2^2` THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT] THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:A`; `q:A`; `r:A`; `s:A`] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_matrix_det f (ring_mat2 p q r s:A^2^2) = ring_1 f` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
  UNDISCH_TAC `ring_matrix_vector_mul f (ring_mat2 p q r s:A^2^2) v = v` THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2_EQ]) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2; RING_MATRIX_MAT2;
               RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `t = ring_mul f
         (ring_sub f
           (ring_mul f d (ring_add f (ring_mul f p b) (ring_mul f q d)))
           (ring_mul f b (ring_add f (ring_mul f r b) (ring_mul f s d))))
         (ring_inv (f:A ring) c)` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REPEAT(FIRST [MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_SUB;
                  MATCH_MP_TAC RING_ADD; CONJ_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `t:A` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let GENERAL_LINEAR_GROUP_2_PGROUP_CONJ_TRANSVECTIONS = prove
 (`!k (P:A^2^2->bool) e.
        field k /\ prime(ring_char k) /\
        P subgroup_of general_linear_group k /\
        P HAS_SIZE (ring_char k EXP e)
        ==> ?g. g IN group_carrier(general_linear_group k) /\
                !m. m IN P
                    ==> ?t. t IN ring_carrier k /\
                            ring_matrix_mul k m g =
                            ring_matrix_mul k g
                              (ring_matrix_transvection k 1 2 t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A^2^2->bool`; `e:num`]
    GENERAL_LINEAR_GROUP_2_PGROUP_FIXED_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A^2`]
    GENERAL_LINEAR_GROUP_2_FIXED_VECTOR_CONJ) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:A^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:A^2^2` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A^2^2->bool`; `e:num`; `m:A^2^2`]
    GENERAL_LINEAR_GROUP_2_PGROUP_UNIPOTENT) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Dickson's lemma, the count (Dickson, Linear Groups, section 251). Let G   *)
(* <= SL_2(k) be finite with an element outside the upper triangular         *)
(* subgroup B of G, let P be the upper unitriangular elements of G, and C    *)
(* the set of (1,1) entries of B. The conjugates of P by elements outside B  *)
(* are disjoint off the identity, and their non-identity elements have trace *)
(* 2 and lie outside B. Counting the elements of trace 2 outside B both      *)
(* ways: if each right coset of B other than B has at most c of them, then   *)
(* |P| <= c + 1, and if |P| = c + 1 each of these cosets has exactly c (the  *)
(* abstract GROUP_CONJUGATES_COSET_COUNT and _EQ; in matrix form             *)
(* DICKSON_TRACE_TWO_COSETS). A coset has at most |C| elements of trace 2,   *)
(* so |P| <= |C| + 1 (DICKSON_UPPER_UNIPOTENT_COUNT).                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONJUGATES_COSET_COUNT = prove
 (`!G B P (X:A->bool) c.
        FINITE(group_carrier G) /\ B subgroup_of G /\ P subgroup_of G /\
        ~(B = group_carrier G) /\ X SUBSET group_carrier G DIFF B /\
        (!h x. h IN group_carrier G DIFF B /\ x IN P DELETE group_id G
               ==> group_mul G h (group_mul G x (group_inv G h)) IN X) /\
        (!h h' x x'.
            h IN group_carrier G /\ h' IN group_carrier G /\
            x IN P DELETE group_id G /\ x' IN P /\
            group_mul G h (group_mul G x (group_inv G h)) =
            group_mul G h' (group_mul G x' (group_inv G h'))
            ==> group_mul G (group_inv G h) h' IN B) /\
        (!g. g IN group_carrier G DIFF B
             ==> CARD(X INTER right_coset G B g) <= c)
        ==> CARD P <= c + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `B SUBSET group_carrier G /\ P SUBSET group_carrier G /\
    FINITE(B:A->bool) /\ FINITE(P:A->bool) /\ FINITE(X:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; subgroup_of; SUBSET_DIFF; SUBSET_TRANS];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = {right_coset G B x |x| x IN group_carrier G} DELETE (B:A->bool)` THEN
  SUBGOAL_THEN
   `FINITE(R:(A->bool)->bool) /\
    (CARD R + 1) * CARD(B:A->bool) = CARD(group_carrier G:A->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    SUBGOAL_THEN
     `(B:A->bool) IN {right_coset G B x |x| x IN group_carrier G} /\
      FINITE {right_coset G B x |x| x IN group_carrier G}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_ID; RIGHT_COSET_ID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN
    MP_TAC(ISPECL [`G:A group`; `B:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 + 1 = (n:num)`) THEN
    ASM_MESON_TAC[CARD_EQ_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(X:A->bool) <= CARD(R:(A->bool)->bool) * c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(UNIONS {X INTER t | t IN (R:(A->bool)->bool)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        EXISTS_TAC `right_coset G B (x:A)` THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G /\ ~(x IN B)`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "R" THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM; IN_INTER] THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; IN_RIGHT_COSET_SELF] THEN
        ASM_MESON_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `X:A->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[]];
      MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
      EXPAND_TAC "R" THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `t:A->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC)
        ASSUME_TAC) THEN
      ASM_SIMP_TAC[FINITE_INTER] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_DIFF] THEN ASM_MESON_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {(h,x) | h IN group_carrier G DIFF B /\ x IN P DELETE group_id G}
    <= CARD(X:A->bool) * CARD(B:A->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(UNIONS
       {{(h,x) | h IN group_carrier G DIFF B /\ x IN P DELETE group_id G /\
                 group_mul G h (group_mul G x (group_inv G h)) = y} |
        y IN (X:A->bool)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; UNIONS_GSPEC] THEN
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
        REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [`h:A`; `x:A`] THEN STRIP_TAC THEN
        EXISTS_TAC `group_mul G h (group_mul G x (group_inv G h)):A` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`h:A`; `x:A`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{(h,x) | h IN group_carrier G DIFF B /\
                   x IN P DELETE (group_id G:A)}` THEN
        ASM_SIMP_TAC[FINITE_PRODUCT; FINITE_DIFF; FINITE_DELETE] THEN
        REWRITE_TAC[SUBSET; FORALL_PAIR_THM; UNIONS_GSPEC] THEN
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
        REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `{(h,x) | h IN group_carrier G DIFF B /\ x IN P DELETE group_id G /\
                 group_mul G h (group_mul G x (group_inv G h)) = y} =
        {}:A#A->bool` THEN
      ASM_REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; LE_0] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      REWRITE_TAC[EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `h0:A` (X_CHOOSE_THEN `x0:A`
        STRIP_ASSUME_TAC)) THEN
      MATCH_MP_TAC(MESON[CARD_SUBSET; FINITE_SUBSET; LE_TRANS]
       `!t:A#A->bool. s SUBSET t /\ FINITE t /\ CARD t <= n
            ==> FINITE s /\ CARD s <= n`) THEN
      EXISTS_TAC
       `IMAGE (\b. group_mul G h0 b,
                   group_mul G (group_inv G (group_mul G h0 b))
                     (group_mul G y (group_mul G h0 b)))
              (B:A->bool)` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN
      REWRITE_TAC[IN_ELIM_PAIR_THM; IN_IMAGE] THEN
      MAP_EVERY X_GEN_TAC [`h:A`; `x:A`] THEN STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF; IN_DELETE]) THEN
      EXISTS_TAC `group_mul G (group_inv G h0) h:A` THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[PAIR_EQ] THEN
        SUBGOAL_THEN
         `group_mul G h0 (group_mul G (group_inv G h0) h) = (h:A)`
        SUBST1_TAC THENL [GROUP_TAC; REWRITE_TAC[]] THEN
        SUBGOAL_THEN `y = group_mul G h (group_mul G x (group_inv G h)):A`
        SUBST1_TAC THENL [ASM_REWRITE_TAC[]; GROUP_TAC];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`x0:A`; `x:A`] THEN
        ASM_REWRITE_TAC[IN_DELETE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_id G:A) IN P /\ ~(CARD(B:A->bool) = 0) /\
    CARD(B:A->bool) < CARD(group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of];
      ASM_SMT_TAC[subgroup_of; NOT_IN_EMPTY];
      MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_PRODUCT; FINITE_DIFF; FINITE_DELETE; CARD_DIFF;
               CARD_DELETE] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              rand(concl th) = `CARD(group_carrier G:A->bool)`)) THEN
  UNDISCH_TAC `CARD(X:A->bool) <= CARD(R:(A->bool)->bool) * c` THEN
  UNDISCH_TAC
   `CARD(B:A->bool) < (CARD(R:(A->bool)->bool) + 1) * CARD(B:A->bool)` THEN
  UNDISCH_TAC `~(CARD(B:A->bool) = 0)` THEN
  MAP_EVERY SPEC_TAC
   [`CARD(X:A->bool)`,`x:num`; `CARD(P:A->bool)`,`p:num`;
    `CARD(B:A->bool)`,`n:num`; `CARD(R:(A->bool)->bool)`,`r:num`] THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(r = 0:num)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `n < (0 + 1) * (n:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `((r + 1) * n - n) * (p - 1) <= x * (n:num)` THEN
  REWRITE_TAC[ARITH_RULE `(r + 1) * n - n = r * (n:num)`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(r * n) * (p - 1) <= (r * n) * (c:num)` MP_TAC THENL
   [TRANS_TAC LE_TRANS `x * (n:num)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `(r * n) * c = (r * c) * (n:num)`] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL];
    ASM_REWRITE_TAC[LE_MULT_LCANCEL; MULT_EQ_0] THEN ARITH_TAC]);;

let GROUP_CONJUGATES_COSET_COUNT_EQ = prove
 (`!G B P (X:A->bool) c.
        FINITE(group_carrier G) /\ B subgroup_of G /\ P subgroup_of G /\
        ~(B = group_carrier G) /\ X SUBSET group_carrier G DIFF B /\
        (!h x. h IN group_carrier G DIFF B /\ x IN P DELETE group_id G
               ==> group_mul G h (group_mul G x (group_inv G h)) IN X) /\
        (!h h' x x'.
            h IN group_carrier G /\ h' IN group_carrier G /\
            x IN P DELETE group_id G /\ x' IN P /\
            group_mul G h (group_mul G x (group_inv G h)) =
            group_mul G h' (group_mul G x' (group_inv G h'))
            ==> group_mul G (group_inv G h) h' IN B) /\
        (!g. g IN group_carrier G DIFF B
             ==> CARD(X INTER right_coset G B g) <= c)
        ==> CARD P <= c + 1 /\
            (CARD P = c + 1
             ==> !g. g IN group_carrier G DIFF B
                     ==> CARD(X INTER right_coset G B g) = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `B:A->bool`; `P:A->bool`; `X:A->bool`;
                   `c:num`] GROUP_CONJUGATES_COSET_COUNT) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP
   (ARITH_RULE `(p:num) = c + 1 ==> c = p - 1`)) THEN
  SUBGOAL_THEN
   `B SUBSET group_carrier G /\ P SUBSET group_carrier G /\
    FINITE(B:A->bool) /\ FINITE(P:A->bool) /\ FINITE(X:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; subgroup_of; SUBSET_DIFF; SUBSET_TRANS];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = {right_coset G B x |x| x IN group_carrier G} DELETE (B:A->bool)` THEN
  SUBGOAL_THEN
   `FINITE(R:(A->bool)->bool) /\
    (CARD R + 1) * CARD(B:A->bool) = CARD(group_carrier G:A->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    SUBGOAL_THEN
     `(B:A->bool) IN {right_coset G B x |x| x IN group_carrier G} /\
      FINITE {right_coset G B x |x| x IN group_carrier G}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_ID; RIGHT_COSET_ID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN
    MP_TAC(ISPECL [`G:A group`; `B:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 + 1 = (n:num)`) THEN
    ASM_MESON_TAC[CARD_EQ_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  X_GEN_TAC `g0:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b /\ ~(a < b) ==> a = b:num`) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `(right_coset G B g0:A->bool) IN R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF]) THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(X:A->bool) <=
    CARD((X:A->bool) INTER right_coset G B g0) +
    (CARD(R:(A->bool)->bool) - 1) * (CARD(P:A->bool) - 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD((X INTER right_coset G B g0) UNION
           UNIONS {X INTER t | t IN (R:(A->bool)->bool) DELETE
                                     right_coset G B g0})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        ASM_CASES_TAC `(x:A) IN right_coset G B g0` THEN
        ASM_REWRITE_TAC[IN_INTER] THEN
        EXISTS_TAC `right_coset G B (x:A)` THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G /\ ~(x IN B)`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "R" THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; IN_RIGHT_COSET_SELF] THEN
        ASM_SMT_TAC[IN_RIGHT_COSET_SELF];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `X:A->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[]];
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC
       `CARD((X:A->bool) INTER right_coset G B g0) +
        CARD(UNIONS {X INTER t | t IN (R:(A->bool)->bool) DELETE
                                       right_coset G B g0})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_UNION_LE THEN ASM_SIMP_TAC[FINITE_INTER] THEN
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `X:A->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        REWRITE_TAC[LE_ADD_LCANCEL]] THEN
      MATCH_MP_TAC CARD_UNIONS_LE THEN
      ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE] THEN
      EXPAND_TAC "R" THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `t:A->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) ASSUME_TAC)
       ASSUME_TAC) THEN
      ASM_SIMP_TAC[FINITE_INTER] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_DIFF] THEN ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {(h,x) | h IN group_carrier G DIFF B /\ x IN P DELETE group_id G}
    <= CARD(X:A->bool) * CARD(B:A->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(UNIONS
       {{(h,x) | h IN group_carrier G DIFF B /\ x IN P DELETE group_id G /\
                 group_mul G h (group_mul G x (group_inv G h)) = y} |
        y IN (X:A->bool)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; UNIONS_GSPEC] THEN
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
        REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [`h:A`; `x:A`] THEN STRIP_TAC THEN
        EXISTS_TAC `group_mul G h (group_mul G x (group_inv G h)):A` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`h:A`; `x:A`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{(h,x) | h IN group_carrier G DIFF B /\
                   x IN P DELETE (group_id G:A)}` THEN
        ASM_SIMP_TAC[FINITE_PRODUCT; FINITE_DIFF; FINITE_DELETE] THEN
        REWRITE_TAC[SUBSET; FORALL_PAIR_THM; UNIONS_GSPEC] THEN
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
        REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `{(h,x) | h IN group_carrier G DIFF B /\ x IN P DELETE group_id G /\
                 group_mul G h (group_mul G x (group_inv G h)) = y} =
        {}:A#A->bool` THEN
      ASM_REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; LE_0] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      REWRITE_TAC[EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `h0:A` (X_CHOOSE_THEN `x0:A`
        STRIP_ASSUME_TAC)) THEN
      MATCH_MP_TAC(MESON[CARD_SUBSET; FINITE_SUBSET; LE_TRANS]
       `!t:A#A->bool. s SUBSET t /\ FINITE t /\ CARD t <= n
            ==> FINITE s /\ CARD s <= n`) THEN
      EXISTS_TAC
       `IMAGE (\b. group_mul G h0 b,
                   group_mul G (group_inv G (group_mul G h0 b))
                     (group_mul G y (group_mul G h0 b)))
              (B:A->bool)` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN
      REWRITE_TAC[IN_ELIM_PAIR_THM; IN_IMAGE] THEN
      MAP_EVERY X_GEN_TAC [`h:A`; `x:A`] THEN STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF; IN_DELETE]) THEN
      EXISTS_TAC `group_mul G (group_inv G h0) h:A` THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[PAIR_EQ] THEN
        SUBGOAL_THEN
         `group_mul G h0 (group_mul G (group_inv G h0) h) = (h:A)`
        SUBST1_TAC THENL [GROUP_TAC; REWRITE_TAC[]] THEN
        SUBGOAL_THEN `y = group_mul G h (group_mul G x (group_inv G h)):A`
        SUBST1_TAC THENL [ASM_REWRITE_TAC[]; GROUP_TAC];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`x0:A`; `x:A`] THEN
        ASM_REWRITE_TAC[IN_DELETE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_id G:A) IN P /\ ~(CARD(B:A->bool) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ASM_SMT_TAC[subgroup_of; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_PRODUCT; FINITE_DIFF; FINITE_DELETE; CARD_DIFF;
               CARD_DELETE] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              rand(concl th) = `CARD(group_carrier G:A->bool)`)) THEN
  UNDISCH_TAC
   `CARD(X:A->bool) <=
    CARD((X:A->bool) INTER right_coset G B g0) +
    (CARD(R:(A->bool)->bool) - 1) * (CARD(P:A->bool) - 1)` THEN
  UNDISCH_TAC
   `CARD((X:A->bool) INTER right_coset G B g0) < CARD(P:A->bool) - 1` THEN
  UNDISCH_TAC `~(CARD(B:A->bool) = 0)` THEN
  SUBGOAL_THEN `~(CARD(R:(A->bool)->bool) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY SPEC_TAC
   [`CARD((X:A->bool) INTER right_coset G B g0)`,`y:num`;
    `CARD(X:A->bool)`,`x:num`; `CARD(P:A->bool)`,`p:num`;
    `CARD(B:A->bool)`,`n:num`; `CARD(R:(A->bool)->bool)`,`r:num`] THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `((r + 1) * n - n) * (p - 1) <= x * (n:num)` THEN
  REWRITE_TAC[ARITH_RULE `(r + 1) * n - n = r * (n:num)`] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `(r * n) * q = (r * q) * (n:num)`] THEN
  ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
  UNDISCH_TAC `x <= y + (r - 1) * (p - 1:num)` THEN
  UNDISCH_TAC `y < p - 1:num` THEN
  UNDISCH_TAC `~(r = 0:num)` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `r * (p - 1) = (r - 1) * (p - 1) + (p - 1:num)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(r = 0:num)` THEN SPEC_TAC(`r:num`,`r:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ARITH_TAC]);;

let SPECIAL_LINEAR_GROUP_MAT2_CONJ_UPPER = prove
 (`!k a b c d t:A.
        ring_mat2 a b c d IN group_carrier(special_linear_group k) /\
        t IN ring_carrier k
        ==> ring_matrix_mul k (ring_mat2 a b c d)
             (ring_matrix_mul k (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
               (ring_matrix_inv k (ring_mat2 a b c d))) =
            ring_mat2 (ring_sub k (ring_1 k) (ring_mul k (ring_mul k a c) t))
                      (ring_mul k (ring_mul k a a) t)
                      (ring_neg k (ring_mul k (ring_mul k c c) t))
                      (ring_add k (ring_1 k) (ring_mul k (ring_mul k a c) t))`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
      (ring_mat2 d (ring_neg k b) (ring_neg k c) a) =
    ring_mat2 (ring_sub k d (ring_mul k t c))
              (ring_add k (ring_neg k b) (ring_mul k t a))
              (ring_neg k c) (a:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_1; RING_0; RING_NEG] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_1; RING_0; RING_NEG; RING_SUB;
               RING_ADD; RING_MUL] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let SPECIAL_LINEAR_GROUP_MAT2_CONJ_UPPER_EQ = prove
 (`!k a b c d t t':A.
        field k /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k) /\
        t IN ring_carrier k /\ t' IN ring_carrier k /\ ~(t = ring_0 k) /\
        ring_matrix_mul k (ring_mat2 a b c d)
         (ring_matrix_mul k (ring_mat2 (ring_1 k) t' (ring_0 k) (ring_1 k))
           (ring_matrix_inv k (ring_mat2 a b c d))) =
        ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k)
        ==> c = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_matrix_mul k (ring_mat2 a b c d)
     (ring_matrix_mul k (ring_mat2 (ring_1 k) t' (ring_0 k) (ring_1 k))
       (ring_matrix_inv k (ring_mat2 a b c d))) =
    ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 (k:A ring))` THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_MAT2_CONJ_UPPER; RING_MAT2_EQ] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(t' = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul k (ring_mul k a a) (ring_0 k) = (t:A)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_neg k (ring_mul k (ring_mul k c c) t') = ring_0 (k:A ring)` THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

let SPECIAL_LINEAR_GROUP_MAT2_UPPER_TRACE_INJ = prove
 (`!k b l d b' l' d' p q r s:A.
        field k /\
        ring_mat2 b l (ring_0 k) d IN group_carrier(special_linear_group k) /\
        ring_mat2 b' l' (ring_0 k) d'
        IN group_carrier(special_linear_group k) /\
        ring_mat2 p q r s IN group_carrier(special_linear_group k) /\
        b = b' /\ ~(r = ring_0 k) /\
        ring_add k
          ((ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
                              (ring_mat2 p q r s))$1$1)
          ((ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
                              (ring_mat2 p q r s))$2$2) =
        ring_add k
          ((ring_matrix_mul k (ring_mat2 b' l' (ring_0 k) d')
                              (ring_mat2 p q r s))$1$1)
          ((ring_matrix_mul k (ring_mat2 b' l' (ring_0 k) d')
                              (ring_mat2 p q r s))$2$2)
        ==> ring_mat2 b l (ring_0 k) d = ring_mat2 b' l' (ring_0 k) d'`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `b:A = b'`)) THEN
  UNDISCH_TAC
   `ring_add k
     ((ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
                         (ring_mat2 p q r s))$1$1)
     ((ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
                         (ring_mat2 p q r s))$2$2) =
    ring_add k
     ((ring_matrix_mul k (ring_mat2 b l' (ring_0 k) d')
                         (ring_mat2 p q r s))$1$1)
     ((ring_matrix_mul k (ring_mat2 b l' (ring_0 k) d')
                         (ring_mat2 p q r (s:A)))$2$2)` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_COMPONENT;
               RING_MAT2_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d:A = d'` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `b:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `ring_sub k (ring_mul k (ring_0 k) d) (ring_mul k l (ring_0 k)) =
        ring_1 (k:A ring)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_RZERO;
                   RING_0] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      UNDISCH_TAC `ring_add k (ring_add k (ring_mul k b p)
                    (ring_mul k l r))
                   (ring_add k (ring_mul k (ring_0 k) q)
                    (ring_mul k d s)) =
                   ring_add k (ring_add k (ring_mul k b p) (ring_mul k l' r))
                   (ring_add k (ring_mul k (ring_0 k) q)
                    (ring_mul k d' (s:A)))` THEN
      DISCH_THEN(K ALL_TAC) THEN RING_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `r:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN RING_TAC);;

let DICKSON_TRACE_TWO_COSET_INTER = prove
 (`!k (G:A^2^2->bool) w.
        G subgroup_of special_linear_group k /\ w IN G
        ==> {g | g IN G /\ ~(g$2$1 = ring_0 k) /\
                 ring_add k (g$1$1) (g$2$2) =
                 ring_add k (ring_1 k) (ring_1 k)} INTER
            right_coset (subgroup_generated (special_linear_group k) G)
                        {g | g IN G /\ g$2$1 = ring_0 k} w =
            {y | y IN G /\ ~(y$2$1 = ring_0 k) /\
                 ring_add k (y$1$1) (y$2$2) =
                 ring_add k (ring_1 k) (ring_1 k) /\
                 (ring_matrix_mul k y (ring_matrix_inv k w))$2$1 = ring_0 k}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group k) G) =
    (G:A^2^2->bool) /\
    group_inv(subgroup_generated (special_linear_group k) G) =
    ring_matrix_inv k /\
    group_mul(subgroup_generated (special_linear_group k) G) =
    ring_matrix_mul k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SPECIAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `y:A^2^2` THEN
  ASM_CASES_TAC `(y:A^2^2) IN G` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group k) (G:A^2^2->bool)`;
    `{g:A^2^2 | g IN G /\ g$2$1 = ring_0 k}`; `y:A^2^2`; `w:A^2^2`]
   IN_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k y (ring_matrix_inv k w) IN (G:A^2^2->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[GSYM CONJ_ASSOC]]);;

let DICKSON_TRACE_TWO_COSETS = prove
 (`!k (G:A^2^2->bool) c.
        field k /\ G subgroup_of special_linear_group k /\ FINITE G /\
        (?g. g IN G /\ ~(g$2$1 = ring_0 k)) /\
        (!g. g IN G /\ ~(g$2$1 = ring_0 k)
             ==> CARD {y | y IN G /\ ~(y$2$1 = ring_0 k) /\
                           ring_add k (y$1$1) (y$2$2) =
                           ring_add k (ring_1 k) (ring_1 k) /\
                           (ring_matrix_mul k y (ring_matrix_inv k g))$2$1 =
                           ring_0 k} <= c)
        ==> CARD {t | t IN ring_carrier k /\
                      ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G}
            <= c + 1 /\
            (CARD {t | t IN ring_carrier k /\
                       ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G} =
             c + 1
             ==> !g. g IN G /\ ~(g$2$1 = ring_0 k)
                     ==> CARD {y | y IN G /\ ~(y$2$1 = ring_0 k) /\
                                   ring_add k (y$1$1) (y$2$2) =
                                   ring_add k (ring_1 k) (ring_1 k) /\
                                   (ring_matrix_mul k y
                                     (ring_matrix_inv k g))$2$1 =
                                   ring_0 k} = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "bnd" o check (is_forall o concl)) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group k) G) =
    (G:A^2^2->bool) /\
    group_id(subgroup_generated (special_linear_group k) G) =
    ring_matrix_1 k /\
    group_inv(subgroup_generated (special_linear_group k) G) =
    ring_matrix_inv k /\
    group_mul(subgroup_generated (special_linear_group k) G) =
    ring_matrix_mul k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SPECIAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d:A. ring_mat2 a b c d IN G
                ==> a IN ring_carrier k /\ b IN ring_carrier k /\
                    c IN ring_carrier k /\ d IN ring_carrier k /\
                    ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k`
  (LABEL_TAC "mem") THENL
   [REWRITE_TAC[GSYM IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "one")
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group k) (G:A^2^2->bool)`;
    `{g:A^2^2 | g IN G /\ g$2$1 = ring_0 k}`;
    `{g:A^2^2 | g IN G /\ g$2$1 = ring_0 k /\ g$1$1 = ring_1 k}`;
    `{g:A^2^2 | g IN G /\ ~(g$2$1 = ring_0 k) /\
                ring_add k (g$1$1) (g$2$2) =
                ring_add k (ring_1 k) (ring_1 k)}`;
    `c:num`]
   GROUP_CONJUGATES_COSET_COUNT_EQ) THEN
  ASM_REWRITE_TAC[subgroup_of] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_DIFF; IN_DELETE] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      ASM_REWRITE_TAC[RING_MATRIX_1_MAT2];
      REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT];
      REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "mem" (MP_TAC o SPECL [`a:A`; `b:A`; `ring_0 k:A`; `d:A`]) THEN
      ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_MAT2_COMPONENT; RING_NEG_0];
      REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
      MAP_EVERY X_GEN_TAC
       [`a:A`; `b:A`; `c:A`; `d:A`; `a':A`; `b':A`; `c':A`; `d':A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `ring_mat2 a b (ring_0 k) d IN (G:A^2^2->bool)`))) THEN
      USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `ring_mat2 a' b' (ring_0 k) d' IN (G:A^2^2->bool)`))) THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN RING_TAC;
      SIMP_TAC[];
      ASM_REWRITE_TAC[RING_MATRIX_1_MAT2];
      REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT];
      REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT];
      REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `ring_mat2 (ring_1 k) b (ring_0 k) d IN (G:A^2^2->bool)`))) THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_MAT2_COMPONENT;
                   RING_NEG_0] THEN
      RING_TAC;
      REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
      MAP_EVERY X_GEN_TAC
       [`a:A`; `b:A`; `c:A`; `d:A`; `a':A`; `b':A`; `c':A`; `d':A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST_ALL_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST_ALL_TAC))) THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `ring_mat2 (ring_1 k) b (ring_0 k) d IN (G:A^2^2->bool)`))) THEN
      USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME
         `ring_mat2 (ring_1 k) b' (ring_0 k) d' IN (G:A^2^2->bool)`))) THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
      REPEAT CONJ_TAC THEN RING_TAC;
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `g:A^2^2`) THEN ASM_REWRITE_TAC[];
      SIMP_TAC[];
      REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT; RING_MATRIX_1_MAT2;
                  RING_MAT2_EQ] THEN
      MAP_EVERY X_GEN_TAC
       [`a:A`; `b:A`; `c:A`; `d:A`; `a':A`; `t:A`; `c':A`; `d':A`] THEN
      DISCH_THEN STRIP_ASSUME_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
      USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `ring_mat2 a b c d IN (G:A^2^2->bool)`))) THEN
      USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `ring_mat2 (ring_1 k) t (ring_0 k) d' IN (G:A^2^2->bool)`))) THEN
      DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
      SUBGOAL_THEN `d' = ring_1 (k:A ring)` SUBST_ALL_TAC THENL
       [RING_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(c = ring_0 (k:A ring)) /\ ~(t = ring_0 k)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REPEAT(FIRST [USE_THEN "mul" MATCH_MP_TAC; USE_THEN "inv" MATCH_MP_TAC;
                      CONJ_TAC]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:A`; `t:A`]
        SPECIAL_LINEAR_GROUP_MAT2_CONJ_UPPER) THEN
      ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RING_MAT2_COMPONENT] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        RING_TAC];
      MAP_EVERY X_GEN_TAC [`h:A^2^2`; `h':A^2^2`; `x:A^2^2`; `x':A^2^2`] THEN
      DISCH_THEN STRIP_ASSUME_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul k (ring_matrix_inv k h) h' IN (G:A^2^2->bool)`
      ASSUME_TAC THENL
       [USE_THEN "mul" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `!y:A^2^2. y IN G /\ y$2$1 = ring_0 k /\ y$1$1 = ring_1 k
                  ==> y$1$2 IN ring_carrier k /\
                      y = ring_mat2 (ring_1 k) (y$1$2) (ring_0 k) (ring_1 k)`
      ASSUME_TAC THENL
       [X_GEN_TAC `y:A^2^2` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_mat2 (ring_1 k) ((y:A^2^2)$1$2) (ring_0 k) (y$2$2) = y`
        ASSUME_TAC THENL
         [GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mat2 (ring_1 k) ((y:A^2^2)$1$2) (ring_0 k) (y$2$2) IN G`
        ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th (ASSUME
         `ring_mat2 (ring_1 k) ((y:A^2^2)$1$2) (ring_0 k) (y$2$2) IN G`))) THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `(y:A^2^2)$2$2 = ring_1 k` ASSUME_TAC THENL
         [UNDISCH_TAC
           `ring_sub k (ring_mul k (ring_1 k) ((y:A^2^2)$2$2))
                       (ring_mul k (y$1$2) (ring_0 k)) = ring_1 k` THEN
          SIMP_TAC[RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
                   ASSUME `(y:A^2^2)$2$2 IN ring_carrier k`;
                   ASSUME `(y:A^2^2)$1$2 IN ring_carrier k`];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul k (ring_matrix_mul k (ring_matrix_inv k h) h')
         (ring_matrix_mul k x'
           (ring_matrix_inv k (ring_matrix_mul k (ring_matrix_inv k h) h'))) =
        (x:A^2^2)`
      MP_TAC THENL
       [UNDISCH_TAC
         `ring_matrix_mul k h (ring_matrix_mul k x (ring_matrix_inv k h)) =
          ring_matrix_mul k h' (ring_matrix_mul k x'
            (ring_matrix_inv k (h':A^2^2)))` THEN
        SUBGOAL_THEN
         `(h:A^2^2) IN
          group_carrier(subgroup_generated (special_linear_group k) G) /\
          (h':A^2^2) IN
           group_carrier(subgroup_generated (special_linear_group k) G) /\
          (x:A^2^2) IN
           group_carrier(subgroup_generated (special_linear_group k) G) /\
          (x':A^2^2) IN
           group_carrier(subgroup_generated (special_linear_group k) G)`
        MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[GSYM(ASSUME
         `group_mul (subgroup_generated (special_linear_group k)
                      (G:A^2^2->bool)) = ring_matrix_mul k`);
                    GSYM(ASSUME
         `group_inv (subgroup_generated (special_linear_group k)
                      (G:A^2^2->bool)) = ring_matrix_inv k`)] THEN
        SPEC_TAC(`subgroup_generated (special_linear_group k) (G:A^2^2->bool)`,
                 `H:(A^2^2)group`) THEN
        GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS
         `group_mul H (group_inv H h)
           (group_mul H (group_mul H h' (group_mul H x' (group_inv H h')))
             (h:A^2^2))` THEN
        CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN GROUP_TAC;
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:A^2^2`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x':A^2^2`) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `t' = (x':A^2^2)$1$2` THEN ABBREV_TAC `t = (x:A^2^2)$1$2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)) THEN
      SUBGOAL_THEN `~(t = ring_0 (k:A ring))` ASSUME_TAC THENL
       [UNDISCH_TAC `~(x = ring_matrix_1 (k:A ring):A^2^2)` THEN
        ASM_REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ];
        ALL_TAC] THEN
      ABBREV_TAC `m = ring_matrix_mul k (ring_matrix_inv k h) (h':A^2^2)` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`;
                     `(m:A^2^2)$2$1`; `(m:A^2^2)$2$2`; `t:A`; `t':A`]
        SPECIAL_LINEAR_GROUP_MAT2_CONJ_UPPER_EQ) THEN
      REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subgroup_of; SUBSET];
      REWRITE_TAC[TAUT `p /\ ~(p /\ q) <=> p /\ ~q`] THEN
      X_GEN_TAC `w:A^2^2` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `w:A^2^2`]
        DICKSON_TRACE_TWO_COSET_INTER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "bnd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `CARD {t | t IN ring_carrier k /\
                ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G} =
      CARD {g:A^2^2 | g IN G /\ g$2$1 = ring_0 k /\ g$1$1 = ring_1 k}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `CARD(IMAGE (\t:A. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
                   {t | t IN ring_carrier k /\
                        ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G})`
      THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
        REWRITE_TAC[IN_ELIM_THM; RING_MAT2_EQ] THEN CONJ_TAC THENL
         [MESON_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{t | ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN
                         (G:A^2^2->bool)}` THEN
        CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
        MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[RING_MAT2_EQ];
        AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `y:A^2^2` THEN EQ_TAC THENL
         [STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT]; ALL_TAC] THEN
        STRIP_TAC THEN EXISTS_TAC `(y:A^2^2)$1$2` THEN
        SUBGOAL_THEN
         `ring_mat2 (ring_1 k) ((y:A^2^2)$1$2) (ring_0 k) (y$2$2) IN G`
        ASSUME_TAC THENL
         [SUBGOAL_THEN
           `ring_mat2 (ring_1 k) ((y:A^2^2)$1$2) (ring_0 k) (y$2$2) = y`
          SUBST1_TAC THENL
           [GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
            ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th (ASSUME
         `ring_mat2 (ring_1 k) ((y:A^2^2)$1$2) (ring_0 k) (y$2$2) IN G`))) THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `(y:A^2^2)$2$2 = ring_1 k` ASSUME_TAC THENL
         [UNDISCH_TAC
           `ring_sub k (ring_mul k (ring_1 k) ((y:A^2^2)$2$2))
                       (ring_mul k (y$1$2) (ring_0 k)) = ring_1 k` THEN
          SIMP_TAC[RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
                   ASSUME `(y:A^2^2)$2$2 IN ring_carrier k`;
                   ASSUME `(y:A^2^2)$1$2 IN ring_carrier k`];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `y = ring_mat2 (ring_1 k) ((y:A^2^2)$1$2) (ring_0 k) (ring_1 k)`
        ASSUME_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `w:A^2^2` THEN
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(w:A^2^2) IN G` THEN
    ASM_SIMP_TAC[DICKSON_TRACE_TWO_COSET_INTER]]);;

let DICKSON_UPPER_UNIPOTENT_COUNT = prove
 (`!k (G:A^2^2->bool).
        field k /\ G subgroup_of special_linear_group k /\ FINITE G /\
        (?g. g IN G /\ ~(g$2$1 = ring_0 k))
        ==> CARD {t | t IN ring_carrier k /\
                      ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G}
            <= CARD {g$1$1 |g| g IN G /\ g$2$1 = ring_0 k} + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group k) G) =
    (G:A^2^2->bool) /\
    group_id(subgroup_generated (special_linear_group k) G) =
    ring_matrix_1 k /\
    group_inv(subgroup_generated (special_linear_group k) G) =
    ring_matrix_inv k /\
    group_mul(subgroup_generated (special_linear_group k) G) =
    ring_matrix_mul k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SPECIAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d:A. ring_mat2 a b c d IN G
                ==> a IN ring_carrier k /\ b IN ring_carrier k /\
                    c IN ring_carrier k /\ d IN ring_carrier k /\
                    ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k`
  (LABEL_TAC "mem") THENL
   [REWRITE_TAC[GSYM IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    ASM_MESON_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "one")
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`;
                 `CARD {g$1$1 |g| g IN G /\ (g:A^2^2)$2$1 = ring_0 k}`]
    DICKSON_TRACE_TWO_COSETS) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `g:A^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:A^2^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `w:A^2^2`]
    DICKSON_TRACE_TWO_COSET_INTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC
   `X = {g:A^2^2 | g IN G /\ ~(g$2$1 = ring_0 k) /\
                   ring_add k (g$1$1) (g$2$2) =
                   ring_add k (ring_1 k) (ring_1 k)}` THEN
  ABBREV_TAC `B = {g:A^2^2 | g IN G /\ g$2$1 = ring_0 k}` THEN
  ABBREV_TAC `C = {g$1$1 |g| g IN G /\ (g:A^2^2)$2$1 = ring_0 k}` THEN
  SUBGOAL_THEN
   `!y:A^2^2. y IN X INTER
              right_coset (subgroup_generated (special_linear_group k) G)
                          B w
              <=> y IN G /\ ~(y$2$1 = ring_0 k) /\
                  ring_add k (y$1$1) (y$2$2) =
                  ring_add k (ring_1 k) (ring_1 k) /\
                  ring_matrix_mul k y (ring_matrix_inv k w) IN G /\
                  (ring_matrix_mul k y (ring_matrix_inv k w))$2$1 =
                  ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A^2^2` THEN EXPAND_TAC "X" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(y:A^2^2) IN G` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group k) (G:A^2^2->bool)`;
      `B:A^2^2->bool`; `y:A^2^2`; `w:A^2^2`] IN_RIGHT_COSET) THEN
    EXPAND_TAC "B" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [EXPAND_TAC "B" THEN SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(C:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\g:A^2^2. g$1$1) G` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN EXPAND_TAC "C" THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = X INTER right_coset (subgroup_generated (special_linear_group k) G)
                            B (w:A^2^2)` THEN
  SUBGOAL_THEN `FINITE(S:A^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `G:A^2^2->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A^2^2. y IN G
              ==> ring_matrix_mul k
                    (ring_matrix_mul k y (ring_matrix_inv k w)) w = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:A^2^2) IN group_carrier(subgroup_generated (special_linear_group k)
                                   G) /\
      (w:A^2^2) IN group_carrier(subgroup_generated (special_linear_group k)
                                   G)`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM(ASSUME
     `group_mul (subgroup_generated (special_linear_group k)
                  (G:A^2^2->bool)) = ring_matrix_mul k`);
                GSYM(ASSUME
     `group_inv (subgroup_generated (special_linear_group k)
                  (G:A^2^2->bool)) = ring_matrix_inv k`)] THEN
    SPEC_TAC(`subgroup_generated (special_linear_group k) (G:A^2^2->bool)`,
             `H:(A^2^2)group`) THEN
    GEN_TAC THEN STRIP_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD(IMAGE (\y:A^2^2. (ring_matrix_mul k y (ring_matrix_inv k w))$1$1)
               S)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`y1:A^2^2`; `y2:A^2^2`] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y1:A^2^2`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `y2:A^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `b1 = ring_matrix_mul k (y1:A^2^2) (ring_matrix_inv k w)` THEN
    ABBREV_TAC
     `b2 = ring_matrix_mul k (y2:A^2^2) (ring_matrix_inv k w)` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `b1:A^2^2 = b2` (fun th -> ASM_SMT_TAC[th]) THEN
    SUBGOAL_THEN
     `b1 = ring_mat2 ((b1:A^2^2)$1$1) (b1$1$2) (ring_0 k) (b1$2$2) /\
      b2 = ring_mat2 ((b2:A^2^2)$1$1) (b2$1$2) (ring_0 k) (b2$2$2) /\
      w = ring_mat2 ((w:A^2^2)$1$1) (w$1$2) (w$2$1) (w$2$2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(b1:A^2^2)$1$1`; `(b1:A^2^2)$1$2`; `(b1:A^2^2)$2$2`;
      `(b2:A^2^2)$1$1`; `(b2:A^2^2)$1$2`; `(b2:A^2^2)$2$2`;
      `(w:A^2^2)$1$1`; `(w:A^2^2)$1$2`; `(w:A^2^2)$2$1`; `(w:A^2^2)$2$2`]
     SPECIAL_LINEAR_GROUP_MAT2_UPPER_TRACE_INJ) THEN
    REWRITE_TAC[GSYM(ASSUME
     `b1 = ring_mat2 ((b1:A^2^2)$1$1) (b1$1$2) (ring_0 k) (b1$2$2)`);
                GSYM(ASSUME
     `b2 = ring_mat2 ((b2:A^2^2)$1$1) (b2$1$2) (ring_0 k) (b2$2$2)`);
                GSYM(ASSUME
     `w = ring_mat2 ((w:A^2^2)$1$1) (w$1$2) (w$2$1) (w$2$2)`)] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET];
      ASM_SMT_TAC[subgroup_of; SUBSET];
      ASM_SMT_TAC[subgroup_of; SUBSET];
      SUBGOAL_THEN
       `ring_matrix_mul k (b1:A^2^2) w = (y1:A^2^2) /\
        ring_matrix_mul k (b2:A^2^2) w = (y2:A^2^2)`
      (fun th -> REWRITE_TAC[th]) THENL
       [MAP_EVERY EXPAND_TAC ["b1"; "b2"] THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]]];
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
    EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_matrix_mul k (y:A^2^2) (ring_matrix_inv k w)` THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Dickson's lemma, the upper entries form a field. Let A be the set of t    *)
(* with [1,t;0,1] in G, which contains 1, and M the multiplier ring {x | x A *)
(* <= A}, a finite subring of the field k inside A, hence a subfield.        *)
(* Conjugating [1,t;0,1] by an upper triangular b in G gives [1,b11^2        *)
(* t;0,1], so b11^2 is in M; squaring is at most 2-to-1, so the count of the *)
(* previous section gives |A| <= 2(|M| - 1) + 1. If A were larger than M, x  *)
(* + y a0 (a0 in A - M) would embed M x M in A. So A = M is a finite         *)
(* subfield of k (Dickson, Linear Groups, section 251).                      *)
(* ------------------------------------------------------------------------- *)

let FIELD_SQUARE_ROOTS_CARD_LE_2 = prove
 (`!k y:A.
        field k
        ==> FINITE {x | x IN ring_carrier k /\ ring_mul k x x = y} /\
            CARD {x | x IN ring_carrier k /\ ring_mul k x x = y} <= 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `{x:A | x IN ring_carrier k /\ ring_mul k x x = y} = {}` THEN
  ASM_REWRITE_TAC[CARD_CLAUSES; FINITE_EMPTY; ARITH] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[CARD_SUBSET; FINITE_SUBSET; LE_TRANS]
   `!t:A->bool. s SUBSET t /\ FINITE t /\ CARD t <= n
                ==> FINITE s /\ CARD s <= n`) THEN
  EXISTS_TAC `{x0:A, ring_neg k x0}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k x x0) (ring_add k x x0) = ring_0 (k:A ring)`
    MP_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_ADD; RING_SUB_EQ_0] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN RING_TAC;
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; NOT_IN_EMPTY] THEN
    COND_CASES_TAC THEN ARITH_TAC]);;

let SPECIAL_LINEAR_GROUP_MAT2_UPPER_CONJ = prove
 (`!k b l d t:A.
        ring_mat2 b l (ring_0 k) d IN group_carrier(special_linear_group k) /\
        t IN ring_carrier k
        ==> ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
             (ring_matrix_mul k (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
               (ring_matrix_inv k (ring_mat2 b l (ring_0 k) d))) =
            ring_mat2 (ring_1 k) (ring_mul k (ring_mul k b b) t)
                      (ring_0 k) (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`; `l:A`; `ring_0 k:A`; `d:A`; `t:A`]
    SPECIAL_LINEAR_GROUP_MAT2_CONJ_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL; RING_0; RING_1;
               RING_SUB_RZERO; RING_ADD_RZERO; RING_NEG_0]);;

let DICKSON_UPPER_SUBFIELD = prove
 (`!k (G:A^2^2->bool).
        field k /\ G subgroup_of special_linear_group k /\ FINITE G /\
        ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k) IN G /\
        (?g. g IN G /\ ~(g$2$1 = ring_0 k))
        ==> FINITE {t | t IN ring_carrier k /\
                        ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G} /\
            {t | t IN ring_carrier k /\
                 ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G}
            subfield_of k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`]
    DICKSON_UPPER_UNIPOTENT_COUNT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d:A. ring_mat2 a b c d IN G
                ==> a IN ring_carrier k /\ b IN ring_carrier k /\
                    c IN ring_carrier k /\ d IN ring_carrier k /\
                    ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k`
  (LABEL_TAC "mem") THENL
   [REWRITE_TAC[GSYM IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    ASM_MESON_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "one")
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  ABBREV_TAC
   `A = {t | t IN ring_carrier k /\
             ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k)
             IN (G:A^2^2->bool)}` THEN
  ABBREV_TAC `C = {g$1$1 |g| g IN G /\ (g:A^2^2)$2$1 = ring_0 k}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `A SUBSET ring_carrier k /\ ring_0 k IN A /\ ring_1 (k:A ring) IN A /\
    (!s t. s IN A /\ t IN A ==> ring_add k s t IN A) /\
    (!t. t IN A ==> ring_neg k t IN A)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_1] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_1 k) (ring_add k (s:A) t) (ring_0 k) (ring_1 k) =
        ring_matrix_mul k (ring_mat2 (ring_1 k) s (ring_0 k) (ring_1 k))
                          (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN RING_TAC;
        USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_1 k) (ring_neg k (t:A)) (ring_0 k) (ring_1 k) =
        ring_matrix_inv k (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_0; RING_1; RING_MAT2_EQ;
                     RING_NEG_0] THEN
        RING_TAC;
        USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(A:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{t | ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN
           (G:A^2^2->bool)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[RING_MAT2_EQ];
      SET_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `M = {x | x IN ring_carrier k /\
             !a. a IN A ==> ring_mul k x a IN (A:A->bool)}` THEN
  SUBGOAL_THEN
   `M SUBSET (A:A->bool) /\ M subring_of k /\
    (!x. x IN M ==> ring_inv k x IN M)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[subring_of] THEN REPEAT CONJ_TAC THEN
    EXPAND_TAC "M" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THENL
     [ASM_SMT_TAC[RING_MUL_RID; SUBSET];
      SET_TAC[];
      REWRITE_TAC[RING_0] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]];
      REWRITE_TAC[RING_1] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[RING_MUL_LID]];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LNEG];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_RDISTRIB];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      ASM_CASES_TAC `x = ring_0 (k:A ring)` THENL
       [ASM_REWRITE_TAC[RING_INV_0; RING_0] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
         [ASM SET_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `IMAGE (ring_mul k x) A = (A:A->bool)` MP_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `x:A`] THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV; RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN C
          ==> b IN ring_carrier k /\ ~(b = ring_0 k) /\ ring_mul k b b IN M`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `b:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `h:A^2^2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 ((h:A^2^2)$1$1) (h$1$2) (ring_0 k) (h$2$2) = h`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 ((h:A^2^2)$1$1) (h$1$2) (ring_0 k) (h$2$2) IN G`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mem" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `ring_mat2 ((h:A^2^2)$1$1) (h$1$2) (ring_0 k) (h$2$2) IN G`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `ring_sub k (ring_mul k (ring_0 k) ((h:A^2^2)$2$2))
                   (ring_mul k (h$1$2) (ring_0 k)) = ring_1 k` THEN
      SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_RZERO; RING_0;
               ASSUME `(h:A^2^2)$2$2 IN ring_carrier k`;
               ASSUME `(h:A^2^2)$1$2 IN ring_carrier k`] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    EXPAND_TAC "M" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `a:A` THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `(h:A^2^2)$1$1`; `(h:A^2^2)$1$2`;
                   `ring_0 k:A`; `(h:A^2^2)$2$2`; `a:A`]
      SPECIAL_LINEAR_GROUP_MAT2_CONJ_UPPER) THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL; RING_0; RING_1;
                 RING_SUB_RZERO; RING_ADD_RZERO; RING_NEG_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST [USE_THEN "mul" MATCH_MP_TAC; USE_THEN "inv" MATCH_MP_TAC;
                  CONJ_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(M:A->bool) /\ ring_0 k IN M /\ ring_1 k IN M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(C:A->bool) <= 2 * CARD(M DELETE ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(UNIONS {{x | x IN ring_carrier k /\ ring_mul k x x = q} |q|
                   q IN M DELETE ring_0 (k:A ring)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_DELETE] THEN
        X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        EXISTS_TAC `ring_mul k b b:A` THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
        REWRITE_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE;
                     FIELD_SQUARE_ROOTS_CARD_LE_2]];
      ONCE_REWRITE_TAC[MULT_SYM] THEN MATCH_MP_TAC CARD_UNIONS_LE THEN
      ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; FIELD_SQUARE_ROOTS_CARD_LE_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `A:A->bool = M` SUBST1_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a0:A. a0 IN A /\ ~(a0 IN M)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `M SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `CARD(M:A->bool) * CARD M <= CARD(A:A->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC
       `CARD(IMAGE (\p. ring_add k (FST p) (ring_mul k (SND p) a0))
                   {(x:A,y:A) | x IN M /\ y IN M})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC EQ_IMP_LE THEN ASM_SIMP_TAC[GSYM CARD_PRODUCT] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
        ASM_SIMP_TAC[FINITE_PRODUCT] THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `x':A`; `y':A`] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         `(x:A) IN ring_carrier k /\ y IN ring_carrier k /\
          x' IN ring_carrier k /\ y' IN ring_carrier k /\
          a0 IN ring_carrier k`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_CASES_TAC `y:A = y'` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_ADD_RCANCEL_IMP THEN
          EXISTS_TAC `k:A ring` THEN
          EXISTS_TAC `ring_mul k (y':A) a0` THEN
          ASM_SIMP_TAC[RING_MUL];
          ALL_TAC] THEN
        UNDISCH_TAC `~((a0:A) IN M)` THEN
        MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
        SUBGOAL_THEN
         `(a0:A) = ring_mul k (ring_sub k x' x) (ring_inv k (ring_sub k y y'))`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `ring_sub k y y':A`] FIELD_MUL_RINV) THEN
          ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_TAC THEN
          MP_TAC(RING_RULE
           `ring_add k x (ring_mul k y a0) =
            ring_add k x' (ring_mul k y' (a0:A))
            ==> ring_mul k (ring_sub k y y') (ring_inv k (ring_sub k y y')) =
                ring_1 k
                ==> a0 = ring_mul k (ring_sub k x' x)
                                    (ring_inv k (ring_sub k y y'))`) THEN
          ASM_SIMP_TAC[RING_INV; RING_SUB];
          ALL_TAC] THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
        SUBGOAL_THEN
         `!u v:A. u IN M /\ v IN M ==> ring_sub k u v IN M`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_sub]; ALL_TAC] THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                    IN_ELIM_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (term_match [] `!s t:A. s IN A /\ t IN A ==> ring_add k s t IN A`)
              (concl th))) THEN
        CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `(y:A) IN M` THEN EXPAND_TAC "M" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `2 <= CARD(M:A->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD {ring_0 k:A, ring_1 k}` THEN
      CONJ_TAC THENL
       [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
        ASM_SIMP_TAC[FIELD_NONTRIVIAL; ARITH] THEN ARITH_TAC;
        MATCH_MP_TAC CARD_SUBSET THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `CARD(C:A->bool) <= 2 * CARD(M DELETE ring_0 (k:A ring))` THEN
    ASM_SIMP_TAC[CARD_DELETE] THEN
    SUBGOAL_THEN `2 * CARD(M:A->bool) <= CARD M * CARD M` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `CARD(M:A->bool) * CARD M <= CARD(A:A->bool)` THEN
    UNDISCH_TAC `CARD(A:A->bool) <= CARD(C:A->bool) + 1` THEN
    UNDISCH_TAC `2 <= CARD(M:A->bool)` THEN ARITH_TAC;
    MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Normalizing the Borel subgroup. Let G <= SL_2(k) be finite with [1,1;0,1] *)
(* in G, an element outside the upper triangular group, and at least 4       *)
(* elements in the field F = {t | [1,t;0,1] in G}. There is b0 in G, upper   *)
(* triangular, with b0_11^2 <> 1; let w be its second fixed point, b0_12 /   *)
(* (b0_22 - b0_11). For every upper triangular b in G, the commutator of b   *)
(* and b0 is [1,s1;0,1] with s1 in F, and this puts [1,w;0,1] diag(b11,b22)  *)
(* [1,-w;0,1] = b [1,-s;0,1] in G for some s in F. So after conjugating by   *)
(* [1,w;0,1] the upper triangular part of G is the product of its diagonal   *)
(* part and its unipotent part.                                              *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_MAT2_UPPER_COMMUTATOR = prove
 (`!k b l d b0 l0 d0:A.
        ring_mat2 b l (ring_0 k) d IN group_carrier(special_linear_group k) /\
        ring_mat2 b0 l0 (ring_0 k) d0
        IN group_carrier(special_linear_group k)
        ==> ring_matrix_mul k
             (ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
                                (ring_mat2 b0 l0 (ring_0 k) d0))
             (ring_matrix_mul k
               (ring_matrix_inv k (ring_mat2 b l (ring_0 k) d))
               (ring_matrix_inv k (ring_mat2 b0 l0 (ring_0 k) d0))) =
            ring_mat2 (ring_1 k)
              (ring_mul k (ring_mul k b b0)
                 (ring_add k (ring_mul k l0 (ring_sub k b d))
                             (ring_mul k l (ring_sub k d0 b0))))
              (ring_0 k) (ring_1 k)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
                      (ring_mat2 b0 l0 (ring_0 k) d0) =
    ring_mat2 (ring_mul k b b0)
              (ring_add k (ring_mul k b l0) (ring_mul k l d0))
              (ring_0 k) (ring_mul k d (d0:A)) /\
    ring_matrix_mul k
     (ring_mat2 d (ring_neg k l) (ring_neg k (ring_0 k)) b)
     (ring_mat2 d0 (ring_neg k l0) (ring_neg k (ring_0 k)) b0) =
    ring_mat2 (ring_mul k d d0)
              (ring_neg k (ring_add k (ring_mul k d l0) (ring_mul k l b0)))
              (ring_0 k) (ring_mul k b b0)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_NEG; RING_0] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k b b0 IN ring_carrier k /\
    ring_add k (ring_mul k b l0) (ring_mul k l d0) IN ring_carrier k /\
    ring_mul k d d0 IN ring_carrier k /\
    ring_neg k (ring_add k (ring_mul k d l0) (ring_mul k l b0)) IN
    ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let SPECIAL_LINEAR_GROUP_MAT2_UPPER_SHIFT = prove
 (`!k b l d w s:A.
        b IN ring_carrier k /\ l IN ring_carrier k /\ d IN ring_carrier k /\
        w IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k b d = ring_1 k /\
        ring_mul k b s = ring_add k l (ring_mul k w (ring_sub k b d))
        ==> ring_matrix_mul k (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k))
             (ring_matrix_mul k (ring_mat2 b (ring_0 k) (ring_0 k) d)
               (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k) (ring_1 k))) =
            ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
             (ring_mat2 (ring_1 k) (ring_neg k s) (ring_0 k) (ring_1 k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul k (ring_mat2 b (ring_0 k) (ring_0 k) d)
      (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k) (ring_1 k)) =
    ring_mat2 b (ring_neg k (ring_mul k b w)) (ring_0 k) (d:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_NEG; RING_0; RING_1] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg k (ring_mul k b w) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_NEG; RING_0; RING_1] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let DICKSON_BOREL_NORMALIZE = prove
 (`!k (G:A^2^2->bool).
        field k /\ G subgroup_of special_linear_group k /\ FINITE G /\
        ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k) IN G /\
        (?g. g IN G /\ ~(g$2$1 = ring_0 k)) /\
        4 <= CARD {t | t IN ring_carrier k /\
                       ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G}
        ==> ?w. w IN ring_carrier k /\
                !b. b IN G /\ b$2$1 = ring_0 k
                    ==> ring_matrix_mul k
                         (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k))
                         (ring_matrix_mul k
                           (ring_mat2 (b$1$1) (ring_0 k) (ring_0 k) (b$2$2))
                           (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k)
                                      (ring_1 k))) IN G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`]
    DICKSON_UPPER_UNIPOTENT_COUNT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`] DICKSON_UPPER_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d:A. ring_mat2 a b c d IN G
                ==> a IN ring_carrier k /\ b IN ring_carrier k /\
                    c IN ring_carrier k /\ d IN ring_carrier k /\
                    ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k`
  (LABEL_TAC "mem") THENL
   [REWRITE_TAC[GSYM IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "one")
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  ABBREV_TAC
   `A = {t | t IN ring_carrier k /\
             ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k)
             IN (G:A^2^2->bool)}` THEN
  ABBREV_TAC `C = {g$1$1 |g| g IN G /\ (g:A^2^2)$2$1 = ring_0 k}` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN G
              ==> ring_mat2 (x$1$1) (x$1$2) (x$2$1) (x$2$2) = x /\
                  x$1$1 IN ring_carrier k /\ x$1$2 IN ring_carrier k /\
                  x$2$1 IN ring_carrier k /\ x$2$2 IN ring_carrier k /\
                  ring_sub k (ring_mul k (x$1$1) (x$2$2))
                             (ring_mul k (x$1$2) (x$2$1)) = ring_1 k`
  (LABEL_TAC "ent") THENL
   [X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
    USE_THEN "mem" MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A^2^2 t. b IN G /\ b$2$1 = ring_0 k /\ t IN A
                ==> ring_mul k (ring_mul k (b$1$1) (b$1$1)) t IN A`
  (LABEL_TAC "sq") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "ent" (MP_TAC o C MATCH_MP (ASSUME `(b:A^2^2) IN G`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(t:A) IN A` THEN EXPAND_TAC "A" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `(b:A^2^2)$1$1`; `(b:A^2^2)$1$2`;
                   `(b:A^2^2)$2$2`; `t:A`]
      SPECIAL_LINEAR_GROUP_MAT2_UPPER_CONJ) THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST [USE_THEN "mul" MATCH_MP_TAC; USE_THEN "inv" MATCH_MP_TAC;
                  CONJ_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b0:A^2^2. b0 IN G /\ b0$2$1 = ring_0 k /\
               ~(ring_mul k (b0$1$1) (b0$1$1) = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
    PURE_REWRITE_TAC[NOT_EXISTS_THM;
                     TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(C:A->bool) SUBSET
      {x | x IN ring_carrier k /\ ring_mul k x x = ring_1 k}`
    ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `y:A` THEN
      DISCH_THEN(X_CHOOSE_THEN `h:A^2^2` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "ent" (MP_TAC o C MATCH_MP (ASSUME `(h:A^2^2) IN G`)) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`]
      FIELD_SQUARE_ROOTS_CARD_LE_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `CARD(C:A->bool) <= 2` MP_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC
       `CARD {x | x IN ring_carrier k /\
                  ring_mul k x x = ring_1 (k:A ring)}` THEN
      ASM_SIMP_TAC[CARD_SUBSET];
      UNDISCH_TAC `CARD(A:A->bool) <= CARD(C:A->bool) + 1` THEN
      UNDISCH_TAC `4 <= CARD(A:A->bool)` THEN ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "ent" (MP_TAC o C MATCH_MP (ASSUME `(b0:A^2^2) IN G`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k ((b0:A^2^2)$1$1) (b0$2$2) = ring_1 k`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sub k (ring_mul k ((b0:A^2^2)$1$1) (b0$2$2))
                 (ring_mul k (b0$1$2) (ring_0 k)) = ring_1 k` THEN
    SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
             ASSUME `(b0:A^2^2)$1$1 IN ring_carrier k`;
             ASSUME `(b0:A^2^2)$1$2 IN ring_carrier k`;
             ASSUME `(b0:A^2^2)$2$2 IN ring_carrier k`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k ((b0:A^2^2)$2$2) (b0$1$1) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul k ((b0:A^2^2)$1$1) (b0$1$1) = ring_1 k)` THEN
    UNDISCH_TAC `ring_mul k ((b0:A^2^2)$1$1) (b0$2$2) = ring_1 k` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((b0:A^2^2)$1$2)
              (ring_inv k (ring_sub k (b0$2$2) (b0$1$1))) IN ring_carrier k /\
    ring_mul k (ring_mul k ((b0:A^2^2)$1$2)
                           (ring_inv k (ring_sub k (b0$2$2) (b0$1$1))))
               (ring_sub k (b0$2$2) (b0$1$1)) = b0$1$2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUB] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_SUB; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = ring_mul k ((b0:A^2^2)$1$2)
                   (ring_inv k (ring_sub k (b0$2$2) (b0$1$1)))` THEN
  EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:A^2^2` THEN STRIP_TAC THEN
  USE_THEN "ent" (MP_TAC o C MATCH_MP (ASSUME `(b:A^2^2) IN G`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k ((b:A^2^2)$1$1) (b$2$2) = ring_1 k`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sub k (ring_mul k ((b:A^2^2)$1$1) (b$2$2))
                 (ring_mul k (b$1$2) (ring_0 k)) = ring_1 k` THEN
    SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
             ASSUME `(b:A^2^2)$1$1 IN ring_carrier k`;
             ASSUME `(b:A^2^2)$1$2 IN ring_carrier k`;
             ASSUME `(b:A^2^2)$2$2 IN ring_carrier k`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k ((b:A^2^2)$1$1) ((b0:A^2^2)$1$1))
      (ring_add k (ring_mul k (b0$1$2) (ring_sub k (b$1$1) (b$2$2)))
                  (ring_mul k (b$1$2) (ring_sub k (b0$2$2) (b0$1$1)))) IN A`
  ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [REPEAT(FIRST [MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_ADD;
                    MATCH_MP_TAC RING_SUB; CONJ_TAC]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(b:A^2^2)$1$1`; `(b:A^2^2)$1$2`;
                   `(b:A^2^2)$2$2`; `(b0:A^2^2)$1$1`; `(b0:A^2^2)$1$2`;
                   `(b0:A^2^2)$2$2`]
      SPECIAL_LINEAR_GROUP_MAT2_UPPER_COMMUTATOR) THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST [USE_THEN "mul" MATCH_MP_TAC; USE_THEN "inv" MATCH_MP_TAC;
                  CONJ_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `s1 = ring_mul k (ring_mul k ((b:A^2^2)$1$1) ((b0:A^2^2)$1$1))
          (ring_add k (ring_mul k (b0$1$2) (ring_sub k (b$1$1) (b$2$2)))
                      (ring_mul k (b$1$2) (ring_sub k (b0$2$2) (b0$1$1))))` THEN
  SUBGOAL_THEN
   `ring_mul k ((b:A^2^2)$1$1) (b$1$1) IN A /\
    ring_mul k ((b0:A^2^2)$1$1) (b0$1$1) IN A`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k (ring_mul k ((b:A^2^2)$1$1) (b$1$1)) (ring_1 k) IN A`
      MP_TAC THENL
       [USE_THEN "sq" MATCH_MP_TAC THEN ASM_SMT_TAC[IN_SUBFIELD_1];
        ASM_SIMP_TAC[RING_MUL_RID; RING_MUL]];
      SUBGOAL_THEN
       `ring_mul k (ring_mul k ((b0:A^2^2)$1$1) (b0$1$1)) (ring_1 k) IN A`
      MP_TAC THENL
       [USE_THEN "sq" MATCH_MP_TAC THEN ASM_SMT_TAC[IN_SUBFIELD_1];
        ASM_SIMP_TAC[RING_MUL_RID; RING_MUL]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) && rhs(concl th) = `s1:A`)) THEN
  SUBGOAL_THEN `~((b:A^2^2)$1$1 = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul k ((b:A^2^2)$1$1) (b$2$2) = ring_1 k` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_1 k) (ring_mul k ((b0:A^2^2)$1$1) (b0$1$1)) =
      ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_MUL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(b:A^2^2)$1$1`; `(b:A^2^2)$1$2`;
                 `(b:A^2^2)$2$2`; `w:A`;
                 `ring_mul k
                   (ring_mul k
                     (ring_mul k (ring_mul k ((b:A^2^2)$1$1)
                                             ((b0:A^2^2)$1$1))
                       (ring_add k
                         (ring_mul k (b0$1$2) (ring_sub k (b$1$1) (b$2$2)))
                         (ring_mul k (b$1$2)
                           (ring_sub k (b0$2$2) (b0$1$1)))))
                     (ring_inv k (ring_mul k (b$1$1) (b$1$1))))
                   (ring_inv k (ring_sub k (ring_1 k)
                                  (ring_mul k (b0$1$1) (b0$1$1))))`]
    SPECIAL_LINEAR_GROUP_MAT2_UPPER_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT(FIRST [MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_ADD;
                    MATCH_MP_TAC RING_SUB; MATCH_MP_TAC RING_INV;
                    MATCH_ACCEPT_TAC RING_1; CONJ_TAC]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mul k ((b:A^2^2)$1$1) (b$1$1)`]
      FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_sub k (ring_1 k) (ring_mul k ((b0:A^2^2)$1$1)
                                                     (b0$1$1))`]
      FIELD_MUL_RINV) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
     `ring_mul k (ring_sub k (ring_1 k) (ring_mul k b0 b0)) i2 = ring_1 k
      ==> ring_mul k (ring_mul k b b) i1 = ring_1 k
      ==> ring_mul k w (ring_sub k d0 b0) = l0
      ==> ring_mul k b0 d0 = ring_1 k
      ==> ring_mul k b
           (ring_mul k
             (ring_mul k
               (ring_mul k (ring_mul k b b0)
                 (ring_add k (ring_mul k l0 (ring_sub k b d))
                             (ring_mul k l (ring_sub k d0 b0))))
               i1) i2) =
          ring_add k l (ring_mul k w (ring_sub k b (d:A)))`))) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL; RING_SUB; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `FINITE (A:A->bool) /\ A subfield_of k` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_neg k
     (ring_mul k
       (ring_mul k
         (ring_mul k (ring_mul k ((b:A^2^2)$1$1) ((b0:A^2^2)$1$1))
           (ring_add k
             (ring_mul k (b0$1$2) (ring_sub k (b$1$1) (b$2$2)))
             (ring_mul k (b$1$2) (ring_sub k (b0$2$2) (b0$1$1)))))
         (ring_inv k (ring_mul k (b$1$1) (b$1$1))))
       (ring_inv k (ring_sub k (ring_1 k)
                      (ring_mul k (b0$1$1) (b0$1$1))))) IN A`
  MP_TAC THENL
   [REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                   MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_INV;
                   MATCH_MP_TAC IN_SUBFIELD_SUB; MATCH_MP_TAC IN_SUBFIELD_1;
                   CONJ_TAC]);
    EXPAND_TAC "A" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Counting the elements of trace 2 in the cosets of the Borel subgroup:     *)
(* field facts. The characteristic of k divides the order of a finite        *)
(* subfield F (SUBFIELD_CHAR_DIVIDES_CARD). The x <> 0 with x^2 in F number  *)
(* at most 2(|F| - 1) and lie in at most two classes x F                     *)
(* (SUBFIELD_SQUARE_ROOTS_CARD, SUBFIELD_SQUARE_ROOT_CLASSES). Let |F| >= 5, *)
(* a1 <> 0, and S a set of such d with a0 + a1 d + a2 d^2 in F. Three        *)
(* elements of S in one class d1 F put a0, a1 d1 and a2 d1^2 in F            *)
(* (SUBFIELD_QUADRATIC_ROOTS_PROPORTIONAL, by interpolation), and then S     *)
(* lies in d1 F. Hence |S| <= |F| - 1; and if 1 is in S and |S| >= 4, either *)
(* a0, a1 and a2 are in F, or |S| = 4 and S meets F outside 1                *)
(* (SUBFIELD_QUADRATIC_ROOTS_CARD).                                          *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_CHAR_DIVIDES_CARD = prove
 (`!k s:A->bool.
        s subfield_of k /\ FINITE s ==> ring_char k divides CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `subring_generated k (s:A->bool)` RING_CHAR_DIVIDES_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
               RING_CHAR_SUBRING_GENERATED]);;

let SUBFIELD_SQUARE_ROOTS_CARD = prove
 (`!k s:A->bool.
        field k /\ s subfield_of k /\ FINITE s
        ==> FINITE {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
                        ring_mul k x x IN s} /\
            CARD {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
                      ring_mul k x x IN s} <= 2 * (CARD s - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[CARD_SUBSET; FINITE_SUBSET; LE_TRANS]
   `!t:A->bool. u SUBSET t /\ FINITE t /\ CARD t <= n
                ==> FINITE u /\ CARD u <= n`) THEN
  EXISTS_TAC
   `UNIONS {{x | x IN ring_carrier k /\ ring_mul k x x = y} |y|
            y IN s DELETE ring_0 (k:A ring)}` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_DELETE] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_mul k x x:A` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    REWRITE_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE; FIELD_SQUARE_ROOTS_CARD_LE_2];
    SUBGOAL_THEN `CARD(s DELETE ring_0 (k:A ring)) = CARD s - 1`
    (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[CARD_DELETE] THEN ASM_MESON_TAC[IN_SUBFIELD_0];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN MATCH_MP_TAC CARD_UNIONS_LE THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; FIELD_SQUARE_ROOTS_CARD_LE_2]]);;

let SUBFIELD_SQUARE_ROOT_CLASSES = prove
 (`!k s x y z:A.
        field k /\ s subfield_of k /\ FINITE s /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ ring_mul k x x IN s /\
        y IN ring_carrier k /\ ~(y = ring_0 k) /\ ring_mul k y y IN s /\
        z IN ring_carrier k /\ ~(z = ring_0 k) /\ ring_mul k z z IN s
        ==> ring_mul k x (ring_inv k y) IN s \/
            ring_mul k x (ring_inv k z) IN s \/
            ring_mul k y (ring_inv k z) IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q /\ ~r ==> F) ==> p \/ q \/ r`) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_SQUARE_ROOTS_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Q = {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
             ring_mul k x x IN (s:A->bool)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring) /\ ring_0 k IN s /\
                ring_1 k IN s /\ ~(ring_1 k = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; IN_SUBFIELD_0; IN_SUBFIELD_1;
                  FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN Q
          ==> IMAGE (ring_mul k w) (s DELETE ring_0 k) SUBSET Q /\
              CARD(IMAGE (ring_mul k w) (s DELETE ring_0 k)) = CARD s - 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:A` THEN EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `f:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(f:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_mul k w f) (ring_mul k w f) =
        ring_mul k (ring_mul k w w) (ring_mul k f (f:A))`
      SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
      ASM_MESON_TAC[IN_SUBFIELD_MUL];
      ASM_SIMP_TAC[CARD_DELETE; FINITE_DELETE] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `CARD(s DELETE ring_0 (k:A ring))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[CARD_DELETE]] THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_DELETE] THEN
      REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `w:A`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:A. u IN Q /\ v IN Q /\ ~(ring_mul k u (ring_inv k v) IN s)
            ==> DISJOINT (IMAGE (ring_mul k u) (s DELETE ring_0 k))
                         (IMAGE (ring_mul k v) (s DELETE ring_0 k))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                IN_DELETE] THEN
    X_GEN_TAC `e:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `f:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `f':A` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `~(ring_mul k u (ring_inv k v) IN (s:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:A) IN ring_carrier k /\ f' IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k u (ring_inv k v) = ring_mul k f' (ring_inv k (f:A))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A`] FIELD_MUL_RINV) THEN
      MP_TAC(ISPECL [`k:A ring`; `f:A`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(RING_RULE
       `ring_mul k u f = ring_mul k v f'
        ==> ring_mul k f (ring_inv k f) = ring_1 k
            ==> ring_mul k v (ring_inv k v) = ring_1 k
                ==> ring_mul k u (ring_inv k v) =
                    ring_mul k f' (ring_inv k (f:A))`) THEN
      ASM_SIMP_TAC[RING_INV] THEN ASM_SMT_TAC[];
      ASM_MESON_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN Q /\ (y:A) IN Q /\ (z:A) IN Q` STRIP_ASSUME_TAC
  THENL [EXPAND_TAC "Q" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(s:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD {ring_0 k:A, ring_1 k}` THEN
    CONJ_TAC THENL
     [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC CARD_SUBSET THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `ix = IMAGE (ring_mul k x) (s DELETE ring_0 (k:A ring))` THEN
  ABBREV_TAC `iy = IMAGE (ring_mul k y) (s DELETE ring_0 (k:A ring))` THEN
  ABBREV_TAC `iz = IMAGE (ring_mul k z) (s DELETE ring_0 (k:A ring))` THEN
  SUBGOAL_THEN
   `FINITE(ix:A->bool) /\ FINITE(iy:A->bool) /\ FINITE(iz:A->bool) /\
    ix SUBSET Q /\ iy SUBSET Q /\ iz SUBSET Q /\
    CARD ix = CARD(s:A->bool) - 1 /\ CARD iy = CARD s - 1 /\
    CARD iz = CARD s - 1 /\
    DISJOINT ix iy /\ DISJOINT ix iz /\ DISJOINT iy iz`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ix"; "iy"; "iz"] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(ix UNION iy UNION iz:A->bool) <= CARD(Q:A->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[UNION_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ix UNION iy UNION iz:A->bool) = CARD ix + CARD iy + CARD iz`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(ix:A->bool) INTER (iy UNION iz) = {} /\ (iy:A->bool) INTER iz = {}`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_UNION; FINITE_UNION; ADD_ASSOC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `CARD(Q:A->bool) <= 2 * (CARD(s:A->bool) - 1)` THEN
  UNDISCH_TAC `2 <= CARD(s:A->bool)` THEN ARITH_TAC);;

let SUBFIELD_QUADRATIC_INTERPOLATION = prove
 (`!k s a b c t1 t2 t3:A.
        field k /\ s subfield_of k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        t1 IN s /\ t2 IN s /\ t3 IN s /\
        ~(t1 = t2) /\ ~(t1 = t3) /\ ~(t2 = t3) /\
        ring_add k a (ring_add k (ring_mul k b t1)
                                 (ring_mul k c (ring_mul k t1 t1))) IN s /\
        ring_add k a (ring_add k (ring_mul k b t2)
                                 (ring_mul k c (ring_mul k t2 t2))) IN s /\
        ring_add k a (ring_add k (ring_mul k b t3)
                                 (ring_mul k c (ring_mul k t3 t3))) IN s
        ==> a IN s /\ b IN s /\ c IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t1:A) IN ring_carrier k /\ t2 IN ring_carrier k /\ t3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k t1 t2:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k t1 t3:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k t2 t3:A`] FIELD_MUL_RINV) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (ring_sub k t1 t2) IN ring_carrier k /\
    ring_inv k (ring_sub k t1 t3) IN ring_carrier k /\
    ring_inv k (ring_sub k t2 t3) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `c = ring_mul k
         (ring_sub k
           (ring_mul k
             (ring_sub k
               (ring_add k a (ring_add k (ring_mul k b t1)
                          (ring_mul k c (ring_mul k t1 t1))))
               (ring_add k a (ring_add k (ring_mul k b t2)
                          (ring_mul k c (ring_mul k t2 t2)))))
             (ring_inv k (ring_sub k t1 t2)))
           (ring_mul k
             (ring_sub k
               (ring_add k a (ring_add k (ring_mul k b t1)
                          (ring_mul k c (ring_mul k t1 t1))))
               (ring_add k a (ring_add k (ring_mul k b t3)
                          (ring_mul k c (ring_mul k t3 t3)))))
             (ring_inv k (ring_sub k t1 t3))))
         (ring_inv k (ring_sub k t2 (t3:A)))`
  ASSUME_TAC THENL
   [MP_TAC(RING_RULE
     `ring_mul k (ring_sub k t2 t3) (ring_inv k (ring_sub k t2 t3)) =
      ring_1 k
      ==> ring_mul k (ring_sub k t1 t3) (ring_inv k (ring_sub k t1 t3)) =
          ring_1 k
          ==> ring_mul k (ring_sub k t1 t2) (ring_inv k (ring_sub k t1 t2)) =
              ring_1 k
              ==> c = ring_mul k
                   (ring_sub k
                     (ring_mul k
                       (ring_sub k
                         (ring_add k a (ring_add k (ring_mul k b t1)
                                    (ring_mul k c (ring_mul k t1 t1))))
                         (ring_add k a (ring_add k (ring_mul k b t2)
                                    (ring_mul k c (ring_mul k t2 t2)))))
                       (ring_inv k (ring_sub k t1 t2)))
                     (ring_mul k
                       (ring_sub k
                         (ring_add k a (ring_add k (ring_mul k b t1)
                                    (ring_mul k c (ring_mul k t1 t1))))
                         (ring_add k a (ring_add k (ring_mul k b t3)
                                    (ring_mul k c (ring_mul k t3 t3)))))
                       (ring_inv k (ring_sub k t1 t3))))
                   (ring_inv k (ring_sub k t2 (t3:A)))`) THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN s` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `c:A`)) THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_MUL;
                  MATCH_MP_TAC IN_SUBFIELD_SUB; MATCH_MP_TAC IN_SUBFIELD_INV;
                  CONJ_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `b = ring_sub k
         (ring_mul k
           (ring_sub k
             (ring_add k a (ring_add k (ring_mul k b t1)
                        (ring_mul k c (ring_mul k t1 t1))))
             (ring_add k a (ring_add k (ring_mul k b t2)
                        (ring_mul k c (ring_mul k t2 t2)))))
           (ring_inv k (ring_sub k t1 t2)))
         (ring_mul k c (ring_add k t1 (t2:A)))`
  ASSUME_TAC THENL
   [MP_TAC(RING_RULE
     `ring_mul k (ring_sub k t1 t2) (ring_inv k (ring_sub k t1 t2)) =
      ring_1 k
      ==> b = ring_sub k
               (ring_mul k
                 (ring_sub k
                   (ring_add k a (ring_add k (ring_mul k b t1)
                              (ring_mul k c (ring_mul k t1 t1))))
                   (ring_add k a (ring_add k (ring_mul k b t2)
                              (ring_mul k c (ring_mul k t2 t2)))))
                 (ring_inv k (ring_sub k t1 t2)))
               (ring_mul k c (ring_add k t1 (t2:A)))`) THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A) IN s` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `b:A`)) THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_MUL;
                  MATCH_MP_TAC IN_SUBFIELD_SUB; MATCH_MP_TAC IN_SUBFIELD_INV;
                  MATCH_MP_TAC IN_SUBFIELD_ADD; CONJ_TAC]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `a = ring_sub k
         (ring_add k a (ring_add k (ring_mul k b t1)
                    (ring_mul k c (ring_mul k t1 t1))))
         (ring_add k (ring_mul k b t1) (ring_mul k c (ring_mul k t1 (t1:A))))`
  SUBST1_TAC THENL
   [RING_TAC;
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_MUL;
                  MATCH_MP_TAC IN_SUBFIELD_SUB; MATCH_MP_TAC IN_SUBFIELD_ADD;
                  CONJ_TAC])]);;

let SUBFIELD_QUADRATIC_ROOTS_PROPORTIONAL = prove
 (`!k s a0 a1 a2 d1 d2 d3:A.
        field k /\ s subfield_of k /\
        a0 IN ring_carrier k /\ a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\ d3 IN ring_carrier k /\
        ~(d1 = ring_0 k) /\ ~(d1 = d2) /\ ~(d1 = d3) /\ ~(d2 = d3) /\
        ring_mul k d2 (ring_inv k d1) IN s /\
        ring_mul k d3 (ring_inv k d1) IN s /\
        ring_add k a0 (ring_add k (ring_mul k a1 d1)
                                  (ring_mul k a2 (ring_mul k d1 d1))) IN s /\
        ring_add k a0 (ring_add k (ring_mul k a1 d2)
                                  (ring_mul k a2 (ring_mul k d2 d2))) IN s /\
        ring_add k a0 (ring_add k (ring_mul k a1 d3)
                                  (ring_mul k a2 (ring_mul k d3 d3))) IN s
        ==> a0 IN s /\ ring_mul k a1 d1 IN s /\
            ring_mul k a2 (ring_mul k d1 d1) IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d1:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k d1 IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A->bool`; `a0:A`; `ring_mul k a1 d1:A`;
    `ring_mul k a2 (ring_mul k d1 d1):A`; `ring_1 k:A`;
    `ring_mul k d2 (ring_inv k d1):A`; `ring_mul k d3 (ring_inv k d1):A`]
   SUBFIELD_QUADRATIC_INTERPOLATION) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[RING_MUL; IN_SUBFIELD_1] THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
            ==> (ring_mul k x (ring_inv k d1) = ring_mul k y (ring_inv k d1)
                 <=> x = y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_inv k d1:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_SMT_TAC[RING_MUL_RZERO; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    MATCH_MP_TAC(MESON[] `!y:A. y IN s /\ (x:A) = y ==> x IN s`) THEN
    EXISTS_TAC
     `ring_add k a0 (ring_add k (ring_mul k a1 d1)
                                (ring_mul k a2 (ring_mul k d1 (d1:A))))` THEN
    ASM_REWRITE_TAC[] THEN RING_TAC;
    MATCH_MP_TAC(MESON[] `!y:A. y IN s /\ (x:A) = y ==> x IN s`) THEN
    EXISTS_TAC
     `ring_add k a0 (ring_add k (ring_mul k a1 d2)
                                (ring_mul k a2 (ring_mul k d2 (d2:A))))` THEN
    ASM_REWRITE_TAC[] THEN RING_TAC;
    MATCH_MP_TAC(MESON[] `!y:A. y IN s /\ (x:A) = y ==> x IN s`) THEN
    EXISTS_TAC
     `ring_add k a0 (ring_add k (ring_mul k a1 d3)
                                (ring_mul k a2 (ring_mul k d3 (d3:A))))` THEN
    ASM_REWRITE_TAC[] THEN RING_TAC]);;

let SUBFIELD_QUADRATIC_ROOTS_CARD = prove
 (`!k s S a0 a1 a2:A.
        field k /\ s subfield_of k /\ FINITE s /\ 5 <= CARD s /\
        a0 IN ring_carrier k /\ a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        ~(a1 = ring_0 k) /\
        (!d. d IN S
             ==> d IN ring_carrier k /\ ~(d = ring_0 k) /\
                 ring_mul k d d IN s /\
                 ring_add k a0 (ring_add k (ring_mul k a1 d)
                                  (ring_mul k a2 (ring_mul k d d))) IN s)
        ==> FINITE S /\ CARD S <= CARD s - 1 /\
            (ring_1 k IN S /\ 4 <= CARD S
             ==> a0 IN s /\ a1 IN s /\ a2 IN s \/
                 CARD S <= 4 /\ ?d. d IN S /\ d IN s /\ ~(d = ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "S" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_SQUARE_ROOTS_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(S:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
                     ring_mul k x x IN (s:A->bool)}` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!x y z:A. x IN ring_carrier k /\ ~(x = ring_0 k) /\
              y IN ring_carrier k /\
              z IN ring_carrier k /\ ~(z = ring_0 k) /\
              ring_mul k x (ring_inv k z) IN s /\
              ring_mul k y (ring_inv k z) IN s
              ==> ring_mul k y (ring_inv k x) IN s`
  (LABEL_TAC "ratio") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k y (ring_inv k x) =
      ring_mul k (ring_mul k y (ring_inv k z))
                 (ring_inv k (ring_mul k x (ring_inv k (z:A))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_INV_MUL; RING_INV; RING_INV_INV; FIELD_UNIT] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_inv k x IN ring_carrier k /\
        ring_inv k z IN ring_carrier (k:A ring)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      RING_TAC;
      ASM_MESON_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ ~(x = ring_0 k) /\
            y IN ring_carrier k /\ ~(y = ring_0 k) /\
            ring_mul k x (ring_inv k y) IN s
            ==> ring_mul k y (ring_inv k x) IN s`
  (LABEL_TAC "sym") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ratio" MATCH_MP_TAC THEN
    EXISTS_TAC `y:A` THEN ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
    ASM_MESON_TAC[IN_SUBFIELD_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d0:A. d0 IN S /\ a0 IN s /\ ring_mul k a1 d0 IN s /\
           ring_mul k a2 (ring_mul k d0 d0) IN s
           ==> !d. d IN S ==> ring_mul k d (ring_inv k d0) IN s`
  (LABEL_TAC "full") THENL
   [X_GEN_TAC `d0:A` THEN STRIP_TAC THEN X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    MAP_EVERY (fun v -> USE_THEN "S" (MP_TAC o SPEC v) THEN
                        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`d0:A`; `d:A`] THEN
    MP_TAC(ISPECL [`k:A ring`; `d0:A`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mul k a1 d0:A`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mul k d0 d0:A`] FIELD_MUL_RINV) THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_inv k d0 IN ring_carrier k /\
      ring_inv k (ring_mul k a1 d0) IN ring_carrier k /\
      ring_inv k (ring_mul k d0 d0) IN ring_carrier (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k a1 (d:A) IN s` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k a1 d =
        ring_sub k
         (ring_add k a0 (ring_add k (ring_mul k a1 d)
                                    (ring_mul k a2 (ring_mul k d d))))
         (ring_add k a0
           (ring_mul k (ring_mul k a2 (ring_mul k d0 d0))
                       (ring_mul k (ring_mul k d d)
                                   (ring_inv k (ring_mul k d0 (d0:A))))))`
      SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_MUL;
                    MATCH_MP_TAC IN_SUBFIELD_SUB; MATCH_MP_TAC IN_SUBFIELD_ADD;
                    MATCH_MP_TAC IN_SUBFIELD_INV; CONJ_TAC]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k d (ring_inv k d0) =
      ring_mul k (ring_mul k a1 d) (ring_inv k (ring_mul k a1 (d0:A)))`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d0:A. d0 IN S /\ (!d. d IN S ==> ring_mul k d (ring_inv k d0) IN s)
           ==> CARD S <= CARD s - 1`
  (LABEL_TAC "bound") THENL
   [X_GEN_TAC `d0:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prop")) THEN
    USE_THEN "S" (MP_TAC o SPEC `d0:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `d0:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv k d0 IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(IMAGE (ring_mul k d0) (s DELETE ring_0 (k:A ring)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE] THEN
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_DELETE] THEN
      X_GEN_TAC `d:A` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_mul k d (ring_inv k (d0:A))` THEN
      USE_THEN "prop" (MP_TAC o SPEC `d:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      USE_THEN "S" (MP_TAC o SPEC `d:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [RING_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      ASM_SMT_TAC[RING_MUL_RZERO; FIELD_NONTRIVIAL];
      MATCH_MP_TAC EQ_IMP_LE THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `CARD(s DELETE ring_0 (k:A ring))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_DELETE] THEN
        REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `d0:A`] THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM SET_TAC[];
        ASM_SIMP_TAC[CARD_DELETE; IN_SUBFIELD_0]]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?d1 d2 d3:A. d1 IN S /\ d2 IN S /\ d3 IN S /\
                 ~(d1 = d2) /\ ~(d1 = d3) /\ ~(d2 = d3) /\
                 ring_mul k d2 (ring_inv k d1) IN s /\
                 ring_mul k d3 (ring_inv k d1) IN s` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d1:A` (X_CHOOSE_THEN `d2:A`
      (X_CHOOSE_THEN `d3:A` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY (fun v -> USE_THEN "S" (MP_TAC o SPEC v) THEN
                        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`d1:A`; `d2:A`; `d3:A`] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `a0:A`; `a1:A`; `a2:A`;
                   `d1:A`; `d2:A`; `d3:A`]
      SUBFIELD_QUADRATIC_ROOTS_PROPORTIONAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "full" (MP_TAC o SPEC `d1:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "f1")] THEN
    CONJ_TAC THENL
     [USE_THEN "bound" MATCH_MP_TAC THEN EXISTS_TAC `d1:A` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; USE_THEN "f1" ACCEPT_TAC];
      STRIP_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `d1:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv k d1 IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k d1 IN (s:A->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_inv k d1 = ring_mul k (ring_1 k) (ring_inv k (d1:A))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
      USE_THEN "f1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `a1 = ring_mul k (ring_mul k a1 d1) (ring_inv k (d1:A))`
      SUBST1_TAC THENL [RING_TAC; ASM_SMT_TAC[IN_SUBFIELD_MUL]];
      SUBGOAL_THEN
       `a2 = ring_mul k (ring_mul k a2 (ring_mul k d1 d1))
                        (ring_mul k (ring_inv k d1) (ring_inv k (d1:A)))`
      SUBST1_TAC THENL [RING_TAC; ASM_MESON_TAC[IN_SUBFIELD_MUL]]];
    POP_ASSUM(LABEL_TAC "np")] THEN
  SUBGOAL_THEN
   `!d:A. d IN S
          ==> CARD {x | x IN S /\ ring_mul k x (ring_inv k d) IN s} <= 2`
  (LABEL_TAC "class") THENL
   [X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(3 <= n) ==> n <= (2:num)`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`3:num`; `{x | x IN S /\ ring_mul k x (ring_inv k d) IN (s:A->bool)}`]
      CHOOSE_SUBSET_STRONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV HAS_SIZE_CONV) THEN
    REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM;
                NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`t:A->bool`; `x:A`; `y:A`; `z:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MAP_EVERY (fun v -> USE_THEN "S" (MP_TAC o SPEC v) THEN
                        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`x:A`; `y:A`; `z:A`; `d:A`] THEN
    USE_THEN "np" MP_TAC THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `z:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN USE_THEN "ratio" MATCH_MP_TAC THEN
    EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d1:A. d1 IN S
           ==> CARD S <=
               CARD {x | x IN S /\ ring_mul k x (ring_inv k d1) IN s} + 2`
  (LABEL_TAC "two") THENL
   [X_GEN_TAC `d1:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `!d:A. d IN S ==> ring_mul k d (ring_inv k d1) IN s` THENL
     [MATCH_MP_TAC(ARITH_RULE `m <= n ==> m <= n + (2:num)`) THEN
      MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD({x | x IN S /\ ring_mul k x (ring_inv k d1) IN s} UNION
           {x | x IN S /\ ring_mul k x (ring_inv k d2) IN (s:A->bool)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:A->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[]] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
      X_GEN_TAC `d3:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY (fun v -> USE_THEN "S" (MP_TAC o SPEC v) THEN
                          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
       [`d1:A`; `d2:A`; `d3:A`] THEN
      MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `d1:A`; `d2:A`; `d3:A`]
        SUBFIELD_SQUARE_ROOT_CLASSES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [MATCH_MP_TAC(TAUT `F ==> p`) THEN
        UNDISCH_TAC `~(ring_mul k d2 (ring_inv k d1) IN (s:A->bool))` THEN
        REWRITE_TAC[];
        DISJ1_TAC;
        DISJ2_TAC] THEN
      USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC
       `CARD {x | x IN S /\ ring_mul k x (ring_inv k d1) IN s} +
        CARD {x | x IN S /\ ring_mul k x (ring_inv k d2) IN (s:A->bool)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_UNION_LE THEN CONJ_TAC THEN
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:A->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        MATCH_MP_TAC(ARITH_RULE `b <= 2 ==> a + b <= a + (2:num)`) THEN
        USE_THEN "class" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(S:A->bool) <= 4` ASSUME_TAC THENL
   [ASM_CASES_TAC `S:A->bool = {}` THENL
     [ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `d1:A` o
      GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD {x | x IN S /\ ring_mul k x (ring_inv k d1) IN (s:A->bool)} + 2` THEN
    CONJ_TAC THENL
     [USE_THEN "two" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `n <= 2 ==> n + 2 <= (4:num)`) THEN
    USE_THEN "class" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "two" (MP_TAC o SPEC `ring_1 k:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN S /\ ring_mul k x (ring_inv k (ring_1 k)) IN s} =
    S INTER (s:A->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; RING_INV_1] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN S` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "S" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[RING_MUL_RID]];
    ALL_TAC] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD(S INTER s:A->bool) <= 1` MP_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD {ring_1 k:A}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_SING] THEN ASM SET_TAC[];
      REWRITE_TAC[CARD_SING; LE_REFL]];
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The unipotent elements of a normalized group. Let G <= SL_2(k) be finite, *)
(* with F = {t | [1,t;0,1] in G} a subfield of size q >= 5 and 2 <> 0 in k,  *)
(* and suppose that diag(b11,b22) is in G for every upper triangular b in G  *)
(* (DICKSON_BOREL_NORMALIZE gives this after a conjugation). For g in G with *)
(* g21 = r <> 0, y -> (y g^-1)22 maps the elements of trace 2 in the coset   *)
(* Bg injectively to the d with d^2 in F and (2d - g11 - g22 d^2)/r in F     *)
(* (DICKSON_NORMAL_COSET_COUNT). So each such coset has at most q - 1 of     *)
(* them, hence exactly q - 1, and a unipotent u outside B has its entries in *)
(* F if q >= 7. For q = 5 write u = [1+ar,-a^2 r;r,1-ar]. If r is in F, the  *)
(* word u [1,t;0,1] u^2 with 2rt = -3 is upper triangular with diagonal -2,  *)
(* -1/2, and normality puts a in F (DICKSON_NORMAL_LOWER_ENTRY); r outside F *)
(* is excluded by comparing the cosets of u and u^2                          *)
(* (DICKSON_FIVE_LOWER_ENTRY). So every element of trace 2 in G has its      *)
(* entries in F (DICKSON_NORMAL_UNIPOTENT).                                  *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_MAT2_UPPER_TRACE_ROOT = prove
 (`!k b l d p q r s:A.
        field k /\
        ring_mat2 b l (ring_0 k) d IN group_carrier(special_linear_group k) /\
        ring_mat2 p q r s IN group_carrier(special_linear_group k) /\
        ~(r = ring_0 k) /\
        ring_add k
          ((ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
                              (ring_mat2 p q r s))$1$1)
          ((ring_matrix_mul k (ring_mat2 b l (ring_0 k) d)
                              (ring_mat2 p q r s))$2$2) =
        ring_add k (ring_1 k) (ring_1 k)
        ==> ring_mul k d l =
            ring_mul k
             (ring_sub k (ring_mul k (ring_of_num k 2) d)
                         (ring_add k p (ring_mul k s (ring_mul k d d))))
             (ring_inv k r)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k r IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `ring_matrix_mul:A ring->A^2^2->A^2^2->A^2^2`))
        (concl th))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  DISCH_TAC THEN RING_TAC);;

let DICKSON_NORMAL_UPPER = prove
 (`!k (G:A^2^2->bool) s x y z.
        field k /\ G subgroup_of special_linear_group k /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        s subfield_of k /\
        (!b. b IN G /\ b$2$1 = ring_0 k
             ==> ring_mat2 (b$1$1) (ring_0 k) (ring_0 k) (b$2$2) IN G) /\
        ring_mat2 x y (ring_0 k) z IN G
        ==> ring_mul k x z = ring_1 k /\
            ring_mul k z y IN s /\ ring_mul k z z IN s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nh") ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `ring_mat2 x y (ring_0 k) (z:A) IN group_carrier(special_linear_group k)`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
                GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `ring_mul k x z = ring_1 (k:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sub k (ring_mul k x z) (ring_mul k y (ring_0 k)) =
      ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_mul k z x = ring_1 (k:A ring)` ASSUME_TAC THENL
   [RING_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k) IN
    (G:A^2^2->bool)`
  ASSUME_TAC THENL
   [USE_THEN "T" (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[IN_SUBFIELD_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mat2 x (ring_0 k) (ring_0 k) (z:A) IN G` ASSUME_TAC THENL
   [USE_THEN "nh" (MP_TAC o SPEC `ring_mat2 x y (ring_0 k) (z:A)`) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mat2 z (ring_0 k) (ring_0 k) (x:A) IN G` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2 z (ring_0 k) (ring_0 k) (x:A) =
      ring_matrix_inv k (ring_mat2 x (ring_0 k) (ring_0 k) z)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_0; RING_1; RING_MUL;
                   RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0];
      USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "T" (SUBST1_TAC o SYM o SPEC `ring_mul k z (y:A)`) THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1 k) (ring_mul k z y) (ring_0 k) (ring_1 k) =
      ring_matrix_mul k (ring_mat2 z (ring_0 k) (ring_0 k) x)
                        (ring_mat2 x y (ring_0 k) (z:A))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN RING_TAC;
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "T" (SUBST1_TAC o SYM o SPEC `ring_mul k z (z:A)`) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `ring_0 k:A`; `x:A`; `ring_1 k:A`]
    SPECIAL_LINEAR_GROUP_MAT2_UPPER_CONJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                 RING_MUL_RZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  SIMP_TAC[RING_MUL_RID; RING_MUL; ASSUME `(z:A) IN ring_carrier k`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT(FIRST [USE_THEN "mul" MATCH_MP_TAC; USE_THEN "inv" MATCH_MP_TAC;
                CONJ_TAC]) THEN
  ASM_REWRITE_TAC[]);;

let DICKSON_NORMAL_COSET_COUNT = prove
 (`!k (G:A^2^2->bool) s p q r w.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        G subgroup_of special_linear_group k /\ FINITE G /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        s subfield_of k /\ FINITE s /\ 5 <= CARD s /\
        (!b. b IN G /\ b$2$1 = ring_0 k
             ==> ring_mat2 (b$1$1) (ring_0 k) (ring_0 k) (b$2$2) IN G) /\
        ring_mat2 p q r w IN G /\ ~(r = ring_0 k)
        ==> CARD {y | y IN G /\ ~(y$2$1 = ring_0 k) /\
                      ring_add k (y$1$1) (y$2$2) =
                      ring_add k (ring_1 k) (ring_1 k) /\
                      (ring_matrix_mul k y
                        (ring_matrix_inv k (ring_mat2 p q r w)))$2$1 =
                      ring_0 k}
            <= CARD s - 1 /\
            (ring_add k p w = ring_add k (ring_1 k) (ring_1 k) /\
             CARD {y | y IN G /\ ~(y$2$1 = ring_0 k) /\
                       ring_add k (y$1$1) (y$2$2) =
                       ring_add k (ring_1 k) (ring_1 k) /\
                       (ring_matrix_mul k y
                         (ring_matrix_inv k (ring_mat2 p q r w)))$2$1 =
                       ring_0 k} = CARD s - 1
             ==> p IN s /\ q IN s /\ r IN s /\ w IN s \/
                 CARD s = 5 /\
                 ?d. d IN s /\ ~(d = ring_0 k) /\ ~(d = ring_1 k) /\
                     ring_mul k (ring_sub k (ring_mul k (ring_of_num k 2) d)
                                 (ring_add k p (ring_mul k w (ring_mul k d d))))
                      (ring_inv k r) IN s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nh") STRIP_ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:A^2^2. m IN G ==> m IN group_carrier(special_linear_group k)`
  (LABEL_TAC "sl") THENL
   [FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
                GEN_REWRITE_RULE I [subgroup_of]);
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN
   `ring_mat2 p q r (w:A) IN group_carrier(special_linear_group k)`
  ASSUME_TAC THENL
   [USE_THEN "sl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ASSUME
   `ring_mat2 p q r (w:A) IN group_carrier(special_linear_group k)`) THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k r IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:A. d IN ring_carrier k
          ==> ring_add k (ring_neg k (ring_mul k p (ring_inv k r)))
               (ring_add k
                 (ring_mul k (ring_mul k (ring_of_num k 2) (ring_inv k r)) d)
                 (ring_mul k (ring_neg k (ring_mul k w (ring_inv k r)))
                             (ring_mul k d d))) =
              ring_mul k (ring_sub k (ring_mul k (ring_of_num k 2) d)
                          (ring_add k p (ring_mul k w (ring_mul k d d))))
               (ring_inv k r)`
  (LABEL_TAC "quad") THENL
   [REPEAT STRIP_TAC THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A^2^2.
      y IN G
      ==> ring_matrix_mul k
           (ring_matrix_mul k y (ring_matrix_inv k (ring_mat2 p q r w)))
           (ring_mat2 p q r w) = y`
  (LABEL_TAC "back") THENL
   [X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:A^2^2) IN group_carrier(special_linear_group k) /\
      ring_mat2 p q r (w:A) IN group_carrier(special_linear_group k)`
    MP_TAC THENL
     [CONJ_TAC THEN USE_THEN "sl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 SPECIAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 SPECIAL_LINEAR_GROUP)))] THEN
    SPEC_TAC(`special_linear_group(k:A ring):(A^2^2)group`,
             `H:(A^2^2)group`) THEN
    GEN_TAC THEN STRIP_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k (ring_mat2 p q r w)
     (ring_matrix_inv k (ring_mat2 p q r w)) =
    ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN
    MP_TAC(MATCH_MP GROUP_MUL_RINV (ASSUME
     `ring_mat2 p q r (w:A) IN group_carrier(special_linear_group k)`)) THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `Y = {y | (y:A^2^2) IN G /\ ~(y$2$1 = ring_0 (k:A ring)) /\
                   ring_add k (y$1$1) (y$2$2) =
                   ring_add k (ring_1 k) (ring_1 k) /\
                   (ring_matrix_mul k y
                     (ring_matrix_inv k (ring_mat2 p q r w)))$2$1 =
                   ring_0 k}` THEN
  SUBGOAL_THEN `FINITE(Y:A^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `G:A^2^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Y" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y b:A^2^2.
      y IN Y /\
      ring_matrix_mul k y (ring_matrix_inv k (ring_mat2 p q r w)) = b
      ==> b$1$1 IN ring_carrier k /\ b$1$2 IN ring_carrier k /\
          b$2$2 IN ring_carrier k /\
          ring_mul k (b$1$1) (b$2$2) = ring_1 k /\
          ring_mul k (b$2$2) (b$2$2) IN s /\
          ring_mul k (b$2$2) (b$1$2) IN s /\
          ring_mul k (b$2$2) (b$1$2) =
          ring_mul k
           (ring_sub k (ring_mul k (ring_of_num k 2) (b$2$2))
             (ring_add k p (ring_mul k w (ring_mul k (b$2$2) (b$2$2)))))
           (ring_inv k r) /\
          ring_mat2 (b$1$1) (b$1$2) (ring_0 k) (b$2$2) = b /\
          ring_matrix_mul k b (ring_mat2 p q r w) = y`
  (LABEL_TAC "facts") THENL
   [MAP_EVERY X_GEN_TAC [`y:A^2^2`; `b:A^2^2`] THEN
    EXPAND_TAC "Y" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b:A^2^2) IN G` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rhs(concl th) = `b:A^2^2`)) THEN
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul k b (ring_mat2 p q r w) = (y:A^2^2)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rhs(concl th) = `b:A^2^2`)) THEN
      USE_THEN "back" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> rhs(concl th) = `b:A^2^2`)) THEN
    SUBGOAL_THEN
     `ring_mat2 ((b:A^2^2)$1$1) (b$1$2) (ring_0 k) (b$2$2) = b`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 ((b:A^2^2)$1$1) (b$1$2) (ring_0 k) (b$2$2) IN
      group_carrier(special_linear_group k)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "sl" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ASSUME
     `ring_mat2 ((b:A^2^2)$1$1) (b$1$2) (ring_0 k) (b$2$2) IN
      group_carrier(special_linear_group k)`) THEN
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`;
                   `(b:A^2^2)$1$1`; `(b:A^2^2)$1$2`; `(b:A^2^2)$2$2`]
      DICKSON_NORMAL_UPPER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(b:A^2^2)$1$1`; `(b:A^2^2)$1$2`;
                   `(b:A^2^2)$2$2`; `p:A`; `q:A`; `r:A`; `w:A`]
      SPECIAL_LINEAR_GROUP_MAT2_UPPER_TRACE_ROOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2:A^2^2.
      y1 IN Y /\ y2 IN Y /\
      (ring_matrix_mul k y1 (ring_matrix_inv k (ring_mat2 p q r w)))$2$2 =
      (ring_matrix_mul k y2 (ring_matrix_inv k (ring_mat2 p q r w)))$2$2
      ==> y1 = y2`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y1:A^2^2`; `y2:A^2^2`] THEN STRIP_TAC THEN
    USE_THEN "facts" (MP_TAC o SPECL
     [`y1:A^2^2`;
      `ring_matrix_mul k (y1:A^2^2)
        (ring_matrix_inv k (ring_mat2 p q r (w:A)))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "facts" (MP_TAC o SPECL
     [`y2:A^2^2`;
      `ring_matrix_mul k (y2:A^2^2)
        (ring_matrix_inv k (ring_mat2 p q r (w:A)))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `b1 = ring_matrix_mul k (y1:A^2^2)
             (ring_matrix_inv k (ring_mat2 p q r (w:A)))` THEN
    ABBREV_TAC
     `b2 = ring_matrix_mul k (y2:A^2^2)
             (ring_matrix_inv k (ring_mat2 p q r (w:A)))` THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `b1:A^2^2 = b2` SUBST_ALL_TAC THENL
     [MAP_EVERY (fun t -> FIRST_ASSUM(SUBST1_TAC o SYM o
                   check (fun th -> rhs(concl th) = t &&
                                    is_comb(lhs(concl th)))))
       [`b1:A^2^2`; `b2:A^2^2`] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_TAC;
      MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o
                   check (fun th -> rhs(concl th) = t)))
       [`y1:A^2^2`; `y2:A^2^2`] THEN
      REFL_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = IMAGE (\y:A^2^2. (ring_matrix_mul k y
                           (ring_matrix_inv k (ring_mat2 p q r (w:A))))$2$2)
              Y` THEN
  SUBGOAL_THEN `CARD(S:A->bool) = CARD(Y:A^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `S:A->bool`;
                 `ring_neg k (ring_mul k p (ring_inv k r)):A`;
                 `ring_mul k (ring_of_num k 2) (ring_inv k r):A`;
                 `ring_neg k (ring_mul k w (ring_inv k r)):A`]
    SUBFIELD_QUADRATIC_ROOTS_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL];
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
      ASM_SIMP_TAC[RING_NEG; RING_MUL];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `ring_mul k r (ring_inv k r) = ring_1 (k:A ring)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      EXPAND_TAC "S" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
      USE_THEN "facts" (MP_TAC o SPECL
       [`y:A^2^2`;
        `ring_matrix_mul k (y:A^2^2)
        (ring_matrix_inv k (ring_mat2 p q r (w:A)))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC
       `b = ring_matrix_mul k (y:A^2^2)
              (ring_matrix_inv k (ring_mat2 p q r (w:A)))` THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        UNDISCH_TAC `ring_mul k ((b:A^2^2)$1$1) (b$2$2) = ring_1 k` THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ASM_REWRITE_TAC[];
        USE_THEN "quad" (fun th ->
          SIMP_TAC[th; ASSUME `(b:A^2^2)$2$2 IN ring_carrier k`]) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          lhs(concl th) = `ring_mul k ((b:A^2^2)$2$2) (b$1$2)`)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q4"))) THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  USE_THEN "q4" MP_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mat2 p q r (w:A)` THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    EXPAND_TAC "Y" THEN ASM_REWRITE_TAC[IN_ELIM_THM; RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    SUBGOAL_THEN `ring_of_num k 2 IN (s:A->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_NUM THEN ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv k (ring_of_num k 2) IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k r IN (s:A->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_inv k r =
        ring_mul k (ring_mul k (ring_of_num k 2) (ring_inv k r))
                   (ring_inv k (ring_of_num k 2:A))`
      SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_MUL;
                    MATCH_MP_TAC IN_SUBFIELD_INV; CONJ_TAC]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:A) IN s` ASSUME_TAC THENL
     [SUBGOAL_THEN `r = ring_inv k (ring_inv k (r:A))` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
        MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:A) IN s /\ (w:A) IN s` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN
         `p = ring_mul k (ring_neg k (ring_neg k (ring_mul k p (ring_inv k r))))
                         (r:A)`
        SUBST1_TAC THENL [RING_TAC; ALL_TAC];
        SUBGOAL_THEN
         `w = ring_mul k (ring_neg k (ring_neg k (ring_mul k w (ring_inv k r))))
                         (r:A)`
        SUBST1_TAC THENL [RING_TAC; ALL_TAC]] THEN
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_MUL;
                    MATCH_MP_TAC IN_SUBFIELD_NEG; CONJ_TAC]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `q = ring_mul k (ring_sub k (ring_mul k p w) (ring_1 k))
                     (ring_inv k (r:A))`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_MUL;
                  MATCH_MP_TAC IN_SUBFIELD_SUB; MATCH_MP_TAC IN_SUBFIELD_1;
                  CONJ_TAC]);
    DISJ2_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(d:A) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^2^2`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    USE_THEN "facts" (MP_TAC o SPECL
     [`y:A^2^2`;
      `ring_matrix_mul k (y:A^2^2)
        (ring_matrix_inv k (ring_mat2 p q r (w:A)))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `b = ring_matrix_mul k (y:A^2^2)
            (ring_matrix_inv k (ring_mat2 p q r (w:A)))` THEN
    STRIP_TAC THEN EXISTS_TAC `(b:A^2^2)$2$2` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_mul k ((b:A^2^2)$1$1) (b$2$2) = ring_1 k` THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        lhs(concl th) = `ring_mul k ((b:A^2^2)$2$2) (b$1$2)`)) THEN
      ASM_REWRITE_TAC[]]]);;

let SUBFIELD_CARD_5 = prove
 (`!k s:A->bool.
        field k /\ s subfield_of k /\ FINITE s /\ CARD s = 5
        ==> ring_char k = 5 /\
            !x. x IN s /\ ~(x = ring_0 k) /\ ~(x = ring_1 k) /\
                ~(x = ring_neg k (ring_1 k))
                ==> ring_mul k x x = ring_neg k (ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 5` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_CHAR_DIVIDES_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_CONV `prime 5`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_CONV `5 divides (2:num)`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_char(k:A ring) = 5` THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k x IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier k /\ ring_mul k y y = ring_1 k
          ==> y = ring_1 k \/ y = ring_neg k (ring_1 k)`
  (LABEL_TAC "sq1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k y (ring_1 k))
                 (ring_sub k y (ring_neg k (ring_1 k))) = ring_0 (k:A ring)`
    MP_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_NEG; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_0 k = ring_1 (k:A ring)) /\
    ~(ring_0 k = ring_neg k (ring_1 (k:A ring))) /\
    ~(ring_1 k = ring_neg k (ring_1 (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(ring_1 k = ring_0 (k:A ring))`;
      UNDISCH_TAC `~(ring_1 k = ring_0 (k:A ring))`;
      UNDISCH_TAC `~(ring_of_num k 2 = ring_0 (k:A ring))`] THEN
    REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(x = ring_neg k x) /\ ~(x = ring_inv k x) /\
    ~(ring_neg k x = ring_inv k (x:A))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THENL
     [UNDISCH_TAC `~(x = ring_0 (k:A ring))` THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`; `x:A`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN RING_TAC;
      USE_THEN "sq1" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN RING_TAC; ASM_REWRITE_TAC[]];
      UNDISCH_TAC `~(ring_mul k x x = ring_neg k (ring_1 (k:A ring)))` THEN
      REWRITE_TAC[] THEN RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x, ring_neg k x, ring_inv k x} SUBSET
    s DIFF {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))}`
  MP_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_DIFF; IN_INSERT;
                NOT_IN_EMPTY; DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[IN_SUBFIELD_NEG; IN_SUBFIELD_INV] THEN
    REPEAT CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(x = ring_0 (k:A ring))`;
      UNDISCH_TAC `~(x = ring_neg k (ring_1 (k:A ring)))`;
      UNDISCH_TAC `~(x = ring_1 (k:A ring))`;
      UNDISCH_TAC `~(ring_1 k = ring_0 (k:A ring))`;
      UNDISCH_TAC `~(x = ring_1 (k:A ring))`;
      UNDISCH_TAC `~(x = ring_neg k (ring_1 (k:A ring)))`] THEN
    REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`{x, ring_neg k x, ring_inv k (x:A)}`;
                 `s DIFF {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))}`]
    CARD_SUBSET) THEN
  ASM_SIMP_TAC[FINITE_DIFF] THEN
  SUBGOAL_THEN
   `{ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))} SUBSET s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0; IN_SUBFIELD_1;
                 IN_SUBFIELD_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {x, ring_neg k x, ring_inv k (x:A)} = 3 /\
    CARD {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))} = 3`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[CARD_DIFF] THEN CONV_TAC NUM_REDUCE_CONV]);;

let DICKSON_FIVE_LOWER_ENTRY = prove
 (`!k s p q r w d1 d2:A.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ s subfield_of k /\
        (!x. x IN s /\ ~(x = ring_0 k) /\ ~(x = ring_1 k) /\
             ~(x = ring_neg k (ring_1 k))
             ==> ring_mul k x x = ring_neg k (ring_1 k)) /\
        p IN ring_carrier k /\ q IN ring_carrier k /\
        r IN ring_carrier k /\ w IN ring_carrier k /\ ~(r = ring_0 k) /\
        ring_add k p w = ring_add k (ring_1 k) (ring_1 k) /\
        d1 IN s /\ ~(d1 = ring_0 k) /\ ~(d1 = ring_1 k) /\
        ring_mul k (ring_sub k (ring_mul k (ring_of_num k 2) d1)
                     (ring_add k p (ring_mul k w (ring_mul k d1 d1))))
                   (ring_inv k r) IN s /\
        d2 IN s /\ ~(d2 = ring_0 k) /\ ~(d2 = ring_1 k) /\
        ring_mul k
         (ring_sub k (ring_mul k (ring_of_num k 2) d2)
           (ring_add k (ring_sub k (ring_mul k (ring_of_num k 2) p) (ring_1 k))
              (ring_mul k (ring_sub k (ring_mul k (ring_of_num k 2) w)
                                      (ring_1 k))
                          (ring_mul k d2 d2))))
         (ring_inv k (ring_mul k (ring_of_num k 2) r)) IN s
        ==> r IN s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sq") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(d1:A) IN ring_carrier k /\ (d2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k r IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_mul k (ring_of_num k 2) r) =
    ring_mul k (ring_inv k (ring_of_num k 2)) (ring_inv k (r:A))`
  SUBST_ALL_TAC THENL [ASM_SIMP_TAC[RING_INV_MUL; RING_OF_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_of_num k 2 IN (s:A->bool) /\
    ring_inv k (ring_of_num k 2) IN (s:A->bool) /\
    ring_inv k (ring_of_num k 2) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_NUM THEN ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
      ASM_MESON_TAC[IN_SUBFIELD_INV];
      ASM_SIMP_TAC[RING_INV; RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k r IN (s:A->bool) ==> r IN s` MATCH_MP_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `r = ring_inv k (ring_inv k (r:A))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `i2 = ring_inv k (ring_of_num k 2:A)` THEN
  UNDISCH_TAC `ring_inv k (ring_of_num k 2) = (i2:A)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `ir = ring_inv k (r:A)` THEN
  UNDISCH_TAC `ring_inv k r = (ir:A)` THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_CASES_TAC `d1 = ring_neg k (ring_1 (k:A ring))` THENL
   [SUBGOAL_THEN
     `ir = ring_neg k
            (ring_mul k (ring_mul k i2 i2)
              (ring_mul k (ring_sub k (ring_mul k (ring_of_num k 2) d1)
                         (ring_add k p (ring_mul k w (ring_mul k d1 d1))))
                         (ir:A)))`
    SUBST1_TAC THENL
     [RING_TAC;
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                    MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                    MATCH_MP_TAC IN_SUBFIELD_INV; CONJ_TAC])];
    ALL_TAC] THEN
  ASM_CASES_TAC `d2 = ring_neg k (ring_1 (k:A ring))` THENL
   [SUBGOAL_THEN
     `ir = ring_neg k
            (ring_mul k i2
              (ring_mul k
               (ring_sub k (ring_mul k (ring_of_num k 2) d2)
                 (ring_add k
                   (ring_sub k (ring_mul k (ring_of_num k 2) p) (ring_1 k))
                   (ring_mul k
                     (ring_sub k (ring_mul k (ring_of_num k 2) w) (ring_1 k))
                     (ring_mul k d2 d2))))
               (ring_mul k i2 (ir:A))))`
    SUBST1_TAC THENL
     [RING_TAC;
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                    MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                    MATCH_MP_TAC IN_SUBFIELD_INV; CONJ_TAC])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k d1 d1 = ring_neg k (ring_1 k) /\
    ring_mul k d2 d2 = ring_neg k (ring_1 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "sq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `d2 = ring_mul k (ring_of_num k 2) (d1:A)` THENL
   [UNDISCH_TAC `~(ring_of_num k 3 = ring_0 (k:A ring))` THEN
    REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e = ring_sub k (ring_mul k (ring_of_num k 2) d1) (d2:A)` THEN
  SUBGOAL_THEN `(e:A) IN s /\ ~(e = ring_0 k)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN CONJ_TAC THENL
     [REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                    MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                    MATCH_MP_TAC IN_SUBFIELD_INV; CONJ_TAC]);
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_OF_NUM] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k e IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k (ring_sub k (ring_mul k (ring_of_num k 2) d1)
                           (ring_add k p (ring_mul k w (ring_mul k d1 d1))))
                           (ir:A))
     (ring_mul k
      (ring_sub k (ring_mul k (ring_of_num k 2) d2)
        (ring_add k
          (ring_sub k (ring_mul k (ring_of_num k 2) p) (ring_1 k))
          (ring_mul k
            (ring_sub k (ring_mul k (ring_of_num k 2) w) (ring_1 k))
            (ring_mul k d2 d2))))
      (ring_mul k i2 (ir:A))) =
    ring_mul k e ir`
  ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k e (ir:A) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rhs(concl th) = `ring_mul k e (ir:A)`)) THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                  MATCH_MP_TAC IN_SUBFIELD_INV; CONJ_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ir = ring_mul k (ring_mul k e ir) (ring_inv k (e:A))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!k e f x:A. ring_mul k e f = ring_1 k /\ e IN ring_carrier k /\
                  f IN ring_carrier k /\ x IN ring_carrier k
                  ==> x = ring_mul k (ring_mul k e x) f`) THEN
    ASM_REWRITE_TAC[];
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                  MATCH_MP_TAC IN_SUBFIELD_INV; CONJ_TAC])]);;

let SPECIAL_LINEAR_GROUP_MAT2_UNIPOTENT_WORD = prove
 (`!k a r i2 ir:A.
        a IN ring_carrier k /\ r IN ring_carrier k /\
        i2 IN ring_carrier k /\ ir IN ring_carrier k /\
        ring_mul k (ring_of_num k 2) i2 = ring_1 k /\
        ring_mul k r ir = ring_1 k
        ==> ring_matrix_mul k
             (ring_mat2 (ring_add k (ring_1 k) (ring_mul k a r))
                        (ring_neg k (ring_mul k (ring_mul k a a) r)) r
                        (ring_sub k (ring_1 k) (ring_mul k a r)))
             (ring_matrix_mul k
               (ring_mat2 (ring_1 k)
                  (ring_neg k (ring_mul k (ring_mul k (ring_of_num k 3) i2) ir))
                  (ring_0 k) (ring_1 k))
               (ring_matrix_mul k
                 (ring_mat2 (ring_add k (ring_1 k) (ring_mul k a r))
                            (ring_neg k (ring_mul k (ring_mul k a a) r)) r
                            (ring_sub k (ring_1 k) (ring_mul k a r)))
                 (ring_mat2 (ring_add k (ring_1 k) (ring_mul k a r))
                            (ring_neg k (ring_mul k (ring_mul k a a) r)) r
                            (ring_sub k (ring_1 k) (ring_mul k a r))))) =
            ring_mat2 (ring_neg k (ring_of_num k 2))
             (ring_add k
               (ring_neg k (ring_mul k (ring_mul k (ring_of_num k 3) i2) ir))
               (ring_mul k (ring_mul k (ring_of_num k 3) i2) a))
             (ring_0 k) (ring_neg k i2)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`p = ring_add k (ring_1 k) (ring_mul k a (r:A))`;
    `q = ring_neg k (ring_mul k (ring_mul k a a) (r:A))`;
    `w = ring_sub k (ring_1 k) (ring_mul k a (r:A))`;
    `t = ring_neg k (ring_mul k (ring_mul k (ring_of_num k 3) i2) (ir:A))`] THEN
  SUBGOAL_THEN
   `p IN ring_carrier k /\ q IN ring_carrier k /\
    w IN ring_carrier k /\ (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "q"; "w"; "t"] THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_1;
                 RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2] THEN
  MAP_EVERY ABBREV_TAC
   [`p2 = ring_add k (ring_mul k p p) (ring_mul k q (r:A))`;
    `q2 = ring_add k (ring_mul k p q) (ring_mul k q (w:A))`;
    `r2 = ring_add k (ring_mul k r p) (ring_mul k w (r:A))`;
    `w2 = ring_add k (ring_mul k r q) (ring_mul k w (w:A))`] THEN
  SUBGOAL_THEN
   `p2 IN ring_carrier k /\ q2 IN ring_carrier k /\
    r2 IN ring_carrier k /\ (w2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p2"; "q2"; "r2"; "w2"] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
  MAP_EVERY ABBREV_TAC
   [`x1 = ring_add k (ring_mul k (ring_1 k) p2) (ring_mul k t (r2:A))`;
    `x2 = ring_add k (ring_mul k (ring_1 k) q2) (ring_mul k t (w2:A))`;
    `x3 = ring_add k (ring_mul k (ring_0 k) p2) (ring_mul k (ring_1 k) (r2:A))`;
    `x4 = ring_add k (ring_mul k (ring_0 k) q2)
                     (ring_mul k (ring_1 k) (w2:A))`] THEN
  SUBGOAL_THEN
   `x1 IN ring_carrier k /\ x2 IN ring_carrier k /\
    x3 IN ring_carrier k /\ (x4:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x1"; "x2"; "x3"; "x4"] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_0; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  MAP_EVERY EXPAND_TAC ["x1"; "x2"; "x3"; "x4"] THEN
  MAP_EVERY EXPAND_TAC ["p2"; "q2"; "r2"; "w2"] THEN
  MAP_EVERY EXPAND_TAC ["p"; "q"; "w"; "t"] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let DICKSON_NORMAL_LOWER_ENTRY = prove
 (`!k (G:A^2^2->bool) s p q r w.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\
        G subgroup_of special_linear_group k /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        s subfield_of k /\
        (!b. b IN G /\ b$2$1 = ring_0 k
             ==> ring_mat2 (b$1$1) (ring_0 k) (ring_0 k) (b$2$2) IN G) /\
        ring_mat2 p q r w IN G /\
        ring_add k p w = ring_add k (ring_1 k) (ring_1 k) /\
        r IN s /\ ~(r = ring_0 k)
        ==> p IN s /\ q IN s /\ w IN s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nh") STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 p q r (w:A) IN group_carrier(special_linear_group k)`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
                GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN
   `ring_of_num k 2 IN (s:A->bool) /\ ring_of_num k 3 IN s /\
    ring_of_num k 4 IN s`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_NUM THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; t] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC)
   [`r:A`; `ring_of_num k 2:A`; `ring_of_num k 3:A`] THEN
  SUBGOAL_THEN
   `ring_inv k r IN (s:A->bool) /\ ring_inv k (ring_of_num k 2) IN s /\
    ring_inv k (ring_of_num k 3) IN s`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC IN_SUBFIELD_INV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`ir = ring_inv k (r:A)`; `i2 = ring_inv k (ring_of_num k 2:A)`;
    `i3 = ring_inv k (ring_of_num k 3:A)`] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    can (find_term ((=) `ring_inv:A ring->A->A`)) (lhs(concl th))))) THEN
  SUBGOAL_THEN
   `ir IN ring_carrier k /\ i2 IN ring_carrier k /\
    (i3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = ring_mul k (ring_sub k p (ring_1 k)) (ir:A)` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p = ring_add k (ring_1 k) (ring_mul k a r) /\
    q = ring_neg k (ring_mul k (ring_mul k a a) r) /\
    w = ring_sub k (ring_1 k) (ring_mul k a (r:A))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `t = ring_neg k (ring_mul k (ring_mul k (ring_of_num k 3) i2) (ir:A))` THEN
  SUBGOAL_THEN `(t:A) IN s` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; CONJ_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN s` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2 (ring_add k (ring_1 k) (ring_mul k a r))
                (ring_neg k (ring_mul k (ring_mul k a a) r)) r
                (ring_sub k (ring_1 k) (ring_mul k a (r:A))) IN
      (G:A^2^2->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_mat2 p q r (w:A) IN G` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `r:A`; `i2:A`; `ir:A`]
      SPECIAL_LINEAR_GROUP_MAT2_UNIPOTENT_WORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`;
      `ring_neg k (ring_of_num k 2):A`;
      `ring_add k t (ring_mul k (ring_mul k (ring_of_num k 3) i2) (a:A))`;
      `ring_neg k (i2:A)`] DICKSON_NORMAL_UPPER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        fst(strip_comb(lhs(concl th))) =
        `ring_matrix_mul:A ring->A^2^2->A^2^2->A^2^2`)) THEN
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; USE_THEN "mul" MATCH_MP_TAC;
                    CONJ_TAC]) THEN
      USE_THEN "T" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `a = ring_mul k
           (ring_sub k
             (ring_neg k
               (ring_mul k (ring_neg k i2)
                 (ring_add k t
                   (ring_mul k (ring_mul k (ring_of_num k 3) i2) a))))
             (ring_mul k i2 t))
           (ring_mul k (ring_of_num k 4) (i3:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!k a t i2 i3:A.
          ring_mul k (ring_of_num k 2) i2 = ring_1 k /\
          ring_mul k (ring_of_num k 3) i3 = ring_1 k /\
          a IN ring_carrier k /\ t IN ring_carrier k /\
          i2 IN ring_carrier k /\ i3 IN ring_carrier k
          ==> a = ring_mul k
                   (ring_sub k
                     (ring_neg k
                       (ring_mul k (ring_neg k i2)
                         (ring_add k t
                           (ring_mul k (ring_mul k (ring_of_num k 3) i2) a))))
                     (ring_mul k i2 t))
                   (ring_mul k (ring_of_num k 4) i3)`) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                    MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                    CONJ_TAC])];
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_ADD;
                  MATCH_MP_TAC IN_SUBFIELD_SUB; MATCH_MP_TAC IN_SUBFIELD_1;
                  CONJ_TAC])]);;

let DICKSON_NORMAL_UNIPOTENT = prove
 (`!k (G:A^2^2->bool) s p q r w.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        G subgroup_of special_linear_group k /\ FINITE G /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        s subfield_of k /\ FINITE s /\ 5 <= CARD s /\
        (!b. b IN G /\ b$2$1 = ring_0 k
             ==> ring_mat2 (b$1$1) (ring_0 k) (ring_0 k) (b$2$2) IN G) /\
        ring_mat2 p q r w IN G /\
        ring_add k p w = ring_add k (ring_1 k) (ring_1 k)
        ==> p IN s /\ q IN s /\ r IN s /\ w IN s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nh") STRIP_ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 p q r (w:A) IN group_carrier(special_linear_group k)`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
                GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC] THEN
  ASM_CASES_TAC `r = ring_0 (k:A ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `p = ring_1 (k:A ring) /\ w = ring_1 k` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k (ring_sub k p (ring_1 k)) (ring_sub k p (ring_1 k)) =
        ring_0 (k:A ring)`
      MP_TAC THENL [RING_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_1; RING_SUB_EQ_0] THEN
      DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN RING_TAC;
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    ASM_MESON_TAC[IN_SUBFIELD_0; IN_SUBFIELD_1];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN
   `{t | t IN ring_carrier k /\
         ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G} = (s:A->bool)`
  ASSUME_TAC THENL
   [USE_THEN "T" (fun th -> REWRITE_TAC[EXTENSION; IN_ELIM_THM; th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `CARD(s:A->bool) - 1`]
    DICKSON_TRACE_TWO_COSETS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `ring_mat2 p q r (w:A)` THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
      X_GEN_TAC `g:A^2^2` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`;
                     `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`; `(g:A^2^2)$2$1`;
                     `(g:A^2^2)$2$2`] DICKSON_NORMAL_COSET_COUNT) THEN
      REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL
   [UNDISCH_TAC `5 <= CARD(s:A->bool)` THEN ARITH_TAC;
    DISCH_THEN(LABEL_TAC "tight")] THEN
  USE_THEN "tight" (MP_TAC o SPEC `ring_mat2 p q r (w:A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MAT2_COMPONENT]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`;
                 `p:A`; `q:A`; `r:A`; `w:A`] DICKSON_NORMAL_COSET_COUNT) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_CARD_5) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sq")) THEN
  SUBGOAL_THEN `~(ring_of_num k 3 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_CONV `5 divides (3:num)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:A) IN s` ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`;
                   `p:A`; `q:A`; `r:A`; `w:A`] DICKSON_NORMAL_LOWER_ENTRY) THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(ring_mul k (ring_of_num k 2) r = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2
     (ring_sub k (ring_mul k (ring_of_num k 2) p) (ring_1 k))
     (ring_mul k (ring_of_num k 2) q) (ring_mul k (ring_of_num k 2) r)
     (ring_sub k (ring_mul k (ring_of_num k 2) w) (ring_1 (k:A ring))) IN G`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2
       (ring_sub k (ring_mul k (ring_of_num k 2) p) (ring_1 k))
       (ring_mul k (ring_of_num k 2) q) (ring_mul k (ring_of_num k 2) r)
       (ring_sub k (ring_mul k (ring_of_num k 2) w) (ring_1 (k:A ring))) =
      ring_matrix_mul k (ring_mat2 p q r w) (ring_mat2 p q r w)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
      REPEAT CONJ_TAC THEN RING_TAC;
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_sub k (ring_mul k (ring_of_num k 2) p) (ring_1 k))
               (ring_sub k (ring_mul k (ring_of_num k 2) w) (ring_1 k)) =
    ring_add k (ring_1 k) (ring_1 (k:A ring))`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    ALL_TAC] THEN
  USE_THEN "tight" (MP_TAC o SPEC
   `ring_mat2
     (ring_sub k (ring_mul k (ring_of_num k 2) p) (ring_1 k))
     (ring_mul k (ring_of_num k 2) q) (ring_mul k (ring_of_num k 2) r)
     (ring_sub k (ring_mul k (ring_of_num k 2) w) (ring_1 (k:A ring)))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MAT2_COMPONENT]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`;
                 `ring_sub k (ring_mul k (ring_of_num k 2) p) (ring_1 k):A`;
                 `ring_mul k (ring_of_num k 2) q:A`;
                 `ring_mul k (ring_of_num k 2) r:A`;
                 `ring_sub k (ring_mul k (ring_of_num k 2) w) (ring_1 k):A`]
    DICKSON_NORMAL_COSET_COUNT) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `r = ring_mul k (ring_inv k (ring_of_num k 2))
                     (ring_mul k (ring_of_num k 2) (r:A))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_inv k (ring_of_num k 2) IN ring_carrier (k:A ring)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
      RING_TAC;
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_NUM THEN ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF]];
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `p:A`; `q:A`; `r:A`; `w:A`;
                   `d:A`; `d':A`] DICKSON_FIVE_LOWER_ENTRY) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Dickson's lemma in the form used for FLT.                                 *)
(* Let G <= SL_2(k) be finite, with ring_char k <> 2, [1,1;0,1] in G and     *)
(* some [1,0;m,1] in G with m <> 0. The upper entries form a finite subfield *)
(* F (DICKSON_UPPER_SUBFIELD). If |F| = 3, k has characteristic 3 and t^3 =  *)
(* t for these entries. Otherwise |F| >= 5, and conjugating by the           *)
(* [1,-w;0,1] of DICKSON_BOREL_NORMALIZE gives a normalized group with the   *)
(* same upper entries (DICKSON_BOREL_CONJUGATE). There the conjugate         *)
(* [1-wm,-w^2 m;m,1+wm] of [1,0;m,1] has its entries in F, so w is in F and  *)
(* G itself is normalized (DICKSON_SUBFIELD_NORMALIZED); so every element of *)
(* trace 2 in G has its entries in F (DICKSON_SUBFIELD_UNIPOTENT). In        *)
(* particular [1,0;t,1] in G puts t in F, and conversely [1,0;t,1] =         *)
(* [1,-1/m;0,1] [1,0;m,1] [1,-t/m^2;0,1] [1,0;-m,1] [1,1/m;0,1]              *)
(* (SPECIAL_LINEAR_GROUP_MAT2_LOWER_FROM_UPPER). So the lower entries form F *)
(* as well (DICKSON_UPPER_LOWER_SUBFIELD). Finally a subgroup of SL_2(k)     *)
(* containing [1,t;0,1] and [1,0;t,1] for all t in F contains SL_2(F), as    *)
(* [a,b;c,d] = [1,(a-1)/c;0,1] [1,0;c,1] [1,(d-1)/c;0,1] when c <> 0         *)
(* (RING_MAT2_UPPER_LOWER_UPPER, DICKSON_SPECIAL_LINEAR_SUBFIELD).           *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_MAT2_LOWER_FROM_UPPER = prove
 (`!k m n u t:A.
        m IN ring_carrier k /\ n IN ring_carrier k /\
        u IN ring_carrier k /\ t IN ring_carrier k /\
        ring_mul k m n = ring_1 k /\
        ring_mul k (ring_mul k m m) u = ring_neg k t
        ==> ring_matrix_mul k
             (ring_mat2 (ring_1 k) (ring_neg k n) (ring_0 k) (ring_1 k))
             (ring_matrix_mul k (ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 k))
               (ring_matrix_mul k (ring_mat2 (ring_1 k) u (ring_0 k) (ring_1 k))
                 (ring_matrix_mul k
                   (ring_mat2 (ring_1 k) (ring_0 k) (ring_neg k m) (ring_1 k))
                   (ring_mat2 (ring_1 k) n (ring_0 k) (ring_1 k))))) =
            ring_mat2 (ring_1 k) (ring_0 k) t (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul k
     (ring_mat2 (ring_1 k) (ring_0 k) (ring_neg k m) (ring_1 k))
     (ring_mat2 (ring_1 k) n (ring_0 k) (ring_1 k)) =
    ring_mat2 (ring_1 k) n (ring_neg k m) (ring_0 (k:A ring))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG;
                 RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k (ring_mat2 (ring_1 k) u (ring_0 k) (ring_1 k))
     (ring_mat2 (ring_1 k) n (ring_neg k m) (ring_0 k)) =
    ring_mat2 (ring_sub k (ring_1 k) (ring_mul k u m)) n
              (ring_neg k m) (ring_0 (k:A ring))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG;
                 RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k (ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 k))
     (ring_mat2 (ring_sub k (ring_1 k) (ring_mul k u m)) n
                (ring_neg k m) (ring_0 k)) =
    ring_mat2 (ring_sub k (ring_1 k) (ring_mul k u m)) n t
              (ring_1 (k:A ring))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL;
                 RING_SUB; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL;
               RING_SUB; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let DICKSON_BOREL_CONJUGATE = prove
 (`!k (G:A^2^2->bool) s w H.
        field k /\ G subgroup_of special_linear_group k /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        w IN ring_carrier k /\
        (!b. b IN G /\ b$2$1 = ring_0 k
             ==> ring_matrix_mul k
                  (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k))
                  (ring_matrix_mul k
                    (ring_mat2 (b$1$1) (ring_0 k) (ring_0 k) (b$2$2))
                    (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k)
                               (ring_1 k))) IN G) /\
        H = IMAGE (group_conjugation (special_linear_group k)
                    (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k)
                               (ring_1 k))) G
        ==> H subgroup_of special_linear_group k /\
            (FINITE G ==> FINITE H) /\
            (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN H <=>
                 t IN s) /\
            (!b. b IN H /\ b$2$1 = ring_0 k
                 ==> ring_mat2 (b$1$1) (ring_0 k) (ring_0 k) (b$2$2) IN H)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nh") SUBST1_TAC))))) THEN
  ABBREV_TAC
   `a = ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k) (ring_1 (k:A ring))` THEN
  SUBGOAL_THEN
   `a IN group_carrier(special_linear_group k) /\
    group_inv (special_linear_group k) a =
    ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 (k:A ring)) /\
    ring_matrix_inv k (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k)) = a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; SPECIAL_LINEAR_GROUP] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k (ring_1 k) (ring_1 k))
                 (ring_mul k (ring_neg k w) (ring_0 k)) = ring_1 (k:A ring) /\
      ring_sub k (ring_mul k (ring_1 k) (ring_1 k))
                 (ring_mul k w (ring_0 k)) = ring_1 (k:A ring)`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_NEG; RING_0; RING_1;
                 RING_NEG_NEG; RING_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G:A^2^2->bool) SUBSET group_carrier(special_linear_group k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2^2.
      x IN IMAGE (group_conjugation (special_linear_group k) a) G <=>
      x IN group_carrier(special_linear_group k) /\
      ring_matrix_mul k (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k))
                        (ring_matrix_mul k x a) IN G`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `x:A^2^2` THEN
    ASM_CASES_TAC `(x:A^2^2) IN group_carrier(special_linear_group k)` THENL
     [ASM_SIMP_TAC[IN_IMAGE_GROUP_CONJUGATION] THEN
      REWRITE_TAC[group_conjugation] THEN
      ASM_SIMP_TAC[GROUP_INV_INV] THEN
      ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`special_linear_group(k:A ring):(A^2^2)group`; `a:A^2^2`;
                     `G:A^2^2->bool`] IMAGE_GROUP_CONJUGATION_SUBSET) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  UNDISCH_THEN
   `ring_matrix_inv k (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k)) =
    (a:A^2^2)` (K ALL_TAC) THEN
  SUBGOAL_THEN `!t:A. t IN s ==> t IN ring_carrier k` ASSUME_TAC THENL
   [X_GEN_TAC `t:A` THEN USE_THEN "T" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN
      group_carrier(special_linear_group(k:A ring))`
    MP_TAC THENL [ASM SET_TAC[]; SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `special_linear_group(k:A ring):(A^2^2)group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
    SIMP_TAC[FINITE_IMAGE];
    X_GEN_TAC `t:A` THEN USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `(t:A) IN ring_carrier k` THENL
     [SUBGOAL_THEN
       `ring_matrix_mul k (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k))
         (ring_matrix_mul k (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
                            a) =
        ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 (k:A ring))`
      SUBST1_TAC THENL
       [EXPAND_TAC "a" THEN
        SUBGOAL_THEN
         `ring_matrix_mul k (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
           (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k) (ring_1 k)) =
          ring_mat2 (ring_1 k) (ring_sub k t w) (ring_0 k) (ring_1 (k:A ring))`
        SUBST1_TAC THENL
         [SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MAT2_EQ;
                   ASSUME `(w:A) IN ring_carrier k`;
                   ASSUME `(t:A) IN ring_carrier k`] THEN
          REPEAT CONJ_TAC THEN RING_TAC;
          ALL_TAC] THEN
        SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_SUB; RING_MAT2_EQ;
                 ASSUME `(w:A) IN ring_carrier k`;
                 ASSUME `(t:A) IN ring_carrier k`] THEN
        REPEAT CONJ_TAC THEN RING_TAC;
        USE_THEN "T" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM SET_TAC[]];
      ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN ASM_MESON_TAC[]];
    X_GEN_TAC `b:A^2^2` THEN USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 ((b:A^2^2)$1$1) (b$1$2) (ring_0 k) (b$2$2) = b`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY ABBREV_TAC
     [`x = (b:A^2^2)$1$1`; `y = (b:A^2^2)$1$2`; `z = (b:A^2^2)$2$2`] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      rhs(concl th) = `b:A^2^2`)) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_MAT2_COMPONENT]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      rand(concl th) =
      `group_carrier(special_linear_group(k:A ring)):A^2^2->bool`)) THEN
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul k (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k))
       (ring_matrix_mul k (ring_mat2 x y (ring_0 k) z) a) =
      ring_mat2 x (ring_add k (ring_sub k y (ring_mul k x w))
                              (ring_mul k w z))
                (ring_0 k) (z:A)`
    ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN
      SUBGOAL_THEN
       `ring_matrix_mul k (ring_mat2 x y (ring_0 k) z)
         (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k) (ring_1 k)) =
        ring_mat2 x (ring_sub k y (ring_mul k x w)) (ring_0 k) (z:A)`
      SUBST1_TAC THENL
       [SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MAT2_EQ;
                 ASSUME `(w:A) IN ring_carrier k`;
                 ASSUME `(x:A) IN ring_carrier k`;
                 ASSUME `(y:A) IN ring_carrier k`;
                 ASSUME `(z:A) IN ring_carrier k`] THEN
        REPEAT CONJ_TAC THEN RING_TAC;
        ALL_TAC] THEN
      SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_SUB; RING_MUL;
               RING_MAT2_EQ; ASSUME `(w:A) IN ring_carrier k`;
               ASSUME `(x:A) IN ring_carrier k`;
               ASSUME `(y:A) IN ring_carrier k`;
               ASSUME `(z:A) IN ring_carrier k`] THEN
      REPEAT CONJ_TAC THEN RING_TAC;
      ALL_TAC] THEN
    USE_THEN "nh" (MP_TAC o SPEC
     `ring_mat2 x (ring_add k (ring_sub k y (ring_mul k x w))
                              (ring_mul k w z))
                (ring_0 k) (z:A)`) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        fst(strip_comb(lhs(concl th))) =
        `ring_matrix_mul:A ring->A^2^2->A^2^2->A^2^2`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0] THEN
    UNDISCH_TAC
     `ring_sub k (ring_mul k x z) (ring_mul k y (ring_0 k)) =
      ring_1 (k:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    DISCH_TAC THEN RING_TAC]);;

let DICKSON_SUBFIELD_NORMALIZED = prove
 (`!k (G:A^2^2->bool) s m.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        G subgroup_of special_linear_group k /\ FINITE G /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        s subfield_of k /\ FINITE s /\ 5 <= CARD s /\
        ~(m = ring_0 k) /\ ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 k) IN G
        ==> m IN s /\
            !b. b IN G /\ b$2$1 = ring_0 k
                ==> ring_mat2 (b$1$1) (ring_0 k) (ring_0 k) (b$2$2) IN G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN G ==> x IN group_carrier(special_linear_group k)`
  (LABEL_TAC "sl") THENL
   [FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
                GEN_REWRITE_RULE I [subgroup_of]);
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN `(m:A) IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "sl" (MP_TAC o SPEC
     `ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 (k:A ring))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{t | t IN ring_carrier k /\
         ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G} = (s:A->bool)`
  ASSUME_TAC THENL
   [USE_THEN "T" (fun th -> REWRITE_TAC[EXTENSION; IN_ELIM_THM; th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k) IN
    (G:A^2^2->bool)`
  ASSUME_TAC THENL
   [USE_THEN "T" (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[IN_SUBFIELD_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`] DICKSON_BOREL_NORMALIZE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 (k:A ring))` THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
      UNDISCH_TAC `5 <= CARD(s:A->bool)` THEN ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
   `H = IMAGE (group_conjugation (special_linear_group k)
                (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k) (ring_1 k)))
              (G:A^2^2->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`; `w:A`;
                 `H:A^2^2->bool`] DICKSON_BOREL_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "TH") (LABEL_TAC "nhH")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k m IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_sub k (ring_1 k) (ring_mul k w m))
              (ring_neg k (ring_mul k (ring_mul k w w) m)) m
              (ring_add k (ring_1 k) (ring_mul k w m)) IN (H:A^2^2->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_sub k (ring_1 k) (ring_mul k w m))
                (ring_neg k (ring_mul k (ring_mul k w w) m)) m
                (ring_add k (ring_1 k) (ring_mul k w m)) =
      group_conjugation (special_linear_group k)
       (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k) (ring_1 k))
       (ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 (k:A ring)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_conjugation; SPECIAL_LINEAR_GROUP] THEN
      SUBGOAL_THEN
       `ring_matrix_inv k
         (ring_mat2 (ring_1 k) (ring_neg k w) (ring_0 k) (ring_1 k)) =
        ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 (k:A ring))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_sub k (ring_mul k (ring_1 k) (ring_1 k))
                     (ring_mul k (ring_neg k w) (ring_0 k)) =
          ring_1 (k:A ring)`
        ASSUME_TAC THENL
         [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
            is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
          RING_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_NEG; RING_0; RING_1;
                     RING_NEG_NEG; RING_NEG_0];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul k (ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 k))
         (ring_mat2 (ring_1 k) w (ring_0 k) (ring_1 k)) =
        ring_mat2 (ring_1 k) w m
                  (ring_add k (ring_mul k m w) (ring_1 (k:A ring)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
        REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
          is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
        REPEAT CONJ_TAC THEN RING_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_ADD;
                   RING_MUL; RING_MAT2_EQ] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
      REPEAT CONJ_TAC THEN RING_TAC;
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `H:A^2^2->bool`; `s:A->bool`;
    `ring_sub k (ring_1 k) (ring_mul k w m):A`;
    `ring_neg k (ring_mul k (ring_mul k w w) m):A`; `m:A`;
    `ring_add k (ring_1 k) (ring_mul k w m):A`] DICKSON_NORMAL_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `(w:A) IN s` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `w = ring_mul k (ring_sub k (ring_1 k)
                        (ring_sub k (ring_1 k) (ring_mul k w m)))
                     (ring_inv k (m:A))`
    SUBST1_TAC THENL
     [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
      RING_TAC;
      REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                    MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                    MATCH_MP_TAC IN_SUBFIELD_INV; MATCH_MP_TAC IN_SUBFIELD_1;
                    CONJ_TAC])];
    ALL_TAC] THEN
  SUBGOAL_THEN `H:A^2^2->bool = G` SUBST_ALL_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC IMAGE_GROUP_CONJUGATION_SUBGROUP THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "T" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                  MATCH_MP_TAC IN_SUBFIELD_INV; MATCH_MP_TAC IN_SUBFIELD_1;
                  CONJ_TAC]);
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; USE_THEN "nhH" ACCEPT_TAC]);;

let DICKSON_SUBFIELD_UNIPOTENT = prove
 (`!k (G:A^2^2->bool) s m p q r w.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        G subgroup_of special_linear_group k /\ FINITE G /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        s subfield_of k /\ FINITE s /\ 5 <= CARD s /\
        ~(m = ring_0 k) /\ ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 k) IN G /\
        ring_mat2 p q r w IN G /\
        ring_add k p w = ring_add k (ring_1 k) (ring_1 k)
        ==> p IN s /\ q IN s /\ r IN s /\ w IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC DICKSON_NORMAL_UNIPOTENT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `G:A^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`; `m:A`]
    DICKSON_SUBFIELD_NORMALIZED) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let DICKSON_UPPER_LOWER_SUBFIELD = prove
 (`!k (G:A^2^2->bool) m.
        field k /\ ~(ring_char k = 2) /\
        G subgroup_of special_linear_group k /\ FINITE G /\
        ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k) IN G /\
        ~(m = ring_0 k) /\ ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 k) IN G
        ==> ring_char k = 3 /\
            (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G
                 ==> ring_pow k t 3 = t) \/
            ?s. s subfield_of k /\ FINITE s /\
                (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=>
                     t IN s) /\
                (!t. ring_mat2 (ring_1 k) (ring_0 k) t (ring_1 k) IN G <=>
                     t IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN G ==> x IN group_carrier(special_linear_group k)`
  (LABEL_TAC "sl") THENL
   [FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
                GEN_REWRITE_RULE I [subgroup_of]);
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN `(m:A) IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "sl" (MP_TAC o SPEC
     `ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 (k:A ring))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`] DICKSON_UPPER_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 (k:A ring))` THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {t | t IN ring_carrier k /\
             ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN
             (G:A^2^2->bool)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> (t:A) IN s`
  (LABEL_TAC "T") THENL
   [X_GEN_TAC `t:A` THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    USE_THEN "sl" (MP_TAC o SPEC
     `ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 (k:A ring))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_CHAR_DIVIDES_CARD) THEN
    MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[IN_SUBFIELD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_0 k = ring_neg k (ring_1 (k:A ring))) /\
    ~(ring_1 k = ring_neg k (ring_1 (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(ring_1 k = ring_0 (k:A ring))`;
      UNDISCH_TAC `~(ring_of_num k 2 = ring_0 (k:A ring))`] THEN
    REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_0 k, ring_1 k, ring_neg k (ring_1 k)} SUBSET (s:A->bool) /\
    CARD {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))} = 3`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0; IN_SUBFIELD_1;
                 IN_SUBFIELD_NEG] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= CARD(s:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `CARD(s:A->bool) = 3` THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_CHAR_DIVIDES_CARD) THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_3];
      ALL_TAC] THEN
    USE_THEN "T" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `s = {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))}`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `t:A` THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `5 <= CARD(s:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE
     `3 <= n /\ ~(n = 3) /\ ~(n = 4) ==> 5 <= (n:num)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_CHAR_DIVIDES_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`ring_char(k:A ring)`; `2:num`; `2:num`] PRIME_DIVPROD) THEN
    ASM_SIMP_TAC[ARITH; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  DISJ2_TAC THEN EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`; `m:A`]
    DICKSON_SUBFIELD_NORMALIZED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nhH")) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k m IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  X_GEN_TAC `t:A` THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
     [USE_THEN "sl" (MP_TAC o SPEC
       `ring_mat2 (ring_1 k) (ring_0 k) t (ring_1 (k:A ring))`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`; `ring_1 k:A`;
      `ring_0 k:A`; `t:A`; `ring_1 k:A`] DICKSON_NORMAL_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `n = ring_inv k (m:A)` THEN
  SUBGOAL_THEN `(n:A) IN s` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                  MATCH_MP_TAC IN_SUBFIELD_INV; MATCH_MP_TAC IN_SUBFIELD_1;
                  CONJ_TAC]);
    ALL_TAC] THEN
  UNDISCH_TAC `ring_inv k m = (n:A)` THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:A) IN s` THEN
    UNDISCH_TAC `s SUBSET ring_carrier (k:A ring)` THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_neg k (ring_mul k t (ring_mul k n (n:A)))` THEN
  SUBGOAL_THEN `(u:A) IN s` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                  MATCH_MP_TAC IN_SUBFIELD_INV; MATCH_MP_TAC IN_SUBFIELD_1;
                  CONJ_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A) IN s` THEN
    UNDISCH_TAC `s SUBSET ring_carrier (k:A ring)` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A`; `n:A`; `u:A`; `t:A`]
    SPECIAL_LINEAR_GROUP_MAT2_LOWER_FROM_UPPER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN
    UNDISCH_TAC `ring_mul k m n = ring_1 (k:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    DISCH_TAC THEN RING_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REPEAT(FIRST [USE_THEN "mul" MATCH_MP_TAC; CONJ_TAC]) THENL
   [USE_THEN "T" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_NEG;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; MATCH_MP_TAC IN_SUBFIELD_SUB;
                  MATCH_MP_TAC IN_SUBFIELD_INV; MATCH_MP_TAC IN_SUBFIELD_1;
                  CONJ_TAC]);
    ASM_REWRITE_TAC[];
    USE_THEN "T" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `ring_mat2 (ring_1 k) (ring_0 k) (ring_neg k m) (ring_1 k) =
      ring_matrix_inv k
       (ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 (k:A ring)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_sub k (ring_mul k (ring_1 k) (ring_1 k))
                   (ring_mul k (ring_0 k) m) = ring_1 (k:A ring)`
      ASSUME_TAC THENL
       [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
          is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
        RING_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_0; RING_1; RING_NEG_0];
      USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "T" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]);;

let RING_MAT2_UPPER_LOWER_UPPER = prove
 (`!k p q r w e:A.
        p IN ring_carrier k /\ q IN ring_carrier k /\ r IN ring_carrier k /\
        w IN ring_carrier k /\ e IN ring_carrier k /\
        ring_mul k r e = ring_1 k /\
        ring_sub k (ring_mul k p w) (ring_mul k q r) = ring_1 k
        ==> ring_mat2 p q r w =
            ring_matrix_mul k
             (ring_mat2 (ring_1 k) (ring_mul k (ring_sub k p (ring_1 k)) e)
                        (ring_0 k) (ring_1 k))
             (ring_matrix_mul k (ring_mat2 (ring_1 k) (ring_0 k) r (ring_1 k))
               (ring_mat2 (ring_1 k) (ring_mul k (ring_sub k w (ring_1 k)) e)
                          (ring_0 k) (ring_1 k)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul k (ring_mat2 (ring_1 k) (ring_0 k) r (ring_1 k))
     (ring_mat2 (ring_1 k) (ring_mul k (ring_sub k w (ring_1 k)) e)
                (ring_0 k) (ring_1 k)) =
    ring_mat2 (ring_1 k) (ring_mul k (ring_sub k w (ring_1 k)) e) r
              (ring_add k
                (ring_mul k r (ring_mul k (ring_sub k w (ring_1 k)) e))
                (ring_1 (k:A ring)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_SUB; RING_MUL;
                 RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`x = ring_mul k (ring_sub k p (ring_1 k)) (e:A)`;
    `y = ring_mul k (ring_sub k w (ring_1 k)) (e:A)`] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k r y) (ring_1 k) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
  MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let DICKSON_SPECIAL_LINEAR_SUBFIELD = prove
 (`!k (G:A^2^2->bool) s a b c d.
        field k /\ G subgroup_of special_linear_group k /\ s subfield_of k /\
        (!t. t IN s ==> ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G) /\
        (!t. t IN s ==> ring_mat2 (ring_1 k) (ring_0 k) t (ring_1 k) IN G) /\
        a IN s /\ b IN s /\ c IN s /\ d IN s /\
        ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k
        ==> ring_mat2 a b c d IN G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "T")
   (CONJUNCTS_THEN2 (LABEL_TAC "L") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q r w:A.
      p IN s /\ q IN s /\ r IN s /\ w IN s /\ ~(r = ring_0 k) /\
      ring_sub k (ring_mul k p w) (ring_mul k q r) = ring_1 k
      ==> ring_mat2 p q r w IN G`
  (LABEL_TAC "nz") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(p:A) IN ring_carrier k /\ q IN ring_carrier k /\
      r IN ring_carrier k /\ w IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A`; `q:A`; `r:A`; `w:A`; `ring_inv k r:A`]
      RING_MAT2_UPPER_LOWER_UPPER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_THEN SUBST1_TAC] THEN
    REPEAT(FIRST [USE_THEN "mul" MATCH_MP_TAC; CONJ_TAC]) THENL
     [USE_THEN "T" MATCH_MP_TAC; USE_THEN "L" MATCH_MP_TAC;
      USE_THEN "T" MATCH_MP_TAC] THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_MUL;
                    MATCH_MP_TAC IN_SUBFIELD_SUB; MATCH_MP_TAC IN_SUBFIELD_INV;
                    MATCH_MP_TAC IN_SUBFIELD_1; CONJ_TAC]);
    ALL_TAC] THEN
  ASM_CASES_TAC `c = ring_0 (k:A ring)` THENL
   [ALL_TAC; USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\ d IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 a b (ring_0 k) d =
    ring_matrix_mul k (ring_mat2 (ring_add k a b) b d d)
     (ring_mat2 (ring_1 k) (ring_0 k) (ring_neg k (ring_1 k))
                (ring_1 (k:A ring)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_0; RING_1; RING_NEG;
                 RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_ADD THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k = ring_0 (k:A ring))` THEN
      REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ring_sub k (ring_mul k a d) (ring_mul k b (ring_0 k)) =
        ring_1 (k:A ring)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      RING_TAC;
      UNDISCH_TAC
       `ring_sub k (ring_mul k a d) (ring_mul k b (ring_0 k)) =
        ring_1 (k:A ring)` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
      DISCH_TAC THEN RING_TAC];
    USE_THEN "L" MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBFIELD_NEG THEN
    ASM_SIMP_TAC[IN_SUBFIELD_1]]);;

(* ------------------------------------------------------------------------- *)
(* Towards the GL_2 form: rational lines.                                    *)
(* If h = [p,q;r,w] is invertible and maps e1, e2 and e1 + e2 to multiples   *)
(* c1 v1, c2 v2 and c3 v3 of vectors with entries in a subfield F, then      *)
(* solving c1 v1 + c2 v2 = c3 v3 by Cramer's rule in F shows that h is c3    *)
(* times a matrix with entries in F (SUBFIELD_RATIONAL_LINES).               *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_RATIONAL_LINES = prove
 (`!k s p q r w c1 c2 c3 x1 y1 x2 y2 x3 y3:A.
        field k /\ s subfield_of k /\
        c1 IN ring_carrier k /\ c2 IN ring_carrier k /\ c3 IN ring_carrier k /\
        x1 IN s /\ y1 IN s /\ x2 IN s /\ y2 IN s /\ x3 IN s /\ y3 IN s /\
        p = ring_mul k c1 x1 /\ r = ring_mul k c1 y1 /\
        q = ring_mul k c2 x2 /\ w = ring_mul k c2 y2 /\
        ring_add k p q = ring_mul k c3 x3 /\
        ring_add k r w = ring_mul k c3 y3 /\
        ~(ring_sub k (ring_mul k p w) (ring_mul k q r) = ring_0 k)
        ==> ?c a b d e. c IN ring_carrier k /\
                        a IN s /\ b IN s /\ d IN s /\ e IN s /\
                        p = ring_mul k c a /\ q = ring_mul k c b /\
                        r = ring_mul k c d /\ w = ring_mul k c e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th))))) THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ y1 IN ring_carrier k /\
    x2 IN ring_carrier k /\ y2 IN ring_carrier k /\
    x3 IN ring_carrier k /\ y3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `e = ring_sub k (ring_mul k x1 y2) (ring_mul k x2 (y1:A))` THEN
  SUBGOAL_THEN `(e:A) IN s /\ e IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN CONJ_TAC THENL
     [REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_SUB;
                    MATCH_MP_TAC IN_SUBFIELD_MUL; CONJ_TAC]);
      ASM_SIMP_TAC[RING_SUB; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(e = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_sub k (ring_mul k (ring_mul k c1 x1) (ring_mul k c2 y2))
                   (ring_mul k (ring_mul k c2 x2) (ring_mul k c1 y1)) =
        ring_0 (k:A ring))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k (ring_mul k c1 x1) (ring_mul k c2 y2))
                 (ring_mul k (ring_mul k c2 x2) (ring_mul k c1 y1)) =
      ring_mul k (ring_mul k c1 c2) (e:A)`
    SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN RING_TAC;
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k e IN (s:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k e IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`al = ring_mul k (ring_sub k (ring_mul k x3 y2) (ring_mul k x2 y3))
                     (ring_inv k (e:A))`;
    `be = ring_mul k (ring_sub k (ring_mul k x1 y3) (ring_mul k x3 y1))
                     (ring_inv k (e:A))`] THEN
  SUBGOAL_THEN `(al:A) IN s /\ (be:A) IN s` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "be"] THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC IN_SUBFIELD_SUB;
                  MATCH_MP_TAC IN_SUBFIELD_MUL; CONJ_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(al:A) IN ring_carrier k /\ (be:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `c1 = ring_mul k c3 al /\ c2 = ring_mul k c3 (be:A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "be"] THEN CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`c3:A`; `ring_mul k al x1:A`; `ring_mul k be x2:A`;
    `ring_mul k al y1:A`; `ring_mul k be y2:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The normalizer of SL_2(F).                                                *)
(* If x = [p,q;r,w] <> 1 has entries in a subfield F and fixes v, then v is  *)
(* a multiple of a vector with entries in F, since one of (p - 1) v1 + q v2  *)
(* = 0 and r v1 + (w - 1) v2 = 0 is a nontrivial equation over F             *)
(* (SUBFIELD_FIXED_VECTOR_RATIONAL). Let G <= SL_2(k) be finite, with        *)
(* [1,t;0,1] and [1,0;t,1] in G exactly for t in F, |F| >= 5 and 2 <> 0,     *)
(* and let h in GL_2(k) normalize G. If x in G has trace 2, x <> 1 and x z   *)
(* = z, then h x h^-1 is in G with trace 2, so it has entries in F           *)
(* (DICKSON_SUBFIELD_UNIPOTENT), and it fixes h z, so h z is a multiple of   *)
(* a vector with entries in F (DICKSON_NORMALIZER_FIXED_VECTOR). Applied to  *)
(* [1,1;0,1], [1,0;1,1] and [2,-1;1,0], which fix e1, e2 and e1 + e2, with   *)
(* SUBFIELD_RATIONAL_LINES this makes h a scalar times a matrix with         *)
(* entries in F (DICKSON_NORMALIZER_RATIONAL).                               *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_FIXED_VECTOR_RATIONAL = prove
 (`!k s p q r w v1 v2:A.
        field k /\ s subfield_of k /\
        p IN s /\ q IN s /\ r IN s /\ w IN s /\
        ~(ring_mat2 p q r w =
          ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 k)) /\
        v1 IN ring_carrier k /\ v2 IN ring_carrier k /\
        ring_add k (ring_mul k p v1) (ring_mul k q v2) = v1 /\
        ring_add k (ring_mul k r v1) (ring_mul k w v2) = v2
        ==> ?c x y. c IN ring_carrier k /\ x IN s /\ y IN s /\
                    v1 = ring_mul k c x /\ v2 = ring_mul k c y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `s SUBSET ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier k /\ q IN ring_carrier k /\
    r IN ring_carrier k /\ w IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 k IN (s:A->bool) /\ ring_1 k IN s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBFIELD_0; IN_SUBFIELD_1]; ALL_TAC] THEN
  ASM_CASES_TAC `q = ring_0 (k:A ring)` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `q:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`v1:A`; `ring_1 k:A`;
      `ring_mul k (ring_sub k (ring_1 k) p) (ring_inv k q):A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[IN_SUBFIELD_SUB; IN_SUBFIELD_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k q IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; RING_TAC]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_CASES_TAC `w = ring_1 (k:A ring)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(ring_sub k (ring_1 k) w = ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub k (ring_1 k) w:A`]
      FIELD_MUL_RINV) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`v1:A`; `ring_1 k:A`;
      `ring_mul k r (ring_inv k (ring_sub k (ring_1 k) w)):A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[IN_SUBFIELD_SUB; IN_SUBFIELD_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv k (ring_sub k (ring_1 k) w) IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_1]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; RING_TAC]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `v1 = ring_0 (k:A ring)` SUBST_ALL_TAC THENL
   [ASM_CASES_TAC `p = ring_1 (k:A ring)` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `~(r = ring_0 (k:A ring))` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul k r v1 = ring_0 (k:A ring)` MP_TAC THENL
       [UNDISCH_TAC
         `ring_add k (ring_mul k r v1)
                     (ring_mul k (ring_1 k) v2) = (v2:A)` THEN
        RING_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]];
      SUBGOAL_THEN `ring_mul k (ring_sub k p (ring_1 k)) v1 = ring_0 (k:A ring)`
      MP_TAC THENL
       [UNDISCH_TAC
         `ring_add k (ring_mul k p v1) (ring_mul k (ring_0 k) v2) = (v1:A)` THEN
        RING_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_SUB; RING_1; RING_SUB_EQ_0]]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`v2:A`; `ring_0 k:A`; `ring_1 k:A`] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID]);;

let DICKSON_NORMALIZER_FIXED_VECTOR = prove
 (`!k (G:A^2^2->bool) s a b c d p0 q0 r0 w0 z1 z2.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        G subgroup_of special_linear_group k /\ FINITE G /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        (!t. ring_mat2 (ring_1 k) (ring_0 k) t (ring_1 k) IN G <=> t IN s) /\
        s subfield_of k /\ FINITE s /\ 5 <= CARD s /\
        ring_mat2 a b c d IN group_carrier(general_linear_group k) /\
        (!x. x IN G
             ==> ring_matrix_mul k (ring_mat2 a b c d)
                  (ring_matrix_mul k x (ring_matrix_inv k (ring_mat2 a b c d)))
                 IN G) /\
        ring_mat2 p0 q0 r0 w0 IN G /\
        ~(ring_mat2 p0 q0 r0 w0 =
          ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 k)) /\
        ring_add k p0 w0 = ring_add k (ring_1 k) (ring_1 k) /\
        z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
        ring_add k (ring_mul k p0 z1) (ring_mul k q0 z2) = z1 /\
        ring_add k (ring_mul k r0 z1) (ring_mul k w0 z2) = z2
        ==> ?e x y. e IN ring_carrier k /\ x IN s /\ y IN s /\
                    ring_add k (ring_mul k a z1) (ring_mul k b z2) =
                    ring_mul k e x /\
                    ring_add k (ring_mul k c z1) (ring_mul k d z2) =
                    ring_mul k e y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 (LABEL_TAC "L")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "norm") STRIP_ASSUME_TAC))))))))))) THEN
  ABBREV_TAC `h = ring_mat2 a b c (d:A)` THEN
  ABBREV_TAC `u = ring_matrix_mul k h
                   (ring_matrix_mul k (ring_mat2 p0 q0 r0 w0)
                     (ring_matrix_inv k (h:A^2^2)))` THEN
  SUBGOAL_THEN `(u:A^2^2) IN G` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN USE_THEN "norm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 p0 q0 r0 w0 IN group_carrier(general_linear_group k) /\
    (u:A^2^2) IN group_carrier(general_linear_group k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!y:A^2^2. y IN G ==> y IN group_carrier(general_linear_group k)`
    (fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) THEN
    X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A^2^2) IN group_carrier(special_linear_group k)`
    MP_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k (u:A^2^2) (h:A^2^2) =
    ring_matrix_mul k h (ring_mat2 p0 q0 r0 (w0:A))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    UNDISCH_TAC `(h:A^2^2) IN group_carrier(general_linear_group k)` THEN
    UNDISCH_TAC
     `ring_mat2 p0 q0 r0 (w0:A) IN group_carrier(general_linear_group k)` THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    SPEC_TAC(`general_linear_group(k:A ring):(A^2^2)group`,
             `H:(A^2^2)group`) THEN
    GEN_TAC THEN REPEAT DISCH_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((u:A^2^2)$1$1) (u$1$2) (u$2$1) (u$2$2) = u`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN REFL_TAC; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`p = (u:A^2^2)$1$1`; `q = (u:A^2^2)$1$2`; `r = (u:A^2^2)$2$1`;
    `w = (u:A^2^2)$2$2`] THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier k /\ q IN ring_carrier k /\
    r IN ring_carrier k /\ w IN ring_carrier k /\
    ring_sub k (ring_mul k p w) (ring_mul k q r) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_SPECIAL_LINEAR_GROUP_MAT2] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
    c IN ring_carrier k /\ d IN ring_carrier k /\
    ring_unit k (ring_sub k (ring_mul k a d) (ring_mul k b c))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP_MAT2] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p0:A) IN ring_carrier k /\ q0 IN ring_carrier k /\
    r0 IN ring_carrier k /\ w0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_mat2 p0 q0 r0 (w0:A) IN group_carrier(general_linear_group k)`) THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    rhs(concl th) = `u:A^2^2` &&
    fst(strip_comb(lhs(concl th))) = `ring_mat2:A->A->A->A->A^2^2`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MAT2_COMPONENT]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rand(lhs(concl th)) = `h:A^2^2`)) THEN
  EXPAND_TAC "h" THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN STRIP_TAC THEN
  ABBREV_TAC `D = ring_sub k (ring_mul k a d) (ring_mul k b (c:A))` THEN
  SUBGOAL_THEN `(D:A) IN ring_carrier k /\ ~(D = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (D:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k p w = ring_add k (ring_1 k) (ring_1 (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `D:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_1] THEN
    EXPAND_TAC "D" THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`; `ring_1 k:A`;
                 `p:A`; `q:A`; `r:A`; `w:A`] DICKSON_SUBFIELD_UNIPOTENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k IN (s:A->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBFIELD_1]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    USE_THEN "L" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mat2 p q r w =
      ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 (k:A ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `~(ring_mat2 p0 q0 r0 w0 =
        ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 (k:A ring)))` THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_var(lhs(concl th)) && mem (lhs(concl th))
        [`p:A`; `q:A`; `r:A`; `w:A`]))) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `D:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_0] THEN
    EXPAND_TAC "D" THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A->bool`; `p:A`; `q:A`; `r:A`; `w:A`;
    `ring_add k (ring_mul k a z1) (ring_mul k b z2):A`;
    `ring_add k (ring_mul k c z1) (ring_mul k d z2):A`]
   SUBFIELD_FIXED_VECTOR_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!k p q r w a b c d p0 q0 r0 w0 z1 z2:A.
        ring_add k (ring_mul k p a) (ring_mul k q c) =
        ring_add k (ring_mul k a p0) (ring_mul k b r0) /\
        ring_add k (ring_mul k p b) (ring_mul k q d) =
        ring_add k (ring_mul k a q0) (ring_mul k b w0) /\
        ring_add k (ring_mul k r a) (ring_mul k w c) =
        ring_add k (ring_mul k c p0) (ring_mul k d r0) /\
        ring_add k (ring_mul k r b) (ring_mul k w d) =
        ring_add k (ring_mul k c q0) (ring_mul k d w0) /\
        ring_add k (ring_mul k p0 z1) (ring_mul k q0 z2) = z1 /\
        ring_add k (ring_mul k r0 z1) (ring_mul k w0 z2) = z2 /\
        p IN ring_carrier k /\ q IN ring_carrier k /\
        r IN ring_carrier k /\ w IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        p0 IN ring_carrier k /\ q0 IN ring_carrier k /\
        r0 IN ring_carrier k /\ w0 IN ring_carrier k /\
        z1 IN ring_carrier k /\ z2 IN ring_carrier k
        ==> ring_add k
             (ring_mul k p (ring_add k (ring_mul k a z1) (ring_mul k b z2)))
             (ring_mul k q (ring_add k (ring_mul k c z1) (ring_mul k d z2))) =
            ring_add k (ring_mul k a z1) (ring_mul k b z2) /\
            ring_add k
             (ring_mul k r (ring_add k (ring_mul k a z1) (ring_mul k b z2)))
             (ring_mul k w (ring_add k (ring_mul k c z1) (ring_mul k d z2))) =
            ring_add k (ring_mul k c z1) (ring_mul k d z2)`) THEN
    MAP_EVERY EXISTS_TAC [`p0:A`; `q0:A`; `r0:A`; `w0:A`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

let DICKSON_NORMALIZER_RATIONAL = prove
 (`!k (G:A^2^2->bool) s a b c d.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        G subgroup_of special_linear_group k /\ FINITE G /\
        (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN G <=> t IN s) /\
        (!t. ring_mat2 (ring_1 k) (ring_0 k) t (ring_1 k) IN G <=> t IN s) /\
        s subfield_of k /\ FINITE s /\ 5 <= CARD s /\
        ring_mat2 a b c d IN group_carrier(general_linear_group k) /\
        (!x. x IN G
             ==> ring_matrix_mul k (ring_mat2 a b c d)
                  (ring_matrix_mul k x (ring_matrix_inv k (ring_mat2 a b c d)))
                 IN G)
        ==> ?e a' b' c' d'. e IN ring_carrier k /\
                            a' IN s /\ b' IN s /\ c' IN s /\ d' IN s /\
                            a = ring_mul k e a' /\ b = ring_mul k e b' /\
                            c = ring_mul k e c' /\ d = ring_mul k e d'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
    c IN ring_carrier k /\ d IN ring_carrier k /\
    ring_unit k (ring_sub k (ring_mul k a d) (ring_mul k b c))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP_MAT2] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 (k:A ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 k IN (s:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBFIELD_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k) IN G /\
    ring_mat2 (ring_1 k) (ring_0 k) (ring_1 k) (ring_1 k) IN G /\
    ring_mat2 (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k) (ring_1 k) IN
    (G:A^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBFIELD_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_add k (ring_1 k) (ring_1 k)) (ring_neg k (ring_1 k))
              (ring_1 k) (ring_0 k) IN (G:A^2^2->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2 (ring_add k (ring_1 k) (ring_1 k)) (ring_neg k (ring_1 k))
                (ring_1 k) (ring_0 k) =
      ring_matrix_mul k
       (ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k))
       (ring_matrix_mul k
         (ring_mat2 (ring_1 k) (ring_0 k) (ring_1 k) (ring_1 k))
         (ring_mat2 (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k)
                    (ring_1 (k:A ring))))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix_mul k
         (ring_mat2 (ring_1 k) (ring_0 k) (ring_1 k) (ring_1 k))
         (ring_mat2 (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k)
                    (ring_1 k)) =
        ring_mat2 (ring_1 k) (ring_neg k (ring_1 k)) (ring_1 k)
                  (ring_0 (k:A ring))`
      SUBST1_TAC THENL
       [SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG;
                 RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN RING_TAC;
        SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG;
                 RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN RING_TAC];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`; `a:A`; `b:A`; `c:A`; `d:A`;
    `ring_1 k:A`; `ring_1 k:A`; `ring_0 k:A`; `ring_1 k:A`;
    `ring_1 k:A`; `ring_0 k:A`] DICKSON_NORMALIZER_FIXED_VECTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MAT2_EQ; RING_0; RING_1] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:A` (X_CHOOSE_THEN `x1:A`
      (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`; `a:A`; `b:A`; `c:A`; `d:A`;
    `ring_1 k:A`; `ring_0 k:A`; `ring_1 k:A`; `ring_1 k:A`;
    `ring_0 k:A`; `ring_1 k:A`] DICKSON_NORMALIZER_FIXED_VECTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MAT2_EQ; RING_0; RING_1] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `e2:A` (X_CHOOSE_THEN `x2:A`
      (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC)))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`; `a:A`; `b:A`; `c:A`; `d:A`;
    `ring_add k (ring_1 k) (ring_1 k):A`; `ring_neg k (ring_1 k):A`;
    `ring_1 k:A`; `ring_0 k:A`; `ring_1 k:A`; `ring_1 k:A`]
   DICKSON_NORMALIZER_FIXED_VECTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MAT2_EQ; RING_0; RING_1; RING_ADD; RING_NEG] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ASM_SIMP_TAC[RING_MUL_RID] THEN
    DISCH_THEN(X_CHOOSE_THEN `e3:A` (X_CHOOSE_THEN `x3:A`
      (X_CHOOSE_THEN `y3:A` STRIP_ASSUME_TAC)))] THEN
  MATCH_MP_TAC SUBFIELD_RATIONAL_LINES THEN
  MAP_EVERY EXISTS_TAC
   [`e1:A`; `e2:A`; `e3:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
    `x3:A`; `y3:A`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 (k:A ring))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Standard position. If m has determinant 1 and fixes the first column of   *)
(* an invertible g, then m g = g [1,t;0,1]; if it fixes the second column, m *)
(* g = g [1,0;t,1] (RING_MAT2_FIXED_COLUMN_CONJ). Let H <= GL_2(k) act       *)
(* irreducibly on k^2, and let P <= H have order p^e, p the characteristic,  *)
(* with some x0 <> 1 in                                                      *)
(* P. The elements of P fix a common v <> 0, and some h in H moves the line  *)
(* of v, so v and w = h v are independent. Then x0 [v,w] = [v,w] [1,y;0,1],  *)
(* and u = h x0 h^-1, which fixes w, satisfies u [v,w] = [v,w] [1,0;z,1],    *)
(* with y and z nonzero. For g = [y v,w] this gives g [1,1;0,1] g^-1 = x0    *)
(* and g [1,0;y z,1] g^-1 = u, both in H, and g^-1 x g is upper              *)
(* unitriangular for every x in P (DICKSON_CONJ_STANDARD).                   *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_CONJ_EQ = prove
 (`!k (x:A^N^N) g y.
        x IN group_carrier(general_linear_group k) /\
        g IN group_carrier(general_linear_group k) /\
        y IN group_carrier(general_linear_group k)
        ==> (ring_matrix_mul k (ring_matrix_inv k g)
              (ring_matrix_mul k x g) = y <=>
             ring_matrix_mul k x g = ring_matrix_mul k g y) /\
            (ring_matrix_mul k g
              (ring_matrix_mul k y (ring_matrix_inv k g)) = x <=>
             ring_matrix_mul k x g = ring_matrix_mul k g y)`,
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
              GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  REPEAT GEN_TAC THEN
  SPEC_TAC(`general_linear_group(k:A ring):(A^N^N)group`,
           `G:(A^N^N)group`) THEN
  REPEAT STRIP_TAC THEN GROUP_TAC);;

let EXISTS_RING_MAT2 = prove
 (`!P. (?m:A^2^2. P m) <=> (?a b c d. P(ring_mat2 a b c d))`,
  MESON_TAC[RING_MAT2_EXPAND]);;

let RING_MAT2_FIXED_COLUMN_CONJ = prove
 (`!k p q r w a b c d:A.
        field k /\
        p IN ring_carrier k /\ q IN ring_carrier k /\
        r IN ring_carrier k /\ w IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        ring_sub k (ring_mul k p w) (ring_mul k q r) = ring_1 k /\
        ~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 k)
        ==> (ring_add k (ring_mul k p a) (ring_mul k q c) = a /\
             ring_add k (ring_mul k r a) (ring_mul k w c) = c
             ==> ?t. t IN ring_carrier k /\
                     ring_matrix_mul k (ring_mat2 p q r w)
                                       (ring_mat2 a b c d) =
                     ring_matrix_mul k (ring_mat2 a b c d)
                       (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))) /\
            (ring_add k (ring_mul k p b) (ring_mul k q d) = b /\
             ring_add k (ring_mul k r b) (ring_mul k w d) = d
             ==> ?t. t IN ring_carrier k /\
                     ring_matrix_mul k (ring_mat2 p q r w)
                                       (ring_mat2 a b c d) =
                     ring_matrix_mul k (ring_mat2 a b c d)
                       (ring_mat2 (ring_1 k) (ring_0 k) t (ring_1 k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = ring_sub k (ring_mul k a d) (ring_mul k b (c:A))` THEN
  SUBGOAL_THEN `(D:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (D:A) IN ring_carrier k /\
    ring_mul k D (ring_inv k D) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THENL
   [ABBREV_TAC
     `t = ring_mul k
           (ring_sub k
             (ring_mul k d (ring_sub k (ring_add k (ring_mul k p b)
                                         (ring_mul k q d)) b))
             (ring_mul k b (ring_sub k (ring_add k (ring_mul k r b)
                                         (ring_mul k w d)) d)))
           (ring_inv k (D:A))`;
    ABBREV_TAC
     `t = ring_mul k
           (ring_sub k
             (ring_mul k a (ring_sub k (ring_add k (ring_mul k r a)
                                         (ring_mul k w c)) c))
             (ring_mul k c (ring_sub k (ring_add k (ring_mul k p a)
                                         (ring_mul k q c)) a)))
           (ring_inv k (D:A))`] THEN
  (SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
    [EXPAND_TAC "t" THEN
     REPEAT(FIRST [MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_SUB;
                   MATCH_MP_TAC RING_ADD; CONJ_TAC]) THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  EXISTS_TAC `t:A` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let DICKSON_CONJ_STANDARD = prove
 (`!k (H:A^2^2->bool) P e.
        field k /\ prime(ring_char k) /\
        H subgroup_of general_linear_group k /\
        P subgroup_of general_linear_group k /\ P SUBSET H /\
        P HAS_SIZE (ring_char k EXP e) /\
        (?x. x IN P /\ ~(x = ring_matrix_1 k)) /\
        (!v:A^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN H /\
                         ~(ring_matrix_vector_mul k h v IN
                           ring_vector_line k v))
        ==> ?g m. g IN group_carrier(general_linear_group k) /\
                  m IN ring_carrier k /\ ~(m = ring_0 k) /\
                  ring_matrix_mul k g
                   (ring_matrix_mul k
                     (ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k))
                     (ring_matrix_inv k g)) IN H /\
                  ring_matrix_mul k g
                   (ring_matrix_mul k
                     (ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 k))
                     (ring_matrix_inv k g)) IN H /\
                  !x. x IN P
                      ==> ?t. t IN ring_carrier k /\
                              ring_matrix_mul k (ring_matrix_inv k g)
                                (ring_matrix_mul k x g) =
                              ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE[EXISTS_RING_MAT2; RING_MATRIX_1_MAT2])
     (LABEL_TAC "irr")))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `b0:A`
   (X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `d0:A` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN P
              ==> x IN group_carrier(general_linear_group k) /\
                  ring_matrix_det k x = ring_1 k`
  (LABEL_TAC "Pgl") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A^2^2->bool`; `e:num`; `x:A^2^2`]
      GENERAL_LINEAR_GROUP_2_PGROUP_UNIPOTENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A^2^2->bool`; `e:num`]
    GENERAL_LINEAR_GROUP_2_PGROUP_FIXED_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2]) THEN
  SUBGOAL_THEN
   `!a b c d:A.
      ring_mat2 a b c d IN P
      ==> a IN ring_carrier k /\ b IN ring_carrier k /\
          c IN ring_carrier k /\ d IN ring_carrier k /\
          ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k /\
          ring_add k (ring_mul k a ((v:A^2)$1)) (ring_mul k b (v$2)) =
          v$1 /\
          ring_add k (ring_mul k c (v$1)) (ring_mul k d (v$2)) = v$2`
  (LABEL_TAC "Pmat") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "Pgl" (MP_TAC o C MATCH_MP
      (ASSUME `ring_mat2 a b c (d:A) IN P`)) THEN
    REMOVE_THEN "fix" (MP_TAC o C MATCH_MP
      (ASSUME `ring_mat2 a b c (d:A) IN P`)) THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    DISCH_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_matrix_det k (ring_mat2 a b c (d:A)) = ring_1 k` THEN
    UNDISCH_TAC `ring_matrix_vector_mul k (ring_mat2 a b c (d:A)) v = v` THEN
    ASM_SIMP_TAC[RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2;
                 RING_MATRIX_MAT2; RING_MAT2_COMPONENT;
                 RING_MATRIX_DET_MAT2];
    ALL_TAC] THEN
  USE_THEN "Pmat" (MP_TAC o C MATCH_MP
    (ASSUME `ring_mat2 a0 b0 c0 (d0:A) IN P`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 a0 b0 c0 (d0:A) IN H /\
    ring_mat2 a0 b0 c0 (d0:A) IN group_carrier(general_linear_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  USE_THEN "irr" (MP_TAC o REWRITE_RULE[EXISTS_RING_MAT2] o SPEC `v:A^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h11:A` (X_CHOOSE_THEN `h12:A`
   (X_CHOOSE_THEN `h21:A` (X_CHOOSE_THEN `h22:A` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_mat2 h11 h12 h21 (h22:A) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  ABBREV_TAC
   `w1 = ring_add k (ring_mul k h11 ((v:A^2)$1)) (ring_mul k h12 (v$2))` THEN
  ABBREV_TAC
   `w2 = ring_add k (ring_mul k h21 ((v:A^2)$1)) (ring_mul k h22 (v$2))` THEN
  SUBGOAL_THEN `(w1:A) IN ring_carrier k /\ w2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w1"; "w2"] THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_mul k ((v:A^2)$1) w2) (ring_mul k w1 (v$2)) =
      ring_0 k)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_matrix_vector_mul k (ring_mat2 h11 h12 h21 h22) v IN
        ring_vector_line k (v:A^2))` THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    MATCH_MP_TAC RING_VECTOR_2_CROSS_EQ THEN
    ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; RING_MATRIX_VECTOR_MUL_2;
                 RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_matrix_mul k (ring_mat2 h11 h12 h21 h22)
         (ring_matrix_mul k (ring_mat2 a0 b0 c0 d0)
           (ring_matrix_inv k (ring_mat2 h11 h12 h21 (h22:A))))` THEN
  SUBGOAL_THEN `(u:A^2^2) IN H` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of] o check (fun th ->
      is_comb(concl th) && lhand(concl th) = `H:A^2^2->bool`)) THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "i") (LABEL_TAC "m")))) THEN
    REPEAT(FIRST [USE_THEN "m" MATCH_MP_TAC THEN CONJ_TAC;
                  USE_THEN "i" MATCH_MP_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det k (u:A^2^2) = ring_1 k` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_mul k h11 h22) (ring_mul k h12 h21) IN
      ring_carrier (k:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
                 RING_MATRIX_MAT2; RING_MATRIX_DET_INV; RING_MATRIX_DET_MAT2;
                 RING_MUL_LID; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k u (ring_mat2 h11 h12 h21 h22) =
    ring_matrix_mul k (ring_mat2 h11 h12 h21 h22) (ring_mat2 a0 b0 c0 (d0:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A^2^2`; `ring_mat2 h11 h12 h21 (h22:A)`;
                   `ring_mat2 a0 b0 c0 (d0:A)`]
                  GENERAL_LINEAR_GROUP_CONJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:A^2^2 = ring_matrix_1 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_matrix_mul k u (ring_mat2 h11 h12 h21 h22) =
      ring_matrix_mul k (ring_mat2 h11 h12 h21 h22)
                        (ring_mat2 a0 b0 c0 (d0:A))` THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MAT2] THEN
    MP_TAC(ISPECL [`general_linear_group(k:A ring):(A^2^2)group`;
                   `ring_mat2 h11 h12 h21 (h22:A)`;
                   `ring_mat2 a0 b0 c0 (d0:A)`] GROUP_RID_EQ) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mat2 ((u:A^2^2)$1$1) (u$1$2) (u$2$1) (u$2$2) = u`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN REFL_TAC; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`a2 = (u:A^2^2)$1$1`; `b2 = (u:A^2^2)$1$2`; `c2 = (u:A^2^2)$2$1`;
    `d2 = (u:A^2^2)$2$2`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    rhs(concl th) = `u:A^2^2` &&
    fst(strip_comb(lhs(concl th))) = `ring_mat2:A->A->A->A->A^2^2`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MAT2_COMPONENT]) THEN
  SUBGOAL_THEN
   `(a2:A) IN ring_carrier k /\ b2 IN ring_carrier k /\
    c2 IN ring_carrier k /\ d2 IN ring_carrier k /\
    ring_sub k (ring_mul k a2 d2) (ring_mul k b2 c2) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_SPECIAL_LINEAR_GROUP_MAT2; SPECIAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_mat2 a2 b2 c2 (d2:A) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
    `ring_matrix_det k (ring_mat2 a2 b2 c2 (d2:A)) = ring_1 k`)) THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k a2 w1) (ring_mul k b2 w2) = w1 /\
    ring_add k (ring_mul k c2 w1) (ring_mul k d2 w2) = (w2:A)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_mul k (ring_mat2 a2 b2 c2 d2) (ring_mat2 h11 h12 h21 h22) =
      ring_matrix_mul k (ring_mat2 h11 h12 h21 h22)
                        (ring_mat2 a0 b0 c0 (d0:A))` THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    MAP_EVERY EXPAND_TAC ["w1"; "w2"] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a0:A`; `b0:A`; `c0:A`; `d0:A`;
                 `(v:A^2)$1`; `w1:A`; `(v:A^2)$2`; `w2:A`]
    RING_MAT2_FIXED_COLUMN_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; RING_0; RING_1;
               RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
               RING_ADD_LZERO] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a2:A`; `b2:A`; `c2:A`; `d2:A`;
                 `(v:A^2)$1`; `w1:A`; `(v:A^2)$2`; `w2:A`]
    RING_MAT2_FIXED_COLUMN_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; RING_0; RING_1;
               RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
               RING_ADD_LZERO] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(y = ring_0 (k:A ring)) /\ ~(z = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC
       `~(ring_mat2 a0 b0 c0 d0 =
          ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 (k:A ring)))` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) &&
        (type_of(lhs(concl th)) <> `:A` ||
         exists (fun x -> vfree_in x (concl th))
          [`a2:A`; `b2:A`; `c2:A`; `d2:A`; `h11:A`; `h12:A`; `h21:A`;
           `h22:A`]))));
      UNDISCH_TAC `~(ring_mat2 a2 b2 c2 d2 = ring_matrix_1 (k:A ring))` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) &&
        (type_of(lhs(concl th)) <> `:A` ||
         exists (fun x -> vfree_in x (concl th))
          [`a0:A`; `b0:A`; `c0:A`; `d0:A`; `h11:A`; `h12:A`; `h21:A`;
           `h22:A`]))))] THEN
    REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `ring_sub k (ring_mul k ((v:A^2)$1) w2) (ring_mul k w1 (v$2))`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_MUL; RING_0;
                 RING_1] THEN
    RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `g1 = ring_mul k y ((v:A^2)$1)` THEN
  ABBREV_TAC `g2 = ring_mul k y ((v:A^2)$2)` THEN
  SUBGOAL_THEN `(g1:A) IN ring_carrier k /\ g2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g1"; "g2"] THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_mul k g1 w2) (ring_mul k w1 g2) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_mul k g1 w2) (ring_mul k w1 g2) =
      ring_mul k y
       (ring_sub k (ring_mul k ((v:A^2)$1) w2) (ring_mul k w1 (v$2)))`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["g1"; "g2"] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
      RING_TAC;
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 g1 w1 g2 (w2:A) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_SUB;
                 RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:A. t IN ring_carrier k
          ==> ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN
              group_carrier(general_linear_group k) /\
              ring_mat2 (ring_1 k) (ring_0 k) t (ring_1 k) IN
              group_carrier(general_linear_group k)`
  (LABEL_TAC "TLgl") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_LID;
             RING_MUL_RZERO; RING_MUL_LZERO; RING_SUB_RZERO; RING_UNIT_1];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ring_mat2 g1 w1 g2 (w2:A)`; `ring_mul k y (z:A)`] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_matrix_mul k (ring_mat2 g1 w1 g2 w2)
       (ring_matrix_mul k
         (ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k))
         (ring_matrix_inv k (ring_mat2 g1 w1 g2 w2))) =
      ring_mat2 a0 b0 c0 (d0:A)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mat2 a0 b0 c0 (d0:A)`;
                   `ring_mat2 g1 w1 g2 (w2:A)`;
                   `ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k):
                    A^2^2`] GENERAL_LINEAR_GROUP_CONJ_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; RING_0; RING_1] THEN
    MAP_EVERY EXPAND_TAC ["g1"; "g2"] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) &&
      (type_of(lhs(concl th)) <> `:A` ||
       exists (fun x -> vfree_in x (concl th))
        [`a2:A`; `b2:A`; `c2:A`; `d2:A`; `z:A`; `h11:A`; `h12:A`; `h21:A`;
         `h22:A`])))) THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    SUBGOAL_THEN
     `ring_matrix_mul k (ring_mat2 g1 w1 g2 w2)
       (ring_matrix_mul k
         (ring_mat2 (ring_1 k) (ring_0 k) (ring_mul k y z) (ring_1 k))
         (ring_matrix_inv k (ring_mat2 g1 w1 g2 w2))) =
      ring_mat2 a2 b2 c2 (d2:A)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mat2 a2 b2 c2 (d2:A)`;
                   `ring_mat2 g1 w1 g2 (w2:A)`;
                   `ring_mat2 (ring_1 k) (ring_0 k) (ring_mul k y z)
                              (ring_1 k):A^2^2`]
                  GENERAL_LINEAR_GROUP_CONJ_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; RING_0; RING_1;
                 RING_MUL] THEN
    MAP_EVERY EXPAND_TAC ["g1"; "g2"] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) &&
      (type_of(lhs(concl th)) <> `:A` ||
       exists (fun x -> vfree_in x (concl th))
        [`a0:A`; `b0:A`; `c0:A`; `d0:A`; `h11:A`; `h12:A`; `h21:A`;
         `h22:A`])))) THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN DISCH_TAC THEN
    USE_THEN "Pmat" (MP_TAC o C MATCH_MP
      (ASSUME `ring_mat2 a b c (d:A) IN P`)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:A`;
                   `g1:A`; `w1:A`; `g2:A`; `w2:A`]
      RING_MAT2_FIXED_COLUMN_CONJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ANTS_TAC THENL
     [MAP_EVERY EXPAND_TAC ["g1"; "g2"] THEN
      MATCH_MP_TAC(RING_RULE
       `!k a b c d y v1 v2:A.
          ring_add k (ring_mul k a v1) (ring_mul k b v2) = v1 /\
          ring_add k (ring_mul k c v1) (ring_mul k d v2) = v2 /\
          a IN ring_carrier k /\ b IN ring_carrier k /\
          c IN ring_carrier k /\ d IN ring_carrier k /\
          y IN ring_carrier k /\ v1 IN ring_carrier k /\
          v2 IN ring_carrier k
          ==> ring_add k (ring_mul k a (ring_mul k y v1))
                         (ring_mul k b (ring_mul k y v2)) =
              ring_mul k y v1 /\
              ring_add k (ring_mul k c (ring_mul k y v1))
                         (ring_mul k d (ring_mul k y v2)) =
              ring_mul k y v2`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_mat2 a b c (d:A)`;
                     `ring_mat2 g1 w1 g2 (w2:A)`;
                     `ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k):A^2^2`]
                    GENERAL_LINEAR_GROUP_CONJ_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [USE_THEN "Pgl" (MP_TAC o C MATCH_MP
            (ASSUME `ring_mat2 a b c (d:A) IN P`)) THEN SIMP_TAC[];
          ASM_SIMP_TAC[]];
        DISCH_THEN(fun th -> REWRITE_TAC[th])]]]);;

(* ------------------------------------------------------------------------- *)
(* Dickson's theorem for subgroups of GL_2 in the form used for FLT.         *)
(* Let H <= GL_2(k) be finite and irreducible, with p = char k <> 2 dividing *)
(* |H|. Then either p = 3 and 9 does not divide |H|, or there are a finite   *)
(* subfield F and g in GL_2(k) with g SL_2(F) g^-1 <= H and every g^-1 h g,  *)
(* h in H, a scalar times a matrix in GL_2(F)                                *)
(* (DICKSON_GENERAL_LINEAR_SUBFIELD). Sylow's theorem gives P <= H of order  *)
(* p, or 9 if p = 3 and 9 divides |H|; put it in standard position and apply *)
(* DICKSON_UPPER_LOWER_SUBFIELD to G = {x in SL_2(k) | g x g^-1 in H}. In    *)
(* the exceptional case, and when t^3 = t on F (then p = 3,                  *)
(* SUBFIELD_POW_3_CHAR), every g^-1 x g with x in P is [1,t;0,1] with t^3 =  *)
(* t, so |P| <= 3 (GENERAL_LINEAR_GROUP_2_UPPER_CUBE_CARD) and 9 does not    *)
(* divide |H|.                                                               *)
(* Otherwise |F| >= 5 (SUBFIELD_CARD_GE_5), SL_2(F) <= G                     *)
(* (DICKSON_SPECIAL_LINEAR_SUBFIELD), and g^-1 h g normalizes G, so          *)
(* DICKSON_NORMALIZER_RATIONAL applies.                                      *)
(* ------------------------------------------------------------------------- *)

let FIELD_POW_3_EQ_SELF = prove
 (`!k t:A.
        field k /\ t IN ring_carrier k
        ==> (ring_pow k t 3 = t <=>
             t = ring_0 k \/ t = ring_1 k \/ t = ring_neg k (ring_1 k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k t (ring_1 k) IN ring_carrier k /\
    ring_sub k t (ring_neg k (ring_1 k)) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_NEG; RING_1]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul k t (ring_mul k (ring_sub k t (ring_1 k))
                             (ring_sub k t (ring_neg k (ring_1 k)))) =
    ring_0 (k:A ring)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!k t:A.
        t IN ring_carrier k
        ==> (ring_pow k t 3 = t <=>
             ring_mul k t (ring_mul k (ring_sub k t (ring_1 k))
                                      (ring_sub k t (ring_neg k (ring_1 k)))) =
             ring_0 k)`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL; RING_SUB_EQ_0; RING_NEG; RING_1]]);;

let SUBFIELD_POW_3_CHAR = prove
 (`!k s:A->bool.
        field k /\ ~(ring_char k = 2) /\ s subfield_of k /\
        (!t. t IN s ==> ring_pow k t 3 = t)
        ==> ring_char k = 3`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num k 2:A`) THEN
  ASM_SIMP_TAC[IN_SUBRING_NUM; SUBFIELD_IMP_SUBRING_OF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_of_num k 6 = ring_0 (k:A ring)` MP_TAC THENL
   [UNDISCH_TAC `ring_pow k (ring_of_num k 2) 3 = ring_of_num k 2:A` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    REWRITE_TAC[RING_OF_NUM_EQ_0]] THEN
  MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV) ASSUME_TAC) THEN
  MP_TAC(SPECL [`ring_char(k:A ring)`; `2:num`; `3:num`] PRIME_DIVPROD) THEN
  ASM_SIMP_TAC[ARITH; DIVIDES_PRIME_PRIME; PRIME_2; PRIME_CONV `prime 3`]);;

let SUBFIELD_CARD_GE_5 = prove
 (`!k s:A->bool.
        field k /\ ~(ring_char k = 2) /\ s subfield_of k /\ FINITE s /\
        ~(!t. t IN s ==> ring_pow k t 3 = t)
        ==> 5 <= CARD s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `s SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_CHAR_DIVIDES_CARD) THEN
    MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[IN_SUBFIELD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_0 k = ring_neg k (ring_1 (k:A ring))) /\
    ~(ring_1 k = ring_neg k (ring_1 (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(ring_1 k = ring_0 (k:A ring))`;
      UNDISCH_TAC `~(ring_of_num k 2 = ring_0 (k:A ring))`] THEN
    REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:A`))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_0 k, ring_1 k, ring_neg k (ring_1 k)} SUBSET (s:A->bool) /\
    CARD {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))} = 3`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0; IN_SUBFIELD_1;
                 IN_SUBFIELD_NEG] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= CARD(s:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE
   `3 <= n /\ ~(n = 3) /\ ~(n = 4) ==> 5 <= (n:num)`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN DISCH_TAC THENL
   [UNDISCH_TAC `~(ring_pow k t 3 = (t:A))` THEN
    ASM_SIMP_TAC[FIELD_POW_3_EQ_SELF] THEN
    SUBGOAL_THEN
     `s = {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))}`
    SUBST_ALL_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[IN_INSERT; NOT_IN_EMPTY]];
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_CHAR_DIVIDES_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`ring_char(k:A ring)`; `2:num`; `2:num`] PRIME_DIVPROD) THEN
    ASM_SIMP_TAC[ARITH; DIVIDES_PRIME_PRIME; PRIME_2]]);;

let GENERAL_LINEAR_GROUP_2_UPPER_CUBE_CARD = prove
 (`!k (P:A^2^2->bool) g.
        field k /\ g IN group_carrier(general_linear_group k) /\
        P SUBSET group_carrier(general_linear_group k) /\
        (!x. x IN P
             ==> ?t. t IN ring_carrier k /\ ring_pow k t 3 = t /\
                     ring_matrix_mul k (ring_matrix_inv k g)
                       (ring_matrix_mul k x g) =
                     ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
        ==> FINITE P /\ CARD P <= 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `P SUBSET IMAGE (\t. ring_matrix_mul k g
                         (ring_matrix_mul k
                           (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
                           (ring_matrix_inv k g)))
                   {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))}`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:A^2^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:A^2^2) IN group_carrier(general_linear_group k)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A^2^2`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x:A^2^2`; `g:A^2^2`;
                     `ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k):A^2^2`]
                    GENERAL_LINEAR_GROUP_CONJ_EQ) THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                   RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
                   RING_UNIT_1] THEN
      MESON_TAC[];
      UNDISCH_TAC `ring_pow k t 3 = (t:A)` THEN
      ASM_SIMP_TAC[FIELD_POW_3_EQ_SELF; IN_INSERT; NOT_IN_EMPTY]];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (MESON[FINITE_SUBSET; CARD_SUBSET;
      LE_TRANS] `s SUBSET (t:B->bool)
                 ==> FINITE t /\ CARD t <= 3 ==> FINITE s /\ CARD s <= 3`)) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_INSERT; FINITE_EMPTY] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD {ring_0 k, ring_1 k, ring_neg k (ring_1 (k:A ring))}` THEN
    REWRITE_TAC[CARD_LE_3] THEN MATCH_MP_TAC CARD_IMAGE_LE THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]]);;

let DICKSON_GENERAL_LINEAR_SUBFIELD = prove
 (`!k (H:A^2^2->bool).
        field k /\ ~(ring_char k = 2) /\
        H subgroup_of general_linear_group k /\ FINITE H /\
        ring_char k divides CARD H /\
        (!v:A^2. ring_vector k v /\ ~(v = lambda i. ring_0 k)
                 ==> ?h. h IN H /\
                         ~(ring_matrix_vector_mul k h v IN
                           ring_vector_line k v))
        ==> ring_char k = 3 /\ ~(9 divides CARD H) \/
            ?s g. s subfield_of k /\ FINITE s /\
                  g IN group_carrier(general_linear_group k) /\
                  (!a b c d.
                      a IN s /\ b IN s /\ c IN s /\ d IN s /\
                      ring_sub k (ring_mul k a d) (ring_mul k b c) =
                      ring_1 k
                      ==> ring_matrix_mul k g
                           (ring_matrix_mul k (ring_mat2 a b c d)
                             (ring_matrix_inv k g)) IN H) /\
                  (!h. h IN H
                       ==> ?z a b c d.
                              z IN ring_carrier k /\
                              a IN s /\ b IN s /\ c IN s /\ d IN s /\
                              ~(ring_sub k (ring_mul k a d) (ring_mul k b c) =
                                ring_0 k) /\
                              ring_matrix_mul k (ring_matrix_inv k g)
                                (ring_matrix_mul k h g) =
                              ring_mat2 (ring_mul k z a) (ring_mul k z b)
                                        (ring_mul k z c) (ring_mul k z d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_char(k:A ring) divides CARD(H:A^2^2->bool)` THEN
    ASM_SIMP_TAC[DIVIDES_ZERO; CARD_EQ_0] THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e P:A^2^2->bool.
        1 <= e /\ (ring_char k = 3 /\ 9 divides CARD H ==> 2 <= e) /\
        P subgroup_of general_linear_group k /\ P SUBSET H /\
        P HAS_SIZE (ring_char k EXP e)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `if ring_char(k:A ring) = 3 /\ 9 divides CARD(H:A^2^2->bool)
      then 2 else 1` THEN
    MP_TAC(ISPECL
     [`subgroup_generated (general_linear_group k) (H:A^2^2->bool)`;
      `ring_char(k:A ring)`;
      `if ring_char(k:A ring) = 3 /\ 9 divides CARD(H:A^2^2->bool)
       then 2 else 1`] SYLOW_THEOREM) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
    ANTS_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[EXP_1; ARITH]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:A^2^2->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `P:A^2^2->bool` THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
    REPEAT CONJ_TAC THEN TRY(COND_CASES_TAC THEN ARITH_TAC) THEN
    REWRITE_TAC[LE_REFL] THEN ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:A^2^2. x IN P /\ ~(x = ring_matrix_1 k)` ASSUME_TAC THENL
   [REWRITE_TAC[MESON[]
     `(?x:B. x IN P /\ ~(x = a)) <=> ~(!x. x IN P ==> x = a)`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `CARD(P:A^2^2->bool) <= CARD {ring_matrix_1 k:A^2^2}`
    MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[FINITE_SING; SUBSET; IN_SING];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_REWRITE_TAC[CARD_SING; NOT_LE] THEN
    MP_TAC(SPECL [`ring_char(k:A ring)`; `0`; `e:num`] LT_EXP) THEN
    ASM_SIMP_TAC[EXP; PRIME_GE_2] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:A^2^2->bool`; `P:A^2^2->bool`; `e:num`]
    DICKSON_CONJ_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` (X_CHOOSE_THEN `m:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Pup")))))))) THEN
  ABBREV_TAC
   `G = {x:A^2^2 | x IN group_carrier(special_linear_group k) /\
                   ring_matrix_mul k g
                    (ring_matrix_mul k x (ring_matrix_inv k g)) IN H}` THEN
  SUBGOAL_THEN `(G:A^2^2->bool) subgroup_of special_linear_group k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`special_linear_group k:(A^2^2)group`;
      `general_linear_group k:(A^2^2)group`;
      `group_conjugation (general_linear_group k) (g:A^2^2)`;
      `H:A^2^2->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[group_conjugation; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[special_linear_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_CONJUGATION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN group_carrier(special_linear_group k)
              ==> x IN group_carrier(general_linear_group k)`
  (LABEL_TAC "slgl") THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(G:A^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\y:A^2^2. ring_matrix_mul k (ring_matrix_inv k g)
                                  (ring_matrix_mul k y g)) H` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_matrix_mul k g (ring_matrix_mul k x (ring_matrix_inv k g)):A^2^2`
    THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "slgl" (MP_TAC o C MATCH_MP (ASSUME
     `(x:A^2^2) IN group_carrier(special_linear_group k)`)) THEN
    UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group k)` THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    SPEC_TAC(`general_linear_group(k:A ring):(A^2^2)group`,
             `K:(A^2^2)group`) THEN
    GEN_TAC THEN REPEAT DISCH_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 k) (ring_1 k) (ring_0 k) (ring_1 k) IN
    (G:A^2^2->bool) /\
    ring_mat2 (ring_1 k) (ring_0 k) m (ring_1 k) IN G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO;
                 RING_MUL_LZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_char(k:A ring) = 3 /\
    (!t. ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k) IN (G:A^2^2->bool)
         ==> ring_pow k t 3 = t)
    ==> ~(9 divides CARD(H:A^2^2->bool))`
  (LABEL_TAC "small") THENL
   [STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 <= e` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_char(k:A ring) = 3 /\ 9 divides CARD(H:A^2^2->bool)
        ==> 2 <= e` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A^2^2->bool`; `g:A^2^2`]
      GENERAL_LINEAR_GROUP_2_UPPER_CUBE_CARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `(P:A^2^2->bool) subgroup_of general_linear_group k` THEN
        SIMP_TAC[subgroup_of];
        ALL_TAC] THEN
      X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
      USE_THEN "Pup" (MP_TAC o C MATCH_MP (ASSUME `(x:A^2^2) IN P`)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                     RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul k g
         (ring_matrix_mul k (ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k))
           (ring_matrix_inv k g)) = (x:A^2^2)`
       (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(ISPECL [`k:A ring`; `x:A^2^2`; `g:A^2^2`;
                       `ring_mat2 (ring_1 k) t (ring_0 k) (ring_1 k):A^2^2`]
                      GENERAL_LINEAR_GROUP_CONJ_EQ) THEN
        ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                     RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
                     RING_UNIT_1] THEN
        ANTS_TAC THENL
         [UNDISCH_TAC `(x:A^2^2) IN P` THEN
          UNDISCH_TAC
           `(P:A^2^2->bool) subgroup_of general_linear_group k` THEN
          SIMP_TAC[subgroup_of; SUBSET];
          MESON_TAC[]];
        UNDISCH_TAC `(x:A^2^2) IN P` THEN
        UNDISCH_TAC `(P:A^2^2->bool) SUBSET H` THEN SIMP_TAC[SUBSET]];
      RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`3:num`; `2:num`; `e:num`] LE_EXP) THEN
      ASM_REWRITE_TAC[ARITH] THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `m:A`]
    DICKSON_UPPER_LOWER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC)) THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "small" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `!t:A. t IN s ==> ring_pow k t 3 = t` THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `ring_char(k:A ring) = 3` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_POW_3_CHAR THEN EXISTS_TAC `s:A->bool` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN USE_THEN "small" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    DISJ2_TAC] THEN
  SUBGOAL_THEN `5 <= CARD(s:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_CARD_GE_5 THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `g:A^2^2`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`;
                   `a:A`; `b:A`; `c:A`; `d:A`]
      DICKSON_SPECIAL_LINEAR_SUBFIELD) THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "G" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `h:A^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(h:A^2^2) IN H` THEN
    UNDISCH_TAC `(H:A^2^2->bool) subgroup_of general_linear_group k` THEN
    SIMP_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = ring_matrix_mul k (ring_matrix_inv k g)
         (ring_matrix_mul k h (g:A^2^2))` THEN
  SUBGOAL_THEN `(y:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN G
              ==> ring_matrix_mul k y
                   (ring_matrix_mul k x (ring_matrix_inv k y)) IN G`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A^2^2` THEN EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    USE_THEN "slgl" (ASSUME_TAC o C MATCH_MP (ASSUME
     `(x:A^2^2) IN group_carrier(special_linear_group k)`)) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` (INST_TYPE [`:2`,`:N`]
        SPECIAL_LINEAR_NORMAL_SUBGROUP)) THEN
      REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION_EQ] THEN
      DISCH_THEN(MP_TAC o SPEC `y:A^2^2` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; group_conjugation;
                      CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN(MP_TAC o SPEC
       `ring_matrix_mul k y
         (ring_matrix_mul k x (ring_matrix_inv k y)):A^2^2`) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `x:A^2^2` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul k g
       (ring_matrix_mul k
         (ring_matrix_mul k y (ring_matrix_mul k x (ring_matrix_inv k y)))
         (ring_matrix_inv k g)) =
      ring_matrix_mul k h
       (ring_matrix_mul k
         (ring_matrix_mul k g (ring_matrix_mul k x (ring_matrix_inv k g)))
         (ring_matrix_inv k (h:A^2^2)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN
      MAP_EVERY UNDISCH_TAC
       [`(x:A^2^2) IN group_carrier(general_linear_group k)`;
        `(h:A^2^2) IN group_carrier(general_linear_group k)`;
        `(g:A^2^2) IN group_carrier(general_linear_group k)`] THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                  GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN
      SPEC_TAC(`general_linear_group(k:A ring):(A^2^2)group`,
               `K:(A^2^2)group`) THEN
      GEN_TAC THEN REPEAT DISCH_TAC THEN GROUP_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of] o check (fun th ->
      is_comb(concl th) && lhand(concl th) = `H:A^2^2->bool`)) THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "i") (LABEL_TAC "m")))) THEN
    USE_THEN "m" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "m" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "i" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:A^2^2->bool`; `s:A->bool`;
                 `(y:A^2^2)$1$1`; `(y:A^2^2)$1$2`; `(y:A^2^2)$2$1`;
                 `(y:A^2^2)$2$2`] DICKSON_NORMALIZER_RATIONAL) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
   (X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `a:A`; `b:A`; `c:A`; `d:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
      c IN ring_carrier k /\ d IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SUBFIELD_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `(y:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SUBST1_TAC(ISPEC `y:A^2^2` RING_MAT2_EXPAND) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_MUL;
                 RING_SUB] THEN
    UNDISCH_TAC
     `ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 (k:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[]]);;
