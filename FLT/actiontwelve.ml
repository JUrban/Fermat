(* ========================================================================= *)
(* Fixed points of a transitive action of a group of order 12 in which every *)
(* element g has g^2 = 1 or g^3 = 1: the set acted on has 1, 3, 4, 6 or 12   *)
(* elements, and the number of fixed points of an element of order 2 or 3 is *)
(* given by a table. General lemmas first: the fixed-point count formula of  *)
(* a transitive action, the conjugacy fibre count, and the structure of such *)
(* a group (the elements with g^2 = 1 form a normal subgroup of order 4,     *)
(* centralizers, conjugacy). No new definitions.                             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := true;;

let actiontwelve_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas                                                             *)
(* ------------------------------------------------------------------------- *)

(* In a finite group the elements h with h^-1 g h equal to a fixed conjugate  *)
(* of g are a coset of the centralizer of g.                                  *)
let GROUP_CONJUGATE_FIBRE_CARD = prove
 (`!G (g:A) z.
        FINITE(group_carrier G) /\ g IN group_carrier G /\
        z IN group_carrier G
        ==> CARD {h | h IN group_carrier G /\
                      group_mul G (group_inv G h) (group_mul G g h) =
                      group_mul G (group_inv G z) (group_mul G g z)} =
            CARD {h | h IN group_carrier G /\
                      group_mul G h g = group_mul G g h}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{h | h IN group_carrier G /\
         group_mul G (group_inv G h) (group_mul G g h) =
         group_mul G (group_inv G z) (group_mul G (g:A) z)} =
    IMAGE (\x. group_mul G x z)
          {h | h IN group_carrier G /\ group_mul G h g = group_mul G g h}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `h:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `group_mul G (h:A) (group_inv G z)` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        FIRST_X_ASSUM(MP_TAC o AP_TERM
         `\y:A. group_mul G h (group_mul G y (group_inv G z))`) THEN
        REWRITE_TAC[] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                     GROUP_MUL_RINV; GROUP_MUL_RID] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID] THEN
        MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 SUBST1_TAC
        STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
      AP_TERM_TAC THEN
      SUBGOAL_THEN `group_mul G g (group_mul G x z) =
                    group_mul G x (group_mul G (g:A) z)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC];
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_LID]]];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL_RCANCEL];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier G:A->bool` THEN ASM SET_TAC[]]]);;

(* Transitive action, x0 in s: the fixed points of g times the stabilizer of  *)
(* x0 count the h with h^-1 g h in that stabilizer (the constant-fibre count  *)
(* is a local copy of CARD_FIBRES_CONST of FLT/mf_gamma0idx.ml).              *)
let GROUP_ACTION_TRANSITIVE_CARD_FIXED_MUL = prove
 (`!G s (a:A->X->X) x0 g.
        FINITE(group_carrier G) /\ group_action G s a /\ x0 IN s /\
        (!y. y IN s ==> ?h. h IN group_carrier G /\ a h x0 = y) /\
        g IN group_carrier G
        ==> CARD {x | x IN s /\ a g x = x} * CARD(group_stabilizer G a x0) =
            CARD {h | h IN group_carrier G /\
                      group_mul G (group_inv G h) (group_mul G g h) IN
                      group_stabilizer G a x0}`,
  let card_fibres_const = prove
   (`!(f:A->B) s t m.
          FINITE s /\ FINITE t /\ IMAGE f s SUBSET t /\
          (!y. y IN t ==> CARD {x | x IN s /\ f x = y} = m)
          ==> CARD s = m * CARD t`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
    MP_TAC(ISPECL [`f:A->B`; `\x:A. 1`; `s:A->bool`; `t:B->bool`]
      NSUM_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME `(y:B) IN t`)) THEN
    MATCH_MP_TAC(GSYM CARD_EQ_NSUM) THEN ASM_SIMP_TAC[FINITE_RESTRICT]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN
   `!h:A. h IN group_carrier G
          ==> (a:A->X->X) (group_mul G (group_inv G h) (group_mul G g h)) x0 =
              a (group_inv G h) (a g (a h x0))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:X->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `s = IMAGE (\h. (a:A->X->X) h x0) (group_carrier G)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  MATCH_MP_TAC card_fibres_const THEN EXISTS_TAC `\h:A. (a:A->X->X) h x0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier G:A->bool` THEN
    ASM SET_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:X->bool` THEN ASM SET_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; group_stabilizer] THEN
    X_GEN_TAC `h:A` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `(a:A->X->X) (group_mul G (group_inv G h) (group_mul G g h)) x0 = x0` THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `(a:A->X->X) h`) THEN
    MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `h:A`;
                   `(a:A->X->X) g (a h x0)`] GROUP_ACTION_RINV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    X_GEN_TAC `y:X` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?h0:A. h0 IN group_carrier G /\ (a:A->X->X) h0 x0 = y`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{h | (h IN group_carrier G /\
            group_mul G (group_inv G h) (group_mul G g h) IN
            group_stabilizer G a x0) /\ (a:A->X->X) h x0 = y} =
      IMAGE (group_mul G h0) (group_stabilizer G a x0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `h:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `group_mul G (group_inv G (h0:A)) (h:A)` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                      GROUP_MUL_LID];
          MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `h0:A`; `h:A`;
                         `x0:X`] GROUP_ACTION_EQ) THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN(X_CHOOSE_THEN `k:A` (CONJUNCTS_THEN2 SUBST1_TAC
          (STRIP_ASSUME_TAC o
           REWRITE_RULE[group_stabilizer; IN_ELIM_THM]))) THEN
        SUBGOAL_THEN `group_mul G h0 (k:A) IN group_carrier G /\
                      (a:A->X->X) (group_mul G h0 k) x0 = y`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        ASM_REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        UNDISCH_TAC `(a:A->X->X) (group_mul G h0 k) x0 = y` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC GROUP_ACTION_LINV THEN
        EXISTS_TAC `s:X->bool` THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
       [REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
        ASM_MESON_TAC[GROUP_MUL_LCANCEL];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier G:A->bool` THEN
        REWRITE_TAC[group_stabilizer] THEN ASM SET_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Groups of order 12 with every g^2 = 1 or g^3 = 1                           *)
(* ------------------------------------------------------------------------- *)

(* No normal subgroup of order 3: a Sylow 2-subgroup would act on it by       *)
(* inversion and the product of two of its involutions would both centralize  *)
(* and invert a generator.                                                    *)
let ORDER_TWELVE_SQ_CUBE_NO_NORMAL_ORDER_THREE = prove
 (`!G n:A->bool.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!g. g IN group_carrier G
             ==> group_pow G g 2 = group_id G \/ group_pow G g 3 = group_id G)
        ==> ~(n normal_subgroup_of G /\ CARD n = 3)`,
  let pw = prove
   (`!G x:A. group_pow G x 3 = group_mul G x (group_pow G x 2) /\
             group_pow G x 4 = group_mul G x (group_pow G x 3)`,
    REWRITE_TAC[ARITH_RULE `4 = SUC 3 /\ 3 = SUC 2`; group_pow]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hexp"))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!h x:A. h subgroup_of G /\ x IN h
            ==> group_pow G x (CARD h) = group_id G`
  (LABEL_TAC "lag") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `x:A`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[FINITE_SUBSET; subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `2`; `2`] SYLOW_THEOREM) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!u:A. u IN p ==> u IN group_carrier G /\
                                 group_pow G u 2 = group_id G`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `group_pow G (u:A) (CARD(p:A->bool)) = group_id G`
    MP_TAC THENL
     [USE_THEN "lag" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ASSUME `CARD(p:A->bool) = 4`] THEN DISCH_TAC] THEN
    USE_THEN "hexp" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> p \/ q ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[GROUP_POW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c:A. c IN n /\ ~(c = group_id G)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!z:A. ~(s SUBSET {z}) ==> ?c. c IN s /\ ~(c = z)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`n:A->bool`; `{group_id G:A}`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[CARD_SING; FINITE_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[normal_subgroup_of; subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (c:A) 3 = group_id G` ASSUME_TAC THENL
   [SUBGOAL_THEN `group_pow G (c:A) (CARD(n:A->bool)) = group_id G`
    MP_TAC THENL
     [USE_THEN "lag" MATCH_MP_TAC THEN ASM_MESON_TAC[normal_subgroup_of];
      REWRITE_TAC[ASSUME `CARD(n:A->bool) = 3`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(group_pow G (c:A) 2 = group_id G)` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPECL [`G:A group`; `c:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c = group_pow G (c:A) 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_2] THEN DISCH_THEN(MP_TAC o SYM) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM(MATCH_MP GROUP_MUL_RID (ASSUME `(c:A) IN group_carrier G`))] THEN
    ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN n /\ ~(y = group_id G)
                      ==> y = c \/ y = group_pow G c 2`
  (LABEL_TAC "nel") THENL
   [SUBGOAL_THEN `n = {group_id G,(c:A),group_pow G c 2}` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[FINITE_SUBSET; normal_subgroup_of; subgroup_of];
        REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
        ASM_SMT_TAC[normal_subgroup_of; subgroup_of; IN_SUBGROUP_POW];
        SUBGOAL_THEN `~(group_id G = (c:A)) /\
                      ~(group_id G = group_pow G c 2)`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
        ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
        CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN p /\ ~(u = group_id G)
          ==> group_conjugation G u c = group_pow G c 2`
  (LABEL_TAC "flip") THENL
   [X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    USE_THEN "inv" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `group_conjugation G u (c:A) IN n /\
                  ~(group_conjugation G u c = group_id G)`
    MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_ID] THEN
      ASM_SMT_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; IN_IMAGE];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "nel" (MP_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_SELF] THEN DISCH_TAC THEN
    USE_THEN "hexp" (MP_TAC o SPEC `group_mul G u (c:A)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL_POW] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_LID; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p DELETE group_id G:A) HAS_SIZE 3` MP_TAC THENL
   [SUBGOAL_THEN `FINITE(p:A->bool) /\ group_id G IN p` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[FINITE_SUBSET; subgroup_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[HAS_SIZE; CARD_DELETE; FINITE_DELETE] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
  REWRITE_TAC[EXTENSION; IN_DELETE; IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:A` (X_CHOOSE_THEN `u2:A`
    (X_CHOOSE_THEN `u3:A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(u1:A) IN p /\ ~(u1 = group_id G) /\
                (u2:A) IN p /\ ~(u2 = group_id G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(u1:A) IN group_carrier G /\
                group_pow G u1 2 = group_id G /\
                (u2:A) IN group_carrier G /\ group_pow G u2 2 = group_id G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G u1 (u2:A) IN p /\
                ~(group_mul G u1 u2 = group_id G)` MP_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `group_inv G (u1:A) = u2` MP_TAC THENL
     [ASM_MESON_TAC[GROUP_LINV_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `group_inv G (u1:A) = u1` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[GROUP_RINV_EQ; GSYM GROUP_POW_2]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "flip" (MP_TAC o C MATCH_MP th)) THEN
  SUBGOAL_THEN `group_conjugation G (group_mul G u1 u2) (c:A) = c`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION] THEN
    USE_THEN "flip" (MP_TAC o SPEC `u2:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `u1:A`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "flip" (MP_TAC o SPEC `u1:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
    REWRITE_TAC[ARITH_RULE `2 * 2 = 4`] THEN
    MP_TAC(ISPECL [`G:A group`; `c:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ASM_REWRITE_TAC[]]);;

(* The elements with g^2 = 1 form a normal subgroup of order 4 (the normal    *)
(* subgroup of order 3 or 4 of GROUP_ORDER_12_NORMAL_SUBGROUP has order 4 and *)
(* a quotient of order 3).                                                    *)
let ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_NORMAL = prove
 (`!G:A group.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!g. g IN group_carrier G
             ==> group_pow G g 2 = group_id G \/ group_pow G g 3 = group_id G)
        ==> {g | g IN group_carrier G /\ group_pow G g 2 = group_id G}
            normal_subgroup_of G /\
            CARD {g | g IN group_carrier G /\
                      group_pow G g 2 = group_id G} = 4`,
  let pw = prove
   (`!G x:A. group_pow G x 3 = group_mul G x (group_pow G x 2) /\
             group_pow G x 4 = group_mul G x (group_pow G x 3)`,
    REWRITE_TAC[ARITH_RULE `4 = SUC 3 /\ 3 = SUC 2`; group_pow]) in
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hexp"))) THEN
  MP_TAC(ISPEC `G:A group` GROUP_ORDER_12_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THENL
   [ASM_SMT_TAC[ORDER_TWELVE_SQ_CUBE_NO_NORMAL_ORDER_THREE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{g | g IN group_carrier G /\ group_pow G g 2 = group_id G} = n:A->bool`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `n subgroup_of (G:A group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN
     `CARD(group_carrier(quotient_group G (n:A->bool))) = 3`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `n:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_group G (n:A->bool)`; `right_coset G n (x:A)`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP; QUOTIENT_GROUP_POW] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; RIGHT_COSET_EQ_SUBGROUP; GROUP_POW] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN MESON_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `group_pow G (x:A) 4 = group_id G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subgroup_generated G (n:A->bool)`; `x:A`]
        GROUP_POW_GROUP_ORDER) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_POW_SUBGROUP_GENERATED] THEN
      REWRITE_TAC[SUBGROUP_GENERATED] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET; subgroup_of]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "hexp" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> p \/ q ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[GROUP_POW_ID]]);;

(* An element commutes with an involution iff its square is 1.                *)
let ORDER_TWELVE_SQ_CUBE_COMMUTE_INVOLUTION = prove
 (`!G (a:A) h.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!g. g IN group_carrier G
             ==> group_pow G g 2 = group_id G \/
                 group_pow G g 3 = group_id G) /\
        a IN group_carrier G /\ ~(a = group_id G) /\
        group_pow G a 2 = group_id G /\ h IN group_carrier G
        ==> (group_mul G h a = group_mul G a h <=>
             group_pow G h 2 = group_id G)`,
  let pw = prove
   (`!G x:A. group_pow G x 3 = group_mul G x (group_pow G x 2) /\
             group_pow G x 4 = group_mul G x (group_pow G x 3)`,
    REWRITE_TAC[ARITH_RULE `4 = SUC 3 /\ 3 = SUC 2`; group_pow]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hexp") STRIP_ASSUME_TAC))) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "hexp" (MP_TAC o SPEC `h:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p /\ q ==> F) ==> p \/ q ==> p`) THEN STRIP_TAC THEN
    USE_THEN "hexp" (MP_TAC o SPEC `group_mul G h (a:A)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL_POW; GROUP_MUL_RID; GROUP_MUL_LID; GROUP_POW] THEN
    MP_TAC(ISPECL [`G:A group`; `a:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    DISCH_TAC THEN
    SUBGOAL_THEN `group_pow G (group_mul G h (a:A)) 2 = group_id G` ASSUME_TAC
    THENL
     [MP_TAC(ISPEC `G:A group` ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_NORMAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
                 CONJUNCT1) THEN
      REWRITE_TAC[subgroup_of; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_inv G (group_mul G h a) = group_mul G h (a:A)`
    MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_LINV_EQ; GROUP_MUL; GSYM GROUP_POW_2]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL] THEN
    SUBGOAL_THEN `group_inv G (a:A) = a /\ group_inv G (h:A) = h`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[GROUP_LINV_EQ; GSYM GROUP_POW_2]; MESON_TAC[]]]);;

(* Any two involutions are conjugate (orbit-stabilizer for conjugation).      *)
let ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_CONJUGATE = prove
 (`!G (a:A) t.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!g. g IN group_carrier G
             ==> group_pow G g 2 = group_id G \/
                 group_pow G g 3 = group_id G) /\
        a IN group_carrier G /\ ~(a = group_id G) /\
        group_pow G a 2 = group_id G /\
        t IN group_carrier G /\ ~(t = group_id G) /\
        group_pow G t 2 = group_id G
        ==> ?z. z IN group_carrier G /\
                group_mul G (group_inv G z) (group_mul G a z) = t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hexp") STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `G:A group` ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_stabilizer G (group_conjugation G) (a:A) =
    {g | g IN group_carrier G /\ group_pow G g 2 = group_id G}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_stabilizer; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `g:A` THEN
    ASM_CASES_TAC `(g:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_SELF] THEN
    MP_TAC(ISPECL [`G:A group`; `a:A`; `g:A`]
      ORDER_TWELVE_SQ_CUBE_COMMUTE_INVOLUTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `group_carrier G:A->bool`;
                 `group_conjugation G:A->A->A`; `a:A`]
    ORBIT_STABILIZER_MUL) THEN
  ASM_REWRITE_TAC[GROUP_ACTION_CONJUGATION] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_orbit G (group_carrier G) (group_conjugation G) (a:A) =
    {g | g IN group_carrier G /\ group_pow G g 2 = group_id G} DELETE
    group_id G`
  MP_TAC THENL
   [SUBGOAL_THEN
     `group_id G IN
      {g:A | g IN group_carrier G /\ group_pow G g 2 = group_id G}`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; GROUP_ID; GROUP_POW_ID]; ALL_TAC] THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_DELETE; FINITE_RESTRICT];
      ASM_SIMP_TAC[GROUP_ORBIT; GROUP_ACTION_CONJUGATION] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `g:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_ID; GROUP_CONJUGATION] THEN
      MP_TAC(ISPECL [`G:A group`; `g:A`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_ID; GROUP_ID];
      ASM_SIMP_TAC[CARD_DELETE; FINITE_RESTRICT] THEN
      UNDISCH_TAC
       `CARD(group_orbit G (group_carrier G) (group_conjugation G) (a:A)) *
        4 = 12` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\s. (t:A) IN s`) THEN
  ASM_REWRITE_TAC[IN_DELETE; IN_ELIM_THM; IN_GROUP_ORBIT] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `group_inv G g:A` THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
  ASM_MESON_TAC[group_conjugation]);;

(* An element of order 3 has a centralizer of order 3.                        *)
let ORDER_TWELVE_SQ_CUBE_CENTRALIZER_CUBE = prove
 (`!G b:A.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!g. g IN group_carrier G
             ==> group_pow G g 2 = group_id G \/
                 group_pow G g 3 = group_id G) /\
        b IN group_carrier G /\ ~(b = group_id G) /\
        group_pow G b 3 = group_id G
        ==> CARD {h | h IN group_carrier G /\
                      group_mul G h b = group_mul G b h} = 3`,
  let pw = prove
   (`!G x:A. group_pow G x 3 = group_mul G x (group_pow G x 2) /\
             group_pow G x 4 = group_mul G x (group_pow G x 3)`,
    REWRITE_TAC[ARITH_RULE `4 = SUC 3 /\ 3 = SUC 2`; group_pow]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hexp") STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `G:A group` ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `~(group_pow G (b:A) 2 = group_id G)` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPECL [`G:A group`; `b:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_stabilizer G (group_conjugation G) (b:A) =
    {h | h IN group_carrier G /\ group_mul G h b = group_mul G b h}`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[group_stabilizer; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `g:A` THEN
    ASM_CASES_TAC `(g:A) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `group_carrier G:A->bool`;
                 `group_conjugation G:A->A->A`; `b:A`]
    ORBIT_STABILIZER_MUL) THEN
  ASM_REWRITE_TAC[GROUP_ACTION_CONJUGATION] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `4 <= CARD(group_orbit G (group_carrier G) (group_conjugation G) (b:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `CARD {g:A | g IN group_carrier G /\
                             group_pow G g 2 = group_id G} = 4` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(IMAGE (\v. group_conjugation G v (b:A))
             {g | g IN group_carrier G /\ group_pow G g 2 = group_id G})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`v:A`; `w:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_conjugation G (group_mul G (group_inv G w) v) (b:A) = b`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION; GROUP_INV] THEN
        ASM_SIMP_TAC[GROUP_CONJUGATION_LINV];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_SELF; GROUP_MUL; GROUP_INV] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `group_mul G (group_inv G w) (v:A) = group_id G`
      MP_TAC THENL
       [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `group_mul G (group_inv G w) (v:A)`;
                       `b:A`] ORDER_TWELVE_SQ_CUBE_COMMUTE_INVOLUTION) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G w) (v:A) IN
          {g | g IN group_carrier G /\ group_pow G g 2 = group_id G}`
        MP_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL [MATCH_MP_TAC IN_SUBGROUP_INV; ALL_TAC] THEN
          ASM_REWRITE_TAC[IN_ELIM_THM];
          ALL_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `group_mul G (w:A)`) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID;
                   GROUP_MUL_RID] THEN
      MESON_TAC[];
      MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_ORBIT; GROUP_ACTION_CONJUGATION] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `v:A` THEN STRIP_TAC THEN
        EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier G:A->bool` THEN
        ASM_SIMP_TAC[GROUP_ORBIT_SUBSET]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `3 <= CARD(group_stabilizer G (group_conjugation G) (b:A))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{group_id G,b,group_pow G b 2} SUBSET
      group_stabilizer G (group_conjugation G) (b:A)`
    MP_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; group_stabilizer;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_POW; GROUP_CONJUGATION_EQ_SELF] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_COMMUTES_POW];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`{group_id G,b,group_pow G b 2}:A->bool`;
                   `group_stabilizer G (group_conjugation G) (b:A)`]
      CARD_SUBSET) THEN
    ASM_SIMP_TAC[FINITE_GROUP_STABILIZER] THEN
    MATCH_MP_TAC(ARITH_RULE `a = 3 ==> a <= b ==> 3 <= b`) THEN
    SUBGOAL_THEN `~(group_id G = (b:A)) /\ ~(group_id G = group_pow G b 2) /\
                  ~(b = group_pow G b 2)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[];
        ASM_MESON_TAC[];
        ASM_SIMP_TAC[GROUP_POW_2] THEN DISCH_THEN(MP_TAC o SYM) THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
         [GSYM(MATCH_MP GROUP_MUL_RID (ASSUME `(b:A) IN group_carrier G`))] THEN
        ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_ID]];
      ALL_TAC] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `4 * CARD(group_stabilizer G (group_conjugation G) (b:A)) <= 12`
  MP_TAC THENL
   [UNDISCH_TAC
     `CARD(group_orbit G (group_carrier G) (group_conjugation G) (b:A)) *
      CARD(group_stabilizer G (group_conjugation G) b) = 12` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL];
    ASM_ARITH_TAC]);;

(* An element c of order 3 is never conjugate to c^2.                         *)
let ORDER_TWELVE_SQ_CUBE_NOT_CONJUGATE_SQUARE = prove
 (`!G (c:A) z.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!g. g IN group_carrier G
             ==> group_pow G g 2 = group_id G \/
                 group_pow G g 3 = group_id G) /\
        c IN group_carrier G /\ ~(c = group_id G) /\
        group_pow G c 3 = group_id G /\ z IN group_carrier G
        ==> ~(group_mul G (group_inv G z) (group_mul G c z) =
              group_pow G c 2)`,
  let pw = prove
   (`!G x:A. group_pow G x 3 = group_mul G x (group_pow G x 2) /\
             group_pow G x 4 = group_mul G x (group_pow G x 3)`,
    REWRITE_TAC[ARITH_RULE `4 = SUC 3 /\ 3 = SUC 2`; group_pow]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hexp") STRIP_ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(group_pow G (c:A) 2 = group_id G) /\
                ~(c = group_pow G c 2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN MP_TAC(ISPECL [`G:A group`; `c:A`] pw) THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[GROUP_POW_2] THEN DISCH_THEN(MP_TAC o SYM) THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [GSYM(MATCH_MP GROUP_MUL_RID (ASSUME `(c:A) IN group_carrier G`))] THEN
      ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_ID]];
    ALL_TAC] THEN
  USE_THEN "hexp" (MP_TAC o SPEC `z:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [MP_TAC(ISPEC `G:A group` ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
               CONJUNCT1) THEN
    SUBGOAL_THEN `group_inv G (z:A) = z` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_LINV_EQ; GSYM GROUP_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (group_mul G z (c:A)) 2 = group_id G`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_2; GROUP_MUL] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G z c) (group_mul G z c) =
        group_mul G (group_mul G z (group_mul G c z)) (c:A)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]; ALL_TAC] THEN
      UNDISCH_TAC
       `group_mul G (group_inv G z) (group_mul G c z) =
        group_pow G (c:A) 2` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `c:A`] pw) THEN
      ASM_SIMP_TAC[GROUP_POW_2; GROUP_MUL_ASSOC; GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G z (group_mul G z c) IN
      {g:A | g IN group_carrier G /\ group_pow G g 2 = group_id G}`
    MP_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_SIMP_TAC[IN_ELIM_THM; GROUP_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GSYM GROUP_POW_2; GROUP_MUL_LID;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G z) (group_mul G (group_inv G z)
                                           (group_inv G z)) = group_id G /\
    group_conjugation G (group_inv G z) c = group_pow G (c:A) 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `group_inv G z:A`] pw) THEN
      ASM_SIMP_TAC[GROUP_POW_2; GROUP_INV] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_INV_ID];
      ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_conjugation G (group_inv G z) (group_pow G (c:A) 2) = c`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `group_inv G z:A`]
      GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
    REWRITE_TAC[ARITH_RULE `2 * 2 = 4`] THEN
    MP_TAC(ISPECL [`G:A group`; `c:A`] pw) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_conjugation G
     (group_mul G (group_inv G z) (group_mul G (group_inv G z)
                                               (group_inv G z))) (c:A) =
    group_pow G c 2`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION; GROUP_MUL; GROUP_INV];
    ASM_SIMP_TAC[GROUP_CONJUGATION_BY_ID]]);;

(* For b and c of order 3, b is conjugate to exactly one of c and c^2.        *)
let ORDER_TWELVE_SQ_CUBE_CUBES_CONJUGATE = prove
 (`!G (b:A) c.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!g. g IN group_carrier G
             ==> group_pow G g 2 = group_id G \/
                 group_pow G g 3 = group_id G) /\
        b IN group_carrier G /\ ~(b = group_id G) /\
        group_pow G b 3 = group_id G /\
        c IN group_carrier G /\ ~(c = group_id G) /\
        group_pow G c 3 = group_id G
        ==> ((?z. z IN group_carrier G /\
                  group_mul G (group_inv G z) (group_mul G b z) = c) <=>
             ~(?z. z IN group_carrier G /\
                   group_mul G (group_inv G z) (group_mul G b z) =
                   group_pow G c 2))`,
  let pw = prove
   (`!G x:A. group_pow G x 3 = group_mul G x (group_pow G x 2) /\
             group_pow G x 4 = group_mul G x (group_pow G x 3)`,
    REWRITE_TAC[ARITH_RULE `4 = SUC 3 /\ 3 = SUC 2`; group_pow]) in
  let p4 = prove
   (`!G x:A. x IN group_carrier G /\ group_pow G x 3 = group_id G
             ==> group_pow G (group_pow G x 2) 2 = x`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
    REWRITE_TAC[ARITH_RULE `2 * 2 = 3 + 1`] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; GROUP_MUL_LID]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hexp") STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `G:A group` ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(group_pow G (b:A) 2 = group_id G) /\
                ~(group_pow G (c:A) 2 = group_id G)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `b:A`] pw);
      MP_TAC(ISPECL [`G:A group`; `c:A`] pw)] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (group_pow G (b:A) 2) 2 = b /\
                group_pow G (group_pow G (c:A) 2) 2 = c` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC p4 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. (?z. z IN group_carrier G /\
               group_mul G (group_inv G z) (group_mul G b z) = y) <=>
          y IN IMAGE (\g. group_conjugation G g b) (group_carrier G)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `group_inv G z:A`; EXISTS_TAC `group_inv G x:A`] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV; group_conjugation];
    ALL_TAC] THEN
  ABBREV_TAC `k = IMAGE (\g. group_conjugation G g (b:A)) (group_carrier G)`
  THEN
  SUBGOAL_THEN
   `!x:A. x IN k ==> ?g. g IN group_carrier G /\
                         x = group_conjugation G g b`
  (LABEL_TAC "kel") THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN k ==> x IN group_carrier G /\
                     ~(group_pow G x 2 = group_id G) /\
                     group_pow G x 3 = group_id G /\
                     group_pow G (group_pow G x 2) 2 = x`
  (LABEL_TAC "kt") THENL
   [X_GEN_TAC `x:A` THEN
    DISCH_THEN(fun th -> USE_THEN "kel" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`G:A group`; `g:A`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_CONJUGATION; GROUP_POW])
    THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_ID; GROUP_POW; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:A. g IN group_carrier G
                      ==> ~(group_conjugation G g b = group_pow G b 2)`
  (LABEL_TAC "nb2") THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `b:A`; `group_inv G g:A`]
      ORDER_TWELVE_SQ_CUBE_NOT_CONJUGATE_SQUARE) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV; group_conjugation];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(k:A->bool) = 4` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `group_carrier G:A->bool`;
                   `group_conjugation G:A->A->A`; `b:A`]
      ORBIT_STABILIZER_MUL) THEN
    ASM_SIMP_TAC[GROUP_ACTION_CONJUGATION; GROUP_ORBIT; SIMPLE_IMAGE] THEN
    SUBGOAL_THEN
     `group_stabilizer G (group_conjugation G) (b:A) =
      {h | h IN group_carrier G /\ group_mul G h b = group_mul G b h}`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_stabilizer; EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `g:A` THEN
      ASM_CASES_TAC `(g:A) IN group_carrier G` THEN
      ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_SELF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `b:A`]
      ORDER_TWELVE_SQ_CUBE_CENTRALIZER_CUBE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(k:A->bool) /\ k SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "k" THEN ASM_SIMP_TAC[FINITE_IMAGE];
      REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `q = IMAGE (\x:A. group_pow G x 2) k` THEN
  SUBGOAL_THEN `CARD(q:A->bool) = 4` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th] THEN
      ASSUME_TAC th) THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "kt" (MP_TAC o SPEC `x:A`) THEN
    USE_THEN "kt" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    UNDISCH_TAC `group_pow G (group_pow G (x:A) 2) 2 = x` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (k:A->bool) q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `x:A`
      (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
    DISCH_THEN(fun th -> USE_THEN "kel" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    DISCH_THEN(fun th -> USE_THEN "kel" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `h:A` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "nb2" (MP_TAC o SPEC
      `group_mul G (group_inv G g) (h:A)`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION; GROUP_INV] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`G:A group`; `g:A`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_LINV; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(k:A->bool) UNION q =
    group_carrier G DIFF
    {g | g IN group_carrier G /\ group_pow G g 2 = group_id G}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIFF];
      EXPAND_TAC "q" THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_DIFF;
                  IN_ELIM_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "kt" (MP_TAC o SPEC `x:A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SIMP_TAC[GROUP_POW] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GROUP_POW_ID]) THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `FINITE(q:A->bool)` ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
      UNDISCH_TAC `DISJOINT (k:A->bool) q` THEN
      REWRITE_TAC[DISJOINT] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CARD_UNION; CARD_DIFF; SUBSET_RESTRICT] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN k \/ c IN q` MP_TAC THENL
   [REWRITE_TAC[GSYM IN_UNION] THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `DISJOINT (k:A->bool) q` THEN EXPAND_TAC "q" THEN
  REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[]);;

(* For a subgroup h and g <> 1 the number of k with k^-1 g k in h, by the     *)
(* order of h and of g.                                                       *)
let ORDER_TWELVE_SQ_CUBE_CONJUGATES_IN_SUBGROUP = prove
 (`!G (h:A->bool) g.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!x. x IN group_carrier G
             ==> group_pow G x 2 = group_id G \/
                 group_pow G x 3 = group_id G) /\
        h subgroup_of G /\ g IN group_carrier G /\ ~(g = group_id G)
        ==> (CARD h = 1
             ==> CARD {k | k IN group_carrier G /\
                           group_mul G (group_inv G k) (group_mul G g k) IN h} =
                 0) /\
            (CARD h = 2
             ==> CARD {k | k IN group_carrier G /\
                           group_mul G (group_inv G k) (group_mul G g k) IN h} =
                 if group_pow G g 2 = group_id G then 4 else 0) /\
            (CARD h = 3
             ==> CARD {k | k IN group_carrier G /\
                           group_mul G (group_inv G k) (group_mul G g k) IN h} =
                 if group_pow G g 2 = group_id G then 0 else 3) /\
            (CARD h = 4
             ==> CARD {k | k IN group_carrier G /\
                           group_mul G (group_inv G k) (group_mul G g k) IN h} =
                 if group_pow G g 2 = group_id G then 12 else 0) /\
            (CARD h = 12
             ==> CARD {k | k IN group_carrier G /\
                           group_mul G (group_inv G k) (group_mul G g k) IN h} =
                 12)`,
  let pw = prove
   (`!G x:A. group_pow G x 3 = group_mul G x (group_pow G x 2) /\
             group_pow G x 4 = group_mul G x (group_pow G x 3)`,
    REWRITE_TAC[ARITH_RULE `4 = SUC 3 /\ 3 = SUC 2`; group_pow]) in
  let cj = prove
   (`!G k y:A. k IN group_carrier G /\ y IN group_carrier G
               ==> group_mul G (group_inv G k) (group_mul G y k) =
                   group_conjugation G (group_inv G k) y`,
    SIMP_TAC[group_conjugation; GROUP_INV_INV]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hexp") STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `G:A group` ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(h:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN h ==> y IN group_carrier G /\
                     group_pow G y (CARD h) = group_id G`
  (LABEL_TAC "lag") THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `y:A`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:A. k IN group_carrier G
          ==> group_mul G (group_inv G k) (group_mul G g k) IN
              group_carrier G /\
              ~(group_mul G (group_inv G k) (group_mul G g k) = group_id G) /\
              (group_pow G (group_mul G (group_inv G k) (group_mul G g k)) 2 =
               group_id G <=> group_pow G g 2 = group_id G) /\
              (group_pow G (group_mul G (group_inv G k) (group_mul G g k)) 3 =
               group_id G <=> group_pow G g 3 = group_id G)`
  (LABEL_TAC "yk") THENL
   [X_GEN_TAC `k:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[cj] THEN
    MP_TAC(ISPECL [`G:A group`; `group_inv G k:A`]
      GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_ID; GROUP_CONJUGATION; GROUP_INV;
                 GROUP_POW];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [(* CARD h = 1 *)
    SUBGOAL_THEN `h = {group_id G:A}` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[SING_SUBSET; CARD_SING] THEN
      ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[CARD_CLAUSES] `(s:A->bool) = {} ==> CARD s = 0`) THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[];
    (* CARD h = 2 *)
    SUBGOAL_THEN `?t:A. t IN h /\ ~(t = group_id G)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!z:A. ~(s SUBSET {z}) ==> ?c. c IN s /\ ~(c = z)`) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->bool`; `{group_id G:A}`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[CARD_SING; FINITE_SING] THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "lag" (MP_TAC o SPEC `t:A`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `h = {group_id G:A,t}` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      SUBGOAL_THEN `~(group_id G = (t:A))` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `{k | k IN group_carrier G /\
             (group_mul G (group_inv G k) (group_mul G g k) = group_id G \/
              group_mul G (group_inv G k) (group_mul G g k) = t)} =
        {k | k IN group_carrier G /\
             group_mul G (group_inv G k) (group_mul G g k) = (t:A)}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `g:A`; `t:A`]
        ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_CONJUGATE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST1_TAC o SYM))) THEN
      ASM_SIMP_TAC[GROUP_CONJUGATE_FIBRE_CARD] THEN
      SUBGOAL_THEN
       `{k | k IN group_carrier G /\ group_mul G k g = group_mul G g k} =
        {x:A | x IN group_carrier G /\ group_pow G x 2 = group_id G}`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `k:A` THEN
      ASM_CASES_TAC `(k:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ORDER_TWELVE_SQ_CUBE_COMMUTE_INVOLUTION THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(MESON[CARD_CLAUSES] `(s:A->bool) = {} ==> CARD s = 0`) THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      X_GEN_TAC `k:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THEN
      USE_THEN "yk" (MP_TAC o SPEC `k:A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      ASM_REWRITE_TAC[]];
    (* CARD h = 3 *)
    COND_CASES_TAC THENL
     [MATCH_MP_TAC(MESON[CARD_CLAUSES] `(s:A->bool) = {} ==> CARD s = 0`) THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      X_GEN_TAC `k:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      USE_THEN "lag" (MP_TAC o SPEC
        `group_mul G (group_inv G k) (group_mul G g k):A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      USE_THEN "yk" (MP_TAC o SPEC `k:A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`;
        `group_mul G (group_inv G k) (group_mul G g k):A`] pw) THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (g:A) 3 = group_id G` ASSUME_TAC THENL
     [USE_THEN "hexp" (MP_TAC o SPEC `g:A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]);
      ALL_TAC] THEN
    SUBGOAL_THEN `?c:A. c IN h /\ ~(c = group_id G)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!z:A. ~(s SUBSET {z}) ==> ?c. c IN s /\ ~(c = z)`) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->bool`; `{group_id G:A}`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[CARD_SING; FINITE_SING] THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "lag" (MP_TAC o SPEC `c:A`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(group_pow G (c:A) 2 = group_id G) /\
                  ~(c = group_pow G c 2)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN MP_TAC(ISPECL [`G:A group`; `c:A`] pw) THEN
        ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[];
        ASM_SIMP_TAC[GROUP_POW_2] THEN DISCH_THEN(MP_TAC o SYM) THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
         [GSYM(MATCH_MP GROUP_MUL_RID
           (ASSUME `(c:A) IN group_carrier G`))] THEN
        ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_ID]];
      ALL_TAC] THEN
    SUBGOAL_THEN `h = {group_id G:A,c,group_pow G c 2}` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
        ASM_SMT_TAC[subgroup_of; IN_SUBGROUP_POW];
        SUBGOAL_THEN `~(group_id G = (c:A)) /\
                      ~(group_id G = group_pow G c 2)` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
        ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
        CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    SUBGOAL_THEN
     `{k | k IN group_carrier G /\
           (group_mul G (group_inv G k) (group_mul G g k) = group_id G \/
            group_mul G (group_inv G k) (group_mul G g k) = c \/
            group_mul G (group_inv G k) (group_mul G g k) =
            group_pow G c 2)} =
      {k | k IN group_carrier G /\
           group_mul G (group_inv G k) (group_mul G g k) = (c:A)} UNION
      {k | k IN group_carrier G /\
           group_mul G (group_inv G k) (group_mul G g k) = group_pow G c 2}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `g:A`; `c:A`]
      ORDER_TWELVE_SQ_CUBE_CUBES_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `g:A`]
      ORDER_TWELVE_SQ_CUBE_CENTRALIZER_CUBE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `?z. z IN group_carrier G /\
          group_mul G (group_inv G z) (group_mul G g z) = (c:A)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `{k | k IN group_carrier G /\
             group_mul G (group_inv G k) (group_mul G g k) =
             group_pow G c 2} = {}:A->bool`
      SUBST1_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[UNION_EMPTY]] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST1_TAC o SYM)));
      SUBGOAL_THEN
       `{k | k IN group_carrier G /\
             group_mul G (group_inv G k) (group_mul G g k) = c} = {}:A->bool`
      SUBST1_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[UNION_EMPTY]] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST1_TAC o SYM)))] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATE_FIBRE_CARD];
    (* CARD h = 4 *)
    SUBGOAL_THEN
     `h = {x:A | x IN group_carrier G /\ group_pow G x 2 = group_id G}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      USE_THEN "lag" (MP_TAC o SPEC `y:A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hexp" (MP_TAC o SPEC `y:A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC(TAUT `(q ==> p) ==> p \/ q ==> p`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `y:A`] pw) THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[GROUP_POW_ID];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `{k | k IN group_carrier G /\
             group_mul G (group_inv G k) (group_mul G g k) IN
             group_carrier G /\
             group_pow G (group_mul G (group_inv G k) (group_mul G g k)) 2 =
             group_id G} = group_carrier G:A->bool`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `k:A` THEN
      ASM_CASES_TAC `(k:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "yk" (MP_TAC o SPEC `k:A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC(MESON[CARD_CLAUSES] `(s:A->bool) = {} ==> CARD s = 0`) THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      X_GEN_TAC `k:A` THEN
      ASM_CASES_TAC `(k:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "yk" (MP_TAC o SPEC `k:A`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SMT_TAC[]];
    (* CARD h = 12 *)
    SUBGOAL_THEN `h = group_carrier G:A->bool` SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{k | k IN group_carrier G /\
           group_mul G (group_inv G k) (group_mul G g k) IN group_carrier G} =
      group_carrier G:A->bool`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[GROUP_MUL; GROUP_INV]]);;

(* The set s is finite (the action is transitive); the fixed points of g are *)
(* {x | x IN s /\ a g x = x}; transitivity is the hypothesis on any two      *)
(* points of s. Proof: orbit-stabilizer, the count formula and the subgroup  *)
(* lemma above for the stabilizer; order 6 is impossible because an element  *)
(* of order 3 fixes both points of a two-point orbit, so the 8 elements of   *)
(* order 3 lie in a stabilizer of order 6.                                   *)
let NATCARD_FIXEDBY_TRANSITIVE_ORDER_TWELVE = prove
 (`!G s (a:A->X->X).
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12 /\
        (!g. g IN group_carrier G
             ==> group_pow G g 2 = group_id G \/
                 group_pow G g 3 = group_id G) /\
        group_action G s a /\ ~(s = {}) /\
        (!x y. x IN s /\ y IN s ==> ?g. g IN group_carrier G /\ a g x = y)
        ==> CARD s IN {1,3,4,6,12} /\
            (!g. g IN group_carrier G /\ ~(g = group_id G) /\
                 group_pow G g 2 = group_id G
                 ==> (CARD s = 1 ==> CARD {x | x IN s /\ a g x = x} = 1) /\
                     (CARD s = 3 ==> CARD {x | x IN s /\ a g x = x} = 3) /\
                     (CARD s = 4 ==> CARD {x | x IN s /\ a g x = x} = 0) /\
                     (CARD s = 6 ==> CARD {x | x IN s /\ a g x = x} = 2) /\
                     (CARD s = 12 ==> CARD {x | x IN s /\ a g x = x} = 0)) /\
            (!g. g IN group_carrier G /\ ~(g = group_id G) /\
                 group_pow G g 3 = group_id G
                 ==> (CARD s = 1 ==> CARD {x | x IN s /\ a g x = x} = 1) /\
                     (CARD s = 3 ==> CARD {x | x IN s /\ a g x = x} = 0) /\
                     (CARD s = 4 ==> CARD {x | x IN s /\ a g x = x} = 1) /\
                     (CARD s = 6 ==> CARD {x | x IN s /\ a g x = x} = 0) /\
                     (CARD s = 12 ==> CARD {x | x IN s /\ a g x = x} = 0))`,
  let pw = prove
   (`!G x:A. group_pow G x 3 = group_mul G x (group_pow G x 2) /\
             group_pow G x 4 = group_mul G x (group_pow G x 3)`,
    REWRITE_TAC[ARITH_RULE `4 = SUC 3 /\ 3 = SUC 2`; group_pow]) in
  let div12 = prove
   (`!m n. m * n = 12
           ==> m = 1 /\ n = 12 \/ m = 2 /\ n = 6 \/ m = 3 /\ n = 4 \/
               m = 4 /\ n = 3 \/ m = 6 /\ n = 2 \/ m = 12 /\ n = 1`,
    SUBGOAL_THEN
     `!m. m < 13 ==> !n. n < 13 ==> m * n = 12
           ==> m = 1 /\ n = 12 \/ m = 2 /\ n = 6 \/ m = 3 /\ n = 4 \/
               m = 4 /\ n = 3 \/ m = 6 /\ n = 2 \/ m = 12 /\ n = 1`
    MP_TAC THENL
     [CONV_TAC(EXPAND_CASES_CONV THENC DEPTH_CONV EXPAND_CASES_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `m <= 12 /\ n <= 12` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        MATCH_MP_TAC(MESON[DIVIDES_LE; ARITH_RULE `~(12 = 0)`]
          `!x. x divides 12 ==> x <= 12`) THEN
        REWRITE_TAC[divides] THEN ASM_SMT_TAC[MULT_SYM];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[]]) in
  let fix_tac =
    REMOVE_THEN "m1" (MP_TAC o SPEC `g:A`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MP_TAC(ISPECL [`G:A group`; `group_stabilizer G (a:A->X->X) x0`; `g:A`]
      ORDER_TWELVE_SQ_CUBE_CONJUGATES_IN_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hexp") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "tr")))))) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `x0:X`) THEN
  SUBGOAL_THEN `FINITE(s:X->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `s = IMAGE (\h. (a:A->X->X) h x0) (group_carrier G)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:X` THEN EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "tr" (MP_TAC o SPECL [`x0:X`; `y:X`]) THEN
        (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN MESON_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `h:A` (CONJUNCTS_THEN2 SUBST1_TAC
          ASSUME_TAC)) THEN
        UNDISCH_TAC `group_action G s (a:A->X->X)` THEN
        REWRITE_TAC[group_action] THEN ASM_MESON_TAC[]];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_orbit G s (a:A->X->X) x0 = s` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_GROUP_ORBIT] THEN X_GEN_TAC `y:X` THEN
    ASM_CASES_TAC `(y:X) IN s` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tr" (MP_TAC o SPECL [`x0:X`; `y:X`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(s:X->bool) * CARD(group_stabilizer G (a:A->X->X) x0) = 12`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `x0:X`]
      ORBIT_STABILIZER_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_stabilizer G (a:A->X->X) x0 subgroup_of G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `s:X->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> CARD {x | x IN s /\ (a:A->X->X) g x = x} *
            CARD(group_stabilizer G a x0) =
            CARD {k | k IN group_carrier G /\
                      group_mul G (group_inv G k) (group_mul G g k) IN
                      group_stabilizer G a x0}`
  (LABEL_TAC "m1") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_ACTION_TRANSITIVE_CARD_FIXED_MUL THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPECL [`x0:X`; `y:X`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(s:X->bool) = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPEC `G:A group` ORDER_TWELVE_SQ_CUBE_INVOLUTIONS_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `CARD(group_stabilizer G (a:A->X->X) x0) = 6` ASSUME_TAC
    THENL
     [UNDISCH_TAC
       `CARD(s:X->bool) * CARD(group_stabilizer G (a:A->X->X) x0) = 12` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier G DIFF
      {g:A | g IN group_carrier G /\ group_pow G g 2 = group_id G} SUBSET
      group_stabilizer G (a:A->X->X) x0`
    MP_TAC THENL
     [REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM; group_stabilizer] THEN
      X_GEN_TAC `b:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_pow G (b:A) 3 = group_id G` ASSUME_TAC THENL
       [USE_THEN "hexp" (MP_TAC o SPEC `b:A`) THEN
        (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      ABBREV_TAC `y = (a:A->X->X) b x0` THEN
      SUBGOAL_THEN `(y:X) IN s /\ ~(x0 = y)` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `s = {x0:X,y}` ASSUME_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
        ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
        SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
        ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
        CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->X->X) b y = x0` ASSUME_TAC THENL
       [SUBGOAL_THEN `(a:A->X->X) b y IN s` MP_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
        DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `b:A`; `y:X`]
          GROUP_ACTION_LINV) THEN
        MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `b:A`; `x0:X`]
          GROUP_ACTION_LINV) THEN
        ASM_REWRITE_TAC[IN_INSERT] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->X->X) (group_pow G b 3) x0 = y` MP_TAC THENL
       [MP_TAC(ISPECL [`G:A group`; `b:A`] pw) THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
        ASM_SIMP_TAC[GROUP_POW_2; GROUP_MUL];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`group_carrier G DIFF
       {g:A | g IN group_carrier G /\ group_pow G g 2 = group_id G}`;
      `group_stabilizer G (a:A->X->X) x0`] CARD_SUBSET) THEN
    ASM_SIMP_TAC[FINITE_GROUP_STABILIZER; CARD_DIFF; SUBSET_RESTRICT] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP div12) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `g:A` THEN STRIP_TAC THEN fix_tac;
     X_GEN_TAC `g:A` THEN STRIP_TAC THEN
     SUBGOAL_THEN `~(group_pow G (g:A) 2 = group_id G)` ASSUME_TAC THENL
      [DISCH_TAC THEN MP_TAC(ISPECL [`G:A group`; `g:A`] pw) THEN
       ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_MESON_TAC[];
       fix_tac]]));;

the_interface := actiontwelve_saved_interface;;
