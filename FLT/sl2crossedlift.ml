(* ========================================================================= *)
(* Crossed homomorphisms out of SL2(Z) from their values at S and ST, and    *)
(* the norm kernel lift along 1 - g in a coinduced module (g of order 2 or   *)
(* 3 modulo h).                                                              *)
(* ========================================================================= *)

needs "Library/sl2z.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/group_cohomology.ml";;
needs "FLT/psl2zpresent.ml";;

(* ------------------------------------------------------------------------- *)
(* Two crossed homomorphisms that agree on a set generating G are equal.     *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISMS_EQ_GENERATED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s f f'.
     group_module r G M act /\
     f IN crossed_homomorphisms G M act /\
     f' IN crossed_homomorphisms G M act /\
     group_carrier(subgroup_generated G s) = group_carrier G /\
     (!x. x IN s ==> f x = f' x)
     ==> f = f'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!(c:K->B) g.
      c IN crossed_homomorphisms G (M:B group#(A->B->B)) act /\
      g IN group_carrier G
      ==> c(group_inv G g) =
          group_inv (FST M) (act (group_inv G g) (c g))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `c:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(c:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`group_inv G (g:K)`; `g:K`]) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_RINV_EQ o snd) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`) THEN
  MP_TAC(ASSUME
   `(f':K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`;
                 `\x:K. x IN group_carrier G /\ (f:K->B) x = f' x`;
                 `s:K->bool`] SUBGROUP_GENERATED_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID] THEN ASM_SMT_TAC[CROSSED_HOMOMORPHISM_ID];
      ALL_TAC] THEN
    CONJ_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
    ASM_CASES_TAC `(x:K) IN group_carrier G` THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* S and ST generate SL2(Z).                                                 *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_GENERATED_S_ST = prove
 (`group_carrier(subgroup_generated (special_linear_group integer_ring)
     {sl2_s, group_mul (special_linear_group integer_ring) sl2_s sl2_t}) =
   group_carrier(special_linear_group integer_ring)`,
  MP_TAC SL2_S_T THEN STRIP_TAC THEN
  ABBREV_TAC
   `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t` THEN
  SUBGOAL_THEN
   `u IN group_carrier(special_linear_group integer_ring) /\
    sl2_t = group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring) sl2_s) u`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM SUBGROUP_GENERATED_SL2_S_T] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; INSERT_SUBSET; EMPTY_SUBSET] THEN
  SUBGOAL_THEN
   `sl2_s IN group_carrier(subgroup_generated
                (special_linear_group integer_ring) {sl2_s,u}) /\
    u IN group_carrier(subgroup_generated
                (special_linear_group integer_ring) {sl2_s,u})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED]
   (ISPEC `subgroup_generated (special_linear_group integer_ring) {sl2_s,u}`
     GROUP_MUL)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[CONJUNCT2 SUBGROUP_GENERATED]
   (ISPEC `subgroup_generated (special_linear_group integer_ring) {sl2_s,u}`
     GROUP_INV)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A crossed homomorphism out of SL2(Z) with values a at S and b at U = ST   *)
(* exists when -I acts trivially, a + S a = 0 and b + U b + U(U b) = 0.      *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_CROSSED_HOMOMORPHISM_EXISTS_S_ST = prove
 (`!r (M:B group#(A->B->B)) (act:int^2^2->B->B) a b.
     group_module r (special_linear_group integer_ring) M act /\
     (!x. x IN group_carrier(FST M)
          ==> act (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) x = x) /\
     a IN group_carrier(FST M) /\ b IN group_carrier(FST M) /\
     group_mul (FST M) a (act sl2_s a) = group_id(FST M) /\
     group_mul (FST M) b
      (group_mul (FST M)
        (act (group_mul (special_linear_group integer_ring) sl2_s sl2_t) b)
        (act (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
          (act (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
               b))) =
     group_id(FST M)
     ==> ?f. f IN crossed_homomorphisms (special_linear_group integer_ring)
                    M act /\
             f sl2_s = a /\
             f (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
             b`,
  let aff_permutes = prove
   (`!r (G:K group) (M:B group#(A->B->B)) act g c.
       group_module r G M act /\
       g IN group_carrier G /\ c IN group_carrier(FST M)
       ==> (\x. if x IN group_carrier(FST M)
                then group_mul (FST M) (act g x) c else x)
           permutes group_carrier(FST M)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    SUBGOAL_THEN
     `!h x. h IN group_carrier(G:K group) /\
            x IN group_carrier(FST(M:B group#(A->B->B)))
            ==> act h (act (group_inv G h) x) = x /\
                act (group_inv G h) (act h x) = x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPECL [`h:K`; `group_inv G (h:K)`; `x:B`] th) THEN
        MP_TAC(SPECL [`group_inv G (h:K)`; `h:K`; `x:B`] th)) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(GEN_ALL PERMUTES_BIJECTIONS) THEN
    EXISTS_TAC
     `\x. if x IN group_carrier(FST(M:B group#(A->B->B)))
          then group_mul (FST M) (act (group_inv G g) x)
                 (group_inv (FST M) (act (group_inv G (g:K)) c))
          else x` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[] THEN
    (SUBGOAL_THEN
     `group_inv G (g:K) IN group_carrier G /\
      act g x IN group_carrier(FST M) /\
      act (group_inv G g) x IN group_carrier(FST M) /\
      act (group_inv G g) c IN group_carrier(FST M) /\
      group_inv (FST M) (act (group_inv G g) c) IN group_carrier(FST M) /\
      group_mul (FST M) (act (g:K) x) c IN group_carrier(FST M) /\
      group_mul (FST M) (act (group_inv G g) x)
       (group_inv (FST M) (act (group_inv G g) c)) IN
      group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RINV; GROUP_MUL_RID])) in
  let aff_crossed = prove
   (`!r (G:K group) (M:B group#(A->B->B)) act s pf.
       group_module r G M act /\
       group_homomorphism (G,symmetric_group(group_carrier(FST M))) pf /\
       group_carrier(subgroup_generated G s) = group_carrier G /\
       (!g x. g IN s /\ g IN group_carrier G /\ x IN group_carrier(FST M)
              ==> pf g x = group_mul (FST M) (act g x) (pf g (group_id(FST M))))
       ==> (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
                  ==> pf g x =
                      group_mul (FST M) (act g x) (pf g (group_id(FST M)))) /\
           RESTRICTION (group_carrier G) (\g. pf g (group_id(FST M))) IN
           crossed_homomorphisms G M act`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] o
                MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `!h x. h IN group_carrier(G:K group) /\
            x IN group_carrier(FST(M:B group#(A->B->B)))
            ==> act h (act (group_inv G h) x) = x /\
                act (group_inv G h) (act h x) = x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPECL [`h:K`; `group_inv G (h:K)`; `x:B`] th) THEN
        MP_TAC(SPECL [`group_inv G (h:K)`; `h:K`; `x:B`] th)) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `group_homomorphism
       (G,symmetric_group(group_carrier(FST(M:B group#(A->B->B)))))
       (pf:K->B->B)` THEN
    REWRITE_TAC[group_homomorphism; SYMMETRIC_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> !x. x IN group_carrier(FST(M:B group#(A->B->B)))
                  ==> (pf:K->B->B) g x =
                      group_mul (FST M) (act g x) (pf g (group_id(FST M)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`G:K group`;
        `\g:K. g IN group_carrier G /\
               !x. x IN group_carrier(FST(M:B group#(A->B->B)))
                   ==> (pf:K->B->B) g x =
                       group_mul (FST M) (act g x) (pf g (group_id(FST M)))`;
        `s:K->bool`] SUBGROUP_GENERATED_INDUCT) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_ID; I_THM; GROUP_MUL_RID]; ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `g:K` THEN STRIP_TAC THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
        ABBREV_TAC
         `c = (pf:K->B->B) g (group_id(FST(M:B group#(A->B->B))))` THEN
        SUBGOAL_THEN `c IN group_carrier(FST(M:B group#(A->B->B)))`
        ASSUME_TAC THENL
         [EXPAND_TAC "c" THEN ASM_SMT_TAC[PERMUTES_IN_IMAGE; GROUP_ID];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
              ==> inverse((pf:K->B->B) g) x =
                  group_mul (FST M) (act (group_inv G g) x)
                   (act (group_inv G g) (group_inv (FST M) c))`
        ASSUME_TAC THENL
         [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
          SUBGOAL_THEN
           `group_inv G (g:K) IN group_carrier G /\
            act (group_inv G g) x IN group_carrier(FST M) /\
            group_inv (FST M) c IN group_carrier(FST M) /\
            act (group_inv G g) (group_inv (FST M) c) IN
            group_carrier(FST M) /\
            group_mul (FST M) (act (group_inv G g) x)
             (act (group_inv G g) (group_inv (FST M) c)) IN
            group_carrier(FST(M:B group#(A->B->B)))`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
          SUBGOAL_THEN
           `(pf:K->B->B) g (group_mul (FST(M:B group#(A->B->B)))
                  (act (group_inv G g) x)
                  (act (group_inv G g) (group_inv (FST M) c))) = x`
          (fun th -> ASM_MESON_TAC[th; PERMUTES_INVERSES]) THEN
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV;
                       GROUP_MUL_RID];
          ALL_TAC] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL_LID] THEN
        SUBGOAL_THEN
         `group_inv (FST M) (act (group_inv G (g:K)) (c:B)) IN
          group_carrier(FST(M:B group#(A->B->B)))`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[GROUP_INV]; ASM_SIMP_TAC[GROUP_MUL_LID]];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`g:K`; `h:K`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL; o_THM] THEN
      SUBGOAL_THEN
       `act (h:K) x IN group_carrier(FST M) /\
        (pf:K->B->B) h (group_id(FST M)) IN group_carrier(FST M) /\
        act g ((pf:K->B->B) h (group_id(FST M))) IN group_carrier(FST M) /\
        act g (act h x) IN group_carrier(FST M) /\
        group_mul (FST M) (act h x) (pf h (group_id(FST M))) IN
        group_carrier(FST(M:B group#(A->B->B)))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL; GROUP_ID; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
      SUBGOAL_THEN
       `(pf:K->B->B) g (group_id(FST M)) IN
        group_carrier(FST(M:B group#(A->B->B)))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[PERMUTES_IN_IMAGE; GROUP_ID]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                    RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; o_THM] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[PERMUTES_IN_IMAGE; GROUP_ID]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(pf:K->B->B) h (group_id(FST M)) IN group_carrier(FST M) /\
      (pf:K->B->B) g (group_id(FST M)) IN group_carrier(FST M) /\
      act g ((pf:K->B->B) h (group_id(FST M))) IN
      group_carrier(FST(M:B group#(A->B->B)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PERMUTES_IN_IMAGE; GROUP_ID]; ALL_TAC] THEN
    ASM_SIMP_TAC[]) in
  let pow3 = prove
   (`!G (x:C). x IN group_carrier G
               ==> group_pow G x 3 = group_mul G x (group_mul G x x)`,
    SIMP_TAC[num_CONV `3`; group_pow; GROUP_POW_2]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC SL2_INTEGER_GENERATED_S_ST THEN
  MP_TAC SL2_S_T THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [EXPAND_TAC "u" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> act sl2_s (act sl2_s x) = x /\ act u (act u (act u x)) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC SL2_S_ST_RELATIONS THEN ASM_SIMP_TAC[GROUP_POW_2; pow3] THEN
    STRIP_TAC THEN CONJ_TAC THEN ASM_SMT_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST M) (act sl2_s a) a = group_id(FST(M:B group#(A->B->B))) /\
    group_mul (FST M) (act u (act u b)) (group_mul (FST M) (act u b) b) =
    group_id(FST M)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] o
                MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_mul (FST M) b
       (group_mul (FST M) (act (u:int^2^2) b) (act u (act u b))) =
      group_id(FST(M:B group#(A->B->B)))` THEN
    MATCH_MP_TAC(MESON[] `(x:B) = y ==> x = z ==> y = z`) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:int^2^2) c. g IN group_carrier(special_linear_group integer_ring) /\
          c IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (\x. if x IN group_carrier(FST M)
                   then group_mul (FST M) (act g x) c else x) IN
              group_carrier(symmetric_group(group_carrier(FST M)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `special_linear_group integer_ring:(int^2^2)group`;
                   `M:B group#(A->B->B)`; `act:int^2^2->B->B`;
                   `g:int^2^2`; `c:B`] aff_permutes) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`symmetric_group(group_carrier(FST(M:B group#(A->B->B))))`;
    `\x. if x IN group_carrier(FST(M:B group#(A->B->B)))
         then group_mul (FST M) ((act:int^2^2->B->B) sl2_s x) a else x`;
    `\x. if x IN group_carrier(FST(M:B group#(A->B->B)))
         then group_mul (FST M) ((act:int^2^2->B->B) u x) b else x`]
   SL2_INTEGER_HOMOMORPHISM_EXISTS_S_ST) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_2; pow3] THEN
    REWRITE_TAC[SYMMETRIC_GROUP; FUN_EQ_THM; o_THM; I_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `group_mul (FST M) (act sl2_s (x:B)) a IN
        group_carrier(FST(M:B group#(A->B->B)))`
      ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RID];
      SUBGOAL_THEN
       `group_mul (FST M) (act (u:int^2^2) (x:B)) b IN
        group_carrier(FST(M:B group#(A->B->B))) /\
        group_mul (FST M) (act u (group_mul (FST M) (act u x) b)) b IN
        group_carrier(FST M) /\
        act u b IN group_carrier(FST M) /\
        act u (act u b) IN group_carrier(FST M) /\
        group_mul (FST M) (act u (act u b)) (act u b) IN
        group_carrier(FST M)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RID]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pf:int^2^2->B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
                 `M:B group#(A->B->B)`; `act:int^2^2->B->B`;
                 `{sl2_s, u}`; `pf:int^2^2->B->B`] aff_crossed) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST1_TAC)
                               STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier(special_linear_group integer_ring))
     (\g. (pf:int^2^2->B->B) g (group_id(FST(M:B group#(A->B->B)))))` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* In the module coinduced from h <= G, a norm-zero element (norm 1 + g      *)
(* with g g in h, or 1 + g + g g with g (g g) in h; g^m central, acting      *)
(* trivially, and no conjugate of g (and of g g) in h) has the form          *)
(* x - g x.                                                                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_COINDUCED_NORM_KERNEL_LIFT = prove
 (`(!r (G:K group) h (M:B group#(A->B->B)) act g a.
       h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
       g IN group_carrier G /\ group_mul G g g IN h /\
       (!x. x IN group_carrier G
            ==> group_mul G x (group_mul G g g) =
                group_mul G (group_mul G g g) x) /\
       (!v. v IN group_carrier(FST M) ==> act (group_mul G g g) v = v) /\
       (!x. x IN group_carrier G
            ==> ~(group_mul G (group_mul G x g) (group_inv G x) IN h)) /\
       a IN group_carrier(FST(group_coinduced G h M act)) /\
       group_mul (FST(group_coinduced G h M act)) a
        (group_coinduced_action G g a) =
       group_id(FST(group_coinduced G h M act))
       ==> ?x. x IN group_carrier(FST(group_coinduced G h M act)) /\
               a = group_mul (FST(group_coinduced G h M act)) x
                    (group_inv (FST(group_coinduced G h M act))
                      (group_coinduced_action G g x))) /\
   (!r (G:K group) h (M:B group#(A->B->B)) act g a.
       h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
       g IN group_carrier G /\ group_mul G g (group_mul G g g) IN h /\
       (!x. x IN group_carrier G
            ==> group_mul G x (group_mul G g (group_mul G g g)) =
                group_mul G (group_mul G g (group_mul G g g)) x) /\
       (!v. v IN group_carrier(FST M)
            ==> act (group_mul G g (group_mul G g g)) v = v) /\
       (!x. x IN group_carrier G
            ==> ~(group_mul G (group_mul G x g) (group_inv G x) IN h)) /\
       (!x. x IN group_carrier G
            ==> ~(group_mul G (group_mul G x (group_mul G g g)) (group_inv G x)
                  IN h)) /\
       a IN group_carrier(FST(group_coinduced G h M act)) /\
       group_mul (FST(group_coinduced G h M act)) a
        (group_mul (FST(group_coinduced G h M act))
          (group_coinduced_action G g a)
          (group_coinduced_action G g (group_coinduced_action G g a))) =
       group_id(FST(group_coinduced G h M act))
       ==> ?x. x IN group_carrier(FST(group_coinduced G h M act)) /\
               a = group_mul (FST(group_coinduced G h M act)) x
                    (group_inv (FST(group_coinduced G h M act))
                      (group_coinduced_action G g x)))`,

  let divmul = prove
   (`!G x y:K. x IN group_carrier G /\ y IN group_carrier G
               ==> group_mul G (group_mul G x y) (group_inv G y) = x`,
    SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
             GROUP_MUL_RID]) in
  let lcancel = prove
   (`!G x y:B. x IN group_carrier G /\ y IN group_carrier G
               ==> group_mul G (group_inv G x) (group_mul G x y) = y`,
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]) in
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!w. w IN group_carrier G
           ==> group_mul (FST M) ((a:K->B) w) (a (group_mul G w g)) =
               group_id(FST(M:B group#(A->B->B)))) /\
      (!w. ~(w IN group_carrier G) ==> (a:K->B) w = ARB) /\
      (!w. w IN group_carrier G ==> (a:K->B) w IN group_carrier(FST M)) /\
      (!y w. y IN h /\ w IN group_carrier G
             ==> (a:K->B)(group_mul G y w) = act y (a w))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_mul (FST(group_coinduced G h M act)) a
         (group_coinduced_action G g a) =
        group_id(FST(group_coinduced G h (M:B group#(A->B->B))
                      (act:K->B->B)))` THEN
      UNDISCH_TAC
       `(a:K->B) IN group_carrier(FST(group_coinduced G h
                        (M:B group#(A->B->B)) (act:K->B->B)))` THEN
      ASM_REWRITE_TAC[group_coinduced_action; IN_ELIM_THM;
                      IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN X_GEN_TAC `w:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `w:K`) THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!w. w IN group_carrier G
           ==> right_coset G h (group_mul G (group_mul G w g) g) =
               right_coset G h w) /\
      (!y w. y IN h /\ w IN group_carrier G
             ==> right_coset G h (group_mul G y w) = right_coset G h w) /\
      (!w. w IN group_carrier G
           ==> ~(right_coset G h (group_mul G w g) = right_coset G h (w:K)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
       [SUBGOAL_THEN
         `group_mul G (group_mul G w g) g = group_mul G (group_mul G g g) (w:K)`
        SUBST1_TAC THENL [ASM_SMT_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divmul];
        ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divmul];
        ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div]];
      ALL_TAC] THEN
    ABBREV_TAC
     `P = \w:K. right_coset G h w =
                CHOICE {right_coset G h w,
                        right_coset G h (group_mul G w g)}` THEN
    SUBGOAL_THEN
     `(!w. w IN group_carrier G
           ==> ((P:K->bool)(group_mul (G:K group) w g) <=> ~P w)) /\
      (!y w. y IN h /\ w IN group_carrier G ==> (P(group_mul G y w) <=> P w))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL] THEN
        SUBGOAL_THEN
         `{right_coset (G:K group) h (group_mul G w g), right_coset G h w} =
          {right_coset G h w, right_coset G h (group_mul G w g)}`
        SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPEC
         `{right_coset (G:K group) h w, right_coset G h (group_mul G w g)}`
        CHOICE_DEF) THEN
        REWRITE_TAC[NOT_INSERT_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
        SUBGOAL_THEN
         `group_mul (G:K group) (group_mul G y w) g =
          group_mul G y (group_mul G w g)`
        SUBST1_TAC THENL [ASM_SMT_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier G)
       (\w. if P w then group_id(FST(M:B group#(A->B->B)))
            else group_inv (FST M) ((a:K->B) (group_mul G w g)))` THEN
    ASM_REWRITE_TAC[group_coinduced_action; IN_ELIM_THM;
                    IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT CONJ_TAC THENL
     [MESON_TAC[RESTRICTION_IN_EXTENSIONAL; IN];
      X_GEN_TAC `w:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`y:K`; `w:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      (SUBGOAL_THEN
        `group_mul (G:K group) (group_mul G y w) g =
         group_mul G y (group_mul G w g)`
       SUBST1_TAC THENL [ASM_SMT_TAC[GROUP_MUL_ASSOC]; ALL_TAC]) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:K` THEN
      REWRITE_TAC[RESTRICTION] THEN
      ASM_CASES_TAC `(w:K) IN group_carrier G` THEN ASM_SIMP_TAC[GROUP_MUL] THEN
      ASM_CASES_TAC `(P:K->bool) w` THEN ASM_SIMP_TAC[GROUP_MUL] THENL
       [SUBGOAL_THEN
         `group_mul G (group_mul G w g) g = group_mul G w (group_mul G g (g:K))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_INV; GROUP_MUL_LID];
        SUBGOAL_THEN
         `(a:K->B)(group_mul G w g) IN group_carrier(FST(M:B group#(A->B->B)))`
        ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_INV_ID; GROUP_INV; GROUP_MUL_RID] THEN
        CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ; GROUP_MUL]]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!w. w IN group_carrier G
           ==> group_mul (FST M) ((a:K->B) w)
                (group_mul (FST M) (a (group_mul G w g))
                  (a (group_mul G w (group_mul G g g)))) =
               group_id(FST(M:B group#(A->B->B)))) /\
      (!w. ~(w IN group_carrier G) ==> (a:K->B) w = ARB) /\
      (!w. w IN group_carrier G ==> (a:K->B) w IN group_carrier(FST M)) /\
      (!y w. y IN h /\ w IN group_carrier G
             ==> (a:K->B)(group_mul G y w) = act y (a w))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_mul (FST(group_coinduced G h M act)) a
         (group_mul (FST(group_coinduced G h M act))
           (group_coinduced_action G g a)
           (group_coinduced_action G g (group_coinduced_action G g a))) =
        group_id(FST(group_coinduced (G:K group) h (M:B group#(A->B->B))
                      (act:K->B->B)))` THEN
      UNDISCH_TAC
       `(a:K->B) IN group_carrier(FST(group_coinduced (G:K group) h
                        (M:B group#(A->B->B)) (act:K->B->B)))` THEN
      ASM_REWRITE_TAC[group_coinduced_action; IN_ELIM_THM;
                      IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN X_GEN_TAC `w:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `w:K`) THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GSYM GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier G
          ==> group_mul G w g IN group_carrier G /\
              group_mul G w (group_mul G g g) IN group_carrier G /\
              (a:K->B)(group_mul G w g) IN group_carrier(FST M) /\
              a(group_mul G w (group_mul G g g)) IN
              group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier G
          ==> group_mul (FST M) ((a:K->B)(group_mul G w g))
               (a(group_mul G w (group_mul G g g))) IN
              group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier G
          ==> (a:K->B)(group_mul G w (group_mul G g (group_mul G g g))) = a w /\
              right_coset G h
               (group_mul G w (group_mul G g (group_mul G g g))) =
              right_coset G h w`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divmul];
      ALL_TAC] THEN
    UNDISCH_THEN
     `!x. x IN group_carrier G
          ==> group_mul G x (group_mul G g (group_mul G g g)) =
              group_mul G (group_mul G g (group_mul G g g)) (x:K)`
     (K ALL_TAC) THEN
    SUBGOAL_THEN
     `(!y w. y IN h /\ w IN group_carrier G
             ==> right_coset G h (group_mul G y w) = right_coset G h (w:K)) /\
      (!w. w IN group_carrier G
           ==> ~(right_coset G h (group_mul G w g) = right_coset G h (w:K)) /\
               ~(right_coset G h (group_mul G w (group_mul G g g)) =
                 right_coset G h w))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divmul];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier G
          ==> ~(right_coset G h (group_mul G w (group_mul G g g)) =
                right_coset G h (group_mul G w (g:K)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul G w (group_mul G g g) = group_mul G (group_mul G w g) (g:K)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ASM_SIMP_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    ABBREV_TAC
     `C = \w:K. CHOICE {right_coset G h w, right_coset G h (group_mul G w g),
                        right_coset G h (group_mul G w (group_mul G g g))}` THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier G ==> (C:K->K->bool)(group_mul G w g) = C w`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:K` THEN DISCH_TAC THEN EXPAND_TAC "C" THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
      AP_TERM_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y w. y IN h /\ w IN group_carrier G
            ==> (C:K->K->bool)(group_mul G y w) = C w`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "C" THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier G
          ==> (C:K->K->bool) w = right_coset G h w \/
              C w = right_coset G h (group_mul G w g) \/
              C w = right_coset G h (group_mul G w (group_mul G g g))`
    (LABEL_TAC "tri") THENL
     [X_GEN_TAC `w:K` THEN DISCH_TAC THEN EXPAND_TAC "C" THEN
      MP_TAC(ISPEC
       `{right_coset (G:K group) h w, right_coset G h (group_mul G w g),
         right_coset G h (group_mul G w (group_mul G g g))}` CHOICE_DEF) THEN
      REWRITE_TAC[NOT_INSERT_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier G)
       (\w. if right_coset G h w = (C:K->K->bool) w
            then group_id(FST(M:B group#(A->B->B)))
            else if right_coset G h (group_mul G w g) = C w
            then group_inv (FST M)
                  (group_mul (FST M) ((a:K->B)(group_mul G w g))
                    (a(group_mul G w (group_mul G g g))))
            else group_inv (FST M) (a(group_mul G w (group_mul G g g))))` THEN
    ASM_REWRITE_TAC[group_coinduced_action; IN_ELIM_THM;
                    IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT CONJ_TAC THENL
     [SMT_TAC[RESTRICTION_IN_EXTENSIONAL; IN];
      X_GEN_TAC `w:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`y:K`; `w:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [COND_RAND] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `w:K` THEN
      REWRITE_TAC[RESTRICTION] THEN
      ASM_CASES_TAC `(w:K) IN group_carrier G` THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
      USE_THEN "tri"
       (fun th -> MP_TAC(MATCH_MP th (ASSUME `(w:K) IN group_carrier G`))) THEN
      STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_INV_INV; GROUP_INV; GROUP_MUL];
        ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_INV; GROUP_MUL] THEN
        CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ; GROUP_MUL];
        ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV; GROUP_MUL; lcancel]]]]);;
