(* ========================================================================= *)
(* Membership in a subfield descends along coefficient extension of Laurent  *)
(* series.                                                                   *)
(* Let h be a ring                                                           *)
(* homomorphism between fields k and l, f a subfield of laurent_field k that *)
(* contains the constants, and x a Laurent series over k. If the image of x  *)
(* under the coefficient map laurent_coeffmap (k,l) h lies in the base       *)
(* change laurent_base_change (k,l) h f, then x lies in f. The proof: the    *)
(* image of x is a quotient a / b of two elements of the l-span of the image *)
(* of f (AJ_SPANDIV). If x is not in f, a basis B of f over the constants    *)
(* and the set x B are disjoint and B UNION x B is independent (AJ_INDEP);   *)
(* by LAURENT_COEFFMAP_RING_INDEPENDENT of modcurve_laurentindep.ml their    *)
(* images stay independent, so the l-spans of the images meet only in 0      *)
(* (AJ_INTER). But a lies in the first span and (image of x) * b = a in the  *)
(* second, so a = 0, hence b = 0 or x = 0, a contradiction.                  *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_laurentindep.ml";;

(* ------------------------------------------------------------------------- *)
(* Membership in a subfield descends from l to k.                            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_BASE_CHANGE_DESCENT =
  let AJ_RSMCG = prove
   (`!k l (h:A->B) t.
          ring_homomorphism (k,l) h /\ t SUBSET ring_carrier l /\
          (!a b. a IN t /\ b IN t ==> ring_mul l a b IN ring_span (k,l) h t)
          ==> !a b. a IN ring_span (k,l) h t /\ b IN ring_span (k,l) h t
                    ==> ring_mul l a b IN ring_span (k,l) h t`,
    (* Library/fieldtheory.ml *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RING_SPAN_MUL_CLOSED_GENERATORS) THEN
    ASM_REWRITE_TAC[]) in
  let AJ_GEN = prove
   (`!(k:A ring) (L:C ring) (c:A->C) (tt:C->bool) (x:C).
        field L /\ ring_homomorphism(k,L) c /\ tt SUBSET ring_carrier L /\
        ring_1 L IN tt /\
        (!a b. a IN tt /\ b IN tt ==> ring_mul L a b IN tt) /\
        x IN ring_carrier
              (subfield_generated L (IMAGE c (ring_carrier k) UNION tt))
        ==> ?a b. a IN ring_span (k,L) c tt /\ b IN ring_span (k,L) c tt /\
                  ~(b = ring_0 L) /\ ring_mul L x b = a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_1 L IN ring_span (k,L) (c:A->C) tt` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_span (k,L) (c:A->C) tt subring_of L` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[subring_of; RING_SPAN_SUBSET; RING_SPAN_ADD;
                      RING_SPAN_0] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:C) IN ring_carrier L` ASSUME_TAC THENL
         [ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
        MP_TAC(ISPECL [`c:A->C`; `k:A ring`; `L:C ring`; `tt:C->bool`;
                       `ring_neg k (ring_1 k):A`; `y:C`] RING_SPAN_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `c:A->C`]
          RING_HOMOMORPHISM_NEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `c:A->C`]
          RING_HOMOMORPHISM_1) THEN
        ASM_SIMP_TAC[RING_NEG; RING_1; RING_MUL_LNEG; RING_MUL_LID];
        MATCH_MP_TAC AJ_RSMCG THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[RING_SPAN_INC; RING_MUL; SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (c:A->C) (ring_carrier k) UNION tt SUBSET ring_span (k,L) c tt`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[UNION_SUBSET; RING_SPAN_SUPERSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:A->C) a IN ring_carrier L` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`c:A->C`; `k:A ring`; `L:C ring`; `tt:C->bool`;
                     `a:A`; `ring_1 L:C`] RING_SPAN_MUL) THEN
      ASM_SIMP_TAC[RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:C ring`; `ring_span (k,L) (c:A->C) tt`]
      SUBFIELD_OF_SUBRING_QUOTIENTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_UNIT] THEN
      ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET];
      DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      SUBFIELD_GENERATED_MINIMAL)) THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE (c:A->C) (ring_carrier k) UNION tt`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:C` THEN
      DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`y:C`; `ring_1 L:C`] THEN
      SUBGOAL_THEN `(y:C) IN ring_span (k,L) (c:A->C) tt` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(y:C) IN ring_carrier L` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_DIV_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:C` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:C`; `v:C`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`u:C`; `v:C`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:C) IN ring_carrier L /\ (v:C) IN ring_carrier L`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID]) in
  let AJ_SPANDIV = prove
   (`!(k:A ring) (l:B ring) (h:A->B) f0 x.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        ring_carrier f0 subfield_of laurent_field k /\
        x IN ring_carrier(laurent_base_change (k,l) h f0)
        ==> ?a b. a IN ring_span (l,laurent_field l) (laurent_const l)
                         (IMAGE (laurent_coeffmap (k,l) h)
                                (ring_carrier f0)) /\
                  b IN ring_span (l,laurent_field l) (laurent_const l)
                         (IMAGE (laurent_coeffmap (k,l) h)
                                (ring_carrier f0)) /\
                  ~(b = ring_0(laurent_field l)) /\
                  ring_mul (laurent_field l) x b = a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_carrier f0 subring_of laurent_field (k:A ring)`
    MP_TAC THENL [ASM_MESON_TAC[subfield_of]; ALL_TAC] THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[laurent_base_change]) THEN
    MATCH_MP_TAC AJ_GEN THEN
    ASM_SIMP_TAC[LAURENT_FIELD; LAURENT_CONST] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IMP_CONJ;
                RIGHT_FORALL_IMP_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; SUBSET]]) in
  let AJ_MIA = prove
   (`!k l (h:A->B) s.
          field k /\ ring_homomorphism(k,l) h
          ==> (module_independent k (algebra_module (k,l) h) s <=>
               ring_independent (k,l) h s)`,
    (* Library/vectorspaces.ml *)
    ACCEPT_TAC MODULE_INDEPENDENT_ALGEBRA_MODULE) in
  let AJ_INTER = prove
   (`!(k:A ring) (l:B ring) (h:A->B) s t.
       field k /\ ring_homomorphism(k,l) h /\
       ring_independent (k,l) h (s UNION t) /\ DISJOINT s t
       ==> ring_span (k,l) h s INTER ring_span (k,l) h t = {ring_0 l}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s UNION t:B->bool`]
      AJ_MIA) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      MODULE_SPAN_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_additive_group(l:B ring)`;
      `\a x. ring_mul l ((h:A->B) a) x`; `s:B->bool`; `t:B->bool`]
     MODULE_SPAN_INTER_DISJOINT_INDEPENDENT) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP]) in
  let AJ_DIVF = prove
   (`!(K:C ring) f x g d.
       field K /\ f subfield_of K /\ x IN ring_carrier K /\
       g IN f /\ ~(g = ring_0 K) /\ d IN f /\ ring_mul K x g = d
       ==> x IN f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `f SUBSET ring_carrier(K:C ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subfield_of; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:C) IN ring_carrier K` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x = ring_mul K (d:C) (ring_inv K g)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_RID; RING_INV];
      ALL_TAC] THEN
    ASM_SMT_TAC[subfield_of; subring_of; IN_SUBFIELD_INV]) in
  let AJ_INDEP = prove
   (`!(k:A ring) (K:C ring) (c:A->C) f b x.
       field k /\ field K /\ ring_homomorphism(k,K) c /\ f subfield_of K /\
       IMAGE c (ring_carrier k) SUBSET f /\ b SUBSET f /\
       ring_independent (k,K) c b /\ x IN ring_carrier K /\ ~(x IN f)
       ==> DISJOINT b (IMAGE (ring_mul K x) b) /\
           ring_independent (k,K) c (b UNION IMAGE (ring_mul K x) b)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `f SUBSET ring_carrier(K:C ring) /\ ring_0 K IN f`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[subfield_of; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!u v:C. u IN f /\ v IN f
            ==> ring_add K u v IN f /\ ring_sub K u v IN f /\
                ring_mul K u v IN f`
    (LABEL_TAC "clo") THENL
     [UNDISCH_TAC `f subfield_of (K:C ring)` THEN
      REWRITE_TAC[subfield_of; subring_of] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ring_sub] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_span (k,K) (c:A->C) f = f` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SPAN_EQ_SELF THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[SUBSET; IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!s. s SUBSET f ==> ring_span (k,K) (c:A->C) s SUBSET f`
    (LABEL_TAC "spf") THENL
     [ASM_MESON_TAC[RING_SPAN_MONO]; ALL_TAC] THEN
    SUBGOAL_THEN `b SUBSET ring_carrier(K:C ring) /\ ~(ring_0 K IN b)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS; RING_INDEPENDENT_NONZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `!s. ring_span (k,K) (c:A->C) s SUBSET ring_carrier K`
    ASSUME_TAC THENL [REWRITE_TAC[RING_SPAN_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `DISJOINT b (IMAGE (ring_mul K x) (b:C->bool))`
    ASSUME_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
      X_GEN_TAC `y:C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC)) THEN
      UNDISCH_TAC `~((x:C) IN f)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC AJ_DIVF THEN
      MAP_EVERY EXISTS_TAC [`K:C ring`; `z:C`; `y:C`] THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `b UNION IMAGE (ring_mul K x) b SUBSET ring_carrier(K:C ring)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN TRY(MATCH_MP_TAC RING_MUL) THEN
      ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_independent (k,K) (c:A->C) b` THEN
    ASM_REWRITE_TAC[ring_independent; ring_dependent; NOT_EXISTS_THM;
      TAUT `~(p /\ q) <=> p ==> ~q`] THEN
    DISCH_THEN(LABEL_TAC "ind") THEN X_GEN_TAC `a:C` THEN
    REWRITE_TAC[IN_UNION] THEN
    STRIP_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `(a:C) IN ring_span (k,K) (c:A->C) ((b DELETE a) UNION
                                    IMAGE (ring_mul K x) b)`
      MP_TAC THENL
       [MP_TAC(ISPECL [`c:A->C`; `k:A ring`; `K:C ring`;
          `(b UNION IMAGE (ring_mul K x) b) DELETE (a:C)`;
          `(b DELETE a) UNION IMAGE (ring_mul K x) (b:C->bool)`]
          RING_SPAN_MONO) THEN
        ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SPAN_UNION; RING_SPAN_IMAGE_MUL] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:C` (X_CHOOSE_THEN `w:C`
        (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `g:C` STRIP_ASSUME_TAC)) ASSUME_TAC))) THEN
      UNDISCH_THEN `w = ring_mul K x (g:C)` SUBST_ALL_TAC THEN
      SUBGOAL_THEN `(u:C) IN f /\ (g:C) IN f` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "spf" (MP_TAC o SPEC `b DELETE (a:C)`);
          USE_THEN "spf" (MP_TAC o SPEC `b:C->bool`)] THEN
        (ANTS_TAC THENL
         [UNDISCH_TAC `(b:C->bool) SUBSET f` THEN SET_TAC[];
          DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          ASM_REWRITE_TAC[]]);
        ALL_TAC] THEN
      SUBGOAL_THEN `(u:C) IN ring_carrier K /\ (g:C) IN ring_carrier K`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_CASES_TAC `g = ring_0(K:C ring)` THENL
       [SUBGOAL_THEN `(a:C) = u` SUBST_ALL_TAC THENL
         [UNDISCH_TAC `a = ring_add K u (ring_mul K x (g:C))` THEN
          ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO];
          ALL_TAC] THEN
        USE_THEN "ind" (MP_TAC o SPEC `u:C`) THEN
        MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> F`) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul K x (g:C) IN f` ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_mul K x (g:C) = ring_sub K a u` SUBST1_TAC THENL
         [UNDISCH_TAC `a = ring_add K u (ring_mul K x (g:C))` THEN
          DISCH_THEN SUBST1_TAC THEN
          ASM_SIMP_TAC[RING_MUL; RING_RULE
           `!r u w:C. u IN ring_carrier r /\ w IN ring_carrier r
                      ==> ring_sub r (ring_add r u w) u = w`];
          SUBGOAL_THEN `(a:C) IN f` ASSUME_TAC THENL
           [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
          USE_THEN "clo" (MP_TAC o SPECL [`a:C`; `u:C`]) THEN
          ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]]];
        ALL_TAC] THEN
      UNDISCH_TAC `~((x:C) IN f)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC AJ_DIVF THEN
      MAP_EVERY EXISTS_TAC [`K:C ring`; `g:C`; `ring_mul K x (g:C)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `bb:C` STRIP_ASSUME_TAC o
      REWRITE_RULE[IN_IMAGE]) THEN
    SUBGOAL_THEN
     `(a:C) IN ring_span (k,K) (c:A->C) (b UNION
                           IMAGE (ring_mul K x) (b DELETE bb))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`c:A->C`; `k:A ring`; `K:C ring`;
        `(b UNION IMAGE (ring_mul K x) b) DELETE (a:C)`;
        `b UNION IMAGE (ring_mul K x) ((b:C->bool) DELETE bb)`]
        RING_SPAN_MONO) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `a = ring_mul K x (bb:C)` THEN DISCH_THEN SUBST1_TAC THEN
        SET_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:C->bool) DELETE bb SUBSET ring_carrier K` ASSUME_TAC
    THENL [UNDISCH_TAC `b SUBSET ring_carrier(K:C ring)` THEN SET_TAC[];
           ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SPAN_UNION; RING_SPAN_IMAGE_MUL] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:C` (X_CHOOSE_THEN `w:C`
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g:C` STRIP_ASSUME_TAC)) ASSUME_TAC))) THEN
    UNDISCH_THEN `w = ring_mul K x (g:C)` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(u:C) IN f /\ (g:C) IN f /\ (bb:C) IN f`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "spf" (MP_TAC o SPEC `b:C->bool`) THEN ANTS_TAC THENL
         [UNDISCH_TAC `(b:C->bool) SUBSET f` THEN SET_TAC[];
          DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          ASM_REWRITE_TAC[]];
        USE_THEN "spf" (MP_TAC o SPEC `b DELETE (bb:C)`) THEN ANTS_TAC THENL
         [UNDISCH_TAC `(b:C->bool) SUBSET f` THEN SET_TAC[];
          DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          ASM_REWRITE_TAC[]];
        ASM_MESON_TAC[SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:C) IN ring_carrier K /\ (bb:C) IN ring_carrier K /\
                  (u:C) IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_CASES_TAC `ring_sub K bb g = ring_0(K:C ring)` THENL
     [USE_THEN "ind" (MP_TAC o SPEC `bb:C`) THEN
      MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> F`) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(bb:C) = g` (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
       [UNDISCH_TAC `ring_sub K bb g = ring_0(K:C ring)` THEN
        ASM_SIMP_TAC[RING_SUB_EQ_0];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `ring_mul K x (bb:C) = ring_add K u (ring_mul K x g)`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul K x (ring_sub K bb (g:C)) = u` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_MUL; RING_RULE
         `!r u w:C. u IN ring_carrier r /\ w IN ring_carrier r
                    ==> ring_sub r (ring_add r u w) w = u`];
        ALL_TAC] THEN
      UNDISCH_TAC `~((x:C) IN f)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC AJ_DIVF THEN
      MAP_EVERY EXISTS_TAC [`K:C ring`; `ring_sub K bb (g:C)`; `u:C`] THEN
      ASM_SIMP_TAC[]]) in
  let AJ_IMG = prove
   (`!(k:A ring) (l:B ring) (h:A->B) s w.
       field k /\ field l /\ ring_homomorphism(k,l) h /\
       w IN ring_span (k,laurent_field k) (laurent_const k) s
       ==> laurent_coeffmap (k,l) h w IN
           ring_span (l,laurent_field l) (laurent_const l)
             (IMAGE (laurent_coeffmap (k,l) h) s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_span (k,laurent_field k) (laurent_const k) s SUBSET
      {w | w IN ring_carrier(laurent_field k) /\
           laurent_coeffmap (k,l) (h:A->B) w IN
           ring_span (l,laurent_field l) (laurent_const l)
             (IMAGE (laurent_coeffmap (k,l) h) s)}`
    MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      STRIP_ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
      STRIP_ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN CONJ_TAC THENL
        [ASM_SIMP_TAC[RING_0; RING_SPAN_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_SPAN_ADD];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; LAURENT_COEFFMAP_CONST] THEN
      MATCH_MP_TAC RING_SPAN_MUL THEN
      ASM_SMT_TAC[ring_homomorphism; SUBSET; IN_IMAGE];
      X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_SPAN_SUPERSET_GEN) THEN
      ASM_SIMP_TAC[IN_INTER; LAURENT_COEFFMAP; FUN_IN_IMAGE]]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) f x.
       field k /\ field l /\ ring_homomorphism(k,l) h /\
       ring_carrier f subfield_of laurent_field k /\
       IMAGE (laurent_const k) (ring_carrier k) SUBSET ring_carrier f /\
       x IN ring_carrier(laurent_field k) /\
       laurent_coeffmap (k,l) h x IN ring_carrier(laurent_base_change (k,l) h f)
       ==> x IN ring_carrier f`,
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
     `f:(((1->num)->A)#((1->num)->A)->bool)ring`;
     `laurent_coeffmap (k,l) (h:A->B) x`] AJ_SPANDIV) THEN ASM_REWRITE_TAC[])
         THEN
    (DISCH_THEN(X_CHOOSE_THEN `a:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `b:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC)))
         THEN
    (MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL [`laurent_const(k:A ring)`; `k:A ring`;
      `laurent_field(k:A ring)`] RING_MATROID) THEN
    MP_TAC(ISPECL [`laurent_const(k:A ring)`; `k:A ring`;
      `laurent_field(k:A ring)`] RING_MATROID_INDEPENDENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`ring_matroid (k,laurent_field k) (laurent_const(k:A ring))`;
      `ring_carrier(f:(((1->num)->A)#((1->num)->A)->bool)ring)`]
     MATROID_SUBSET_CONTAINS_BASIS) THEN
    ASM_REWRITE_TAC[]) THEN
    (ANTS_TAC THENL [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC]) THEN
    (DISCH_THEN(X_CHOOSE_THEN `bb:(((1->num)->A)#((1->num)->A)->bool)->bool`
     STRIP_ASSUME_TAC)) THEN
    (MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC) THEN
    (MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
    MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
    (MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`; `laurent_const(k:A
        ring)`;
     `ring_carrier(f:(((1->num)->A)#((1->num)->A)->bool)ring)`;
     `bb:(((1->num)->A)#((1->num)->A)->bool)->bool`;
     `x:((1->num)->A)#((1->num)->A)->bool`] AJ_INDEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
     `bb UNION IMAGE (ring_mul (laurent_field k) x)
        (bb:(((1->num)->A)#((1->num)->A)->bool)->bool)`]
     LAURENT_COEFFMAP_RING_INDEPENDENT) THEN
    ASM_REWRITE_TAC[IMAGE_UNION] THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `bb UNION IMAGE (ring_mul (laurent_field k) x) bb SUBSET
     ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
    [ASM_SMT_TAC[RING_INDEPENDENT_IMP_SUBSET]; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`l:B ring`; `laurent_field(l:B ring)`; `laurent_const(l:B
        ring)`;
     `IMAGE (laurent_coeffmap (k,l) (h:A->B)) bb`;
     `IMAGE (laurent_coeffmap (k,l) (h:A->B))
        (IMAGE (ring_mul (laurent_field k) x) bb)`] AJ_INTER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `DISJOINT (IMAGE (laurent_coeffmap (k,l) (h:A->B)) bb)
     (IMAGE (laurent_coeffmap (k,l) h) (IMAGE (ring_mul (laurent_field k) x)
         bb))`
    (fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THENL
    [REWRITE_TAC[SET_RULE `DISJOINT (IMAGE (g:C->D) s) (IMAGE g t) <=>
                           !y z. y IN s /\ z IN t ==> ~(g y = g z)`] THEN
     MAP_EVERY X_GEN_TAC [`y:((1->num)->A)#((1->num)->A)->bool`;
                          `z:((1->num)->A)#((1->num)->A)->bool`] THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `(y:((1->num)->A)#((1->num)->A)->bool) IN
         ring_carrier(laurent_field(k:A ring)) /\
       (z:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field k)`
     STRIP_ASSUME_TAC THENL
      [UNDISCH_TAC `bb UNION IMAGE (ring_mul (laurent_field k) x) bb SUBSET
         ring_carrier(laurent_field(k:A ring))` THEN
       REWRITE_TAC[SUBSET; IN_UNION] THEN
       DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
       LAURENT_COEFFMAP_INJECTIVE) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPECL [`y:((1->num)->A)#((1->num)->A)->bool`;
                                `z:((1->num)->A)#((1->num)->A)->bool`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
     DISCH_THEN SUBST_ALL_TAC THEN
     UNDISCH_TAC `DISJOINT bb (IMAGE (ring_mul (laurent_field k) x)
       (bb:(((1->num)->A)#((1->num)->A)->bool)->bool))` THEN
     REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
     DISCH_THEN(MP_TAC o SPEC `z:((1->num)->A)#((1->num)->A)->bool`) THEN
     ASM_REWRITE_TAC[];
     DISCH_TAC]) THEN
    (SUBGOAL_THEN `ring_span (l,laurent_field l) (laurent_const l)
       (IMAGE (laurent_coeffmap (k,l) h) (ring_carrier f)) SUBSET
     ring_span (l,laurent_field l) (laurent_const l)
       (IMAGE (laurent_coeffmap (k,l) (h:A->B)) bb)` (LABEL_TAC "sub") THENL
    [GEN_REWRITE_TAC RAND_CONV [GSYM RING_SPAN_SPAN] THEN
     MATCH_MP_TAC RING_SPAN_MONO THEN
     REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
     X_GEN_TAC `w:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
     MATCH_MP_TAC AJ_IMG THEN ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPECL [`laurent_const(k:A ring)`; `k:A ring`;
       `laurent_field(k:A ring)`;
       `ring_carrier(f:(((1->num)->A)#((1->num)->A)->bool)ring)`]
       RING_SPAN_SUPERSET) THEN
     ANTS_TAC THENL [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
     REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
    (USE_THEN "sub" (MP_TAC o SPEC `a:((1->num)->B)#((1->num)->B)->bool` o
      REWRITE_RULE[SUBSET]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `b:((1->num)->B)#((1->num)->B)->bool` o
      REWRITE_RULE[SUBSET]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!z. z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,l) (h:A->B) z IN ring_carrier(laurent_field l)`
    ASSUME_TAC THENL
    [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
     REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC]) THEN
    (SUBGOAL_THEN `a IN ring_span (l,laurent_field l) (laurent_const l)
      (IMAGE (laurent_coeffmap (k,l) (h:A->B))
         (IMAGE (ring_mul (laurent_field k) x) bb))` ASSUME_TAC THENL
    [UNDISCH_TAC `ring_mul (laurent_field l) (laurent_coeffmap (k,l) (h:A->B) x)
       b = a` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     SUBGOAL_THEN `IMAGE (laurent_coeffmap (k,l) (h:A->B))
         (IMAGE (ring_mul (laurent_field k) x) bb) =
       IMAGE (ring_mul (laurent_field l) (laurent_coeffmap (k,l) h x))
         (IMAGE (laurent_coeffmap (k,l) h) bb)` SUBST1_TAC THENL
      [MATCH_MP_TAC(SET_RULE `(!y. y IN s ==> (f:C->D)((g:C->C) y) = (m:D->D)(f
          y))
                      ==> IMAGE f (IMAGE g s) = IMAGE m (IMAGE f s)`) THEN
       X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
       FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
         check (fun th -> can (find_term ((=) `laurent_coeffmap (k,l)
             (h:A->B)`))
                            (concl th) && is_comb(concl th) &&
                          fst(dest_const(fst(strip_comb(concl th)))) =
                            "ring_homomorphism")) THEN
       DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
       UNDISCH_TAC `bb UNION IMAGE (ring_mul (laurent_field k) x) bb SUBSET
         ring_carrier(laurent_field(k:A ring))` THEN
       REWRITE_TAC[SUBSET; IN_UNION] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     MP_TAC(ISPECL [`laurent_const(l:B ring)`; `l:B ring`;
       `laurent_field(l:B ring)`; `IMAGE (laurent_coeffmap (k,l) (h:A->B)) bb`;
       `laurent_coeffmap (k,l) (h:A->B) x`] RING_SPAN_IMAGE_MUL) THEN
     ANTS_TAC THENL
      [ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
       X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
       FIRST_X_ASSUM MATCH_MP_TAC THEN
       UNDISCH_TAC `bb UNION IMAGE (ring_mul (laurent_field k) x) bb SUBSET
         ring_carrier(laurent_field(k:A ring))` THEN
       REWRITE_TAC[SUBSET; IN_UNION] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[];
       DISCH_THEN SUBST1_TAC] THEN
     MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
    (FIRST_ASSUM(MP_TAC o SPEC `a:((1->num)->B)#((1->num)->B)->bool` o
      MATCH_MP(SET_RULE `!s t (z:C). s INTER t = {z}
                           ==> !y. y IN s /\ y IN t ==> y = z`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `b IN ring_carrier(laurent_field(l:B ring))` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`laurent_const(l:B ring)`; `l:B ring`;
       `laurent_field(l:B ring)`; `IMAGE (laurent_coeffmap (k,l) (h:A->B)) bb`]
       RING_SPAN_SUBSET) THEN
     REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
    (SUBGOAL_THEN `laurent_coeffmap (k,l) (h:A->B) x = ring_0(laurent_field l)`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL [`laurent_field(l:B ring)`;
       `laurent_coeffmap (k,l) (h:A->B) x`;
       `b:((1->num)->B)#((1->num)->B)->bool`] FIELD_MUL_EQ_0) THEN
     ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `x = ring_0(laurent_field(k:A ring))` SUBST_ALL_TAC THENL
    [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
       LAURENT_COEFFMAP_INJECTIVE) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
     ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (UNDISCH_TAC `IMAGE (laurent_const k) (ring_carrier k) SUBSET
      ring_carrier(f:(((1->num)->A)#((1->num)->A)->bool)ring)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_0(k:A ring)`) THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
      `laurent_const(k:A ring)`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RING_0]));;
