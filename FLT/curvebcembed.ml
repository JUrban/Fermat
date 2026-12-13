(* ========================================================================= *)
(* The places of a constant field extension over the embeddings, and degrees *)
(* and zero counts. For k and k' algebraically closed and l' = k'(l), a      *)
(* k-embedding e of l into k' has exactly one place of l' at which j f -     *)
(* e(f) lies in the maximal ideal for every f in l, and every place of l'    *)
(* containing j(l) arises so.                                                *)
(* For E = K'(F) inside a field L with t = j y transcendental over K',       *)
(* [F:k(y)] <= [E:K'(t)], and the zeros and poles of u in E are finitely     *)
(* many and no more than in F.                                               *)
(*                                                                           *)
(* Embeddings: take t separating and y primitive with j y outside h'(k')     *)
(* (CURVE_BASE_CHANGE_EMBEDDING_SETUP), and g the minimal polynomial of j y  *)
(* over k'(j t), whose coefficients come from k(t)                           *)
(* (CURVE_BASE_CHANGE_EMBEDDING_PRIMITIVE). The place u of k'(j t) at j t =  *)
(* e(t) is unique (CURVE_RATFUNC_SUBFIELD_POINT_PLACE). At a place W of l'   *)
(* with j t - e(t) in m_W, the f with j f - e(f) in m_W form a subfield      *)
(* (CURVE_EMBEDDING_REDUCTION_SUBFIELD), so g(e y) lies in m_u and g'(e y)   *)
(* is a unit, and the simple-root lemma gives the unique place over u with j *)
(* y - e(y) in its maximal ideal (CURVE_BASE_CHANGE_EMBEDDING_KEY).          *)
(* Conversely, the values at a place containing j(l) give the embedding      *)
(* (CURVE_EMBEDDING_OF_PLACE). Degrees and zeros: power bases give [l:k(y)]  *)
(* = [E:K'(t)] (CURVE_BASE_CHANGE_ADJOIN_DEGREE_EQ), and restriction maps    *)
(* the places of E without j u injectively to the places of l without u      *)
(* (CURVE_BASE_CHANGE_POLES_RESTRICT_LE, by the uniqueness at places of      *)
(* degree 1).                                                                *)
(*                                                                           *)
(* The fields k, l, k', l' come with homomorphisms h, i, h', j and j(h c) =  *)
(* h'(i c); an embedding is a ring homomorphism e : l -> k' with e(h c) = i  *)
(* c. Some hypotheses are kept where the proofs do not need them (the        *)
(* embedding theorems use neither ring_char k = 0 nor curve_over).           *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

needs "FLT/curvebcgenus.ml";;
needs "FLT/curvekummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas                                                          *)
(* ------------------------------------------------------------------------- *)

(* The k-embedding condition at a place W spreads from a set s and h(k)      *)
(* to the subfield they generate                                             *)
let CURVE_EMBEDDING_REDUCTION_SUBFIELD = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) e W s.
        field_extension (k',l') h' /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        ring_homomorphism (l,k') e /\
        (!c. c IN ring_carrier k ==> e(h c) = i c) /\
        curve_place (k',l') h' W /\
        (!f. f IN s /\ f IN ring_carrier l
             ==> ring_sub l' (j f) (h'(e f)) IN
                 {z | z IN W /\ (z = ring_0 l' \/ ~(ring_inv l' z IN W))})
        ==> !f. f IN ring_carrier
                     (subfield_generated l (s UNION IMAGE h (ring_carrier k)))
                ==> ring_sub l' (j f) (h'(e f)) IN
                    {z | z IN W /\ (z = ring_0 l' \/ ~(ring_inv l' z IN W))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring) /\ field (k':C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->D) /\
                ring_homomorphism (k',l') (h':C->D) /\
                ring_monomorphism (k',l') (h':C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l,k') (e:B->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k':C ring`; `e:B->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN REWRITE_TAC[RING_1] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (l,k') (e:B->C)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ABBREV_TAC
   `m = {z | z IN W /\ (z = ring_0 l' \/ ~(ring_inv l' z IN (W:D->bool)))}`
  THEN
  MP_TAC(ISPECL [`l':D ring`; `W:D->bool`; `m:D->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> (e:B->C) x IN ring_carrier k' /\ (j:B->D) x IN ring_carrier l' /\
            (h':C->D)(e x) IN ring_carrier l' /\ h'(e x) IN W`
  (LABEL_TAC "car") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:B->C) x IN ring_carrier k'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `l:B ring`; EXISTS_TAC `k':C ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> ~((h':C->D)((e:B->C) x) = ring_0 l') /\
            ring_inv l' (h'(e x)) IN W /\ ~(h'(e x) IN m)`
  (LABEL_TAC "unit") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(x:B) IN ring_carrier l`)) THEN
    SUBGOAL_THEN `~((e:B->C) x = ring_0 k')` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `k':C ring`; `e:B->C`; `x:B`]
        RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h':C->D)((e:B->C) x) = ring_0 l')` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `(e:B->C) x`]
        RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l' ((h':C->D)((e:B->C) x)) IN W` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        FIELD_HOMOMORPHISM_INV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `(e:B->C) x`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 l' IN (m:D->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 l' =
      ring_mul l' (ring_inv l' ((h':C->D)((e:B->C) x))) (h'(e x))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_LINV THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l /\
        ring_sub l' ((j:B->D) x) ((h':C->D)((e:B->C) x)) IN m
        ==> j x IN W`
  (LABEL_TAC "inW") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(x:B) IN ring_carrier l`)) THEN
    SUBGOAL_THEN
     `ring_add l' (ring_sub l' ((j:B->D) x) ((h':C->D)((e:B->C) x)))
                  (h' (e x)) = j x`
    (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC(RING_RULE `ring_add r (ring_sub r z a) a = (z:D)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `\f. ring_sub l' ((j:B->D) f) ((h':C->D)((e:B->C) f)) IN m`;
    `(s:B->bool) UNION IMAGE (h:A->B) (ring_carrier k)`]
   SUBFIELD_GENERATED_INDUCT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:B->C)((h:A->B) c) = (i:A->C) c` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h':C->D)((i:A->C) c) IN ring_carrier l'` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      USE_THEN "car" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        C MATCH_MP (ASSUME `(h:A->B) c IN ring_carrier l`));
      ASM_SIMP_TAC[RING_SUB_REFL]];
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism (l,l') (j:B->D)`);
                MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism (l,k') (e:B->C)`);
                MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism (k',l') (h':C->D)`)] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_0];
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (l,l') (j:B->D)`);
                MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (l,k') (e:B->C)`);
                MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (k',l') (h':C->D)`)] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(x:B) IN ring_carrier l`)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
      (ASSUME `ring_homomorphism (l,l') (j:B->D)`);
                 MATCH_MP RING_HOMOMORPHISM_NEG
      (ASSUME `ring_homomorphism (l,k') (e:B->C)`);
                 MATCH_MP RING_HOMOMORPHISM_NEG
      (ASSUME `ring_homomorphism (k',l') (h':C->D)`)] THEN
    SUBGOAL_THEN
     `ring_sub l' (ring_neg l' ((j:B->D) x))
                  (ring_neg l' ((h':C->D)((e:B->C) x))) =
      ring_sub l' (ring_0 l') (ring_sub l' (j x) (h'(e x)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_neg r a) (ring_neg r b) =
        ring_sub r (ring_0 r) (ring_sub r a (b:D))`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(x:B) IN ring_carrier l`)) THEN
    USE_THEN "unit" (STRIP_ASSUME_TAC o C MATCH_MP
      (CONJ (ASSUME `(x:B) IN ring_carrier l`)
            (ASSUME `~((x:B) = ring_0 l)`))) THEN
    USE_THEN "inW" (ASSUME_TAC o C MATCH_MP
      (CONJ (ASSUME `(x:B) IN ring_carrier l`)
            (ASSUME `ring_sub l' ((j:B->D) x) ((h':C->D)((e:B->C) x)) IN
                     m`))) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(x:B) IN ring_carrier l`)]) THEN
    MP_TAC(ISPECL [`l:B ring`; `k':C ring`; `e:B->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(x:B) IN ring_carrier l`)]) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(e:B->C) x IN ring_carrier k'`)]) THEN
    ABBREV_TAC `z = (j:B->D) x` THEN
    ABBREV_TAC `a = (h':C->D)((e:B->C) x)` THEN
    SUBGOAL_THEN `~((z:D) IN m)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((a:D) IN m)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_sub l' z (ring_sub l' z a) = (a:D)`
      (SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r z (ring_sub r z a) = (a:D)`) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 l') /\ ring_inv l' z IN (W:D->bool)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l' (ring_inv l' z) (ring_inv l' a) =
      ring_mul l' (ring_mul l' (ring_inv l' z) (ring_inv l' a))
                  (ring_sub l' (ring_0 l') (ring_sub l' z (a:D)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul r z w = ring_1 r ==> ring_mul r a v = ring_1 r
        ==> ring_sub r w v =
            ring_mul r (ring_mul r w v) (ring_sub r (ring_0 r)
                                                    (ring_sub r z (a:D)))`))
      THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l' (ring_inv l' z) (ring_inv l' a) IN (W:D->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l' (ring_0 l') (ring_sub l' z a) IN (m:D->bool)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(x:B) IN ring_carrier l`)) THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(y:B) IN ring_carrier l`)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism (l,l') (j:B->D)`);
                 MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism (l,k') (e:B->C)`);
                 MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism (k',l') (h':C->D)`)] THEN
    SUBGOAL_THEN
     `ring_sub l' (ring_add l' ((j:B->D) x) (j y))
                  (ring_add l' ((h':C->D)((e:B->C) x)) (h'(e y))) =
      ring_add l' (ring_sub l' (j x) (h'(e x))) (ring_sub l' (j y) (h'(e y)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_add r a b) (ring_add r c d) =
        ring_add r (ring_sub r a c) (ring_sub r b (d:D))`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(x:B) IN ring_carrier l`)) THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(y:B) IN ring_carrier l`)) THEN
    USE_THEN "inW" (ASSUME_TAC o C MATCH_MP
      (CONJ (ASSUME `(x:B) IN ring_carrier l`)
            (ASSUME `ring_sub l' ((j:B->D) x) ((h':C->D)((e:B->C) x)) IN
                     m`))) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism (l,l') (j:B->D)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism (l,k') (e:B->C)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism (k',l') (h':C->D)`)] THEN
    SUBGOAL_THEN
     `ring_sub l' (ring_mul l' ((j:B->D) x) (j y))
                  (ring_mul l' ((h':C->D)((e:B->C) x)) (h'(e y))) =
      ring_add l' (ring_mul l' (j x) (ring_sub l' (j y) (h'(e y))))
                  (ring_mul l' (h'(e y)) (ring_sub l' (j x) (h'(e x))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r a b) (ring_mul r c d) =
        ring_add r (ring_mul r a (ring_sub r b d))
                   (ring_mul r d (ring_sub r a (c:D)))`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* The place of k'(t) at t = c exists and is the only place with             *)
(* t - c in its maximal ideal                                                *)
let CURVE_RATFUNC_SUBFIELD_POINT_PLACE = prove
 (`!k' L (h':C->D) t c F1.
        algebraically_closed_field k' /\ field_extension (k',L) h' /\
        transcendental_over (k',L) h' t /\ c IN ring_carrier k' /\
        F1 = subfield_generated L (t INSERT IMAGE h' (ring_carrier k'))
        ==> ?u. curve_place (k',F1) h' u /\
                ring_sub L t (h' c) IN
                {z | z IN u /\ (z = ring_0 F1 \/ ~(ring_inv F1 z IN u))} /\
                !u'. curve_place (k',F1) h' u' /\
                     ring_sub L t (h' c) IN
                     {z | z IN u' /\ (z = ring_0 F1 \/ ~(ring_inv F1 z IN u'))}
                     ==> u' = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  SUBGOAL_THEN `field (k':C ring) /\ field (L:D ring) /\ field (F1:D ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "F1" THEN
    ASM_SMT_TAC[field_extension; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k',L) (h':C->D) /\ (t:D) IN ring_carrier L /\
                (h':C->D) c IN ring_carrier L /\ ~(t = h' c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  TRANSCENDENTAL_OVER_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
                  TRANSCENDENTAL_OVER_NE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub (F1:D ring) = ring_sub L /\ ring_add F1 = ring_add L`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "F1" THEN REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `L:D ring`; `h':C->D`; `t:D`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->C)#((1->num)->C)->bool)->D`
    (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN MP_TAC th)
      STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':D->(((1->num)->C)#((1->num)->C)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k':C ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k':C ring` RATFUNC_X) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `c:C`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension (fraction_ring(poly_ring (k':C ring) (:1)),F1)
      (g:(((1->num)->C)#((1->num)->C)->bool)->D)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',F1) (h':C->D) w
        ==> curve_place (k',fraction_ring(poly_ring k' (:1)))
             (ring_fractionate (poly_ring k' (:1))
                {y | ring_regular (poly_ring k' (:1)) y} o poly_const k')
             {Y | Y IN ring_carrier(fraction_ring(poly_ring k' (:1))) /\
                  (g:(((1->num)->C)#((1->num)->C)->bool)->D) Y IN w}`
  (LABEL_TAC "res") THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`; `F1:D ring`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `g:(((1->num)->C)#((1->num)->C)->bool)->D`; `w:D->bool`]
     CURVE_PLACE_RESTRICT) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    MP_TAC(ISPECL
     [`k':C ring`; `F1:D ring`;
      `(g:(((1->num)->C)#((1->num)->C)->bool)->D) o
       ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `h':C->D`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w Y. w SUBSET ring_carrier F1 /\
          Y IN ring_carrier(fraction_ring(poly_ring (k':C ring) (:1)))
          ==> (Y IN
               {y | y IN {Y | Y IN ring_carrier
                                     (fraction_ring(poly_ring k' (:1))) /\
                              (g:(((1->num)->C)#((1->num)->C)->bool)->D) Y IN
                              w} /\
                    (y = ring_0 (fraction_ring(poly_ring k' (:1))) \/
                     ~(ring_inv (fraction_ring(poly_ring k' (:1))) y IN
                       {Y | Y IN ring_carrier
                                   (fraction_ring(poly_ring k' (:1))) /\
                            g Y IN w}))} <=>
              g Y IN {z | z IN w /\ (z = ring_0 F1 \/ ~(ring_inv F1 z IN w))})`
  (LABEL_TAC "tr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(ISPECL [`fraction_ring(poly_ring (k':C ring) (:1))`; `F1:D ring`;
                   `g:(((1->num)->C)#((1->num)->C)->bool)->D`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN
     `(g:(((1->num)->C)#((1->num)->C)->bool)->D) Y = ring_0 F1 <=>
      Y = ring_0 (fraction_ring(poly_ring (k':C ring) (:1)))`
    (fun th -> REWRITE_TAC[th]) THEN
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `Y = (g':D->(((1->num)->C)#((1->num)->C)->bool))
              ((g:(((1->num)->C)#((1->num)->C)->bool)->D) Y)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate (poly_ring k' (:1))
      {y | ring_regular (poly_ring k' (:1)) y}
      (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                (poly_const (k':C ring) c)) IN
    ring_carrier(fraction_ring(poly_ring k' (:1))) /\
    ~(ring_fractionate (poly_ring k' (:1))
       {y | ring_regular (poly_ring k' (:1)) y}
       (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                 (poly_const (k':C ring) c)) =
      ring_0 (fraction_ring(poly_ring k' (:1)))) /\
    (g:(((1->num)->C)#((1->num)->C)->bool)->D)
     (ring_fractionate (poly_ring k' (:1))
      {y | ring_regular (poly_ring k' (:1)) y}
      (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                (poly_const k' c))) =
    ring_sub L t (h' c)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`;
      `ring_sub (poly_ring k' (:1)) (poly_var k' one)
                (poly_const (k':C ring) c)`] RATFUNC_FRACTIONATE_POLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `poly_deg k'
         (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                   (poly_const (k':C ring) c)) = 1` THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_var (k':C ring) one IN ring_carrier(poly_ring k' (:1)) /\
      poly_const (k':C ring) c IN ring_carrier(poly_ring k' (:1))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR;
                      RING_POLYNOMIAL_CONST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
     `ring_homomorphism (poly_ring k' (:1),fraction_ring(poly_ring k' (:1)))
       (ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring (k':C ring) (:1)) y})`)] THEN
    SUBGOAL_THEN
     `ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y}
        (poly_const (k':C ring) c) IN
      ring_carrier(fraction_ring(poly_ring k' (:1)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k':C ring) (:1)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
     `ring_homomorphism (fraction_ring(poly_ring (k':C ring) (:1)),F1)
       (g:(((1->num)->C)#((1->num)->C)->bool)->D)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',F1) (h':C->D) w /\
        ring_sub L t (h' c) IN
        {z | z IN w /\ (z = ring_0 F1 \/ ~(ring_inv F1 z IN w))}
        ==> {Y | Y IN ring_carrier(fraction_ring(poly_ring k' (:1))) /\
                 (g:(((1->num)->C)#((1->num)->C)->bool)->D) Y IN w} =
            ratfunc_place k'
            (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `w:D->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      ASSUME_TAC th THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[IN_ELIM_THM] th)))) THEN
    USE_THEN "res" (ASSUME_TAC o C MATCH_MP
      (ASSUME `curve_place (k',F1) (h':C->D) w`)) THEN
    MP_TAC(ISPECL [`k':C ring`; `F1:D ring`; `h':C->D`; `w:D->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:D) IN w` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_add L (ring_sub L t ((h':C->D) c)) (h' c) = t`
      (SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC(RING_RULE `ring_add r (ring_sub r t a) a = (t:D)`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_add (F1:D ring) = ring_add L`)) THEN
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o C MATCH_MP (CONJ
      (ASSUME `(w:D->bool) SUBSET ring_carrier F1`)
      (ASSUME `ring_fractionate (poly_ring k' (:1))
                {y | ring_regular (poly_ring k' (:1)) y}
                (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                   (poly_const (k':C ring) c)) IN
               ring_carrier(fraction_ring(poly_ring k' (:1)))`))) THEN
    ABBREV_TAC
     `W = {Y | Y IN ring_carrier(fraction_ring(poly_ring k' (:1))) /\
               (g:(((1->num)->C)#((1->num)->C)->bool)->D) Y IN w}` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[IN_ELIM_THM] th))) THEN
    SUBGOAL_THEN
     `ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y}
        (poly_var (k':C ring) one) IN
      (W:(((1->num)->C)#((1->num)->C)->bool)->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `W:(((1->num)->C)#((1->num)->C)->bool)->bool`]
      CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `W:(((1->num)->C)#((1->num)->C)->bool)->bool`;
      `{y | y IN W /\
            (y = ring_0 (fraction_ring(poly_ring (k':C ring) (:1))) \/
             ~(ring_inv (fraction_ring(poly_ring k' (:1))) y IN
               (W:(((1->num)->C)#((1->num)->C)->bool)->bool)))}`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y}
         (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                   (poly_const (k':C ring) c))`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `W:(((1->num)->C)#((1->num)->C)->bool)->bool`]
      RATFUNC_PLACE_POINT_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC)) THENL
     [MP_TAC(ISPEC `k':C ring` RATFUNC_ORD_INFTY_X) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
        `ring_fractionate (poly_ring k' (:1))
           {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
        `W:(((1->num)->C)#((1->num)->C)->bool)->bool`;
        `ring_fractionate (poly_ring k' (:1))
           {y | ring_regular (poly_ring k' (:1)) y}
           (poly_var (k':C ring) one)`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC(MESON[INT_ARITH `!x:int. &0 <= x ==> ~(x = -- &1)`]
       `!x:int q. &0 <= x ==> x = -- &1 ==> q`);
      ALL_TAC] THEN
    SUBGOAL_THEN `a:C = c` (fun th -> ASM_REWRITE_TAC[SYM th]) THEN
    MP_TAC(ISPECL [`k':C ring`; `a:C`;
      `ring_sub (poly_ring k' (:1)) (poly_var k' one)
                (poly_const (k':C ring) c)`] RATFUNC_PLACE_POINT_POLY_ORD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `poly_deg k'
         (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                   (poly_const (k':C ring) c)) = 1` THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE o CONJUNCT2) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `!x:int. &0 < x ==> &1 <= x`) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) =
          `W:(((1->num)->C)#((1->num)->C)->bool)->bool`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`; `F1:D ring`;
    `ring_fractionate (poly_ring k' (:1))
       {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
    `g:(((1->num)->C)#((1->num)->C)->bool)->D`;
    `ratfunc_place (k':C ring)
      (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`]
   CURVE_PLACE_RESTRICT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_PLACE_RATFUNC_PLACE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:D->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "equ")))] THEN
  SUBGOAL_THEN `curve_place (k',F1) (h':C->D) u` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k':C ring`; `F1:D ring`;
      `(g:(((1->num)->C)#((1->num)->C)->bool)->D) o
       ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `h':C->D`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `u:D->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(u:D->bool) SUBSET ring_carrier F1` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
        concl th = `curve_place (k',F1) (h':C->D) u`)) THEN SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o C MATCH_MP (CONJ
      (ASSUME `(u:D->bool) SUBSET ring_carrier F1`)
      (ASSUME `ring_fractionate (poly_ring k' (:1))
                {y | ring_regular (poly_ring k' (:1)) y}
                (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                   (poly_const (k':C ring) c)) IN
               ring_carrier(fraction_ring(poly_ring k' (:1)))`))) THEN
    REMOVE_THEN "equ" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `curve_place (k',fraction_ring(poly_ring (k':C ring) (:1)))
       (ring_fractionate (poly_ring k' (:1))
          {y | ring_regular (poly_ring k' (:1)) y} o poly_const k')
       (ratfunc_place k'
         (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RATFUNC_PLACE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`;
      `ring_sub (poly_ring k' (:1)) (poly_var k' one)
                (poly_const (k':C ring) c)`] RATFUNC_ORD_PLACE_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `ratfunc_place (k':C ring)
        (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y}
         (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                   (poly_const (k':C ring) c))`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_POS] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `ratfunc_place (k':C ring)
        (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`]
      CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `ratfunc_place (k':C ring)
        (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`;
      `{y | y IN ratfunc_place (k':C ring)
               (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                         (poly_const k' c)) /\
            (y = ring_0 (fraction_ring(poly_ring (k':C ring) (:1))) \/
             ~(ring_inv (fraction_ring(poly_ring k' (:1))) y IN
               ratfunc_place (k':C ring)
                (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                          (poly_const k' c))))}`;
      `ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y}
         (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                   (poly_const (k':C ring) c))`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_LT_01];
    ALL_TAC] THEN
  X_GEN_TAC `u':D->bool` THEN STRIP_TAC THEN
  USE_THEN "cl" (MP_TAC o C MATCH_MP (CONJ
    (ASSUME `curve_place (k',F1) (h':C->D) u'`)
    (ASSUME `ring_sub L t ((h':C->D) c) IN
             {z | z IN u' /\ (z = ring_0 F1 \/ ~(ring_inv F1 z IN u'))}`)))
  THEN
  USE_THEN "equ" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`k':C ring`; `F1:D ring`; `h':C->D`]
    CURVE_PLACE_SUBSET_EQ) THEN
  ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:D` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:D) IN ring_carrier F1` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
      concl th = `curve_place (k',F1) (h':C->D) u'`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g':D->(((1->num)->C)#((1->num)->C)->bool)) z IN
    ring_carrier(fraction_ring(poly_ring (k':C ring) (:1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `F1:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `(g':D->(((1->num)->C)#((1->num)->C)->bool)) z` o
    GEN_REWRITE_RULE I [EXTENSION] o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(rator(lhs(concl th)))) = "GSPEC"
       with _ -> false) &&
      (try fst(dest_const(rator(rhs(concl th)))) = "GSPEC"
       with _ -> false))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

(* Two coefficient maps congruent modulo m_W give congruent values           *)
(* of a polynomial at a point of W                                           *)
let CURVE_POLY_EVAL_CONGRUENT = prove
 (`!k' L (h':C->D) W r (f:B->D) g x p.
        curve_place (k',L) h' W /\
        ring_homomorphism (r,L) f /\ ring_homomorphism (r,L) g /\
        (!a. a IN ring_carrier r
             ==> ring_sub L (f a) (g a) IN
                 {z | z IN W /\ (z = ring_0 L \/ ~(ring_inv L z IN W))}) /\
        x IN W /\ p IN ring_carrier(poly_ring r (:1))
        ==> ring_sub L (poly_extend (r,L) f (\v. x) p)
                       (poly_extend (r,L) g (\v. x) p) IN
            {z | z IN W /\ (z = ring_0 L \/ ~(ring_inv L z IN W))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ABBREV_TAC
   `m = {z | z IN W /\ (z = ring_0 L \/ ~(ring_inv L z IN (W:D->bool)))}`
  THEN
  MP_TAC(ISPECL [`L:D ring`; `W:D->bool`; `m:D->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:D) IN ring_carrier L` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(x:D) IN W`; `(W:D->bool) SUBSET ring_carrier L`]
    THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->B) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ring_carrier(poly_ring (r:B ring) (:1))` THEN
    SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (f:B->D)(coeff i (p:(1->num)->B)) IN ring_carrier L /\
        (g:B->D)(coeff i p) IN ring_carrier L`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_sub L (ring_mul L ((f:B->D)(coeff i p)) (ring_pow L x i))
                   (ring_mul L ((g:B->D)(coeff i (p:(1->num)->B)))
                               (ring_pow L x i)) IN m`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN
     `ring_sub L (ring_mul L ((f:B->D)(coeff i (p:(1->num)->B)))
                             (ring_pow L x i))
                 (ring_mul L (g(coeff i p)) (ring_pow L x i)) =
      ring_mul L (ring_pow L x i) (ring_sub L (f(coeff i p)) (g(coeff i p)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r a z) (ring_mul r b z) =
        ring_mul r z (ring_sub r a (b:D))`) THEN
      ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[IN_SUBRING_POW]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`r:B ring`; `L:D ring`; `f:B->D`; `\v:1. (x:D)`;
                           `p:(1->num)->B`] POLY_EXTEND_UNIVARIATE)) THEN
  MP_TAC(BETA_RULE(ISPECL [`r:B ring`; `L:D ring`; `g:B->D`; `\v:1. (x:D)`;
                           `p:(1->num)->B`] POLY_EXTEND_UNIVARIATE)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  BETA_TAC THEN
  SPEC_TAC(`poly_deg (r:B ring) (p:(1->num)->B)`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* Maximal ideals of a place and of its restriction to a subfield            *)
let CURVE_PLACE_MAXIMAL_IDEAL_RESTRICT = prove
 (`!r L (W:D->bool) u z.
        field_extension (r,L) I /\
        {x | x IN ring_carrier r /\ I x IN W} = u /\ z IN ring_carrier r
        ==> (z IN {y | y IN u /\ (y = ring_0 r \/ ~(ring_inv r y IN u))} <=>
             z IN {y | y IN W /\ (y = ring_0 L \/ ~(ring_inv L y IN W))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[IN_ELIM_THM; I_THM] THEN
  SUBGOAL_THEN `field (r:D ring) /\ ring_homomorphism (r,L) (I:D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 r = ring_0 (L:D ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:D ring`; `L:D ring`; `I:D->D`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv r z IN ring_carrier r /\ ring_inv r z = ring_inv L (z:D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(ISPECL [`r:D ring`; `L:D ring`; `I:D->D`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[I_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* A separating t and a primitive y with j y outside h'(k')                  *)
let CURVE_BASE_CHANGE_EMBEDDING_SETUP = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
        ==> ?t y. t IN ring_carrier l /\
                  transcendental_over (k',l') h' (j t) /\
                  finite_extension
                   (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                   I /\
                  finite_extension
                   (subfield_generated l'
                     (j t INSERT IMAGE h' (ring_carrier k')),l') I /\
                  separable_extension
                   (subfield_generated l'
                     (j t INSERT IMAGE h' (ring_carrier k')),l') I /\
                  y IN ring_carrier l /\
                  algebraic_over
                   (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                   I y /\
                  subring_generated l
                   (y INSERT IMAGE I
                     (ring_carrier
                       (subfield_generated l
                         (t INSERT IMAGE h (ring_carrier k))))) = l /\
                  ~(j y IN IMAGE h' (ring_carrier k'))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP CURVE_BASE_CHANGE_SEPARABLE_SETUP th) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:B` THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `F0 = subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`
  THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_homomorphism (k',l') (h':C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_CASES_TAC `(j:B->D) y0 IN IMAGE (h':C->D) (ring_carrier k')` THENL
   [ALL_TAC; EXISTS_TAC `y0:B` THEN ASM_REWRITE_TAC[]] THEN
  EXISTS_TAC `ring_add l y0 (t:B)` THEN
  SUBGOAL_THEN `ring_carrier (F0:B ring) SUBSET ring_carrier l /\
                (t:B) IN ring_carrier F0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "F0" THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add l y0 (t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `finite_extension (F0:B ring,l) I` THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBRING_GENERATED_SUPERSET] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM th]) o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `l:B ring` &&
        not(is_var(lhs(concl th))))) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `ring_sub l (ring_add l y0 t) (t:B) = y0`
      (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THENL
       [MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r y t) t = (y:B)`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN
      REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN CONJ_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT; IMAGE_I];
      REWRITE_TAC[SUBSET; IMAGE_I] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT; IMAGE_I] THEN
      UNDISCH_TAC `ring_carrier (F0:B ring) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    UNDISCH_TAC `(j:B->D) y0 IN IMAGE (h':C->D) (ring_carrier k')` THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:C` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:C` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `(j:B->D) t`;
                   `ring_sub k' d (d0:C)`] TRANSCENDENTAL_OVER_NE_IMAGE) THEN
    ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism (k',l') (h':C->D)`)] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(j:B->D) y0`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(j:B->D)(ring_add l y0 t)`)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism (l,l') (j:B->D)`)] THEN
    SUBGOAL_THEN
     `ring_sub l' (ring_add l' ((j:B->D) y0) (j t)) (j y0) = j t`
    (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r a b) a = (b:D)`) THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[]]);;

(* j y is primitive over k'(j t); its minimal polynomial g has degree        *)
(* [l':k'(j t)], coefficients from k(t), no root in k'(j t) other            *)
(* than j y, and comes from p over k(t) with p(y) = 0, p'(y) <> 0            *)
let CURVE_BASE_CHANGE_EMBEDDING_PRIMITIVE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) t y F0 F1 f0.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        t IN ring_carrier l /\ transcendental_over (k',l') h' (j t) /\
        finite_extension (F1,l') I /\ separable_extension (F1,l') I /\
        y IN ring_carrier l /\ algebraic_over (F0,l) I y /\
        subring_generated l (y INSERT IMAGE I (ring_carrier F0)) = l /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        F0 = subfield_generated l (t INSERT IMAGE h (ring_carrier k)) /\
        F1 = subfield_generated l' (j t INSERT IMAGE h' (ring_carrier k')) /\
        f0 = subfield_generated l' (j t INSERT IMAGE (h' o i) (ring_carrier k))
       ==> subfield_generated l' (j y INSERT IMAGE I (ring_carrier F1)) = l' /\
            poly_deg F1 (minimal_polynomial (F1,l') I (j y)) =
            extension_degree (F1,l') I /\
            (!m. minimal_polynomial (F1,l') I (j y) m IN
                 IMAGE j (ring_carrier F0)) /\
            (!b. b IN ring_carrier F1 /\ ~(b = j y)
                 ==> ~(poly_eval F1 (minimal_polynomial (F1,l') I (j y)) b =
                       ring_0 F1)) /\
            ?p. p IN ring_carrier(poly_ring F0 (:1)) /\
                j o p = minimal_polynomial (F1,l') I (j y) /\
                poly_extend (F0,l) I (\v. y) p = ring_0 l /\
                ~(poly_extend (F0,l) I (\v. y) (poly_deriv F0 p) = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`;
                 `F0:B ring`; `F1:D ring`; `f0:D ring`]
    CURVE_BASE_CHANGE_SUBFIELDS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':D ring) /\ ring_monomorphism (l,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (l:B ring,l') (j:B->D)` THEN
    REWRITE_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l') (j:B->D) /\
    ring_homomorphism (F0,l) (I:B->B) /\ ring_homomorphism (F0,l') j /\
    ring_homomorphism (F0,F1) j /\ ring_monomorphism (F0,F1) j /\
    ring_homomorphism (F1,l') (I:D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (f0:D ring) /\ field_extension (f0,l') (I:D->D)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f0" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k' ==> (h':C->D) c IN ring_carrier l'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN
    EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->D) y IN ring_carrier l' /\ (j:B->D) t IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (F1,l') (I:D->D) ((j:B->D) y)` ASSUME_TAC THENL
   [UNDISCH_TAC `finite_extension (F1:D ring,l') I` THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l (y INSERT IMAGE (I:B->B) (ring_carrier F0)) = l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`; `y:B`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l' ((j:B->D) y INSERT IMAGE I (ring_carrier F1)) = l'`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `l':D ring` &&
                       not(is_var(lhs(concl th))))) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:C` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      SUBGOAL_THEN `(h':C->D) c IN ring_carrier F1` ASSUME_TAC THENL
       [EXPAND_TAC "F1" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        ASM_SIMP_TAC[FIELD_EXTENSION_CARRIER; IN_INSERT; FUN_IN_IMAGE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_CARRIER; IN_INSERT; IMAGE_I];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                   `(y:B) INSERT IMAGE (I:B->B) (ring_carrier F0)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[INSERT_SUBSET; FIELD_EXTENSION_IMP_SUBSET];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[IMAGE_CLAUSES; IMAGE_I] THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> (a:D) INSERT s SUBSET a INSERT t`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg F1 (minimal_polynomial (F1,l') I ((j:B->D) y)) =
    extension_degree (F1,l') (I:D->D)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`; `(j:B->D) y`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. minimal_polynomial (F1,l') I ((j:B->D) y) m IN
        IMAGE j (ring_carrier F0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `algebraic_over (F0,l') (j:B->D) (j y)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `j:B->D`; `F0:B ring`; `l:B ring`;
                     `l':D ring`; `y:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[I_O_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `subfield_generated l' (ring_carrier f0) = (f0:D ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "f0" THEN
      REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_over (f0,l') (I:D->D) ((j:B->D) y)` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL [`j:B->D`; `I:D->D`; `F0:B ring`; `f0:D ring`;
                     `l':D ring`; `(j:B->D) y`]
        ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[I_O_ID] THEN
      MP_TAC(ISPECL [`j:B->D`; `F0:B ring`; `l':D ring`;
                     `ring_carrier(f0:D ring)`]
        FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `i:A->C`;
                   `h':C->D`; `(j:B->D) t`; `(j:B->D) y`]
      MINIMAL_POLYNOMIAL_TRANSCENDENTAL_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`I:D->D`; `f0:D ring`; `l':D ring`; `(j:B->D) y`]
      MINIMAL_POLYNOMIAL_IN_CARRIER) THEN
    ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_POLYNOMIAL_IMP_POWERSERIES) THEN
    REWRITE_TAC[ring_powerseries] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier F1 /\ ~(b = (j:B->D) y)
        ==> ~(poly_eval F1 (minimal_polynomial (F1,l') I (j y)) b =
              ring_0 F1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:D` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`]
      FINITE_EXTENSION_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g:num->D`) THEN
    SUBGOAL_THEN `(b:D) IN ring_carrier l'` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`F1:D ring`; `l':D ring`] FIELD_EXTENSION_IMP_SUBSET_I)
      THEN ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `algebra_norm (F1,l') I (ring_sub l' (I b) ((j:B->D) y)) =
      poly_eval F1 (minimal_polynomial (F1,l') I (j y)) b`
    (SUBST1_TAC o SYM) THENL
     [MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`;
                     `extension_degree (F1,l') (I:D->D)`; `g:num->D`;
                     `b:D`; `(j:B->D) y`] ALGEBRA_NORM_SUB_CHARPOLY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`;
                     `extension_degree (F1,l') (I:D->D)`; `g:num->D`;
                     `(j:B->D) y`] FIELD_CHARPOLY_MINIMAL_POLYNOMIAL) THEN
      ASM_SIMP_TAC[EXTENSION_DEGREE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[POLY_EVAL_POW; RING_POLYNOMIAL;
                   MINIMAL_POLYNOMIAL_IN_CARRIER; RING_POW_1; POLY_EVAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`;
                   `ring_sub l' (I b) ((j:B->D) y)`] ALGEBRA_NORM_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; I_THM; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ring_carrier(poly_ring F0 (:1))
        ==> (j:B->D)(poly_extend (F0,l) I (\v. y) P) =
            poly_extend (F1,l') I (\v. j y) (j o P)`
  (LABEL_TAC "jpe") THENL
   [X_GEN_TAC `P:(1->num)->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`F0:B ring`; `l:B ring`; `l':D ring`; `I:B->B`; `(:1)`;
                   `\v:1. (y:B)`; `j:B->D`; `P:(1->num)->B`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`F0:B ring`; `F1:D ring`; `l':D ring`; `j:B->D`;
                   `I:D->D`; `\v:1. (j:B->D) y`; `P:(1->num)->B`]
      POLY_EXTEND_COMPOSE_COEFFS) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`F0:B ring`; `F1:D ring`; `j:B->D`;
                 `minimal_polynomial (F1,l') I ((j:B->D) y)`]
    POLY_PREIMAGE_MONOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:(1->num)->B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                   `poly_extend (F0,l) I (\v:1. (y:B)) p`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[POLY_EXTEND; MINIMAL_POLYNOMIAL_VANISHES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_extend (F1,l') I (\v. (j:B->D) y)
       (poly_deriv F1 (minimal_polynomial (F1,l') I (j y))) = ring_0 l')`
  MP_TAC THENL
   [MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`;
                   `minimal_polynomial (F1,l') I ((j:B->D) y)`; `(j:B->D) y`]
      POLY_SEPARABLE_ROOT_DERIV) THEN
    REWRITE_TAC[poly_eval] THEN
    REWRITE_TAC[GSYM(MATCH_MP POLY_EXTEND_EVALUATE (ASSUME
      `ring_homomorphism (F1,l') (I:D->D)`))] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER;
                 MINIMAL_POLYNOMIAL_VANISHES] THEN
    UNDISCH_TAC `separable_extension (F1:D ring,l') I` THEN
    REWRITE_TAC[separable_extension; separable_element] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(j:B->D) o (p:(1->num)->B)`)) THEN
  MP_TAC(ISPECL [`F0:B ring`; `F1:D ring`; `j:B->D`; `p:(1->num)->B`]
    POLY_DERIV_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "jpe" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
    (MATCH_MP POLY_DERIV_IN_CARRIER (ASSUME
      `p IN ring_carrier(poly_ring (F0:B ring) (:1))`)))]) THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]);;

(* The key lemma: one place reduces to e, and it is the only one             *)
let CURVE_BASE_CHANGE_EMBEDDING_KEY = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) e.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        algebraically_closed_field k' /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_homomorphism (l,k') e /\
        (!c. c IN ring_carrier k ==> e(h c) = i c)
        ==> ?w0. curve_place (k',l') h' w0 /\
                 (!f. f IN ring_carrier l
                      ==> ring_sub l' (j f) (h'(e f)) IN
                          {y | y IN w0 /\
                               (y = ring_0 l' \/ ~(ring_inv l' y IN w0))}) /\
                 (!P. curve_place (k',l') h' P /\
                      (!f. f IN ring_carrier l
                           ==> ring_sub l' (j f) (h'(e f)) IN
                               {y | y IN P /\
                                    (y = ring_0 l' \/ ~(ring_inv l' y IN P))})
                      ==> P = w0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
                     CURVE_BASE_CHANGE_EMBEDDING_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `F0 = subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`
  THEN
  ABBREV_TAC
   `F1 = subfield_generated l'
          ((j:B->D) t INSERT IMAGE (h':C->D) (ring_carrier k'))` THEN
  ABBREV_TAC
   `f0 = subfield_generated l'
          ((j:B->D) t INSERT IMAGE ((h':C->D) o (i:A->C)) (ring_carrier k))`
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`; `y:B`;
                 `F0:B ring`; `F1:D ring`; `f0:D ring`]
                     CURVE_BASE_CHANGE_EMBEDDING_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "qnz")
   (X_CHOOSE_THEN `p:(1->num)->B` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`;
                 `F0:B ring`; `F1:D ring`; `f0:D ring`]
    CURVE_BASE_CHANGE_SUBFIELDS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':D ring) /\ field (k':C ring) /\
    ring_monomorphism (l,l') (j:B->D) /\ ring_monomorphism (k',l') (h':C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l') (j:B->D) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (F0,l) (I:B->B) /\ ring_homomorphism (F0,l') j /\
    ring_homomorphism (F0,F1) j /\ ring_homomorphism (F1,l') (I:D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (F0,k') (e:B->C)` ASSUME_TAC THENL
   [EXPAND_TAC "F0" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l,k') (e:B->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k':C ring`; `e:B->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN REWRITE_TAC[RING_1] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (l,k') (e:B->C)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k' ==> (h':C->D) c IN ring_carrier l'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN
    EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k' ==> (h':C->D) c IN ring_carrier F1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "F1" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:B->C) t IN ring_carrier k' /\ (e:B->C) y IN ring_carrier k' /\
    (j:B->D) t IN ring_carrier l' /\ (j:B->D) y IN ring_carrier l' /\
    (j:B->D) t IN ring_carrier F1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    EXPAND_TAC "F1" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_INSERT] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (F1:D ring) subring_of l'` ASSUME_TAC THENL
   [EXPAND_TAC "F1" THEN
    MP_TAC(ISPECL [`l':D ring`;
      `(j:B->D) t INSERT IMAGE (h':C->D) (ring_carrier k')`]
      SUBFIELD_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[subfield_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `subring_generated l' (ring_carrier F1) = (F1:D ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "F1" THEN REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `(j:B->D) t`;
                 `(e:B->C) t`; `F1:D ring`] CURVE_RATFUNC_SUBFIELD_POINT_PLACE)
                     THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "uu" o ONCE_REWRITE_RULE[GSYM I_THM])))) THEN
  MP_TAC(ISPECL [`k':C ring`; `F1:D ring`; `l':D ring`; `h':C->D`;
                 `I:D->D`; `u:D->bool`] CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:D->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k',l') (h':C->D) W`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k',F1) (h':C->D) u`)) THEN
  SUBGOAL_THEN
   `!z:D. z IN ring_carrier F1
         ==> (z IN {x | x IN u /\ (x = ring_0 F1 \/ ~(ring_inv F1 x IN u))} <=>
               z IN {x | x IN W /\ (x = ring_0 l' \/ ~(ring_inv l' x IN W))})`
  (LABEL_TAC "resW") THENL
   [X_GEN_TAC `z:D` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_MAXIMAL_IDEAL_RESTRICT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D) t) ((h':C->D)((e:B->C) t)) IN ring_carrier F1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier F0
        ==> ring_sub l' ((j:B->D) a) ((h':C->D)((e:B->C) a)) IN
            {x | x IN W /\ (x = ring_0 l' \/ ~(ring_inv l' x IN W))}`
  (LABEL_TAC "redW") THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `e:B->C`;
                   `W:D->bool`; `{t:B}`] CURVE_EMBEDDING_REDUCTION_SUBFIELD)
                       THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_SING] THEN X_GEN_TAC `f:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
      USE_THEN "resW" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
        `ring_sub l' ((j:B->D) t) ((h':C->D)((e:B->C) t)) IN
         ring_carrier F1`))]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SET_RULE `{a:B} UNION s = a INSERT s`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier F0 ==> (j:B->D) a IN u`
  (LABEL_TAC "ju") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `u:D->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM; I_THM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `IMAGE (j:B->D) (ring_carrier F0) SUBSET ring_carrier F1`
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "redW" (MP_TAC o C MATCH_MP (ASSUME `(a:B) IN ring_carrier F0`))
    THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`F0:B ring`; `l:B ring`] FIELD_EXTENSION_IMP_SUBSET_I)
      THEN ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:B->C) a IN ring_carrier k'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l' (ring_sub l' ((j:B->D) a) ((h':C->D)((e:B->C) a)))
                  (h' (e a)) = j a`
    (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC(RING_RULE `ring_add r (ring_sub r z a) a = (z:D)`) THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. minimal_polynomial (F1,l') I ((j:B->D) y) m IN u`
  (LABEL_TAC "qu") THENL
   [X_GEN_TAC `m:1->num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:1->num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "minimal_polynomial"
                               with _ -> false)) (concl th) &&
      not(can (find_term (fun t -> try fst(dest_const t) = "poly_eval"
                                   with _ -> false)) (concl th)))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "ju" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h':C->D)((e:B->C) y) IN ring_carrier F1 /\ h'(e y) IN ring_carrier l' /\
    h'(e y) IN W /\ h'(e y) IN u /\ ~(h'(e y) = (j:B->D) y) /\
    algebraic_over (F1,l') (I:D->D) (j y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((j:B->D) y IN IMAGE (h':C->D) (ring_carrier k'))` THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:B->C) y` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `finite_extension (F1:D ring,l') I` THEN
      DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
      REWRITE_TAC[algebraic_extension] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X x. X IN ring_carrier(poly_ring F1 (:1)) /\ x IN ring_carrier F1
          ==> poly_extend (F1,F1) (I:D->D) (\v:1. x) X =
              poly_extend (F1,l') I (\v. x) X`
  (LABEL_TAC "c1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`F1:D ring`; `l':D ring`; `ring_carrier(F1:D ring)`;
                   `I:D->D`; `(:1)`; `\v:1. (x:D)`; `X:(1->num)->D`]
      POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ring_carrier(poly_ring F0 (:1))
        ==> poly_extend (F1,F1) (I:D->D) (\v:1. (h':C->D)((e:B->C) y))
              ((j:B->D) o X) =
            poly_extend (F0,l') j (\v. h'(e y)) X`
  (LABEL_TAC "c4") THENL
   [X_GEN_TAC `X:(1->num)->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(j:B->D) o (X:(1->num)->B) IN ring_carrier(poly_ring F1 (:1))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `F0:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "c1" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(j:B->D) o (X:(1->num)->B) IN ring_carrier(poly_ring F1 (:1))`)
      (ASSUME `(h':C->D)((e:B->C) y) IN ring_carrier F1`))]) THEN
    MP_TAC(ISPECL [`F0:B ring`; `F1:D ring`; `l':D ring`; `j:B->D`;
                   `I:D->D`; `\v:1. (h':C->D)((e:B->C) y)`;
                   `X:(1->num)->B`] POLY_EXTEND_COMPOSE_COEFFS) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ring_carrier(poly_ring F0 (:1))
        ==> ring_sub l'
             (poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y)) X)
             (h'(e(poly_extend (F0,l) I (\v:1. y) X))) IN
            {x | x IN W /\ (x = ring_0 l' \/ ~(ring_inv l' x IN W))}`
  (LABEL_TAC "red") THENL
   [X_GEN_TAC `X:(1->num)->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h':C->D)((e:B->C)(poly_extend (F0,l) I (\v:1. y) X)) =
      poly_extend (F0,l') (h' o e) (\v:1. h'(e y)) X`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`F0:B ring`; `l:B ring`; `k':C ring`; `I:B->B`; `(:1)`;
                     `\v:1. (y:B)`; `e:B->C`; `X:(1->num)->B`]
        POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`F0:B ring`; `k':C ring`; `l':D ring`; `e:B->C`; `(:1)`;
                     `\v:1. (e:B->C) y`; `h':C->D`; `X:(1->num)->B`]
        POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
      REWRITE_TAC[I_O_ID] THEN REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `W:D->bool`;
                   `F0:B ring`; `j:B->D`; `(h':C->D) o (e:B->C)`;
                   `(h':C->D)((e:B->C) y)`; `X:(1->num)->B`]
      CURVE_POLY_EVAL_CONGRUENT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k':C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `minimal_polynomial (F1,l') I ((j:B->D) y) IN
    ring_carrier(poly_ring (subring_generated F1 u) (:1)) /\
    monic (subring_generated F1 u) (minimal_polynomial (F1,l') I (j y)) /\
    poly_extend (subring_generated F1 u,l') I (\v:1. j y)
      (minimal_polynomial (F1,l') I (j y)) = ring_0 l'`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC POLY_RING_CARRIER_SUBRING_TRANSFER THEN
      EXISTS_TAC `F1:D ring` THEN
      ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED];
      MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`; `(j:B->D) y`]
        MINIMAL_POLYNOMIAL_MONIC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[monic; poly_deg; SUBRING_GENERATED];
      REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
      MATCH_MP_TAC MINIMAL_POLYNOMIAL_VANISHES THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (F1,F1) I (\v:1. (h':C->D)((e:B->C) y))
      (minimal_polynomial (F1,l') I ((j:B->D) y)) IN
    {x | x IN u /\ (x = ring_0 F1 \/ ~(ring_inv F1 x IN u))} /\
    ~(poly_extend (F1,F1) I (\v:1. (h':C->D)((e:B->C) y))
       (minimal_polynomial (F1,l') I ((j:B->D) y)) = ring_0 F1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "resW" (fun th -> REWRITE_TAC[MATCH_MP th
        (ISPECL [`F1:D ring`; `F1:D ring`; `I:D->D`;
                 `minimal_polynomial (F1,l') I ((j:B->D) y)`;
                 `\v:1. (h':C->D)((e:B->C) y)`] POLY_EXTEND)]) THEN
      REWRITE_TAC[GSYM(ASSUME
       `(j:B->D) o (p:(1->num)->B) = minimal_polynomial (F1,l') I (j y)`)] THEN
      USE_THEN "c4" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
        `p IN ring_carrier(poly_ring (F0:B ring) (:1))`)]) THEN
      USE_THEN "red" (MP_TAC o C MATCH_MP (ASSUME
        `p IN ring_carrier(poly_ring (F0:B ring) (:1))`)) THEN
      REWRITE_TAC[ASSUME `poly_extend (F0,l) I (\v:1. (y:B)) p = ring_0 l`;
                  MATCH_MP RING_HOMOMORPHISM_0
                   (ASSUME `ring_homomorphism (l,k') (e:B->C)`);
                  MATCH_MP RING_HOMOMORPHISM_0
                   (ASSUME `ring_homomorphism (k',l') (h':C->D)`)] THEN
      SIMP_TAC[RING_SUB_RZERO; POLY_EXTEND];
      USE_THEN "qnz" (MP_TAC o C MATCH_MP (CONJ
        (ASSUME `(h':C->D)((e:B->C) y) IN ring_carrier F1`)
        (ASSUME `~((h':C->D)((e:B->C) y) = (j:B->D) y)`))) THEN
      REWRITE_TAC[poly_eval; poly_evaluate]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord F1 u
      (poly_extend (subring_generated F1 u,F1) I
         (\v:1. (h':C->D)((e:B->C) y))
         (minimal_polynomial (F1,l') I ((j:B->D) y)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`k':C ring`; `F1:D ring`; `h':C->D`; `u:D->bool`;
      `{x | x IN u /\ (x = ring_0 F1 \/ ~(ring_inv F1 x IN (u:D->bool)))}`;
      `poly_extend (F1,F1) I (\v:1. (h':C->D)((e:B->C) y))
         (minimal_polynomial (F1,l') I ((j:B->D) y))`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ACCEPT_TAC(MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL
        (ASSUME `curve_place (k',F1) (h':C->D) u`));
      UNDISCH_TAC
       `poly_extend (F1,F1) I (\v:1. (h':C->D)((e:B->C) y))
          (minimal_polynomial (F1,l') I ((j:B->D) y)) IN
        {x | x IN u /\ (x = ring_0 F1 \/ ~(ring_inv F1 x IN u))}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated F1 u)
     (poly_extend (subring_generated F1 u,subring_generated F1 u) I
       (\v:1. (h':C->D)((e:B->C) y))
       (poly_deriv (subring_generated F1 u)
         (minimal_polynomial (F1,l') I ((j:B->D) y))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_carrier(subring_generated F1 u) = (u:D->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (subring_generated F1 u,subring_generated F1 u) I
       (\v:1. (h':C->D)((e:B->C) y))
       (poly_deriv (subring_generated F1 u)
         (minimal_polynomial (F1,l') I ((j:B->D) y))) IN u`
    ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> concl th =
          `ring_carrier(subring_generated F1 u) = (u:D->bool)`)) THEN
      REWRITE_TAC[POLY_EXTEND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (subring_generated F1 u,subring_generated F1 u) I
       (\v:1. (h':C->D)((e:B->C) y))
       (poly_deriv (subring_generated F1 u)
         (minimal_polynomial (F1,l') I ((j:B->D) y))) =
      poly_extend (F1,F1) I (\v:1. h'(e y))
       (poly_deriv F1 (minimal_polynomial (F1,l') I (j y)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated F1 (u:D->bool)`; `F1:D ring`;
        `u:D->bool`; `I:D->D`; `(:1)`; `\v:1. (h':C->D)((e:B->C) y)`;
        `poly_deriv (subring_generated F1 u)
           (minimal_polynomial (F1,l') I ((j:B->D) y))`]
        POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_I; IN_UNIV; POLY_DERIV_IN_CARRIER] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; poly_deriv; RING_OF_NUM_SUBRING_GENERATED;
                  SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (F1,F1) I (\v:1. (h':C->D)((e:B->C) y))
       (poly_deriv F1 (minimal_polynomial (F1,l') I ((j:B->D) y))) =
      poly_extend (F0,l') j (\v. h'(e y)) (poly_deriv F0 p)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME
       `(j:B->D) o (p:(1->num)->B) = minimal_polynomial (F1,l') I (j y)`)] THEN
      MP_TAC(ISPECL [`F0:B ring`; `F1:D ring`; `j:B->D`; `p:(1->num)->B`]
        POLY_DERIV_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "c4" MATCH_MP_TAC THEN
      MATCH_MP_TAC POLY_DERIV_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
        (poly_deriv F0 p) IN u`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `poly_extend (subring_generated F1 u,subring_generated F1 u) I
         (\v:1. (h':C->D)((e:B->C) y))
         (poly_deriv (subring_generated F1 u)
           (minimal_polynomial (F1,l') I ((j:B->D) y))) IN u` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
          (poly_deriv F0 p) IN
        {x | x IN W /\ (x = ring_0 l' \/ ~(ring_inv l' x IN W))})`
    ASSUME_TAC THENL
     [ABBREV_TAC
       `zz = poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
               (poly_deriv F0 p)` THEN
      ABBREV_TAC `dp = poly_extend (F0,l) I (\v:1. (y:B)) (poly_deriv F0 p)`
      THEN
      SUBGOAL_THEN `(dp:B) IN ring_carrier l /\ (e:B->C) dp IN ring_carrier k'
                    /\ ~(e dp = ring_0 k')`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
        CONJ_TAC THENL [EXPAND_TAC "dp" THEN REWRITE_TAC[POLY_EXTEND];
                        ALL_TAC] THEN
        DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`l:B ring`; `k':C ring`; `e:B->C`; `dp:B`]
            RING_MONOMORPHISM_EQ_0) THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      USE_THEN "red" (MP_TAC o C MATCH_MP (MATCH_MP POLY_DERIV_IN_CARRIER
        (ASSUME `p IN ring_carrier(poly_ring (F0:B ring) (:1))`))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l':D ring`; `W:D->bool`;
        `{x | x IN W /\ (x = ring_0 l' \/ ~(ring_inv l' x IN (W:D->bool)))}`]
        VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        ACCEPT_TAC(MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL
          (ASSUME `curve_place (k',l') (h':C->D) W`));
        ALL_TAC] THEN
      STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h':C->D)((e:B->C) dp) IN
        {x | x IN W /\ (x = ring_0 l' \/ ~(ring_inv l' x IN W))}`
      MP_TAC THENL
       [SUBGOAL_THEN
         `(h':C->D)((e:B->C) dp) =
          ring_sub l' zz (ring_sub l' zz (h'(e dp)))`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC(RING_RULE `ring_sub r z (ring_sub r z a) = (a:D)`) THEN
          ASM_SIMP_TAC[] THEN EXPAND_TAC "zz" THEN REWRITE_TAC[POLY_EXTEND];
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `(e:B->C) dp`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(e:B->C) dp IN ring_carrier k'`))]) THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
          (poly_deriv F0 p) IN
        {x | x IN u /\ (x = ring_0 F1 \/ ~(ring_inv F1 x IN u))})`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
          (poly_deriv F0 p) IN ring_carrier F1`
      ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(u:D->bool) SUBSET ring_carrier F1`;
          `poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
             (poly_deriv F0 p) IN u`] THEN
        SET_TAC[];
        ALL_TAC] THEN
      USE_THEN "resW" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
          (poly_deriv F0 p) IN ring_carrier F1`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`F1:D ring`; `u:D->bool`;
      `poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
          (poly_deriv F0 p)`] RING_UNIT_SUBRING_OF_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `~(poly_extend (F0,l') (j:B->D) (\v:1. (h':C->D)((e:B->C) y))
          (poly_deriv F0 p) IN
        {x | x IN u /\ (x = ring_0 F1 \/ ~(ring_inv F1 x IN u))})` THEN
    REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord F1 u
     (algebra_norm (F1,l') I
       (ring_sub l' ((j:B->D) y) (I((h':C->D)((e:B->C) y))))) =
    curve_ord F1 u
     (poly_extend (subring_generated F1 u,F1) I (\v:1. h'(e y))
       (minimal_polynomial (F1,l') I (j y)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`k':C ring`; `F1:D ring`; `l':D ring`; `h':C->D`;
                   `I:D->D`; `u:D->bool`; `(j:B->D) y`;
                   `(h':C->D)((e:B->C) y)`] CURVE_ORD_NORM_SUB_EVAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[coeff]; ALL_TAC] THEN
    REWRITE_TAC[poly_eval; poly_evaluate];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `F1:D ring`; `l':D ring`; `h':C->D`;
                 `I:D->D`; `u:D->bool`;
                 `minimal_polynomial (F1,l') I ((j:B->D) y)`;
                 `(j:B->D) y`; `(h':C->D)((e:B->C) y)`]
    CURVE_PLACE_OVER_SIMPLE_ROOT_SEPARABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_O_ID] THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[I_O_ID; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "w0u" o ONCE_REWRITE_RULE[GSYM I_THM]))))))) THEN
  SUBGOAL_THEN
   `~(ring_sub l' ((j:B->D) y) ((h':C->D)((e:B->C) y)) = ring_0 l')`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((h':C->D)((e:B->C) y) = (j:B->D) y)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `w0:D->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub l' ((j:B->D) t) ((h':C->D)((e:B->C) t)) IN
      {x | x IN w0 /\ (x = ring_0 l' \/ ~(ring_inv l' x IN w0))}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`F1:D ring`; `l':D ring`; `w0:D->bool`; `u:D->bool`;
        `ring_sub l' ((j:B->D) t) ((h':C->D)((e:B->C) t))`]
        CURVE_PLACE_MAXIMAL_IDEAL_RESTRICT) THEN
      ASM_REWRITE_TAC[I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l' ((j:B->D) y) ((h':C->D)((e:B->C) y)) IN
      {x | x IN w0 /\ (x = ring_0 l' \/ ~(ring_inv l' x IN w0))}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub l' ((j:B->D) y) ((h':C->D)((e:B->C) y)) IN w0`
      ASSUME_TAC THENL
       [MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
          CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        ASM_SIMP_TAC[RING_SUB; INT_LT_IMP_LE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w0:D->bool`;
        `{x | x IN w0 /\ (x = ring_0 l' \/ ~(ring_inv l' x IN (w0:D->bool)))}`;
        `ring_sub l' ((j:B->D) y) ((h':C->D)((e:B->C) y))`]
        CURVE_PLACE_IDEAL_ORD) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ACCEPT_TAC(MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL
          (ASSUME `curve_place (k',l') (h':C->D) w0`));
        SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `e:B->C`;
                   `w0:D->bool`; `{t:B,y}`] CURVE_EMBEDDING_REDUCTION_SUBFIELD)
                       THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN X_GEN_TAC `f:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST1_TAC) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier l SUBSET
      ring_carrier (subfield_generated l
        ({t:B,y} UNION IMAGE (h:A->B) (ring_carrier k)))`
    MP_TAC THENL
     [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th]) o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `l:B ring` && not(is_var(lhs(concl th))))) THEN
      MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
          ASM_REWRITE_TAC[IN_UNION; IN_INSERT];
          REWRITE_TAC[IMAGE_I] THEN EXPAND_TAC "F0" THEN
          MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[]];
        MP_TAC(ISPECL [`l:B ring`;
          `{t:B,y} UNION IMAGE (h:A->B) (ring_carrier k)`]
          SUBFIELD_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[subfield_of]];
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `P:D->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "star")) THEN
  USE_THEN "w0u" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `curve_place (k',F1) (h':C->D) {x | x IN ring_carrier F1 /\ x IN P}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `F1:D ring`; `l':D ring`; `h':C->D`;
                   `I:D->D`; `P:D->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "uu" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`F1:D ring`; `l':D ring`; `P:D->bool`;
      `{x | x IN ring_carrier F1 /\ x IN (P:D->bool)}`;
      `ring_sub l' ((j:B->D) t) ((h':C->D)((e:B->C) t))`]
      CURVE_PLACE_MAXIMAL_IDEAL_RESTRICT) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "star" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "star" (MP_TAC o C MATCH_MP (ASSUME `(y:B) IN ring_carrier l`)) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[IN_ELIM_THM] th))) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `P:D->bool`;
    `{x | x IN P /\ (x = ring_0 l' \/ ~(ring_inv l' x IN (P:D->bool)))}`;
    `ring_sub l' ((j:B->D) y) ((h':C->D)((e:B->C) y))`]
    CURVE_PLACE_IDEAL_ORD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ACCEPT_TAC(MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL
      (ASSUME `curve_place (k',l') (h':C->D) P`));
    SIMP_TAC[]]);;

(* A place containing j(l) gives a k-embedding by its values                 *)
let CURVE_EMBEDDING_OF_PLACE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) P.
        field_extension (k,k') i /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k' /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        curve_place (k',l') h' P /\
        (!f. f IN ring_carrier l ==> j f IN P)
        ==> ?e. ring_homomorphism (l,k') e /\
                (!c. c IN ring_carrier k ==> e(h c) = i c) /\
                (!f. f IN ring_carrier l
                     ==> ring_sub l' (j f) (h'(e f)) IN
                         {y | y IN P /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN P))})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `curve_place_degree (k',l') (h':C->D) P = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
    EXISTS_TAC `x:D` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  EXISTS_TAC `curve_eval (k',l') (h':C->D) P o (j:B->D)` THEN
  REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated l' (P:D->bool)` THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                   FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      MATCH_MP_TAC CURVE_EVAL_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_CARRIER];
    X_GEN_TAC `f:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `P:D->bool`;
      `{y | y IN P /\ (y = ring_0 l' \/ ~(ring_inv l' y IN (P:D->bool)))}`;
      `(j:B->D) f`] CURVE_EVAL_IN_IDEAL) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`l':D ring`; `P:D->bool`;
      `{y | y IN P /\ (y = ring_0 l' \/ ~(ring_inv l' y IN (P:D->bool)))}`]
      VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub l' ((j:B->D) f) ((h':C->D)(curve_eval (k',l') h' P (j f))) =
      ring_sub l' (ring_0 l') (ring_sub l' (h'(curve_eval (k',l') h' P (j f)))
                                           (j f))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r a b = ring_sub r (ring_0 r) (ring_sub r b (a:D))`) THEN
      CONJ_TAC THENL
       [ASM SET_TAC[];
        MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `k':C ring` THEN
        ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]];
      ASM_SIMP_TAC[]]]);;

let CURVE_BASE_CHANGE_EMBEDDING_PLACE_UNIQUE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) e P Q.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        curve_over (k,l) h /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        algebraically_closed_field k' /\ curve_over (k',l') h' /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_homomorphism (l,k') e /\
        (!c. c IN ring_carrier k ==> e(h c) = i c) /\
        curve_place (k',l') h' P /\ curve_place (k',l') h' Q /\
        (!f. f IN ring_carrier l
             ==> ring_sub l' (j f) (h'(e f)) IN
                 {y | y IN P /\ (y = ring_0 l' \/ ~(ring_inv l' y IN P))}) /\
        (!f. f IN ring_carrier l
             ==> ring_sub l' (j f) (h'(e f)) IN
                 {y | y IN Q /\ (y = ring_0 l' \/ ~(ring_inv l' y IN Q))})
        ==> P = Q`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `e:B->C`]
    CURVE_BASE_CHANGE_EMBEDDING_KEY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "un")))) THEN
  SUBGOAL_THEN `P:D->bool = w0 /\ Q = w0` (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The field fe inside ll                                                    *)
(* ------------------------------------------------------------------------- *)

(* fe is a field over k' and over l, t stays transcendental in fe, and       *)
(* k'(t) and the generation of fe read the same inside fe and ll             *)
let CURVE_BASE_CHANGE_ADJOIN_FACTS = prove
 (`!k' ll (h':C->D) t e (l:B ring) (j:B->D) f1 fe.
        field_extension (k',ll) h' /\
        transcendental_over (k',ll) h' t /\
        f1 = subfield_generated ll (t INSERT IMAGE h' (ring_carrier k')) /\
        e subfield_of ll /\ ring_carrier f1 SUBSET e /\
        fe = subfield_generated ll e /\
        field l /\ ring_homomorphism (l,fe) j /\
        subfield_generated ll
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = fe
        ==> field fe /\
            field_extension (k',fe) h' /\ field_extension (l,fe) j /\
            transcendental_over (k',fe) h' t /\
            subfield_generated fe (t INSERT IMAGE h' (ring_carrier k')) = f1 /\
            subfield_generated fe
             (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = fe`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `fe:D ring`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `f1:D ring`)) THEN
  SUBGOAL_THEN `field (ll:D ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subfield_generated ll e:D ring) = e`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field (subfield_generated ll (e:D->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:D) IN ring_carrier ll /\
    IMAGE (h':C->D) (ring_carrier k') SUBSET ring_carrier ll`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER; FIELD_EXTENSION_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:D) IN e /\ IMAGE (h':C->D) (ring_carrier k') SUBSET e`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INSERT_SUBSET] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier (subfield_generated ll
        ((t:D) INSERT IMAGE (h':C->D) (ring_carrier k')))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (j:B->D) (ring_carrier l) SUBSET e` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (l,subfield_generated ll e) (j:B->D)` THEN
    ASM_SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `subring_generated ll (e:D->bool) = subfield_generated ll e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ll:D ring`; `e:D->bool`]
      SUBRING_GENERATED_BY_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    MP_TAC(ISPECL [`k':C ring`; `ll:D ring`; `h':C->D`; `e:D->bool`; `t:D`]
      TRANSCENDENTAL_OVER_SUBFIELD) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    MP_TAC(ISPECL [`ll:D ring`;
                   `IMAGE (h':C->D) (ring_carrier k') UNION
                    IMAGE (j:B->D) (ring_carrier l)`;
                   `e:D->bool`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[UNION_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The degree                                                                *)
(* ------------------------------------------------------------------------- *)

(* [l : k(y)] = [l' : k'(j y)], by a primitive element z of l over           *)
(* k(y) and the power bases of z and of j z                                  *)
let CURVE_BASE_CHANGE_ADJOIN_DEGREE_EQ = prove
 (`!k l (h:A->B) y k' (i:A->C) l' (h':C->D) (j:B->D).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ y IN ring_carrier l /\
        finite_extension
         (subfield_generated l (y INSERT IMAGE h (ring_carrier k)),l) I /\
        field_extension (k',l') h' /\ field_extension (k,k') i /\
        field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        transcendental_over (k',l') h' (j y) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
        ==> extension_degree
             (subfield_generated l (y INSERT IMAGE h (ring_carrier k)),l) I =
            extension_degree
             (subfield_generated l' (j y INSERT IMAGE h' (ring_carrier k')),
              l') I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (subfield_generated l (y INSERT IMAGE (h:A->B) (ring_carrier k))) /\
    field (subfield_generated l'
            ((j:B->D) y INSERT IMAGE (h':C->D) (ring_carrier k'))) /\
    ring_homomorphism
     (subfield_generated l (y INSERT IMAGE (h:A->B) (ring_carrier k)),l)
     (I:B->B) /\
    ring_homomorphism
     (subfield_generated l'
       ((j:B->D) y INSERT IMAGE (h':C->D) (ring_carrier k')),l') (I:D->D) /\
    ring_char
     (subfield_generated l (y INSERT IMAGE (h:A->B) (ring_carrier k))) = 0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
      MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
      REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN
      ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension]];
    ALL_TAC] THEN
  ABBREV_TAC
   `F0 = subfield_generated l (y INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  ABBREV_TAC
   `F1 = subfield_generated l'
          ((j:B->D) y INSERT IMAGE (h':C->D) (ring_carrier k'))` THEN
  SUBGOAL_THEN `separable_extension (F0,l) (I:B->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`]
    PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `algebraic_over (F0,l) (I:B->B) z` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `y:B`; `z:B`;
                 `F0:B ring`; `F1:D ring`]
    CURVE_BASE_CHANGE_FREE_BASIS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`;
                 `poly_deg (F0:B ring) (minimal_polynomial (F0,l) I (z:B))`;
                 `ring_pow l (z:B)`] FREE_BASIS_EXTENSION_DEGREE) THEN
  MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`;
                 `poly_deg (F0:B ring) (minimal_polynomial (F0,l) I (z:B))`;
                 `(j:B->D) o ring_pow l (z:B)`]
    FREE_BASIS_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Zeros and poles                                                           *)
(* ------------------------------------------------------------------------- *)

(* the poles of x are the places without x, the zeros those without          *)
(* 1/x                                                                       *)
let CURVE_ORD_SIGN_SETS = prove
 (`!k l (h:A->B) x.
        field l /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> {P | curve_place (k,l) h P /\ curve_ord l P x < &0} =
            {P | curve_place (k,l) h P /\ ~(x IN P)} /\
            {P | curve_place (k,l) h P /\ &0 < curve_ord l P x} =
            {P | curve_place (k,l) h P /\ ~(ring_inv l x IN P)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv l x IN ring_carrier l /\ ~(ring_inv l x:B = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  CONJ_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `curve_place (k,l) (h:A->B) P` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_inv l x:B`] CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`]
    CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC);;

(* restriction to l maps the places of l' without j y injectively to         *)
(* the places of l without y (the places of l have degree 1)                 *)
let CURVE_BASE_CHANGE_POLES_RESTRICT_LE = prove
 (`!k l (h:A->B) x k' (i:A->C) l' (h':C->D) (j:B->D) y.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        field_extension (k',l') h' /\ field_extension (k,k') i /\
        field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        y IN ring_carrier l
        ==> FINITE {P | curve_place (k',l') h' P /\ ~(j y IN P)} /\
            CARD {P | curve_place (k',l') h' P /\ ~(j y IN P)} <=
            CARD {v | curve_place (k,l) h v /\ ~(y IN v)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->D)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k',l') (h':C->D) P /\ ~((j:B->D) y IN P)
        ==> curve_place (k,l) (h:A->B)
             {z | z IN ring_carrier l /\ j z IN P}`
  (LABEL_TAC "res") THENL
   [X_GEN_TAC `P:D->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`;
                   `j:B->D`; `x:B`; `P:D->bool`] CURVE_PLACE_PREIMAGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(i:A->C) c IN ring_carrier k'` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q. curve_place (k',l') (h':C->D) P /\ curve_place (k',l') h' Q /\
          curve_place (k,l) (h:A->B) {z | z IN ring_carrier l /\ j z IN P} /\
          (!z. z IN ring_carrier l ==> ((j:B->D) z IN P <=> j z IN Q))
          ==> P = Q`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`P:D->bool`; `Q:D->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `{z | z IN ring_carrier l /\ (j:B->D) z IN P}`;
                   `P:D->bool`; `Q:D->bool`]
      CURVE_BASE_CHANGE_RATIONAL_PLACE_UNIQUE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[CARD_LE_FINITE; CARD_LE_CARD_IMP]
   `FINITE (t:(B->bool)->bool) /\ (s:(D->bool)->bool) <=_c t
    ==> FINITE s /\ CARD s <= CARD t`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[le_c] THEN
  EXISTS_TAC `\P:D->bool. {z:B | z IN ring_carrier l /\ (j:B->D) z IN P}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:D->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "res" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`P:D->bool`; `Q:D->bool`] THEN STRIP_TAC THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "res" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION] o
        check (is_eq o concl)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]]);;

let CURVE_BASE_CHANGE_DEGREE_AND_ZEROS_LE = prove
 (`!k l (h:A->B) y k' (i:A->C) ll (h':C->D) t e (j:B->D) f0 f1 fe.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        transcendental_over (k,l) h y /\
        f0 = subfield_generated l (y INSERT IMAGE h (ring_carrier k)) /\
        finite_extension (f0,l) I /\
        field_extension (k,k') i /\ field_extension (k',ll) h' /\
        transcendental_over (k',ll) h' t /\
        f1 = subfield_generated ll (t INSERT IMAGE h' (ring_carrier k')) /\
        e subfield_of ll /\ ring_carrier f1 SUBSET e /\
        fe = subfield_generated ll e /\
        finite_extension (f1,fe) I /\
        ring_homomorphism (l,fe) j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        j y = t /\
        subfield_generated ll
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = fe
        ==> extension_degree (f0,l) I <= extension_degree (f1,fe) I /\
            !u. u IN ring_carrier l /\ ~(u = ring_0 l)
                ==> (FINITE {P | curve_place (k',fe) h' P /\
                                 &0 < curve_ord fe P (j u)} /\
                     CARD {P | curve_place (k',fe) h' P /\
                               &0 < curve_ord fe P (j u)} <=
                     CARD {P | curve_place (k,l) h P /\
                               &0 < curve_ord l P u}) /\
                    (FINITE {P | curve_place (k',fe) h' P /\
                                 curve_ord fe P (j u) < &0} /\
                     CARD {P | curve_place (k',fe) h' P /\
                               curve_ord fe P (j u) < &0} <=
                     CARD {P | curve_place (k,l) h P /\
                               curve_ord l P u < &0})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ (y:B) IN ring_carrier l` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[field_extension; TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  MP_TAC(ISPECL [`k':C ring`; `ll:D ring`; `h':C->D`; `t:D`; `e:D->bool`;
                 `l:B ring`; `j:B->D`; `f1:D ring`; `fe:D ring`]
    CURVE_BASE_CHANGE_ADJOIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `k':C ring`;
                   `i:A->C`; `fe:D ring`; `h':C->D`; `j:B->D`]
      CURVE_BASE_CHANGE_ADJOIN_DEGREE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `u:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism (l,fe) (j:B->D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:B->D) u IN ring_carrier fe /\ ~(j u = ring_0 fe) /\
    ring_inv l u IN ring_carrier l /\ j(ring_inv l u) = ring_inv fe (j u)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `fe:D ring`; `j:B->D`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_INV];
      MP_TAC(ISPECL [`l:B ring`; `fe:D ring`; `j:B->D`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `fe:D ring`; `h':C->D`; `(j:B->D) u`]
    CURVE_ORD_SIGN_SETS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B`]
    CURVE_ORD_SIGN_SETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `k':C ring`;
                   `i:A->C`; `fe:D ring`; `h':C->D`; `j:B->D`;
                   `ring_inv l u:B`] CURVE_BASE_CHANGE_POLES_RESTRICT_LE);
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `k':C ring`;
                   `i:A->C`; `fe:D ring`; `h':C->D`; `j:B->D`;
                   `u:B`] CURVE_BASE_CHANGE_POLES_RESTRICT_LE)] THEN
  ASM_REWRITE_TAC[]);;
