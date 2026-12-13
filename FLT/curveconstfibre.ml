(* ========================================================================= *)
(* The places over a place under constant field extensions, with no new      *)
(* constant. For k perfect, k'/k algebraic, l with constants k and l' =      *)
(* k'(l), a place v of degree 1 has exactly one place of l' over it, with    *)
(* the orders preserved. For k perfect and k' algebraically closed (not      *)
(* assumed algebraic over k), with l and k' linearly disjoint in l' = k'(l), *)
(* the places of l' over v are finitely many, deg v in number, and two of    *)
(* them that agree on the nonunits j f - h' a (f in O_v, a in k') are equal. *)
(*                                                                           *)
(* Routes: the rational case is the place extension and orders with the      *)
(* uniqueness over a rational place, after l' = k'(l) = l[k'] for algebraic  *)
(* k'. The linearly disjoint case: linear disjointness gives constants k     *)
(* (CURVE_BASE_CHANGE_LINEARLY_DISJOINT_CONSTANTS); inside an algebraic      *)
(* closure L of l' the algebraic closure k1 of k lies in k', and l1 = k1(l)  *)
(* lies in l'; the fibre (curvebcfibre.ml) counts the places of l1 over v    *)
(* and labels them by the embeddings of the residue field, and the unique    *)
(* extension of places over the algebraically closed k1 transports both to   *)
(* l' (CURVE_BASE_CHANGE_FIBRE_CARD_MAIN; left inverses avoid transporting   *)
(* places).                                                                  *)
(*                                                                           *)
(* The comap of w is {y | y IN ring_carrier l /\ j y IN w}; a nonunit of w   *)
(* is an element of w that is 0 or has no inverse in w. Some hypotheses are  *)
(* kept where the proofs do not need them: the rational case does not use    *)
(* curve_over (k,l) h nor the two transcendental elements; the linearly      *)
(* disjoint case uses the linear disjointness only for constants k           *)
(* (CURVE_BASE_CHANGE_FIBRE_CARD_CONSTANTS states it with constants k).      *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

needs "FLT/curveconstext.ml";;
needs "FLT/curvebcfibre.ml";;

(* ------------------------------------------------------------------------- *)
(* Inverse maps and field equations                                          *)
(* ------------------------------------------------------------------------- *)

(* the inverse of J on a subring m of L inside IMAGE J r is a monomorphism *)
let RING_MONOMORPHISM_LEFT_INVERSE = prove
 (`!(r:A ring) (m:B ring) (L:B ring) (J:A->B) (g:B->A).
        ring_monomorphism (r,L) J /\ ring_homomorphism (m,L) I /\
        (!z. z IN ring_carrier m ==> g z IN ring_carrier r /\ J (g z) = z)
        ==> ring_monomorphism (m,r) g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj"))
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g"))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    REMOVE_THEN "g" (fun th -> MP_TAC(SPEC `x:B` th) THEN
                               MP_TAC(SPEC `y:B` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]] THEN
  UNDISCH_TAC `ring_homomorphism (r,L) (J:A->B)` THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_homomorphism (m,L) (I:B->B)` THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
  ASM_SMT_TAC[I_THM]);;

(* solving a y + b = 0 in a field *)
let FIELD_LINEAR_SOLVE_ZERO = prove
 (`!(f:A ring) a b y.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        y IN ring_carrier f /\ ~(a = ring_0 f) /\
        ring_add f (ring_mul f a y) b = ring_0 f
        ==> y = ring_neg f (ring_mul f b (ring_inv f a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv f (a:A) IN ring_carrier f` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  UNDISCH_TAC `ring_add f (ring_mul f a y) b = ring_0 (f:A ring)` THEN
  SPEC_TAC(`ring_inv f (a:A)`,`ia:A`) THEN
  UNDISCH_TAC `(a:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(b:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(y:A) IN ring_carrier f` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finite generation and the constants from linear disjointness              *)
(* ------------------------------------------------------------------------- *)

(* l' = k'(l) is finitely generated over k' when l is over k *)
let FINITELY_GENERATED_EXTENSION_BASE_CHANGE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        finitely_generated_extension (k,l) h /\
        field_extension (k',l') h' /\ field_extension (k,k') i /\
        field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
        ==> finitely_generated_extension (k',l') h'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_extension] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b0:B->bool` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\
    ring_monomorphism (l,l') (j:B->D) /\ ring_homomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(IMAGE (h:A->B) (ring_carrier k) UNION b0) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (j:B->D) b0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  UNDISCH_TAC
   `subfield_generated l'
     (IMAGE (h':C->D) (ring_carrier k') UNION
      IMAGE (j:B->D) (ring_carrier l)) = l'` THEN
  REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:C` THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISJ1_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  TRANS_TAC SUBSET_TRANS
   `ring_carrier(subfield_generated l'
     (IMAGE (j:B->D) (IMAGE (h:A->B) (ring_carrier k) UNION b0)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                   `IMAGE (h:A->B) (ring_carrier k) UNION b0`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET_REFL];
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_IMAGE; IMAGE_UNION;
                IN_UNION] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN DISJ1_TAC THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN DISJ2_TAC THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]]]);;

(* Linear disjointness gives constants k: an element y of L(0) is algebraic  *)
(* over k, so j y = h'(a) with a in k'; if y were not a constant, {y, 1}     *)
(* would be k-independent with the nontrivial k'-relation 1 * j y + (-a) * j *)
(* 1 = 0                                                                     *)
let CURVE_BASE_CHANGE_LINEARLY_DISJOINT_CONSTANTS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        (!n (b:num->B) (c:num->C).
           (!m. m < n ==> b m IN ring_carrier l /\ c m IN ring_carrier k') /\
           (!c0. (!m. m < n ==> c0 m IN ring_carrier k) /\
                 ring_sum l {m | m < n} (\m. ring_mul l (h(c0 m)) (b m)) =
                 ring_0 l
                 ==> !m. m < n ==> c0 m = ring_0 k) /\
           ring_sum l' {m | m < n} (\m. ring_mul l' (h'(c m)) (j(b m))) =
           ring_0 l'
           ==> !m. m < n ==> c m = ring_0 k')
        ==> curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "ld" o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:num`)) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_monomorphism (k,l) h /\
    ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; curve_lspace; IN_ELIM_THM;
                DEST_FRAG_0; INT_ADD_RID] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISJ2_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
      CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[INT_LE_REFL]] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:B) IN curve_lspace (k,l) (h:A->B) frag_0` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_CONSTANTS_ALGEBRAIC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
    EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_0] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC `(y:B) IN curve_lspace (k,l) (h:A->B) frag_0` THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; INT_ADD_RID] THEN
    DISCH_THEN(DISJ_CASES_TAC o CONJUNCT2) THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->D) y IN IMAGE (h':C->D) (ring_carrier k')` MP_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `(j:B->D) y`]
      ALGEBRAIC_OVER_ALGEBRAICALLY_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`i:A->C`; `h':C->D`; `k:A ring`; `k':C ring`;
                         `l':D ring`] ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) y`;
                         `(j:B->D) o (h:A->B)`; `(h':C->D) o (i:A->C)`]
      ALGEBRAIC_OVER_EQ) THEN
    ASM_SIMP_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`h:A->B`; `j:B->D`; `k:A ring`; `l:B ring`; `l':D ring`;
                     `y:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC)] THEN
  REWRITE_TAC[IN_IMAGE] THEN REFUTE_THEN ASSUME_TAC THEN
  REMOVE_THEN "ld" (MP_TAC o SPECL
   [`2:num`; `\m:num. if m = 0 then (y:B) else ring_1 l`;
    `\m:num. if m = 0 then ring_1 (k':C ring) else ring_neg k' a`]) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `0:num`) THEN REWRITE_TAC[ARITH] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_1; RING_NEG];
    X_GEN_TAC `c0:num->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c0:num->A) 0 IN ring_carrier k /\ c0 1 IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) ((c0:num->A) 0) IN ring_carrier l /\
      (h:A->B) ((c0:num->A) 1) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `\m:num. ring_mul l ((h:A->B) ((c0:num->A) m))
                            (if m = 0 then (y:B) else ring_1 l)`]
     RING_SUM_LT_2)) THEN
    REWRITE_TAC[ARITH_EQ] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_1]; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) ((c0:num->A) 1)`] RING_MUL_RID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_CASES_TAC `(c0:num->A) 0 = ring_0 k` THENL
     [SUBGOAL_THEN `(c0:num->A) 1 = ring_0 k` ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_add l (ring_mul l ((h:A->B) ((c0:num->A) 0)) y)
                     (h (c0 1)) = ring_0 l` THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
          check (fun th -> concl th = `ring_homomorphism (k,l) (h:A->B)`))
        THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(c0:num->A) 1`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `m:num` THEN
        DISCH_THEN(DISJ_CASES_TAC o MATCH_MP
          (ARITH_RULE `(m:num) < 2 ==> m = 0 \/ m = 1`)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_exists(rand(concl th)))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `ring_neg k (ring_mul k ((c0:num->A) 1)
                            (ring_inv k (c0 0)))` THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) ((c0:num->A) 0)`;
                   `(h:A->B) ((c0:num->A) 1)`; `y:B`] FIELD_LINEAR_SOLVE_ZERO)
                       THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(c0:num->A) 0`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                                        MATCH_MP RING_HOMOMORPHISM_MUL th;
                                        RING_MUL; RING_INV]) o
      check (fun th -> concl th = `ring_homomorphism (k,l) (h:A->B)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o lhand o snd) THEN
  BETA_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN
   `(h':C->D) (ring_1 k') = ring_1 l' /\ (j:B->D) (ring_1 l) = ring_1 l' /\
    h' (ring_neg k' a) = ring_neg l' (h' a) /\ h' a IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_1; RING_NEG; RING_MUL_LID; RING_MUL_RID] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_ADD_RNEG]);;

(* ------------------------------------------------------------------------- *)
(* The setting in an algebraic closure of l'                                 *)
(* ------------------------------------------------------------------------- *)

(* The setting in an algebraic closure L of l' (J : l' -> L, jL = J o j):    *)
(* k1, the algebraic closure of k in L, lies in J(h'(k')) and l1 = k1(jL l)  *)
(* in J(l'); with left inverses i1 of J o h' and j1 of J, the hypotheses of  *)
(* CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED for k1, l1, k', l' hold       *)
let CURVE_BASE_CHANGE_ALGEBRAIC_CLOSURE_SETTING = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (L:E ring) (J:D->E)
    (jL:B->E) k1 l1 (i1:E->C) (j1:E->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraic_extension (l',L) J /\ algebraically_closed_field L /\
        (!y. J(j y) = jL y) /\
        k1 = subfield_generated L {z | algebraic_over (k,L) (jL o h) z} /\
        l1 = subfield_generated L
              (IMAGE jL (ring_carrier l) UNION
               {z | algebraic_over (k,L) (jL o h) z}) /\
        (!c. c IN ring_carrier k' ==> i1(J(h' c)) = c) /\
        (!y. y IN ring_carrier l' ==> j1(J y) = y)
        ==> field_extension (l,L) jL /\
            field_extension (k1,l1) I /\ field_extension (k1,k') i1 /\
            field_extension (l1,l') j1 /\
            (!c. c IN ring_carrier k1 ==> j1(I c) = h'(i1 c)) /\
            algebraically_closed_field k1 /\
            (?x. transcendental_over (k1,l1) I x /\
                 finite_extension
                  (subfield_generated l1 (x INSERT IMAGE I (ring_carrier k1)),
                   l1) I) /\
            (?x. transcendental_over (k',l') h' x /\
                 finite_extension
                  (subfield_generated l'
                   (x INSERT IMAGE h' (ring_carrier k')),l') I) /\
            subfield_generated l'
             (IMAGE h' (ring_carrier k') UNION IMAGE j1 (ring_carrier l1)) =
            l' /\
            curve_over (k1,l1) I /\
            (!y. y IN ring_carrier l
                 ==> jL y IN ring_carrier l1 /\ j1(jL y) = j y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k1:E ring`; `l1:E ring`] THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l',L) (J:D->E)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (L:E ring) /\ ring_homomorphism (l',L) (J:D->E) /\
    ring_monomorphism (l',L) J`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l,L) (jL:B->E)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(jL:B->E) = J o (j:B->D)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l':D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k',L) ((J:D->E) o (h':C->D))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l':D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:E ring`; `jL:B->E`;
                 `k1:E ring`; `l1:E ring`] CURVE_BASE_CHANGE_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:E ring`; `jL:B->E`;
                 `k1:E ring`; `l1:E ring`] CURVE_BASE_CHANGE_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:E ring`; `jL:B->E`;
                 `k1:E ring`; `l1:E ring`]
    CURVE_BASE_CHANGE_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!z. algebraic_over (k,L) ((jL:B->E) o (h:A->B)) z
        ==> ?c. c IN ring_carrier k' /\ (J:D->E) ((h':C->D) c) = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:E` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `L:E ring`; `(J:D->E) o (h':C->D)`; `z:E`]
      ALGEBRAIC_OVER_ALGEBRAICALLY_CLOSED) THEN
    REWRITE_TAC[IN_IMAGE; o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`i:A->C`; `(J:D->E) o (h':C->D)`; `k:A ring`;
                           `k':C ring`; `L:E ring`]
        ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `L:E ring`; `z:E`;
                           `(jL:B->E) o (h:A->B)`;
                           `((J:D->E) o (h':C->D)) o (i:A->C)`]
        ALGEBRAIC_OVER_EQ) THEN
      ASM_SIMP_TAC[o_THM; FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(SPEC `(h:A->B) c`
        (ASSUME `!y. (J:D->E) ((j:B->D) y) = jL y`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l1 ==> ?y. y IN ring_carrier l' /\ (J:D->E) y = z`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_carrier (l1:E ring) SUBSET IMAGE (J:D->E) (ring_carrier l')`
    MP_TAC THENL
     [EXPAND_TAC "l1" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      CONJ_TAC THENL
       [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
          EXISTS_TAC `(j:B->D) y` THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          X_GEN_TAC `z:E` THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `z:E` o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `(h':C->D)`)) (concl th) &&
            is_imp(snd(dest_forall(concl th))))) THEN
          ASM_REWRITE_TAC[IN_IMAGE] THEN
          DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC) THEN
          EXISTS_TAC `(h':C->D) c` THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
        MP_TAC(ISPECL [`J:D->E`; `l':D ring`; `L:E ring`]
          RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier k1
         ==> (i1:E->C) z IN ring_carrier k' /\
             (J:D->E) ((h':C->D) (i1 z)) = z) /\
    (!z. z IN ring_carrier l1
         ==> (j1:E->D) z IN ring_carrier l' /\ (J:D->E) (j1 z) = z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:E` THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:E` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `(h':C->D)`)) (concl th) &&
        is_imp(snd(dest_forall(concl th))))) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `(z:E) IN ring_carrier k1` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        DISCH_THEN(X_CHOOSE_THEN `c:C` (CONJUNCTS_THEN2 ASSUME_TAC
          (SUBST1_TAC o SYM))) THEN
        ASM_SIMP_TAC[]];
      FIRST_X_ASSUM(MP_TAC o SPEC `z:E` o check (fun th ->
        is_forall(concl th) &&
        is_imp(snd(dest_forall(concl th))) &&
        lhand(snd(dest_forall(concl th))) = `(z:E) IN ring_carrier l1`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:D` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST1_TAC o SYM))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k1,k') (i1:E->C) /\ field_extension (l1,l') (j1:E->D)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[field_extension] THEN
    SUBGOAL_THEN `field (k1:E ring) /\ field (l1:E ring)` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[field_extension]; ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `k1:E ring`; `L:E ring`;
                     `(J:D->E) o (h':C->D)`; `i1:E->C`]
        RING_MONOMORPHISM_LEFT_INVERSE);
      MP_TAC(ISPECL [`l':D ring`; `l1:E ring`; `L:E ring`;
                     `J:D->E`; `j1:E->D`]
        RING_MONOMORPHISM_LEFT_INVERSE)] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[o_THM; FIELD_EXTENSION_IMP_MONOMORPHISM;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l' /\ y IN ring_carrier l' /\
          (J:D->E) x = J y ==> x = y`
  (LABEL_TAC "jinj") THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k1 ==> (j1:E->D)(I c) = h'((i1:E->C) c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:E` THEN DISCH_TAC THEN REWRITE_TAC[I_THM] THEN
    SUBGOAL_THEN `(c:E) IN ring_carrier l1` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l
        ==> (jL:B->E) y IN ring_carrier l1 /\ (j1:E->D)(jL y) = j y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      MP_TAC(SPEC `y:B` (ASSUME `!y. (J:D->E) ((j:B->D) y) = jL y`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l'
     (IMAGE (h':C->D) (ring_carrier k') UNION
      IMAGE (j1:E->D) (ring_carrier l1)) = l'`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    UNDISCH_TAC
     `subfield_generated l'
       (IMAGE (h':C->D) (ring_carrier k') UNION
        IMAGE (j:B->D) (ring_carrier l)) = l'` THEN
    REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE] THEN X_GEN_TAC `z:D` THEN
    MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(jL:B->E) y` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. transcendental_over (k',l') (h':C->D) x /\
        finite_extension
         (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l') I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_EXISTS THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
      FINITELY_GENERATED_EXTENSION_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. transcendental_over (k1,l1) (I:E->E) x /\
        finite_extension
         (subfield_generated l1 (x INSERT IMAGE I (ring_carrier k1)),l1) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_EXISTS THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Values at places under the restriction along j1                           *)
(* ------------------------------------------------------------------------- *)

(* the maximal ideal of a place is closed under a - b |-> b - a *)
let CURVE_PLACE_IDEAL_SUB_SYM = prove
 (`!k l (h:A->B) w a b.
        curve_place (k,l) h w /\ a IN ring_carrier l /\ b IN ring_carrier l
        ==> (ring_sub l a b IN
             {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} <=>
             ring_sub l b a IN
             {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated l w)
     {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
                   `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
                   `ring_sub l (a:B) b`] IN_RING_IDEAL_NEG);
    MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
                   `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
                   `ring_sub l (b:B) a`] IN_RING_IDEAL_NEG)] THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2
    SUBRING_GENERATED)))] THEN
  ASM_SIMP_TAC[RING_NEG_SUB]);;

(* Two places u1, u2 of l1 (algebraically closed k1) under w1, w2 of l'      *)
(* along j1: if every nonunit j1 x - h' a of w1 is one of w2, the values of  *)
(* x at u1 and u2 agree                                                      *)
let CURVE_BASE_CHANGE_EVAL_TRANSFER = prove
 (`!k1 l1 k' l' (h':C->D) (i1:E->C) (j1:E->D) u1 u2 w1 w2 x.
        field_extension (k1,l1) I /\ field_extension (k1,k') i1 /\
        field_extension (l1,l') j1 /\
        (!c. c IN ring_carrier k1 ==> j1(I c) = h'(i1 c)) /\
        algebraically_closed_field k1 /\ curve_over (k1,l1) I /\
        curve_place (k1,l1) I u1 /\ curve_place (k1,l1) I u2 /\
        (!z. z IN ring_carrier l1 ==> (j1 z IN w1 <=> z IN u1)) /\
        (!z. z IN ring_carrier l1 ==> (j1 z IN w2 <=> z IN u2)) /\
        x IN u1 /\ x IN u2 /\
        (!a. a IN ring_carrier k' /\
             ring_sub l' (j1 x) (h' a) IN w1 /\
             (ring_sub l' (j1 x) (h' a) = ring_0 l' \/
              ~(ring_inv l' (ring_sub l' (j1 x) (h' a)) IN w1))
             ==> ring_sub l' (j1 x) (h' a) IN w2 /\
                 (ring_sub l' (j1 x) (h' a) = ring_0 l' \/
                  ~(ring_inv l' (ring_sub l' (j1 x) (h' a)) IN w2)))
        ==> curve_eval (k1,l1) I u2 x = curve_eval (k1,l1) I u1 x`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "nu" o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    can (find_term ((=) `w2:D->bool`)) (concl th) &&
    can (find_term ((=) `w1:D->bool`)) (concl th))) THEN
  SUBGOAL_THEN
   `curve_place_degree (k1,l1) (I:E->E) u1 = 1 /\
    curve_place_degree (k1,l1) (I:E->E) u2 = 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[CURVE_OVER_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l1 u1)
     {y:E | y IN u1 /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN u1))} /\
    maximal_ideal (subring_generated l1 u2)
     {y:E | y IN u2 /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN u2))}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `I:E->E`; `u1:E->bool`;
        `{y:E | y IN u1 /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN u1))}`]
        CURVE_PLACE_MAXIMAL_IDEAL);
      MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `I:E->E`; `u2:E->bool`;
        `{y:E | y IN u2 /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN u2))}`]
        CURVE_PLACE_MAXIMAL_IDEAL)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `I:E->E`; `u1:E->bool`;
    `{y:E | y IN u1 /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN u1))}`; `x:E`]
    CURVE_EVAL_IN_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `I:E->E`; `u1:E->bool`; `x:E`]
    CURVE_EVAL_IN_CARRIER) THEN
  SPEC_TAC(`curve_eval (k1,l1) (I:E->E) u1 x`,`c:E`) THEN
  X_GEN_TAC `c:E` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:E) IN ring_carrier l1 /\ (I:E->E) c IN ring_carrier l1 /\
    ring_homomorphism (l1,l') (j1:E->D) /\
    ring_homomorphism (k1,k') (i1:E->C)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[I_THM] THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP; SUBRING_OF_IMP_SUBSET; SUBSET;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j1:E->D) (ring_sub l1 x (I c)) = ring_sub l' (j1 x) (h'((i1:E->C) c))`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
      check (fun th -> concl th = `ring_homomorphism (l1,l') (j1:E->D)`));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l1 x ((I:E->E) c) IN
    {y | y IN u1 /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN u1))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `I:E->E`; `u1:E->bool`;
                   `x:E`; `(I:E->E) c`] CURVE_PLACE_IDEAL_SUB_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j1:E->D) (ring_sub l1 x ((I:E->E) c)) IN
    {y | y IN w1 /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w1))}`
  MP_TAC THENL
   [MP_TAC(ISPECL [`l1:E ring`; `l':D ring`; `j1:E->D`; `u1:E->bool`;
                   `w1:D->bool`; `ring_sub l1 x ((I:E->E) c)`]
      CURVE_PLACE_LIES_OVER_IDEAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sub l1 x ((I:E->E) c) IN
      {y | y IN u1 /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN u1))}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub l' ((j1:E->D) x) (h'((i1:E->C) c)) IN w2 /\
    (ring_sub l' ((j1:E->D) x) (h'((i1:E->C) c)) = ring_0 l' \/
     ~(ring_inv l' (ring_sub l' ((j1:E->D) x) (h'((i1:E->C) c))) IN w2))`
  MP_TAC THENL
   [REMOVE_THEN "nu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `(j1:E->D) (ring_sub l1 x ((I:E->E) c))`)) THEN
  MP_TAC(ISPECL [`l1:E ring`; `l':D ring`; `j1:E->D`; `u2:E->bool`;
                 `w2:D->bool`; `ring_sub l1 x ((I:E->E) c)`]
    CURVE_PLACE_LIES_OVER_IDEAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN
  EXISTS_TAC `{y:E | y IN u2 /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN u2))}`
  THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `I:E->E`; `u2:E->bool`;
                 `(I:E->E) c`; `x:E`] CURVE_PLACE_IDEAL_SUB_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The fibre of l' over v and the fibre of l1 over v                         *)
(* ------------------------------------------------------------------------- *)

(* The target in the setting of an algebraic closure L of l' (k1, l1, i1, j1 *)
(* as in CURVE_BASE_CHANGE_ALGEBRAIC_CLOSURE_SETTING): w |-> {z in l1 | j1 z *)
(* IN w} maps the fibre of l' over v bijectively onto the fibre of l1 over v *)
(* (CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED at each place of l1), which  *)
(* CURVE_BASE_CHANGE_FIBRE counts and labels by residue embeddings           *)
let CURVE_BASE_CHANGE_FIBRE_CARD_MAIN = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v (L:E ring) (J:D->E)
    (jL:B->E) k1 l1 (i1:E->C) (j1:E->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        curve_place (k,l) h v /\
        algebraic_extension (l',L) J /\ algebraically_closed_field L /\
        (!y. J(j y) = jL y) /\
        k1 = subfield_generated L {z | algebraic_over (k,L) (jL o h) z} /\
        l1 = subfield_generated L
              (IMAGE jL (ring_carrier l) UNION
               {z | algebraic_over (k,L) (jL o h) z}) /\
        (!c. c IN ring_carrier k' ==> i1(J(h' c)) = c) /\
        (!y. y IN ring_carrier l' ==> j1(J y) = y)
        ==> FINITE {w | curve_place (k',l') h' w /\
                        {y | y IN ring_carrier l /\ j y IN w} = v} /\
            CARD {w | curve_place (k',l') h' w /\
                      {y | y IN ring_carrier l /\ j y IN w} = v} =
            curve_place_degree (k,l) h v /\
            !w1 w2. curve_place (k',l') h' w1 /\ curve_place (k',l') h' w2 /\
                    {y | y IN ring_carrier l /\ j y IN w1} = v /\
                    {y | y IN ring_carrier l /\ j y IN w2} = v /\
                    (!f a. f IN v /\ a IN ring_carrier k' /\
                           ring_sub l' (j f) (h' a) IN w1 /\
                           (ring_sub l' (j f) (h' a) = ring_0 l' \/
                            ~(ring_inv l' (ring_sub l' (j f) (h' a)) IN w1))
                           ==> ring_sub l' (j f) (h' a) IN w2 /\
                               (ring_sub l' (j f) (h' a) = ring_0 l' \/
                                ~(ring_inv l' (ring_sub l' (j f) (h' a)) IN
                                  w2)))
                    ==> w1 = w2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `L:E ring`;
                 `J:D->E`; `jL:B->E`; `k1:E ring`; `l1:E ring`;
                 `i1:E->C`; `j1:E->D`]
                     CURVE_BASE_CHANGE_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  POP_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k1:E ring`; `l1:E ring`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:E ring`; `jL:B->E`;
                 `k1:E ring`; `l1:E ring`; `v:B->bool`]
    CURVE_BASE_CHANGE_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin1") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "lab") (LABEL_TAC "uniq")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:E ring`; `jL:B->E`;
                 `k1:E ring`; `l1:E ring`; `v:B->bool`]
    CURVE_BASE_CHANGE_FIBRE_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "card1")] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w /\
        {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v
        ==> curve_place (k1,l1) (I:E->E)
             {z | z IN ring_carrier l1 /\ (j1:E->D) z IN w} /\
            (!y. y IN ring_carrier l
                 ==> ((jL:B->E) y IN
                      {z | z IN ring_carrier l1 /\ j1 z IN w} <=>
                      y IN v))`
  (LABEL_TAC "A") THENL
   [X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN EXPAND_TAC "v" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `k':C ring`; `l':D ring`;
                   `I:E->E`; `h':C->D`; `j1:E->D`; `w:D->bool`]
      CURVE_PLACE_RESTRICT_NE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:E` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [curve_place] o check (fun th ->
          concl th = `curve_place (k',l') (h':C->D) w`)) THEN
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [curve_place] o check (fun th ->
          concl th = `curve_place (k,l) (h:A->B) v`)) THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [EXPAND_TAC "v" THEN SET_TAC[];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
          is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
          is_iff(rand(snd(dest_forall(concl th)))))) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. curve_place (k1,l1) (I:E->E) u
        ==> ?w. curve_place (k',l') (h':C->D) w /\
                {y | y IN ring_carrier l1 /\ (j1:E->D) y IN w} = u /\
                !w'. curve_place (k',l') h' w' /\
                     {y | y IN ring_carrier l1 /\ j1 y IN w'} = u
                     ==> w' = w`
  (LABEL_TAC "B") THENL
   [X_GEN_TAC `u:E->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `k':C ring`; `l':D ring`;
                   `I:E->E`; `h':C->D`; `i1:E->C`; `j1:E->D`; `u:E->bool`]
      CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w | curve_place (k1,l1) (I:E->E) w /\
         (!y. y IN ring_carrier l ==> ((jL:B->E) y IN w <=> y IN v))} =
    IMAGE (\w. {z | z IN ring_carrier l1 /\ (j1:E->D) z IN w})
          {w | curve_place (k',l') (h':C->D) w /\
               {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}`
  (LABEL_TAC "eq") THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `u:E->bool` THEN
    REWRITE_TAC[IN_IMAGE] THEN GEN_REWRITE_TAC (LAND_CONV) [IN_ELIM_THM] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      USE_THEN "B" (MP_TAC o SPEC `u:E->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
      EXISTS_TAC `w:D->bool` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:B` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
          is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
          is_iff(rand(snd(dest_forall(concl th)))))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
          CONJUNCT2 o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
            concl th = `curve_place (k,l) (h:A->B) v`)) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `w:D->bool` (CONJUNCTS_THEN2 SUBST1_TAC
        MP_TAC)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "A" (MP_TAC o SPEC `w:D->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_ELIM_THM]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w w'. w IN {w | curve_place (k',l') (h':C->D) w /\
                     {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v} /\
           w' IN {w | curve_place (k',l') (h':C->D) w /\
                      {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v} /\
           (\w. {z | z IN ring_carrier l1 /\ (j1:E->D) z IN w}) w =
           (\w. {z | z IN ring_carrier l1 /\ (j1:E->D) z IN w}) w'
           ==> w = w'`
  (LABEL_TAC "inj") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:D->bool`; `w':D->bool`] THEN STRIP_TAC THEN
    USE_THEN "A" (MP_TAC o SPEC `w:D->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "B" (MP_TAC o SPEC
      `{z | z IN ring_carrier l1 /\ (j1:E->D) z IN w}`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u0")))) THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `w0:D->bool` THEN CONJ_TAC THENL
     [REMOVE_THEN "u0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN REMOVE_THEN "u0" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {w | curve_place (k',l') (h':C->D) w /\
                {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\w. {z | z IN ring_carrier l1 /\ (j1:E->D) z IN w}`;
      `{w | curve_place (k',l') (h':C->D) w /\
            {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL [USE_THEN "inj" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "eq" (SUBST1_TAC o SYM) THEN USE_THEN "fin1" ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\w. {z | z IN ring_carrier l1 /\ (j1:E->D) z IN w}`;
      `{w | curve_place (k',l') (h':C->D) w /\
            {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}`]
      CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "inj" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "eq" (SUBST1_TAC o SYM) THEN USE_THEN "card1" ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w1:D->bool`; `w2:D->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "H"))))) THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["eq"; "fin1"; "card1"] THEN
  REMOVE_THEN "inj" MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "A" (MP_TAC o SPEC `w1:D->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "A" (MP_TAC o SPEC `w2:D->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "lab" (MP_TAC o SPEC
    `{z | z IN ring_carrier l1 /\ (j1:E->D) z IN w1}`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->E` STRIP_ASSUME_TAC) THEN
  USE_THEN "uniq" (MP_TAC o SPEC `s:(B->bool)->E`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `s:(B->bool)->E`)) (concl th) &&
    is_imp(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2 o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
        concl th = `curve_place (k,l) (h:A->B) v`)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:E ring`; `l1:E ring`; `k':C ring`; `l':D ring`;
                 `h':C->D`; `i1:E->C`; `j1:E->D`;
                 `{z | z IN ring_carrier l1 /\ (j1:E->D) z IN w1}`;
                 `{z | z IN ring_carrier l1 /\ (j1:E->D) z IN w2}`;
                 `w1:D->bool`; `w2:D->bool`; `(jL:B->E) y`]
    CURVE_BASE_CHANGE_EVAL_TRANSFER) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[IN_ELIM_THM];
    SIMP_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[] THEN X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    USE_THEN "H" (MATCH_MP_TAC o SPECL [`y:B`; `a:C`]) THEN
    ASM_REWRITE_TAC[]]);;

(* The theorem with constants k in place of the linear disjointness: an      *)
(* algebraic closure L of l' (the library's                                  *)
(* ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH), left inverses of J and J o h', and   *)
(* CURVE_BASE_CHANGE_FIBRE_CARD_MAIN                                         *)
let CURVE_BASE_CHANGE_FIBRE_CARD_CONSTANTS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        curve_place (k,l) h v
        ==> FINITE {w | curve_place (k',l') h' w /\
                        {y | y IN ring_carrier l /\ j y IN w} = v} /\
            CARD {w | curve_place (k',l') h' w /\
                      {y | y IN ring_carrier l /\ j y IN w} = v} =
            curve_place_degree (k,l) h v /\
            !w1 w2. curve_place (k',l') h' w1 /\ curve_place (k',l') h' w2 /\
                    {y | y IN ring_carrier l /\ j y IN w1} = v /\
                    {y | y IN ring_carrier l /\ j y IN w2} = v /\
                    (!f a. f IN v /\ a IN ring_carrier k' /\
                           ring_sub l' (j f) (h' a) IN w1 /\
                           (ring_sub l' (j f) (h' a) = ring_0 l' \/
                            ~(ring_inv l' (ring_sub l' (j f) (h' a)) IN w1))
                           ==> ring_sub l' (j f) (h' a) IN w2 /\
                               (ring_sub l' (j f) (h' a) = ring_0 l' \/
                                ~(ring_inv l' (ring_sub l' (j f) (h' a)) IN
                                  w2)))
                    ==> w1 = w2`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `l':D ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(D#num)ring` (X_CHOOSE_THEN `J:D->D#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_monomorphism (l',L) (J:D->D#num) /\
    ring_monomorphism (k',l') (h':C->D)`
  MP_TAC THENL
   [ASM_SMT_TAC[field_extension; ALGEBRAIC_IMP_FIELD_EXTENSION];
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `?j1:D#num->D. !y. y IN ring_carrier l' ==> j1((J:D->D#num) y) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INJECTIVE_ON_LEFT_INVERSE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i1:D#num->C. !c. c IN ring_carrier k'
                      ==> i1((J:D->D#num)((h':C->D) c)) = c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(J:D->D#num) o (h':C->D)`; `ring_carrier (k':C ring)`]
      INJECTIVE_ON_LEFT_INVERSE) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
    `i:A->C`; `j:B->D`; `v:B->bool`; `L:(D#num)ring`; `J:D->D#num`;
    `(J:D->D#num) o (j:B->D)`;
    `subfield_generated (L:(D#num)ring)
      {z | algebraic_over (k,L) (((J:D->D#num) o (j:B->D)) o (h:A->B)) z}`;
    `subfield_generated (L:(D#num)ring)
      (IMAGE ((J:D->D#num) o (j:B->D)) (ring_carrier l) UNION
       {z | algebraic_over (k,L) (((J:D->D#num) o (j:B->D)) o (h:A->B)) z})`;
    `i1:D#num->C`; `j1:D#num->D`] CURVE_BASE_CHANGE_FIBRE_CARD_MAIN) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[o_THM]);;
