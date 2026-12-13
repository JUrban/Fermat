(* ========================================================================= *)
(* Elements of a base-changed Laurent subfield lie in the coefficient span.  *)
(* Let l be a finite extension of the rationals via h and f0 a subfield of   *)
(* the Laurent series field over the rationals. Every element x of the base  *)
(* change laurent_base_change (rational_field,l) h f0 lies in the l-span S   *)
(* of the coefficient images of f0.                                          *)
(* The proof: LAURENT_BASE_CHANGE_SPAN_DIV gives x * b = a with a and        *)
(* nonzero b in S, a subring of l((q)) (a local copy of                      *)
(* RING_SPAN_MUL_CLOSED_GENERATORS of Library/fieldtheory.ml gives the       *)
(* products). S lies in the span over the image of f0 of the constants of a  *)
(* finite basis of l over the rationals, so b is algebraic over that image   *)
(* (FINITE_IMP_ALGEBRAIC_EXTENSION_EXPLICIT) and the inverse of b lies in S  *)
(* (SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC); hence x = a * inv b lies in S.     *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_basechangediv.ml";;

(* ------------------------------------------------------------------------- *)
(* Base-changed Laurent subfields inside coefficient spans.                  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_IN_SPAN =
  let LBSI_RSMCG = prove
   (`!k l (h:A->B) t.
          ring_homomorphism (k,l) h /\ t SUBSET ring_carrier l /\
          (!a b. a IN t /\ b IN t ==> ring_mul l a b IN ring_span (k,l) h t)
          ==> !a b. a IN ring_span (k,l) h t /\ b IN ring_span (k,l) h t
                    ==> ring_mul l a b IN ring_span (k,l) h t`,
    (* Library/fieldtheory.ml *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RING_SPAN_MUL_CLOSED_GENERATORS) THEN
    ASM_REWRITE_TAC[]) in
  let LBSI_SUBRING = prove
   (`!(k:A ring) (L:C ring) (c:A->C) (tt:C->bool).
          ring_homomorphism(k,L) c /\ tt SUBSET ring_carrier L /\
          ring_1 L IN tt /\
          (!a b. a IN tt /\ b IN tt ==> ring_mul L a b IN tt)
          ==> ring_span (k,L) c tt subring_of L`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_1 L IN ring_span (k,L) (c:A->C) tt` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    ASM_REWRITE_TAC[subring_of; RING_SPAN_SUBSET; RING_SPAN_ADD;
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
      MATCH_MP_TAC LBSI_RSMCG THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_SPAN_INC; RING_MUL; SUBSET]]) in
  let LBSI_INV = prove
   (`!(K:D ring) (L:C ring) (ff:D->C) (S:C->bool) (b:C).
          field_extension (K,L) ff /\ S subring_of L /\
          IMAGE ff (ring_carrier K) SUBSET S /\
          algebraic_over (K,L) ff b /\ b IN S
          ==> ring_inv L b IN S`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ff:D->C`; `K:D ring`; `L:C ring`; `b:C`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`L:C ring`; `S:C->bool`;
                   `(b:C) INSERT IMAGE (ff:D->C) (ring_carrier K)`]
      SUBRING_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    MATCH_MP_TAC(SET_RULE `(x:C) IN s ==> s SUBSET t ==> x IN t`) THEN
    SUBGOAL_THEN `(b:C) IN ring_carrier L` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_INC_GEN; IN_INSERT] THEN
    ASM_MESON_TAC[FIELD_SUBFIELD_GENERATED; field_extension]) in
  let LBSI_ALG = prove
   (`!(K:D ring) (L:C ring) (ff:D->C) (S:C->bool) (bb:C->bool) (n:num) (b:C).
          field_extension (K,L) ff /\ S subring_of L /\
          IMAGE ff (ring_carrier K) SUBSET S /\
          bb HAS_SIZE n /\ bb SUBSET S /\
          S SUBSET ring_span (K,L) ff bb /\ b IN S
          ==> algebraic_over (K,L) ff b`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
    SUBGOAL_THEN `ring_homomorphism(K,subring_generated L S) (ff:D->C)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
      ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ff:D->C`; `K:D ring`; `subring_generated L (S:C->bool)`;
                   `b:C`; `bb:C->bool`; `n:num`]
      FINITE_IMP_ALGEBRAIC_EXTENSION_EXPLICIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
      MP_TAC(ISPECL [`K:D ring`; `L:C ring`; `ff:D->C`; `S:C->bool`;
                     `bb:C->bool`] RING_SPAN_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[algebraic_over] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->D` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `p:(1->num)->D` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:D ring`; `L:C ring`; `S:C->bool`; `ff:D->C`; `(:1)`;
                   `(\v. b):1->C`; `p:(1->num)->D`]
      POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED]) in
  let LBSI_CMUL = prove
   (`!(Q0:E ring) (l:B ring) (h:E->B) (K:D ring) (L:C ring) (cst:B->C)
      (ff:D->C) (cq:E->D) (B0:B->bool) (u:D).
          ring_homomorphism(Q0,l) h /\ ring_homomorphism(l,L) cst /\
          ring_homomorphism(K,L) ff /\
          ring_span (Q0,l) h B0 = ring_carrier l /\
          (!q. q IN ring_carrier Q0
               ==> cq q IN ring_carrier K /\ ff(cq q) = cst(h q)) /\
          u IN ring_carrier K
          ==> !c. c IN ring_carrier l
                  ==> ring_mul L (cst c) (ff u) IN
                      ring_span (K,L) ff (IMAGE cst B0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(ff:D->C) u IN ring_carrier L` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN ring_span (Q0,l) (h:E->B) B0
          ==> c IN ring_carrier l /\
              ring_mul L ((cst:B->C) c) ((ff:D->C) u) IN
              ring_span (K,L) ff (IMAGE cst B0)`
    MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[] THEN MESON_TAC[]] THEN
    MATCH_MP_TAC ring_span_INDUCT THEN REWRITE_TAC[RING_0] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `L:C ring`; `cst:B->C`]
        RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_SPAN_0];
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(cst:B->C) x IN ring_carrier L` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`L:C ring`; `(cst:B->C) x`; `(ff:D->C) u`]
        RING_MUL_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      MP_TAC(ISPECL [`l:B ring`; `L:C ring`; `cst:B->C`]
        RING_HOMOMORPHISM_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `(cst:B->C) x IN ring_carrier L /\ cst y IN ring_carrier L`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_SPAN_ADD];
      MAP_EVERY X_GEN_TAC [`a:E`; `x:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MP_TAC(ISPECL [`l:B ring`; `L:C ring`; `cst:B->C`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:E`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      SUBGOAL_THEN `(ff:D->C) (cq(a:E)) IN ring_carrier L /\
                    (cst:B->C) x IN ring_carrier L`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
      MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[]]) in
  let LBSI_SPAN = prove
   (`!(Q0:E ring) (l:B ring) (h:E->B) (K:D ring) (L:C ring) (cst:B->C)
      (ff:D->C) (cq:E->D) (B0:B->bool).
          ring_homomorphism(Q0,l) h /\ ring_homomorphism(l,L) cst /\
          ring_homomorphism(K,L) ff /\
          ring_span (Q0,l) h B0 = ring_carrier l /\
          (!q. q IN ring_carrier Q0
               ==> cq q IN ring_carrier K /\ ff(cq q) = cst(h q))
          ==> ring_span (l,L) cst (IMAGE ff (ring_carrier K)) SUBSET
              ring_span (K,L) ff (IMAGE cst B0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y. y IN ring_span (l,L) (cst:B->C) (IMAGE (ff:D->C) (ring_carrier K))
          ==> y IN ring_span (K,L) ff (IMAGE cst B0) /\
              !c. c IN ring_carrier l
                  ==> ring_mul L (cst c) y IN ring_span (K,L) ff (IMAGE cst B0)`
    (fun th -> REWRITE_TAC[SUBSET] THEN MESON_TAC[th]) THEN
    MATCH_MP_TAC ring_span_INDUCT THEN REWRITE_TAC[RING_SPAN_0] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(cst:B->C) c IN ring_carrier L` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SPAN_0];
      REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `u:D` THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`Q0:E ring`; `l:B ring`; `h:E->B`; `K:D ring`;
                     `L:C ring`; `cst:B->C`; `ff:D->C`; `cq:E->D`;
                     `B0:B->bool`; `u:D`] LBSI_CMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 l:B`) THEN REWRITE_TAC[RING_1] THEN
      MP_TAC(ISPECL [`l:B ring`; `L:C ring`; `cst:B->C`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SPAN_ADD] THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:C) IN ring_carrier L /\ (y:C) IN ring_carrier L /\
        (cst:B->C) c IN ring_carrier L`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_SPAN_SUBSET; SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_SPAN_ADD];
      MAP_EVERY X_GEN_TAC [`d:B`; `y:C`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(y:C) IN ring_carrier L /\ (cst:B->C) c IN ring_carrier L`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_SPAN_SUBSET; SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul L ((cst:B->C) c) (ring_mul L (cst d) y) =
        ring_mul L (cst (ring_mul l c d)) y`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `L:C ring`; `cst:B->C`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC];
        ASM_SIMP_TAC[RING_MUL]]]) in
  prove
   (`!(l:B ring) (h:real->B) f0 x.
          finite_extension(rational_field,l) h /\
          ring_carrier f0 subfield_of laurent_field rational_field /\
          x IN ring_carrier(laurent_base_change (rational_field,l) h f0)
          ==> x IN ring_span (l,laurent_field l) (laurent_const l)
                     (IMAGE (laurent_coeffmap (rational_field,l) h)
                            (ring_carrier f0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `finite_extension(rational_field,l:B ring) (h:real->B)` THEN
    REWRITE_TAC[finite_extension; field_extension] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `B0:B->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(SPECL [`l:B ring`; `h:real->B`;
                  `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
                  `x:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_BASE_CHANGE_SPAN_DIV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `l:B ring` LAURENT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_carrier f0 subring_of laurent_field rational_field`
    ASSUME_TAC THENL [ASM_SMT_TAC[subfield_of]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
    SUBGOAL_THEN
     `field(subring_generated (laurent_field rational_field) (ring_carrier f0))`
    ASSUME_TAC THENL [ASM_SMT_TAC[subfield_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_span (l:B ring,laurent_field l) (laurent_const l)
        (IMAGE (laurent_coeffmap (rational_field,l) h) (ring_carrier f0))
      subring_of laurent_field l`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LBSI_SUBRING THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_carrier f0 subring_of laurent_field rational_field` THEN
      REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IMP_CONJ;
                  RIGHT_FORALL_IMP_THM] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
        ASM_SMT_TAC[RING_HOMOMORPHISM_1];
        ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (subring_generated (laurent_field rational_field) (ring_carrier f0),
        laurent_field l)
       (laurent_coeffmap (rational_field,l:B ring) h)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field_extension
       (subring_generated (laurent_field rational_field) (ring_carrier f0),
        laurent_field l)
       (laurent_coeffmap (rational_field,l:B ring) h)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (laurent_coeffmap (rational_field,l:B ring) h) (ring_carrier f0)
      SUBSET ring_span (l,laurent_field l) (laurent_const l)
              (IMAGE (laurent_coeffmap (rational_field,l) h) (ring_carrier f0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SPAN_SUPERSET THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_1(laurent_field l) IN
      ring_span (l:B ring,laurent_field l) (laurent_const l)
        (IMAGE (laurent_coeffmap (rational_field,l) h) (ring_carrier f0))`
    ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (laurent_field l) b IN
      ring_span (l:B ring,laurent_field l) (laurent_const l)
        (IMAGE (laurent_coeffmap (rational_field,l) h) (ring_carrier f0))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated (laurent_field rational_field) (ring_carrier f0)`;
        `laurent_field (l:B ring)`;
        `laurent_coeffmap (rational_field,l:B ring) h`;
        `ring_span (l:B ring,laurent_field l) (laurent_const l)
          (IMAGE (laurent_coeffmap (rational_field,l) h) (ring_carrier f0))`;
        `b:((1->num)->B)#((1->num)->B)->bool`] LBSI_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC LBSI_ALG THEN
      MAP_EVERY EXISTS_TAC
       [`ring_span (l:B ring,laurent_field l) (laurent_const l)
          (IMAGE (laurent_coeffmap (rational_field,l) h) (ring_carrier f0))`;
        `IMAGE (laurent_const l) (B0:B->bool)`;
        `CARD(IMAGE (laurent_const l) (B0:B->bool))`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[HAS_SIZE; FINITE_IMAGE];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `e:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(e:B) IN ring_carrier l` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`laurent_const (l:B ring)`; `l:B ring`;
                       `laurent_field (l:B ring)`;
                       `IMAGE (laurent_coeffmap (rational_field,l:B ring) h)
                              (ring_carrier f0)`;
                       `e:B`; `ring_1(laurent_field (l:B ring))`]
          RING_SPAN_MUL) THEN
        ASM_SIMP_TAC[RING_MUL_RID];
        MP_TAC(ISPECL
         [`rational_field`; `l:B ring`; `h:real->B`;
          `subring_generated (laurent_field rational_field) (ring_carrier f0)`;
          `laurent_field (l:B ring)`; `laurent_const (l:B ring)`;
          `laurent_coeffmap (rational_field,l:B ring) h`;
          `laurent_const rational_field`; `B0:B->bool`] LBSI_SPAN) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        X_GEN_TAC `q:real` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL
           [`laurent_field rational_field`;
            `ring_carrier (f0:(((1->num)->real)#((1->num)->real)->bool)ring)`;
            `{}:(((1->num)->real)#((1->num)->real)->bool)->bool`]
            SUBFIELD_GENERATED_MINIMAL) THEN
          ASM_REWRITE_TAC[EMPTY_SUBSET; SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN
          MATCH_MP_TAC MC_LAURENT_CONST_PRIME THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
          ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x IN ring_carrier(laurent_field (l:B ring)) /\
      a IN ring_carrier(laurent_field l) /\
      b IN ring_carrier(laurent_field l)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[laurent_base_change]) THEN
      ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; RING_SPAN_SUBSET;
                    SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x = ring_mul (laurent_field (l:B ring)) a
            (ring_inv (laurent_field l) b)`
    SUBST1_TAC THENL
     [EXPAND_TAC "a" THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_RID];
      ASM_SMT_TAC[subring_of]]);;
