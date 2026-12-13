(* ========================================================================= *)
(* Automorphisms of an algebraically closed field moving a given element.    *)
(* If l is an algebraically closed field extension of a field k of           *)
(* characteristic 0 and c is an element of l outside the image of k, then    *)
(* some ring automorphism of l fixes the image of k pointwise and moves c.   *)
(* Proof: if c is algebraic over k, its minimal polynomial is separable of   *)
(* degree at least 2, so it has a second root d in l; the relative algebraic *)
(* closure A of k in l has a k-embedding into l sending c to d; it extends   *)
(* over a transcendence basis of l over k and then (l being algebraic over   *)
(* the image) to an automorphism of l. If c is transcendental, choose a      *)
(* transcendence basis containing c and extend the map c |-> c + 1.          *)
(*                                                                           *)
(* The theorem is ALGCLOSED_EXISTS_AUTOMORPHISM_MOVES.                       *)
(*                                                                           *)
(* All helpers are local lets of the theorem (prefix QC4_).                  *)
(* ========================================================================= *)

needs "Library/fieldtheory.ml";;

let ALGCLOSED_EXISTS_AUTOMORPHISM_MOVES =
  let QC4_ALGEXT = prove
   (`!(kk:C ring) (l:B ring) (u:C->B) (s:B->bool).
       field kk /\ field l /\ ring_homomorphism (kk,l) u /\
       s SUBSET IMAGE u (ring_carrier kk) /\
       (!y. y IN ring_carrier l
            ==> algebraic_over (subring_generated l s,l) (I:B->B) y)
       ==> ring_monomorphism (kk,l) u /\ algebraic_extension (kk,l) u`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_monomorphism (kk,l) (u:C->B)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`kk:C ring`; `l:B ring`; `u:C->B`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 kk:C`) THEN
      ASM_SIMP_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism (kk,l) (u:C->B)`)] THEN
      ASM_MESON_TAC[field];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ALGEBRAIC_OVER_RANGE] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_SUBRING_GENERATED_MONO THEN
    EXISTS_TAC `s:B->bool` THEN ASM_SIMP_TAC[]) in
  let QC4_LIFT = prove
   (`!(kk:C ring) (l:B ring) (f:C->B) (g:C->B) (s:B->bool).
       field kk /\ algebraically_closed_field l /\
       ring_homomorphism (kk,l) f /\ ring_homomorphism (kk,l) g /\
       s SUBSET IMAGE f (ring_carrier kk) /\
       s SUBSET IMAGE g (ring_carrier kk) /\
       (!y. y IN ring_carrier l
            ==> algebraic_over (subring_generated l s,l) (I:B->B) y)
       ==> ?t. ring_automorphism l t /\
               (!x. x IN ring_carrier kk ==> t (f x) = g x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`kk:C ring`; `l:B ring`; `f:C->B`; `s:B->bool`]
      QC4_ALGEXT) THEN
    MP_TAC(ISPECL [`kk:C ring`; `l:B ring`; `g:C->B`; `s:B->bool`]
      QC4_ALGEXT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`kk:C ring`; `l:B ring`; `l:B ring`; `f:C->B`; `g:C->B`]
      ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:B->B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ring_automorphism] THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION THEN
    ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
    SUBGOAL_THEN `ring_monomorphism (l,l) (t:B->B)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `t:B->B`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN
      ASM_SIMP_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism (l,l) (t:B->B)`)] THEN
      ASM_MESON_TAC[field];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`f:C->B`; `t:B->B`; `kk:C ring`; `l:B ring`;
      `l:B ring`; `z:B`] ALGEBRAIC_OVER_FROM_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_EQ THEN EXISTS_TAC `g:C->B` THEN
    ASM_SIMP_TAC[o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebraic_extension]) THEN
    ASM_SIMP_TAC[]) in
  let QC4_FRACEVAL = prove
   (`!(a:A ring) (l:B ring) (e:A->B) (vs:V->bool) (w:V->B).
       field a /\ field l /\ ring_homomorphism (a,l) e /\
       (!v. v IN vs ==> w v IN ring_carrier l) /\
       (!p. p IN ring_carrier (poly_ring a vs) /\
            poly_extend (a,l) e w p = ring_0 l
            ==> p = ring_0 (poly_ring a vs))
       ==> field (fraction_ring (poly_ring a vs)) /\
           ?u. ring_homomorphism (fraction_ring (poly_ring a vs),l) u /\
               (!c. c IN ring_carrier a
                    ==> u (ring_fractionate (poly_ring a vs)
                            {q | ring_regular (poly_ring a vs) q}
                            (poly_const a c)) = e c) /\
               (!v. v IN vs
                    ==> u (ring_fractionate (poly_ring a vs)
                            {q | ring_regular (poly_ring a vs) q}
                            (poly_var a v)) = w v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (poly_ring (a:A ring) (vs:V->bool))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; field_of_fractions];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (poly_ring a vs,l)
        (poly_extend (a:A ring,l:B ring) e (w:V->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (a:A ring) (vs:V->bool)`; `l:B ring`;
      `poly_extend (a:A ring,l:B ring) e (w:V->B)`]
      FRACTION_RING_UNIVERSAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_UNIT] THEN
      X_GEN_TAC `q:(V->num)->A` THEN STRIP_TAC THEN CONJ_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
          FORALL_IN_IMAGE]) THEN ASM_SIMP_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR; POLY_EXTEND_CONST; POLY_EXTEND_VAR]) in
  let QC4_ROOT = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (c:B).
       field_extension (k,l) h /\ algebraically_closed_field l /\
       ring_char k = 0 /\ algebraic_over (k,l) h c /\
       ~(c IN IMAGE h (ring_carrier k))
       ==> ?d. d IN ring_carrier l /\ ~(d = c) /\
               poly_eval l (h o minimal_polynomial (k,l) h c) d = ring_0 l`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:B`]
      SEPARABLE_ELEMENT_CHAR0) THEN
    ASM_REWRITE_TAC[separable_element] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
      `minimal_polynomial (k,l) (h:A->B) c`] POLY_SEPARABLE_ROOT_COUNT_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:B`]
      MINIMAL_POLYNOMIAL_DEG_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier l /\
           poly_eval l ((h:A->B) o minimal_polynomial (k:A ring,l) h c) x =
           ring_0 l} =
      {c:B}`
    SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_SING]] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ALGEBRAIC_OVER_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:B`]
      MINIMAL_POLYNOMIAL_VANISHES) THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; poly_eval;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM]) in
  let QC4_CASE_T = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (c:B).
       field_extension (k,l) h /\ algebraically_closed_field l /\
       c IN ring_carrier l /\ ~algebraic_over (k,l) h c
       ==> ?s. ring_automorphism l s /\
               (!a. a IN ring_carrier k ==> s (h a) = h a) /\ ~(s c = c)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?t. (c:B) IN t /\ transcendence_basis (k,l) (h:A->B) t`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`algebraic_matroid (k,l) (h:A->B)`; `{c:B}`]
        MATROID_INDEPENDENT_EXTENDS_TO_BASIS) THEN
      ASM_SIMP_TAC[ALGEBRAIC_MATROID_INDEPENDENT; ALGEBRAIC_MATROID_BASIS;
                   ALGEBRAICALLY_INDEPENDENT_SING; transcendental_over;
                   SING_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[TRANSCENDENCE_BASIS_IMP_SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `e = subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION (t DELETE c))` THEN
    SUBGOAL_THEN
     `field (e:B ring) /\ field_extension (e,l) (I:B->B) /\
      IMAGE (h:A->B) (ring_carrier k) UNION (t DELETE c) SUBSET
      ring_carrier e`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN
      SIMP_TAC[FIELD_SUBFIELD_GENERATED; ASSUME `field (l:B ring)`;
        FIELD_EXTENSION_FROM_SUBFIELD_GENERATED; FIELD_EXTENSION_REFL] THEN
      GEN_REWRITE_TAC I [SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_DELETE; IN_IMAGE] THEN
      ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `~algebraic_over (e,l) (I:B->B) c` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN
      SIMP_TAC[ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED;
               FIELD_EXTENSION_REFL; ASSUME `field (l:B ring)`] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t DELETE (c:B)`;
        `c:B`] ALGEBRAICALLY_INDEPENDENT_INSERT) THEN
      ASM_SIMP_TAC[INSERT_DELETE; IN_DELETE;
                   TRANSCENDENCE_BASIS_IMP_ALGEBRAICALLY_INDEPENDENT] THEN
      REWRITE_TAC[algebraic_span; IN_INSERT; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~algebraic_over (e,l) (I:B->B) (ring_add l c (ring_1 l))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~algebraic_over (e,l) (I:B->B) c` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `c = ring_sub l (ring_add l c (ring_1 l)) (ring_1 l):B`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r x y) y = x:B`; RING_1];
        ASM_SIMP_TAC[ALGEBRAIC_OVER_SUB; ALGEBRAIC_OVER_1]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`e:B ring`; `l:B ring`; `I:B->B`; `(:1)`;
      `\v:1. c:B`] QC4_FRACEVAL) THEN
    MP_TAC(ISPECL [`e:B ring`; `l:B ring`; `I:B->B`; `(:1)`;
      `\v:1. ring_add l c (ring_1 l):B`] QC4_FRACEVAL) THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; IN_UNIV;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC(TAUT
     `p2 /\ p1 /\ (q2 /\ q1 ==> r) ==> (p2 ==> q2) ==> (p1 ==> q1) ==> r`) THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `~algebraic_over (e,l) (I:B->B) (ring_add l c (ring_1 l))`;
      UNDISCH_TAC `~algebraic_over (e,l) (I:B->B) c`;
      ALL_TAC] THEN
    ASM_SIMP_TAC[algebraic_over; RING_ADD; RING_1] THEN
    TRY(MESON_TAC[]) THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier (poly_ring (e:B ring) (:1))
          ==> ring_fractionate (poly_ring e (:1))
                {q | ring_regular (poly_ring e (:1)) q} p IN
              ring_carrier (fraction_ring (poly_ring e (:1)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `poly_ring (e:B ring) (:1)`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier e
          ==> ?y. y IN ring_carrier
                         (fraction_ring (poly_ring (e:B ring) (:1))) /\
                  u' y = x /\ u y = (x:B)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_fractionate (poly_ring (e:B ring) (:1))
        {q | ring_regular (poly_ring e (:1)) q} (poly_const e x)` THEN
      ASM_SIMP_TAC[POLY_CONST; I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?y. y IN ring_carrier (fraction_ring (poly_ring (e:B ring) (:1))) /\
          u' y = (c:B) /\ u y = ring_add l c (ring_1 l) /\
          ring_sub (fraction_ring (poly_ring e (:1))) y
            (ring_1 (fraction_ring (poly_ring e (:1)))) IN
          ring_carrier (fraction_ring (poly_ring e (:1))) /\
          u (ring_sub (fraction_ring (poly_ring e (:1))) y
            (ring_1 (fraction_ring (poly_ring e (:1))))) = c`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_fractionate (poly_ring (e:B ring) (:1))
        {q | ring_regular (poly_ring e (:1)) q} (poly_var e (one:1))` THEN
      ASM_SIMP_TAC[POLY_VAR; IN_UNIV; RING_SUB; RING_1] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
        `ring_homomorphism (fraction_ring (poly_ring (e:B ring) (:1)),l)
           (u:(((1->num)->B)#((1->num)->B)->bool)->B)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
        `ring_homomorphism (fraction_ring (poly_ring (e:B ring) (:1)),l)
           (u:(((1->num)->B)#((1->num)->B)->bool)->B)`);
        POLY_VAR; IN_UNIV; RING_1] THEN
      ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r x y) y = x:B`; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN IMAGE (h:A->B) (ring_carrier k) UNION t
           ==> x IN ring_carrier e \/ x = c) /\
      (!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier e)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) UNION (t DELETE c) SUBSET
                   ring_carrier e` THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_DELETE; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fraction_ring (poly_ring (e:B ring) (:1))`; `l:B ring`;
      `u':(((1->num)->B)#((1->num)->B)->bool)->B`;
      `u:(((1->num)->B)#((1->num)->B)->bool)->B`;
      `IMAGE (h:A->B) (ring_carrier k) UNION t`] QC4_LIFT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SMT_TAC[];
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SMT_TAC[];
        UNDISCH_TAC `transcendence_basis (k,l) (h:A->B) t` THEN
        SIMP_TAC[transcendence_basis; algebraically_spanning]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:B->B) c = ring_add l c (ring_1 l)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_EQ_LEFT; RING_1] THEN ASM_SMT_TAC[field]) in
  let QC4_CASE_A = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (c:B).
       field_extension (k,l) h /\ algebraically_closed_field l /\
       ring_char k = 0 /\ algebraic_over (k,l) h c /\
       ~(c IN IMAGE h (ring_carrier k))
       ==> ?s. ring_automorphism l s /\
               (!a. a IN ring_carrier k ==> s (h a) = h a) /\ ~(s c = c)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:B`] QC4_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `aa = subfield_generated l {x | algebraic_over (k,l) (h:A->B) x}` THEN
    SUBGOAL_THEN
     `field (aa:B ring) /\ field_extension (aa,l) (I:B->B) /\
      algebraic_extension (k,aa) (h:A->B) /\ (c:B) IN ring_carrier aa`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "aa" THEN
      SIMP_TAC[FIELD_SUBFIELD_GENERATED; ASSUME `field (l:B ring)`;
        FIELD_EXTENSION_FROM_SUBFIELD_GENERATED; FIELD_EXTENSION_REFL;
        ALGEBRAIC_EXTENSION_SUBFIELD_GENERATED_ALGEBRAIC;
        ASSUME `field_extension (k,l) (h:A->B)`] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[ALGEBRAIC_OVER_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (k,aa) (h:A->B) /\
      (!a. a IN ring_carrier k ==> h a IN ring_carrier aa)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `algebraic_extension (k,aa) (h:A->B)` THEN
      REWRITE_TAC[algebraic_extension; field_extension; ring_monomorphism] THEN
      SIMP_TAC[] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `aa:B ring`; `l:B ring`; `h:A->B`; `h:A->B`;
      `c:B`; `d:B`] ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`; `aa:B ring`; `l:B ring`;
      `c:B`] MINIMAL_POLYNOMIAL_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      TRANSCENDENCE_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `tb:B->bool`) THEN
    SUBGOAL_THEN `(tb:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[TRANSCENDENCE_BASIS_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (aa,l) (t:B->B)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MP_TAC(ISPECL [`aa:B ring`; `l:B ring`; `t:B->B`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 aa:B`) THEN
      ASM_SIMP_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism (aa,l) (t:B->B)`)] THEN
      ASM_SMT_TAC[field];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e:B->B. field_extension (aa,l) e /\
               (!a. a IN ring_carrier k ==> e ((h:A->B) a) = h a)
               ==> !p. p IN ring_carrier (poly_ring aa tb) /\
                       poly_extend (aa,l) e (\x:B. x) p = ring_0 l
                       ==> p = ring_0 (poly_ring aa tb)`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:B->B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `e:B->B`; `k:A ring`; `aa:B ring`;
        `l:B ring`; `tb:B->bool`]
        ALGEBRAICALLY_INDEPENDENT_OVER_ALGEBRAIC_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `algebraically_independent (k,l) ((e:B->B) o (h:A->B)) tb`
       (fun th -> REWRITE_TAC[th]) THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP
          TRANSCENDENCE_BASIS_IMP_ALGEBRAICALLY_INDEPENDENT) THEN
        REWRITE_TAC[algebraically_independent; algebraically_dependent] THEN
        MATCH_MP_TAC(TAUT
          `(r ==> q) ==> s /\ ~(s /\ q) ==> s /\ ~(s /\ r)`) THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:(B->num)->A` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC POLY_EXTEND_EQ THEN
        ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[SUBSET];
        ALL_TAC] THEN
      REWRITE_TAC[algebraically_independent; algebraically_dependent] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`aa:B ring`; `l:B ring`; `I:B->B`; `tb:B->bool`;
      `\x:B. x`] QC4_FRACEVAL) THEN
    MP_TAC(ISPECL [`aa:B ring`; `l:B ring`; `t:B->B`; `tb:B->bool`;
      `\x:B. x`] QC4_FRACEVAL) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET; I_THM]; ALL_TAC] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier (poly_ring (aa:B ring) (tb:B->bool))
          ==> ring_fractionate (poly_ring aa tb)
                {q | ring_regular (poly_ring aa tb) q} p IN
              ring_carrier (fraction_ring (poly_ring aa tb))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `poly_ring (aa:B ring) (tb:B->bool)`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier aa
           ==> ?y. y IN ring_carrier (fraction_ring
                          (poly_ring (aa:B ring) (tb:B->bool))) /\
                   u' y = (x:B) /\ u y = (t:B->B) x) /\
      (!x. x IN IMAGE (h:A->B) (ring_carrier k) UNION tb
           ==> ?y. y IN ring_carrier (fraction_ring
                          (poly_ring (aa:B ring) (tb:B->bool))) /\
                   u' y = (x:B) /\ u y = x)`
    MP_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        EXISTS_TAC `ring_fractionate (poly_ring (aa:B ring) (tb:B->bool))
          {q | ring_regular (poly_ring aa tb) q} (poly_const aa x)` THEN
        ASM_SIMP_TAC[POLY_CONST; I_THM];
        DISCH_TAC THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
        X_GEN_TAC `x:B` THEN STRIP_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[];
          EXISTS_TAC `ring_fractionate (poly_ring (aa:B ring) (tb:B->bool))
            {q | ring_regular (poly_ring aa tb) q} (poly_var aa x)` THEN
          ASM_SIMP_TAC[POLY_VAR]]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> let c1,c2 = CONJ_PAIR th in
      MP_TAC(ISPECL [`fraction_ring (poly_ring (aa:B ring) (tb:B->bool))`;
        `l:B ring`; `u':(((B->num)->B)#((B->num)->B)->bool)->B`;
        `u:(((B->num)->B)#((B->num)->B)->bool)->B`;
        `IMAGE (h:A->B) (ring_carrier k) UNION tb`] QC4_LIFT) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[c2];
          REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[c2];
          UNDISCH_TAC `transcendence_basis (k,l) (h:A->B) tb` THEN
          SIMP_TAC[transcendence_basis; algebraically_spanning]];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        MP_TAC(SPEC `(h:A->B) a` c2) THEN
        ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `y:((B->num)->B)#((B->num)->B)->bool`
          STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:((B->num)->B)#((B->num)->B)->bool`) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(SPEC `c:B` c1) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `y:((B->num)->B)#((B->num)->B)->bool`
          STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:((B->num)->B)#((B->num)->B)->bool`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[]])) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (c:B).
       field_extension (k,l) h /\ algebraically_closed_field l /\
       ring_char k = 0 /\ c IN ring_carrier l /\
       ~(c IN IMAGE h (ring_carrier k))
       ==> ?s. ring_automorphism l s /\
               (!a. a IN ring_carrier k ==> s (h a) = h a) /\ ~(s c = c)`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `algebraic_over (k,l) (h:A->B) c` THENL
     [MATCH_MP_TAC QC4_CASE_A; MATCH_MP_TAC QC4_CASE_T] THEN
    ASM_REWRITE_TAC[]);;
