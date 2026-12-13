(* ========================================================================= *)
(* Unramified places of a finite separable extension of function fields over *)
(* an algebraically closed field (no Elliptic).                              *)
(*                                                                           *)
(* Over an algebraically closed k, for l finite over k(x) (x                 *)
(* transcendental) and l' finite and separable over l, all but finitely      *)
(* many places of l' are unramified over l (CURVE_UNRAMIFIED_COFINITE), and  *)
(* all but finitely many places of l have exactly [l':l] places above them   *)
(* (CURVE_UNRAMIFIED_FIBRE_CARD). The Galois case comes first                *)
(* (CURVE_UNRAMIFIED_COFINITE_GALOIS): off a finite set of places every      *)
(* stabilizer is trivial (an element moved by s has residue fixed by s,      *)
(* CURVE_GALOIS_STABILIZER_FIX), so a fibre has [l':l] places and the        *)
(* fundamental identity gives e = f = 1; then a Galois closure               *)
(* (GALOIS_CLOSURE_EXISTS) and the tower law for e.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

needs "FLT/curvegenus.ml";;

(* ------------------------------------------------------------------------- *)
(* Counting, degree one and trivial stabilizers                              *)
(* ------------------------------------------------------------------------- *)

(* N (e f) = n <= N with N, e, f positive forces e = 1 *)
let FIBRE_COUNT_RAMIFICATION_EQ_1 = prove
 (`!(N:num) (n:num) (e:num) (f:num).
        N * (e * f) = n
        ==> n <= N /\ 0 < N /\ 0 < e /\ 0 < f ==> e = 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((e:num) * f = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(e:num) * f = 1` MP_TAC THENL
   [MP_TAC(SPECL [`N:num`; `(e:num) * f`; `1:num`] LE_MULT_LCANCEL) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
    SIMP_TAC[MULT_EQ_1]]);;

(* Over an algebraically closed k, every place of a finite extension l' of   *)
(* a function field l has degree 1                                           *)
let CURVE_PLACE_DEGREE_ONE_FINITE_ALGCLOSED = prove
 (`!k l l' (h:A->B) (j:B->C) x w.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        finite_extension (l,l') j /\ curve_place (k,l') (j o h) w
        ==> curve_place_degree (k,l') (j o h) w = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
    check (fun th ->
      concl th = `finite_extension (l:B ring,l':C ring) j`)) THEN
  SUBGOAL_THEN `field_extension (k:A ring,l':C ring) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_DEGREE_ALGCLOSED) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `v:B->bool`]
    CURVE_PLACE_RATIONAL_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

(* Residues: an element s of the Galois group with s(w) = w fixes the        *)
(* residue of each c in w, so s(c) - c is in the maximal ideal of w; hence   *)
(* s(c) = c when 1/(s(c) - c) is in w                                        *)
let CURVE_GALOIS_STABILIZER_FIX = prove
 (`!k l m (h:A->B) (g:B->D) x w s c.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        finite_extension (l,m) g /\ curve_place (k,m) (g o h) w /\
        s IN group_carrier(galois_group(l,m) g) /\ IMAGE s w = w /\
        c IN w /\ ring_inv m (ring_sub m (s c) c) IN w
        ==> s c = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                 `x:B`; `w:D->bool`] CURVE_PLACE_DEGREE_ONE_FINITE_ALGCLOSED)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
    check (fun th -> concl th = `finite_extension (l:B ring,m:D ring) g`)) THEN
  SUBGOAL_THEN `field_extension (k:A ring,m:D ring) ((g:B->D) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th ->
      concl th = `curve_place (k,m) ((g:B->D) o (h:A->B)) w`)) THEN
  SUBGOAL_THEN
   `ring_automorphism m (s:D->D) /\
    (!y. y IN ring_carrier l ==> s((g:B->D) y) = g y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (m,m) (s:D->D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  ABBREV_TAC
   `mw = {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN (w:D->bool)))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated m w) (mw:D->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "mw" THEN ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN mw ==> (s:D->D) y IN mw` ASSUME_TAC THENL
   [SUBGOAL_THEN `IMAGE (s:D->D) mw = mw` MP_TAC THENL
     [ALL_TAC; SET_TAC[]] THEN
    FIRST_ASSUM(X_CHOOSE_TAC `s':D->D` o
      REWRITE_RULE[ring_automorphism; ring_isomorphism] o
      check (fun th -> concl th = `ring_automorphism m (s:D->D)`)) THEN
    MP_TAC(ISPECL [`m:D ring`; `s:D->D`; `s':D->D`; `w:D->bool`]
      VALUATION_SUBRING_ISOMORPHISM_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `mw:D->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES o
    CONJ (ASSUME `valuation_subring m (w:D->bool)`)) THEN
  ABBREV_TAC `e0 = curve_eval (k,m) ((g:B->D) o (h:A->B)) w c` THEN
  SUBGOAL_THEN `ring_sub m ((g:B->D)((h:A->B) e0)) c IN mw` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:D ring`; `(g:B->D) o (h:A->B)`;
                   `w:D->bool`; `mw:D->bool`; `c:D`] CURVE_EVAL_IN_IDEAL) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) e0 IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN
    ASM_SMT_TAC[CURVE_EVAL_IN_CARRIER; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:B->D)((h:A->B) e0) IN ring_carrier m /\ (c:D) IN ring_carrier m /\
    (s:D->D) c IN ring_carrier m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub m ((g:B->D)((h:A->B) e0)) ((s:D->D) c) IN mw`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub m ((g:B->D)((h:A->B) e0)) ((s:D->D) c) =
      s(ring_sub m (g(h e0)) c)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]);
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub m ((s:D->D) c) c IN mw` MP_TAC THENL
   [SUBGOAL_THEN
     `ring_sub m ((s:D->D) c) c =
      ring_sub m (ring_sub m ((g:B->D)((h:A->B) e0)) c)
                 (ring_sub m (g(h e0)) (s c))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`m:D ring`; `(g:B->D)((h:A->B) e0)`; `c:D`;
                     `(s:D->D) c`]
       (RING_RULE `!r a c d:A. ring_sub r d c =
                    ring_sub r (ring_sub r a c) (ring_sub r a d)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXPAND_TAC "mw" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The Galois case                                                           *)
(* ------------------------------------------------------------------------- *)

(* CURVE_UNRAMIFIED_COFINITE for m Galois over l: off the finite set of the  *)
(* poles of b(s) and the zeros of s(b(s)) - b(s), b(s) an element moved by s *)
(* (s not the identity), stabilizers are trivial, so the fibre over v has    *)
(* |G| = [m:l] places, and CARD(fibre) e f = [m:l] gives e = 1               *)
let CURVE_UNRAMIFIED_COFINITE_GALOIS = prove
 (`!k l m (h:A->B) (g:B->D) x.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        finite_extension (l,m) g /\ galois_extension (l,m) g
        ==> ?s. FINITE s /\
                !w. curve_place (k,m) (g o h) w /\ ~(w IN s)
                    ==> ramification_index
                         (subring_generated l
                           {y | y IN ring_carrier l /\ g y IN w},
                          subring_generated m w) g
                         {y | y IN w /\
                              (y = ring_0 m \/
                               ~(ring_inv m y IN w))} = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
    check (fun th -> concl th = `finite_extension (l:B ring,m:D ring) g`)) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier m
        ==> FINITE {w | curve_place (k,m) ((g:B->D) o (h:A->B)) w /\
                        ~(y IN w)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                   `y:D`] CURVE_POLES_FINITE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `z:B`]
      CURVE_POLES_FINITE_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(l,m) (g:B->D)) /\ ~(s = I)
        ==> ?b. b IN ring_carrier m /\ ~(s b = b)`
  MP_TAC THENL
   [X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
    ASM_SMT_TAC[PERMUTES_EQ; PERMUTES_I; GALOIS_GROUP_PERMUTES; I_THM];
    DISCH_THEN(X_CHOOSE_TAC `b:(D->D)->D` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC
   `UNIONS
     (IMAGE (\s. {w | curve_place (k,m) ((g:B->D) o (h:A->B)) w /\
                      ~((b:(D->D)->D) s IN w)} UNION
                 {w | curve_place (k,m) (g o h) w /\
                      ~(ring_inv m (ring_sub m (s (b s)) (b s)) IN w)})
            (group_carrier(galois_group(l,m) g) DELETE I))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; FINITE_UNION] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE; FINITE_GALOIS_GROUP] THEN
    X_GEN_TAC `s:D->D` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(b:(D->D)->D) s IN ring_carrier m /\ (s:D->D)(b s) IN ring_carrier m`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB];
    ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_DELETE; IN_UNION;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "good")) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(l,m) (g:B->D)) /\ IMAGE s w = w
        ==> s = I`
  (LABEL_TAC "stab") THENL
   [X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
    ASM_CASES_TAC `s:D->D = I` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                   `x:B`; `w:D->bool`; `s:D->D`; `(b:(D->D)->D) s`]
      CURVE_GALOIS_STABILIZER_FIX) THEN
    USE_THEN "good"
      (MP_TAC o SPEC `s:D->D` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                 `w:D->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (g:B->D) y IN w}` THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((g:B->D) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN group_carrier(galois_group(l,m) (g:B->D)) /\
          t IN group_carrier(galois_group(l,m) g) /\
          IMAGE s w = IMAGE t w
          ==> s = t`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`s:D->D`; `t:D->D`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES_o o
      MATCH_MP GALOIS_GROUP_PERMUTES o
      check (fun th -> concl th =
        `(t:D->D) IN group_carrier(galois_group(l,m) (g:B->D))`)) THEN
    REMOVE_THEN "stab" (MP_TAC o SPEC `inverse(t:D->D) o (s:D->D)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE; IMAGE_o] THEN
      ASM_REWRITE_TAC[GSYM IMAGE_o; IMAGE_I];
      DISCH_TAC THEN
      SUBGOAL_THEN `(t:D->D) o (inverse t o s) = t o I` MP_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[o_ASSOC; I_O_ID] THEN ASM_REWRITE_TAC[I_O_ID]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\s. IMAGE s w) (group_carrier(galois_group(l,m) (g:B->D))) SUBSET
    {u | curve_place (k,m) ((g:B->D) o (h:A->B)) u /\
         !y. y IN ring_carrier l ==> (g y IN u <=> y IN v)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                   `v:B->bool`; `s:D->D`; `w:D->bool`]
      CURVE_PLACE_GALOIS_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `CARD(group_carrier(galois_group(l,m) (g:B->D))) <=
    CARD {u | curve_place (k,m) ((g:B->D) o (h:A->B)) u /\
              !y. y IN ring_carrier l ==> (g y IN u <=> y IN v)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(IMAGE (\s. IMAGE s w)
                 (group_carrier(galois_group(l,m) (g:B->D))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
      MAP_EVERY X_GEN_TAC [`s:D->D`; `t:D->D`] THEN BETA_TAC THEN
      STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:B->D`; `l:B ring`; `m:D ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                 `v:B->bool`; `w:D->bool`]
    CURVE_FUNDAMENTAL_IDENTITY_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    fst(strip_comb(rand(concl th))) =
    `extension_degree:B ring#D ring->(B->D)->num`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FIBRE_COUNT_RAMIFICATION_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                 `v:B->bool`; `w:D->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`; `g:B->D`;
                 `v:B->bool`; `w:D->bool`] CURVE_INERTIA_DEGREE_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LT_NZ] THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `w:D->bool` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Unramified places and the fibre count                                     *)
(* ------------------------------------------------------------------------- *)

(* Over an algebraically closed k, all but finitely many places of l' are    *)
(* unramified over l, for l' finite separable over a function field l        *)
let CURVE_UNRAMIFIED_COFINITE = prove
 (`!k l l' (h:A->B) (j:B->C) x.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        finite_extension (l,l') j /\ separable_extension (l,l') j
        ==> ?s. FINITE s /\
                !w. curve_place (k,l') (j o h) w /\ ~(w IN s)
                    ==> ramification_index
                         (subring_generated l
                           {y | y IN ring_carrier l /\ j y IN w},
                          subring_generated l' w) j
                         {y | y IN w /\
                              (y = ring_0 l' \/
                               ~(ring_inv l' y IN w))} = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`] GALOIS_CLOSURE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(C#num)ring` (X_CHOOSE_THEN `i:C->C#num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:(C#num)ring`; `h:A->B`;
                 `(i:C->C#num) o (j:B->C)`; `x:B`]
                     CURVE_UNRAMIFIED_COFINITE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(C#num->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gal"))) THEN
  EXISTS_TAC
   `IMAGE (\u. {y | y IN ring_carrier l' /\ (i:C->C#num) y IN u})
          (s:(C#num->bool)->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "notin")) THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,l') (j:B->C) /\
    field_extension (l',m) (i:C->C#num) /\
    field_extension (k:A ring,l') (j o h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
    MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> (j:B->C) y IN ring_carrier l'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `m:(C#num)ring`;
                 `(j:B->C) o (h:A->B)`; `i:C->C#num`; `w:C->bool`]
    CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C#num->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~((u:C#num->bool) IN s)` ASSUME_TAC THENL
   [REMOVE_THEN "notin" (MP_TAC o SPEC `u:C#num->bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l' ==> ((i:C->C#num) y IN u <=> y IN w)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `w:C->bool`)) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier l /\ ((i:C->C#num) o (j:B->C)) y IN u} = v`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "gal" (MP_TAC o SPEC `u:C#num->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM o_ASSOC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `m:(C#num)ring`;
                 `h:A->B`; `j:B->C`; `i:C->C#num`; `v:B->bool`; `w:C->bool`;
                 `u:C#num->bool`] CURVE_RAMIFICATION_INDEX_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SYM) THEN SIMP_TAC[MULT_EQ_1]);;
