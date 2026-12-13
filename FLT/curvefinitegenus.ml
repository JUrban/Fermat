(* ========================================================================= *)
(* The genus of a curve over a finite field does not change over an          *)
(* algebraically closed field, with no new constant. For k finite, k'        *)
(* algebraically closed (no map from k to k' is given), l' = k'(l) a curve   *)
(* over k', constants k for l and a k'-endomorphism fr of l' acting as x |-> *)
(* x^q on l, the genus of l' over k' is the genus of l over k.               *)
(*                                                                           *)
(* Route: CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP gives i : k -> k' with j o h *)
(* = h' o i, and k is perfect (FINITE_FIELD_IMP_PERFECT). In an algebraic    *)
(* closure L of l' (ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH, at type D#num, with  *)
(* left inverses of the embeddings) the algebraic closure k1 of k and l1 =   *)
(* k1(l) satisfy every hypothesis of CURVE_BASE_CHANGE_GENUS_EQ for (k1,l1)  *)
(* -> (k',l') (CURVE_BASE_CHANGE_ALGEBRAIC_CLOSURE_SETTING), so g(l') =      *)
(* g(l1). CURVE_BASE_CHANGE_CONSTANTS and CURVE_BASE_CHANGE_FIELDS make k1   *)
(* algebraic, hence separable, over k and l1 algebraic over l, so l1 = l[k1] *)
(* (SUBRING_EQ_SUBFIELD_GENERATED, FIELD_ALGEBRAIC_EXTENSION,                *)
(* SUBFIELD_GENERATED_IDEMPOT); with constants k                             *)
(* (CURVE_CONSTANTS_BASE_ALGEBRAIC),                                         *)
(* CURVE_CONSTANT_EXTENSION_GENUS_SEPARABLE gives g(l1) = g(l).              *)
(*                                                                           *)
(* The fields k, k', l, l' come with homomorphisms h, h', j; a               *)
(* k'-endomorphism is a ring homomorphism fr with fr(h' c) = h' c. The three *)
(* hypotheses on fr are not used (the proof drops them at the start); with   *)
(* the other hypotheses (curve_over (k,l) h aside) they imply constants k    *)
(* (CURVE_FROBENIUS_CONSTANTS_ARE_BASE).                                     *)
(* ========================================================================= *)

needs "FLT/curvefrobfixed.ml";;
needs "FLT/curveconstgenus.ml";;

let CURVE_FINITE_BASE_CHANGE_GENUS_ALGCLOSED = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> fr (j x) =
                 j (ring_pow l x (CARD (ring_carrier k)))) /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
        ==> curve_genus (k',l') h' = curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term ((=) `fr:D->D`)) (concl th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`]
    CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_FIELD_IMP_PERFECT THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l':D ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(D#num)ring` (X_CHOOSE_THEN `J:D->D#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(?j1:D#num->D. !y. y IN ring_carrier l' ==> j1((J:D->D#num) y) = y) /\
    (?i1:D#num->C. !c. c IN ring_carrier k'
                       ==> i1((J:D->D#num)((h':C->D) c)) = c)`
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC `j1:D#num->D`) (X_CHOOSE_TAC `i1:D#num->C`))
  THENL
   [SUBGOAL_THEN
     `ring_monomorphism (l',L) (J:D->D#num) /\
      ring_monomorphism (k',l') (h':C->D)`
    MP_TAC THENL
     [ASM_SMT_TAC[field_extension; ALGEBRAIC_IMP_FIELD_EXTENSION];
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INJECTIVE_ON_LEFT_INVERSE] THEN ASM_SMT_TAC[];
      MP_TAC(ISPECL [`(J:D->D#num) o (h':C->D)`; `ring_carrier (k':C ring)`]
        INJECTIVE_ON_LEFT_INVERSE) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  ABBREV_TAC
   `k1 = subfield_generated (L:(D#num)ring)
          {z | algebraic_over (k,L) (((J:D->D#num) o (j:B->D)) o (h:A->B)) z}`
  THEN
  ABBREV_TAC
   `l1 = subfield_generated (L:(D#num)ring)
          (IMAGE ((J:D->D#num) o (j:B->D)) (ring_carrier l) UNION
           {z | algebraic_over (k,L) (((J:D->D#num) o (j:B->D)) o (h:A->B))
                 z})` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `L:(D#num)ring`;
                 `J:D->D#num`; `(J:D->D#num) o (j:B->D)`; `k1:(D#num)ring`;
                 `l1:(D#num)ring`; `i1:D#num->C`; `j1:D#num->D`]
    CURVE_BASE_CHANGE_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k1:(D#num)ring`; `l1:(D#num)ring`; `k':C ring`; `l':D ring`;
                 `I:D#num->D#num`; `h':C->D`; `i1:D#num->C`; `j1:D#num->D`]
    CURVE_BASE_CHANGE_GENUS_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:(D#num)ring`;
                 `(J:D->D#num) o (j:B->D)`; `k1:(D#num)ring`; `l1:(D#num)ring`]
    CURVE_BASE_CHANGE_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:(D#num)ring`;
                 `(J:D->D#num) o (j:B->D)`; `k1:(D#num)ring`; `l1:(D#num)ring`]
    CURVE_BASE_CHANGE_FIELDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (l1:(D#num)ring)
     (IMAGE ((J:D->D#num) o (j:B->D)) (ring_carrier l) UNION
      IMAGE (I:D#num->D#num) (ring_carrier k1)) = l1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l1:(D#num)ring`;
                   `IMAGE ((J:D->D#num) o (j:B->D)) (ring_carrier l) UNION
                    IMAGE (I:D#num->D#num) (ring_carrier k1)`]
      SUBRING_EQ_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(ISPECL [`(J:D->D#num) o (j:B->D)`; `l:B ring`;
                           `l1:(D#num)ring`] FIELD_ALGEBRAIC_EXTENSION) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; I_THM] THEN
      X_GEN_TAC `z:D#num` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `algebraic_extension (l,l1) ((J:D->D#num) o (j:B->D))` THEN
      REWRITE_TAC[algebraic_extension] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      UNDISCH_TAC `ring_carrier (k1:(D#num)ring) SUBSET ring_carrier l1` THEN
      UNDISCH_TAC `(z:D#num) IN ring_carrier k1` THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IMAGE_I] THEN
    UNDISCH_TAC
     `ring_carrier (k1:(D#num)ring) =
      {z | algebraic_over (k,L) (((J:D->D#num) o (j:B->D)) o (h:A->B)) z}` THEN
    DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "l1" THEN REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension (k,k1) (((J:D->D#num) o (j:B->D)) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. algebraic_over (k,l) (h:A->B) y ==> y IN IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`]
      CURVE_CONSTANTS_BASE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k1:(D#num)ring`; `l1:(D#num)ring`;
                 `h:A->B`; `I:D#num->D#num`;
                 `((J:D->D#num) o (j:B->D)) o (h:A->B)`;
                 `(J:D->D#num) o (j:B->D)`]
    CURVE_CONSTANT_EXTENSION_GENUS_SEPARABLE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[I_THM; o_THM]);;
