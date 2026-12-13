(* ========================================================================= *)
(* For a correspondence (phi,psi) from the function field l of a curve over  *)
(* an algebraically closed field k of characteristic 0 to the function field *)
(* l' of another curve, the trace along phi of the pullback along psi of a   *)
(* regular differential of l is regular (CURVE_CORRESPONDENCE_DIFF_REGULAR). *)
(* Helpers: CURVE_FINITE_ALONG_TRANSCENDENTAL_FINITE and                     *)
(* CURVE_DIFFERENTIAL_TRACE_REGULAR (place by place at the uniformizer by    *)
(* CURVE_DIFFERENTIAL_TRACE_SEPARATING and                                   *)
(* CURVE_TRACE_DIFFERENTIAL_REGULAR). Helpers used once are local lets.      *)
(* ========================================================================= *)

needs "FLT/curvedifftrace.ml";;
needs "FLT/curveresthm.ml";;

let CURVE_FINITE_ALONG_TRANSCENDENTAL_FINITE = prove
 (`!k l l' (h:A->B) (j:B->C) x.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> transcendental_over (k,l') (j o h) (j x) /\
            finite_extension
             (subfield_generated l' (j x INSERT IMAGE (j o h) (ring_carrier k)),
              l') I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `x:B`] TRANSCENDENTAL_OVER_FIELD_EXTENSION_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = (x:B) INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
  SUBGOAL_THEN `(j:B->C) x INSERT IMAGE (j o (h:A->B)) (ring_carrier k) =
    IMAGE j s`
  SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IMAGE_CLAUSES; IMAGE_o]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[INSERT_SUBSET] THEN
    ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER; FIELD_EXTENSION_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (subfield_generated l s,l) (I:B->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(subfield_generated l (s:B->bool)) /\ field (l':C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `s:B->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field_extension (subfield_generated l s,l') (j:B->C)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `field_extension (subfield_generated l s,l') ((j:B->C) o (I:B->B))`
     (fun th -> REWRITE_TAC[REWRITE_RULE[I_O_ID] th]) THEN
    ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `subfield_generated l (s:B->bool)`;
                 `subfield_generated l' (IMAGE (j:B->C) s)`; `l':C ring`]
    FINITE_EXTENSION_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`I:B->B`; `j:B->C`; `subfield_generated l (s:B->bool)`;
                 `l:B ring`; `l':C ring`] FINITE_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[I_O_ID]);;

let CURVE_DIFFERENTIAL_TRACE_REGULAR =
  let mh_lemma = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (f:B->C).
       module_homomorphism (r:A ring) (M,N) f
       ==> !x. x IN group_carrier(FST M) ==> f x IN group_carrier(FST N)`,
    REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]) in
  prove
 (`!k l l' (h:A->B) (j:B->C) om.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_extension (k,l') (j o h) /\
        curve_over (k,l') (j o h) /\
        om IN
         {z | z IN group_carrier(FST(kahler_module (k,l') (j o h))) /\
              !w. curve_place (k,l') (j o h) w
                  ==> ?f. f IN w /\
                          z = SND(kahler_module (k,l') (j o h)) f
                               (kahler_d (k,l') (j o h)
                                 (curve_uniformizer l' w))}
        ==> curve_differential_trace (k,l,l') h j om IN
             {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
                  !v. curve_place (k,l) h v
                      ==> ?f. f IN v /\
                              z = SND(kahler_module (k,l) h) f
                                   (kahler_d (k,l) h
                                     (curve_uniformizer l v))}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
    CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y0:C` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC
   `finite_extension (l:B ring,l':C ring) j /\ separable_extension (l,l') j`
  THENL
  [POP_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
   ASM_SIMP_TAC[CURVE_DIFFERENTIAL_TRACE_NOT_SEPARABLE; GROUP_ID] THEN
   X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN EXISTS_TAC `ring_0 l:B` THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
     CURVE_PLACE_KAHLER_BASICS) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[IN_SUBRING_0; KAHLER_MODULE_SMUL_0]] THEN
  SUBGOAL_THEN `field_extension (l:B ring,l':C ring) j /\
                ring_homomorphism (l,l') j` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> transcendental_over (k,l) h (curve_uniformizer l v) /\
            finite_extension (subfield_generated l
              (curve_uniformizer l v INSERT IMAGE h (ring_carrier k)),l) I /\
            separable_extension (subfield_generated l
              (curve_uniformizer l v INSERT IMAGE h (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x0:B`; `v:B->bool`;
                   `curve_uniformizer l (v:B->bool)`]
      CURVE_ORD_ONE_SEPARATING) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_OVER_FINITE_TRANSCENDENTAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> curve_differential_trace (k,l,l') h (j:B->C) om =
            SND (kahler_module (k,l) h)
             (algebra_trace (l,l') j
               (curve_kahler_coeff (k,l') (j o h)
                 (j (curve_uniformizer l v)) om))
             (kahler_d (k,l) h (curve_uniformizer l v))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_DIFFERENTIAL_TRACE_SEPARATING THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x1:B` STRIP_ASSUME_TAC)
      THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x1:B`]
      CURVE_PLACE_POLE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`]
      CURVE_DIFFERENTIAL_TRACE_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `curve_uniformizer l (v1:B->bool)` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP mh_lemma) THEN ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  EXISTS_TAC `algebra_trace (l,l') (j:B->C)
    (curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B))
      (j (curve_uniformizer l (v:B->bool))) om)` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
    `v:B->bool`; `curve_uniformizer l (v:B->bool)`;
    `curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B))
      (j (curve_uniformizer l (v:B->bool))) om`]
    CURVE_TRACE_DIFFERENTIAL_REGULAR) THEN
  ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SND (kahler_module (k,l') ((j:B->C) o (h:A->B)))
     (curve_kahler_coeff (k,l') (j o h) (j (curve_uniformizer l (v:B->bool)))
       om)
     (kahler_d (k,l') (j o h) (j (curve_uniformizer l v))) = om`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `(j:B->C) (curve_uniformizer l (v:B->bool))`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                       `j:B->C`; `curve_uniformizer l (v:B->bool)`]
          CURVE_FINITE_ALONG_TRANSCENDENTAL_FINITE) THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                       `j:B->C`; `curve_uniformizer l (v:B->bool)`]
          SEPARABLE_EXTENSION_SUBFIELD_GENERATED_INSERT_IMAGE) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1 th])];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_KAHLER_BASICS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `y0:C`;
    `w:C->bool`; `curve_uniformizer l' (w:C->bool)`; `f:C`]
    CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let CURVE_CORRESPONDENCE_DIFF_REGULAR = prove
 (`!k l l' (h:A->B) (phi:B->C) (psi:B->C) om.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ field_extension (k,l') (phi o h) /\
        curve_over (k,l) h /\ curve_over (k,l') (phi o h) /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) /\
        algebraic_extension (l,l') phi /\ algebraic_extension (l,l') psi /\
        (!c. c IN ring_carrier k ==> psi(h c) = phi(h c)) /\
        finite_extension (l,l') psi /\
        om IN
         {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
              !v. curve_place (k,l) h v
                  ==> ?f. f IN v /\
                          z = SND(kahler_module (k,l) h) f
                               (kahler_d (k,l) h (curve_uniformizer l v))}
        ==> curve_differential_trace (k,l,l') h phi
             (kahler_lift (k,l) h
               (FST(kahler_module (k,l') (phi o h)),
                \a y. SND(kahler_module (k,l') (phi o h)) (psi a) y)
               (\z. kahler_d (k,l') (phi o h) (psi z)) om) IN
             {z | z IN group_carrier(FST(kahler_module (k,l) h)) /\
                  !v. curve_place (k,l) h v
                      ==> ?f. f IN v /\
                              z = SND(kahler_module (k,l) h) f
                                   (kahler_d (k,l) h
                                     (curve_uniformizer l v))}`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
    `f1:B->C`; `psi:B->C`] THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
    ASM_SMT_TAC[transcendental_over];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `finite_extension (l:B ring,l':C ring) f1 /\
    separable_extension (l,l') f1`
  THENL
  [POP_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
   ASM_SIMP_TAC[CURVE_DIFFERENTIAL_TRACE_NOT_SEPARABLE; IN_ELIM_THM;
                GROUP_ID] THEN
   X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN EXISTS_TAC `ring_0 l:B` THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
     CURVE_PLACE_KAHLER_BASICS) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[IN_SUBRING_0; KAHLER_MODULE_SMUL_0]] THEN
  MATCH_MP_TAC CURVE_DIFFERENTIAL_TRACE_REGULAR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
   [MATCH_MP_TAC FINITELY_GENERATED_EXTENSION_TRANS THEN
    EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((psi:B->C) o (h:A->B)) (ring_carrier k) =
    IMAGE ((f1:B->C) o h) (ring_carrier k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                 `psi:B->C`; `x:B`] CURVE_FINITE_ALONG_TRANSCENDENTAL_FINITE)
                   THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PULLBACK_DIFF_REGULAR_GEN THEN
  EXISTS_TAC `(psi:B->C) x` THEN
  ASM_REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[transcendental_over]);;
