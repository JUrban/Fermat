(* ========================================================================= *)
(* The trace of differentials along a finite separable extension of function *)
(* fields. curve_differential_trace is the trace of a Kahler differential of *)
(* l' along j : l -> l', computed at any separating transcendental t of l    *)
(* over k; then its compatibility with scalars and pullbacks, its value when *)
(* the extension is not finite separable, its l-linearity, the pullback      *)
(* along an isomorphism, the swap of pullback and trace,                     *)
(* CURVE_DIFFERENTIAL_TRACE_IS_TRACE_DIFF and the swap of the Kahler residue *)
(* sum with the trace. Helpers used once are INDENTED local lets of the      *)
(* proves; the two helpers                                                   *)
(* SEPARABLE_EXTENSION_SUBFIELD_GENERATED_INSERT_IMAGE and                   *)
(* KAHLER_PULLBACK_SMUL_D_TWIST are top-level.                               *)
(*                                                                           *)
(* CURVE_KAHLER_RESIDUE_SUM_TRACE_SWAP has perfect_field k as the FIRST      *)
(* conjunct of its antecedent: curve_kahler_coeff is linear at a uniformizer *)
(* only when the differential of the uniformizer is nonzero, which can fail  *)
(* over an imperfect field (k = F_p(s), the place of t^p - s, where          *)
(* d(uniformizer) = 0).                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 10 theorems of this file are kept.   *)

needs "FLT/curvepullbackdiff.ml";;
needs "FLT/curvekahlerrr.ml";;
needs "FLT/curvekummer.ml";;
needs "FLT/curvehurwitz.ml";;

let curve_differential_trace = new_definition
 `curve_differential_trace (k:A ring,l:B ring,l':C ring) (h:A->B) (j:B->C)
                           (om:(C->C)->bool) =
        if finite_extension (l,l') j /\ separable_extension (l,l') j /\
           (?t. transcendental_over (k,l) h t /\
                finite_extension
                 (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                 I /\
                separable_extension
                 (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                 I)
        then @om0. !t. transcendental_over (k,l) h t /\
                       finite_extension
                        (subfield_generated l
                          (t INSERT IMAGE h (ring_carrier k)),l) I /\
                       separable_extension
                        (subfield_generated l
                          (t INSERT IMAGE h (ring_carrier k)),l) I
                       ==> om0 =
                           SND(kahler_module (k,l) h)
                            (algebra_trace (l,l') j
                              (curve_kahler_coeff (k,l') (j o h) (j t) om))
                            (kahler_d (k,l) h t)
        else group_id(FST(kahler_module (k,l) h))`;;

(* Helper: a separable k(t) <= l gives a separable k(j t) <= l' *)
let SEPARABLE_EXTENSION_SUBFIELD_GENERATED_INSERT_IMAGE = prove
 (`!k l l' (h:A->B) (j:B->C) t.
     field_extension (k,l) h /\ field_extension (l,l') j /\
     separable_extension (l,l') j /\ t IN ring_carrier l /\
     separable_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I
     ==> separable_extension
          (subfield_generated l' (j t INSERT IMAGE (j o h) (ring_carrier k)),
           l') I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring) /\
                ring_monomorphism (l,l') (j:B->C)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l'
      ((j:B->C) t INSERT IMAGE (j o (h:A->B)) (ring_carrier k))) =
    IMAGE j (ring_carrier(subfield_generated l
      (t INSERT IMAGE h (ring_carrier k))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 IMAGE_CLAUSES)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; INSERT_SUBSET;
                 FIELD_EXTENSION_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension
     (subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
      l':C ring) (j:B->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `j:B->C`;
      `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `l':C ring`] SEPARABLE_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `I:C->C`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated l'
      ((j:B->C) t INSERT IMAGE (j o (h:A->B)) (ring_carrier k))`;
    `l':C ring`] SEPARABLE_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`;
      `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l':C ring`;
      `ring_carrier(subfield_generated l'
         ((j:B->C) t INSERT IMAGE (j o (h:A->B)) (ring_carrier k)))`]
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_FROM_SUBFIELD_GENERATED; SUBSET_REFL];
    SIMP_TAC[]]);;

let CURVE_DIFFERENTIAL_TRACE_SEPARATING =
  let indep_lemma = prove
   (`!k l l' (h:A->B) (j:B->C) t1 t2 om.
       field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
       field_extension (l,l') j /\ separable_extension (l,l') j /\
       transcendental_over (k,l) h t1 /\
       separable_extension
        (subfield_generated l (t1 INSERT IMAGE h (ring_carrier k)),l) I /\
       transcendental_over (k,l) h t2 /\
       separable_extension
        (subfield_generated l (t2 INSERT IMAGE h (ring_carrier k)),l) I /\
       om IN group_carrier(FST(kahler_module (k,l') (j o h)))
       ==> SND(kahler_module (k,l) h)
            (algebra_trace (l,l') j (curve_kahler_coeff (k,l') (j o h) (j t1)
              om))
            (kahler_d (k,l) h t1) =
           SND(kahler_module (k,l) h)
            (algebra_trace (l,l') j (curve_kahler_coeff (k,l') (j o h) (j t2)
              om))
            (kahler_d (k,l) h t2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(t1:B) IN ring_carrier l /\ (t2:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) (j:B->C)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l'`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(l:B ring,l':C ring) (j:B->C)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t1:B`]
      TRANSCENDENTAL_OVER_FIELD_EXTENSION_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t2:B`]
      TRANSCENDENTAL_OVER_FIELD_EXTENSION_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t1:B`]
      SEPARABLE_EXTENSION_SUBFIELD_GENERATED_INSERT_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t2:B`]
      SEPARABLE_EXTENSION_SUBFIELD_GENERATED_INSERT_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t2:B`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `kahler_d (k:A ring,l:B ring) (h:A->B) t1`) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN
    ABBREV_TAC
     `u = curve_kahler_coeff (k:A ring,l:B ring) (h:A->B) t2 (kahler_d (k,l) h
       t1)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `kahler_d (k,l') ((j:B->C) o (h:A->B)) (j t1) =
      SND(kahler_module (k,l') (j o h)) (j(u:B))
       (kahler_d (k,l') (j o h) (j t2))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(j:B->C)(ring_1 l) = ring_1 l'` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `ring_1 l:B`; `t1:B`] KAHLER_PULLBACK_SMUL_D) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `u:B`; `t2:B`] KAHLER_PULLBACK_SMUL_D) THEN
      ASM_SIMP_TAC[RING_1; KAHLER_D_IN_CARRIER; KAHLER_MODULE_SMUL_1;
                   RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C)
      t2`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C)
      t1`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `om:(C->C)->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `c1 = curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B)) (j t1) om` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
    SUBGOAL_THEN
     `curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B)) (j t2)
       (SND(kahler_module (k,l') (j o h)) (c1:C)
         (SND(kahler_module (k,l') (j o h)) (j(u:B))
           (kahler_d (k,l') (j o h) (j t2)))) =
      ring_mul l' c1 (j u)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM KAHLER_MODULE_MUL_SMUL; KAHLER_D_IN_CARRIER; RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `algebra_trace (l,l') (j:B->C) (ring_mul l' (c1:C) (j(u:B))) =
      ring_mul l (algebra_trace (l,l') j c1) u` SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_mul l' (c1:C) ((j:B->C) u) = ring_mul l' (j u) c1`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[ALGEBRA_TRACE_SCALAR] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[KAHLER_MODULE_MUL_SMUL; ALGEBRA_TRACE_NORM_IN_CARRIER;
                 KAHLER_D_IN_CARRIER]) in
  prove
   (`!k l l' (h:A->B) (j:B->C) t om.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        ring_homomorphism (l,l') j /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        om IN group_carrier(FST(kahler_module (k,l') (j o h)))
        ==> curve_differential_trace (k,l,l') h j om =
            SND(kahler_module (k,l) h)
             (algebra_trace (l,l') j
               (curve_kahler_coeff (k,l') (j o h) (j t) om))
             (kahler_d (k,l) h t)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (j:B->C)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    REWRITE_TAC[curve_differential_trace] THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `om0:(B->B)->bool` THEN
    BETA_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `t':B` THEN STRIP_TAC THEN
      MATCH_MP_TAC indep_lemma THEN ASM_REWRITE_TAC[]]);;

let CURVE_DIFFERENTIAL_TRACE_SMUL_PULLBACK =
  prove
   (`!k l l' (h:A->B) (j:B->C) u om.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        ring_homomorphism (l,l') j /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        (?t. transcendental_over (k,l) h t /\
             finite_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I /\
             separable_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        u IN ring_carrier l' /\ om IN group_carrier(FST(kahler_module (k,l) h))
        ==> curve_differential_trace (k,l,l') h j
             (SND(kahler_module (k,l') (j o h)) u
               (kahler_lift (k,l) h
                (FST(kahler_module (k,l') (j o h)),
                 \a y. SND(kahler_module (k,l') (j o h)) (j a) y)
                (\z. kahler_d (k,l') (j o h) (j z)) om)) =
            SND(kahler_module (k,l) h) (algebra_trace (l,l') j u) om`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (j:B->C)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l'`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(l:B ring,l':C ring) (j:B->C)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t:B`]
      TRANSCENDENTAL_OVER_FIELD_EXTENSION_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t:B`]
      SEPARABLE_EXTENSION_SUBFIELD_GENERATED_INSERT_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C) t`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `om:(B->B)->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `g = curve_kahler_coeff (k:A ring,l:B ring) (h:A->B) t om` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
    ASM_SIMP_TAC[KAHLER_PULLBACK_SMUL_D] THEN
    ASM_SIMP_TAC[GSYM KAHLER_MODULE_MUL_SMUL; KAHLER_D_IN_CARRIER;
                 ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t:B`;
      `SND(kahler_module (k,l') ((j:B->C) o (h:A->B)))
         (ring_mul l' (u:C) (j(g:B))) (kahler_d (k,l') (j o h) (j(t:B)))`]
      CURVE_DIFFERENTIAL_TRACE_SEPARATING) THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL; KAHLER_D_IN_CARRIER; RING_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `ring_mul l' (u:C) ((j:B->C) g) = ring_mul l' (j g) u`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_SCALAR] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let CURVE_DIFFERENTIAL_TRACE_NOT_SEPARABLE =
  prove
   (`!k l l' (h:A->B) (j:B->C) om.
        ~(finite_extension (l,l') j /\ separable_extension (l,l') j)
        ==> curve_differential_trace (k,l,l') h j om =
            group_id(FST(kahler_module (k,l) h))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[curve_differential_trace]);;

let CURVE_DIFFERENTIAL_TRACE_HOMOMORPHISM =
  let lin_lemma = prove
   (`!k l (h:A->B) s.
       field_extension (k,l) h /\ transcendental_over (k,l) h s /\
       separable_extension
        (subfield_generated l (s INSERT IMAGE h (ring_carrier k)),l) I
       ==> (!x y. x IN group_carrier(FST(kahler_module (k,l) h)) /\
                  y IN group_carrier(FST(kahler_module (k,l) h))
                  ==> curve_kahler_coeff (k,l) h s
                       (group_mul (FST(kahler_module (k,l) h)) x y) =
                      ring_add l (curve_kahler_coeff (k,l) h s x)
                                 (curve_kahler_coeff (k,l) h s y)) /\
           (!a x. a IN ring_carrier l /\
                  x IN group_carrier(FST(kahler_module (k,l) h))
                  ==> curve_kahler_coeff (k,l) h s
                       (SND(kahler_module (k,l) h) a x) =
                      ring_mul l a (curve_kahler_coeff (k,l) h s x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN
       `group_mul (FST(kahler_module (k,l) (h:A->B))) x y =
        SND(kahler_module (k,l) h)
         (ring_add l (curve_kahler_coeff (k,l) h (s:B) x)
                     (curve_kahler_coeff (k,l) h s y))
         (kahler_d (k,l) h s)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[KAHLER_MODULE_ADD_SMUL; KAHLER_D_IN_CARRIER];
        ASM_SIMP_TAC[RING_ADD]];
      SUBGOAL_THEN
       `SND(kahler_module (k,l) (h:A->B)) a x =
        SND(kahler_module (k,l) h)
         (ring_mul l a (curve_kahler_coeff (k,l) h (s:B) x))
         (kahler_d (k,l) h s)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[KAHLER_MODULE_MUL_SMUL; KAHLER_D_IN_CARRIER];
        ASM_SIMP_TAC[RING_MUL]]]) in
  prove
   (`!k l l' (h:A->B) (j:B->C).
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        ring_homomorphism (l,l') j /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        (?t. transcendental_over (k,l) h t /\
             finite_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I /\
             separable_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I)
        ==> module_homomorphism l
             ((FST(kahler_module (k,l') (j o h)),
               \a y. SND(kahler_module (k,l') (j o h)) (j a) y),
              kahler_module (k,l) h)
             (curve_differential_trace (k,l,l') h j)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (j:B->C)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l'`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(l:B ring,l':C ring) (j:B->C)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t:B`]
      TRANSCENDENTAL_OVER_FIELD_EXTENSION_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
      `t:B`]
      SEPARABLE_EXTENSION_SUBFIELD_GENERATED_INSERT_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C) t`]
      lin_lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C) t`]
      CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `!om. om IN group_carrier(FST(kahler_module (k,l') ((j:B->C) o (h:A->B))))
           ==> curve_differential_trace (k,l,l') h j om =
               SND(kahler_module (k,l) h)
                (algebra_trace (l,l') j
                  (curve_kahler_coeff (k,l') (j o h) (j(t:B)) om))
                (kahler_d (k,l) h t)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_DIFFERENTIAL_TRACE_SEPARATING
       THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBST1_TAC(ISPEC `kahler_module (k:A ring,l:B ring) (h:A->B)` (GSYM PAIR))
      THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
      FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[GROUP_MUL; KAHLER_MODULE_SMUL; KAHLER_D_IN_CARRIER;
                 ALGEBRA_TRACE_NORM_IN_CARRIER; ALGEBRA_TRACE_ADD;
                 ALGEBRA_TRACE_SCALAR; KAHLER_MODULE_ADD_SMUL;
                 KAHLER_MODULE_MUL_SMUL]);;

(* Helper: the Kahler lift along th of g dt is th(g) d(th t) *)
let KAHLER_PULLBACK_SMUL_D_TWIST = prove
 (`!k l l0 (h:A->B) (h0:A->D) (th:B->D) g t.
        field_extension (k,l) h /\ ring_homomorphism (l,l0) th /\
        (!x. x IN ring_carrier k ==> th(h x) = h0 x) /\
        g IN ring_carrier l /\ t IN ring_carrier l
        ==> kahler_lift (k,l) h
             (FST(kahler_module (k,l0) h0),
              \a y. SND(kahler_module (k,l0) h0) (th a) y)
             (\z. kahler_d (k,l0) h0 (th z))
             (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)) =
            SND(kahler_module (k,l0) h0) (th g) (kahler_d (k,l0) h0 (th t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `l0:D ring`; `(th:B->D) o (h:A->B)`;
                 `h0:A->D`] KAHLER_MODULE_BASE_IMAGE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f:A->D) x = f' x) ==> IMAGE f s = IMAGE f' s`) THEN
    ASM_REWRITE_TAC[o_THM];
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
  MATCH_MP_TAC KAHLER_PULLBACK_SMUL_D THEN ASM_REWRITE_TAC[]);;
