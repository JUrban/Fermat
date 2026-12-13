(* ========================================================================= *)
(* The genus of tame covers and of Kummer covers of curves, with no new      *)
(* constant: five theorems. CURVE_GENUS_RIEMANN_HURWITZ_TAME is the          *)
(* Riemann-Hurwitz formula for a finite separable tame extension;            *)
(* CURVE_GENUS_KUMMER_UNRAMIFIED and CURVE_GENUS_KUMMER_UNRAMIFIED_CHAR0     *)
(* give g' - 1 = n (g - 1) for an unramified Kummer cover;                   *)
(* CURVE_GENUS_KUMMER_LOWER_BOUND is the lower bound for the genus of a      *)
(* Kummer cover; CURVE_GENUS_POW_EQ_X_SUB_X_POW computes the genus of the    *)
(* cover c^n = x - x^q of the projective line in characteristic q.           *)
(*                                                                           *)
(* Local copy (an INDENTED local let, no new top-level name): iag1kg_tower   *)
(* in CURVE_GENUS_RIEMANN_HURWITZ_TAME, CURVE_GENUS_KUMMER_UNRAMIFIED,       *)
(* CURVE_GENUS_KUMMER_LOWER_BOUND and CURVE_GENUS_POW_EQ_X_SUB_X_POW is a    *)
(* copy of TRANSCENDENTAL_FINITE_EXTENSION_TOWER (FLT/curveweilpair.ml,      *)
(* outside the needs closure). FIELD_POW_FIXED_ROOTS_HAS_SIZE is used from   *)
(* FLT/curvefrobendo.ml (needs line), not copied. All other helpers are      *)
(* INDENTED local lets of the theorems.                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

needs "FLT/curvepullbackdiff.ml";;
needs "FLT/curvekahlerrr.ml";;
needs "FLT/curvekummer.ml";;
needs "FLT/curvehurwitz.ml";;
needs "FLT/curvekummergcd.ml";;
needs "FLT/curvefrobendo.ml";;

let CURVE_GENUS_RIEMANN_HURWITZ_TAME =
  let iag1kg_tower = prove
   (`!k l l' (h:A->B) (j:B->C) z.
          field_extension (k,l) h /\ finite_extension (l,l') j /\
          z IN ring_carrier l /\ transcendental_over (k,l) h z /\
          finite_extension
           (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l) I
          ==> j z IN ring_carrier l' /\
              transcendental_over (k,l') (j o h) (j z) /\
              finite_extension
               (subfield_generated l' (j z INSERT IMAGE (j o h) (ring_carrier
                 k)),
                l') I`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (j:B->C)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field (l:B ring) /\ field (l':C ring) /\
      ring_monomorphism(k:A ring,l) (h:A->B) /\ ring_monomorphism(l,l')
        (j:B->C)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k:A ring,l:B ring) (h:A->B) /\
      ring_homomorphism(l,l') (j:B->C)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l'`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(l:B ring,l':C ring) (j:B->C)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[transcendental_over] THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `l':C ring`;
                     `z:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[transcendental_over];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated l'
        ((j:B->C) z INSERT IMAGE (j o (h:A->B)) (ring_carrier k))) =
      IMAGE j (ring_carrier(subfield_generated l
        (z INSERT IMAGE h (ring_carrier k))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_o] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 IMAGE_CLAUSES)] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; INSERT_SUBSET] THEN
      ASM_SMT_TAC[ring_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
        l':C ring) (j:B->C)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `j:B->C`;
        `subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `l':C ring`] FINITE_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`j:B->C`; `I:C->C`;
      `subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated l'
        ((j:B->C) z INSERT IMAGE (j o (h:A->B)) (ring_carrier k))`;
      `l':C ring`] FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; IMAGE_I;
                 FIELD_EXTENSION_SUBFIELD_GENERATED]) in
  let iag1kg_ff_basic = prove
   (`!k l (h:A->B) x.
       algebraically_closed_field k /\ field_extension (k,l) h /\
       x IN ring_carrier l /\ transcendental_over (k,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
       ==> perfect_field k /\ curve_over (k,l) h /\
           finitely_generated_extension (k,l) h /\
           (!w. curve_place (k,l) h w
                ==> module_span l (kahler_module (k,l) h)
                     {kahler_d (k,l) h (curve_uniformizer l w)} =
                    group_carrier (FST (kahler_module (k,l) h))) /\
           curve_has_canonical_divisor (k,l) h /\
           (!w u. curve_place (k,l) h w /\ u IN ring_carrier l /\
                  ~(u = ring_0 l) /\ curve_ord l w u = &0
                  ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                        (kahler_d (k,l) h u) = ring_0 l \/
                      &0 <= curve_ord l w
                             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                               (kahler_d (k,l) h u))) /\
           (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `perfect_field (k:A ring) /\ curve_over (k,l) (h:A->B) /\
      finitely_generated_extension (k,l) h`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_OVER_ALGCLOSED_TRANSCENDENTAL THEN
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w
          ==> module_span l (kahler_module (k,l) h)
               {kahler_d (k,l) h (curve_uniformizer l w)} =
              group_carrier (FST (kahler_module (k,l) h))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_DCOORD_GENERATES THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CURVE_LOCAL_UNIT_DERIVATIVE_REGULAR THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]) in
  let iag1kg_ff_canonical = prove
   (`!k l (h:A->B) x.
       algebraically_closed_field k /\ field_extension (k,l) h /\
       x IN ring_carrier l /\ transcendental_over (k,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
       ==> (?om. om IN group_carrier (FST (kahler_module (k,l) h)) /\
                 ~(om = group_id (FST (kahler_module (k,l) h)))) /\
           (!om c. om IN group_carrier (FST (kahler_module (k,l) h)) /\
                   ~(om = group_id (FST (kahler_module (k,l) h))) /\
                   c IN group_carrier
                         (free_abelian_group {w | curve_place (k,l) h w}) /\
                   (!w. curve_place (k,l) h w
                        ==> dest_frag c w =
                            curve_ord l w
                             (curve_kahler_coeff (k,l) h
                               (curve_uniformizer l w) om))
                   ==> curve_divisor_degree (k,l) h c =
                       &2 * &(curve_genus (k,l) h) - &2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] iag1kg_ff_basic) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_KAHLER_NONZERO_EXISTS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(group_carrier (FST (kahler_module (k,l) (h:A->B))) =
        {group_id (FST (kahler_module (k,l) h))})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_KAHLER_NONZERO_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_has_principal_divisors (k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w ==> ~(curve_place_degree (k,l) h w = 0)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_lspace (k,l) (h:A->B) frag_0 = IMAGE h (ring_carrier k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?t. transcendental_over (k,l) (h:A->B) t /\
          finite_extension
           (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
          separable_extension
           (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC FUNCTION_FIELD_SEPARATING THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
      CURVE_RIEMANN_ROCH_ALGCLOSED_CURVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_DEGREE_CANONICAL_OF_RIEMANN_ROCH)) THEN
    ASM_REWRITE_TAC[]) in
  let iag1kg_ring_of_num_eq_0 = prove
   (`!k l (h:A->B) n.
       field_extension (k,l) h
       ==> (ring_of_num l n = ring_0 l <=> ring_of_num k n = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_monomorphism (k,l) (h:A->B)` MP_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_OF_NUM; RING_0]) in
  prove
   (`!k l l' (h:A->B) (j:B->C) x.
          algebraically_closed_field k /\ field_extension (k,l) h /\
          field_extension (k,l') (j o h) /\
          x IN ring_carrier l /\ transcendental_over (k,l) h x /\
          finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          finite_extension (l,l') j /\ separable_extension (l,l') j /\
          (!w. curve_place (k,l') (j o h) w
               ==> ~(ring_of_num k
                      (ramification_index
                        (subring_generated l
                          {y | y IN ring_carrier l /\ j y IN w},
                         subring_generated l' w) j
                        {y | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
                     ring_0 k))
          ==> (&2:int) * &(curve_genus (k,l') (j o h)) - &2 =
              &(extension_degree (l,l') j) *
              (&2 * &(curve_genus (k,l) h) - &2) +
              isum {w | curve_place (k,l') (j o h) w}
               (\w. &(ramification_index
                       (subring_generated l
                         {y | y IN ring_carrier l /\ j y IN w},
                        subring_generated l' w) j
                       {y | y IN w /\
                            (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) - &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `x:B`] iag1kg_tower) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] iag1kg_ff_basic)
      THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C) x`]
      iag1kg_ff_basic) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      iag1kg_ff_canonical) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `om0:(B->B)->bool` STRIP_ASSUME_TAC o CONJUNCT1)
      THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
      iag1kg_ring_of_num_eq_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `algebraic_extension (l,l') (j:B->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_SMT_TAC[field_extension; FINITE_IMP_FIELD_EXTENSION];
      ALL_TAC] THEN
    SUBGOAL_THEN `?w0. curve_place (k,l') ((j:B->C) o (h:A->B)) w0`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_EXISTS_FUNCTION_FIELD THEN
      EXISTS_TAC `(j:B->C) x` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `om1 = kahler_lift (k,l) (h:A->B)
             (FST (kahler_module (k,l') ((j:B->C) o h)),
              (\a y. SND (kahler_module (k,l') (j o h)) (j a) y))
             (\z. kahler_d (k,l') (j o h) (j z)) om0` THEN
    SUBGOAL_THEN
     `~(om1 = group_id (FST (kahler_module (k,l') ((j:B->C) o (h:A->B)))))`
    ASSUME_TAC THENL
     [EXPAND_TAC "om1" THEN MATCH_MP_TAC CURVE_PULLBACK_DIFF_NONZERO_TAME THEN
      EXISTS_TAC `w0:C->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(om1:(C->C)->bool) IN
      group_carrier (FST (kahler_module (k,l') ((j:B->C) o (h:A->B))))`
    ASSUME_TAC THENL
     [EXPAND_TAC "om1" THEN MATCH_MP_TAC CURVE_PULLBACK_DIFF_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:A->B`; `l:B ring`]
      curve_has_canonical_divisor) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `om0:(B->B)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `(j:B->C) o (h:A->B)`; `l':C ring`]
      curve_has_canonical_divisor) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `om1:(C->C)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':(C->bool)frag` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      iag1kg_ff_canonical) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`om0:(B->B)->bool`; `c:(B->bool)frag`] o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C) x`]
      iag1kg_ff_canonical) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`om1:(C->C)->bool`; `c':(C->bool)frag`] o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `om0:(B->B)->bool`; `c:(B->bool)frag`; `c':(C->bool)frag`]
      CURVE_RIEMANN_HURWITZ_TAME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INT_MUL_RID]);;

let CURVE_GENUS_KUMMER_LOWER_BOUND =
  let iag1kg_ring_of_num_eq_0 = prove
   (`!k l (h:A->B) n.
       field_extension (k,l) h
       ==> (ring_of_num l n = ring_0 l <=> ring_of_num k n = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_monomorphism (k,l) (h:A->B)` MP_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_OF_NUM; RING_0]) in
  let iag1kg_ff_basic = prove
   (`!k l (h:A->B) x.
       algebraically_closed_field k /\ field_extension (k,l) h /\
       x IN ring_carrier l /\ transcendental_over (k,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
       ==> perfect_field k /\ curve_over (k,l) h /\
           finitely_generated_extension (k,l) h /\
           (!w. curve_place (k,l) h w
                ==> module_span l (kahler_module (k,l) h)
                     {kahler_d (k,l) h (curve_uniformizer l w)} =
                    group_carrier (FST (kahler_module (k,l) h))) /\
           curve_has_canonical_divisor (k,l) h /\
           (!w u. curve_place (k,l) h w /\ u IN ring_carrier l /\
                  ~(u = ring_0 l) /\ curve_ord l w u = &0
                  ==> curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                        (kahler_d (k,l) h u) = ring_0 l \/
                      &0 <= curve_ord l w
                             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                               (kahler_d (k,l) h u))) /\
           (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `perfect_field (k:A ring) /\ curve_over (k,l) (h:A->B) /\
      finitely_generated_extension (k,l) h`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_OVER_ALGCLOSED_TRANSCENDENTAL THEN
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w
          ==> module_span l (kahler_module (k,l) h)
               {kahler_d (k,l) h (curve_uniformizer l w)} =
              group_carrier (FST (kahler_module (k,l) h))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_DCOORD_GENERATES THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CURVE_LOCAL_UNIT_DERIVATIVE_REGULAR THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]) in
  let iag1kg_tower = prove
   (`!k l l' (h:A->B) (j:B->C) z.
          field_extension (k,l) h /\ finite_extension (l,l') j /\
          z IN ring_carrier l /\ transcendental_over (k,l) h z /\
          finite_extension
           (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l) I
          ==> j z IN ring_carrier l' /\
              transcendental_over (k,l') (j o h) (j z) /\
              finite_extension
               (subfield_generated l' (j z INSERT IMAGE (j o h) (ring_carrier
                 k)),
                l') I`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (j:B->C)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field (l:B ring) /\ field (l':C ring) /\
      ring_monomorphism(k:A ring,l) (h:A->B) /\ ring_monomorphism(l,l')
        (j:B->C)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k:A ring,l:B ring) (h:A->B) /\
      ring_homomorphism(l,l') (j:B->C)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l'`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(l:B ring,l':C ring) (j:B->C)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[transcendental_over] THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `l':C ring`;
                     `z:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[transcendental_over];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated l'
        ((j:B->C) z INSERT IMAGE (j o (h:A->B)) (ring_carrier k))) =
      IMAGE j (ring_carrier(subfield_generated l
        (z INSERT IMAGE h (ring_carrier k))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_o] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 IMAGE_CLAUSES)] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; INSERT_SUBSET] THEN
      ASM_SMT_TAC[ring_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
        l':C ring) (j:B->C)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `j:B->C`;
        `subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `l':C ring`] FINITE_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`j:B->C`; `I:C->C`;
      `subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated l'
        ((j:B->C) z INSERT IMAGE (j o (h:A->B)) (ring_carrier k))`;
      `l':C ring`] FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; IMAGE_I;
                 FIELD_EXTENSION_SUBFIELD_GENERATED]) in
  let iag1kg_c4_basic = prove
   (`!k l l' (h:A->B) (j:B->C) x n c.
       algebraically_closed_field k /\ field_extension (k,l) h /\
       field_extension (k,l') (j o h) /\
       x IN ring_carrier l /\ transcendental_over (k,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       ~(ring_of_num k n = ring_0 k) /\ c IN ring_carrier l /\
       splitting_extension (l,l') j
        (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l c)) /\
       extension_degree (l,l') j = n
       ==> ~(n = 0) /\ field k /\ field_extension (l,l') j /\
           finite_extension (l,l') j /\ ~(ring_of_num l n = ring_0 l)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l,l') (j:B->C) /\ finite_extension (l,l') j`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SPLITTING_IMP_FIELD_EXTENSION;
                    SPLITTING_IMP_FINITE_EXTENSION];
      ALL_TAC] THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_0]) THEN ASM_MESON_TAC[];
      ASM_SMT_TAC[iag1kg_ring_of_num_eq_0]]) in
  let iag1kg_isum_fibres_le = prove
   (`!(W:C->bool) (r:C->D) (s:D->bool) (t:D->bool) (f:C->int) (a:D->int).
       FINITE s /\ FINITE t /\
       (!v. v IN s UNION t ==> FINITE {w | w IN W /\ r w = v}) /\
       (!w. w IN W /\ ~(r w IN t) ==> f w = &0) /\
       (!w. w IN W ==> &0 <= f w) /\
       (!v. v IN s ==> isum {w | w IN W /\ r w = v} f = a v)
       ==> isum s a <= isum W f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE {w | w IN W /\ (r:C->D) w IN s UNION t}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `UNIONS (IMAGE (\v. {w | w IN W /\ (r:C->D) w = v}) (s UNION t))` THEN
      ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FINITE_UNION;
                   FORALL_IN_IMAGE] THEN
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS `isum {w | w IN W /\ (r:C->D) w IN s} f` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INT_EQ_IMP_LE THEN
      MP_TAC(ISPECL [`r:C->D`; `f:C->int`; `{w | w IN W /\ (r:C->D) w IN s}`;
                     `s:D->bool`] ISUM_GROUP) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `{w | w IN W /\ (r:C->D) w IN s UNION t}` THEN
          ASM_REWRITE_TAC[] THEN SET_TAC[];
          SET_TAC[]];
        DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC ISUM_EQ THEN
        X_GEN_TAC `v:D` THEN DISCH_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN
         `{x | x IN {w | w IN W /\ (r:C->D) w IN s} /\ r x = v} =
          {w | w IN W /\ r w = v}`
        SUBST1_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[]]];
      TRANS_TAC INT_LE_TRANS `isum {w | w IN W /\ (r:C->D) w IN s UNION t} f`
        THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [SET_TAC[]; REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
        MATCH_MP_TAC INT_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
         [SET_TAC[];
          REWRITE_TAC[IN_ELIM_THM; IN_UNION; DE_MORGAN_THM] THEN
          ASM_SMT_TAC[]]]]) in
  let iag1kg_ord_support = prove
   (`!k l (h:A->B) x c.
       field_extension (k,l) h /\ transcendental_over (k,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       c IN ring_carrier l /\ ~(c = ring_0 l)
       ==> FINITE {v | curve_place (k,l) h v /\ ~(curve_ord l v c = &0)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_inv l c = ring_0 (l:B ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_MUL_RINV; RING_MUL_RZERO; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{v | curve_place (k,l) (h:A->B) v /\ ~(c IN v)} UNION
      {v | curve_place (k,l) h v /\ ~(ring_inv l c IN v)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
      MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:B`]
      CURVE_PLACE_MEM_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_inv l c:B`] CURVE_PLACE_MEM_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:B`]
      CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[RING_INV] THEN ASM_INT_ARITH_TAC) in
  let iag1kg_c4_arith = prove
   (`(!(s:A->bool) f n.
        nsum s f = n /\ ~(n = 0) /\ (!x. x IN s ==> ~(f x = 0))
        ==> FINITE s) /\
     (!a z:int. gcd(a,abs z) = gcd(a,z))`,
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `support (+) (f:A->num) s = s` ASSUME_TAC THENL
       [REWRITE_TAC[support; NEUTRAL_ADD] THEN ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      UNDISCH_TAC `nsum s (f:A->num) = n` THEN
      ASM_REWRITE_TAC[nsum; iterate; NEUTRAL_ADD] THEN ASM_ARITH_TAC;
      REPEAT GEN_TAC THEN REWRITE_TAC[INT_ABS] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `gcd(a,--z) divides gcd(a,z) /\ gcd(a,z) divides gcd(a,--z)`
      MP_TAC THENL [INTEGER_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`a:int`; `z:int`] int_gcd) THEN
      MP_TAC(SPECL [`a:int`; `--z:int`] int_gcd) THEN
      SPEC_TAC(`gcd(a:int,--z)`,`d1:int`) THEN
      SPEC_TAC(`gcd(a:int,z)`,`d2:int`) THEN
      REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`d1:int`; `d2:int`] INT_DIVIDES_LE) THEN
      MP_TAC(SPECL [`d2:int`; `d1:int`] INT_DIVIDES_LE) THEN
      MP_TAC(ISPECL [`d1:int`; `d2:int`] (INTEGER_RULE
        `!x y:int. x divides y ==> x = &0 ==> y = &0`)) THEN
      MP_TAC(ISPECL [`d2:int`; `d1:int`] (INTEGER_RULE
        `!x y:int. x divides y ==> x = &0 ==> y = &0`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]) in
  let iag1kg_gcd1 = prove
   (`!z:int. gcd(&1,z) = &1`,
    GEN_TAC THEN MP_TAC(SPECL [`&1:int`; `z:int`] int_gcd) THEN
    SPEC_TAC(`gcd(&1:int,z)`,`d:int`) THEN GEN_TAC THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:int` MP_TAC o CONJUNCT1)) THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[INT_MUL_EQ_1] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC) in
  let iag1kg_c4_sep = prove
   (`!k l l' (h:A->B) (j:B->C) x n c.
       algebraically_closed_field k /\ field_extension (k,l) h /\
       field_extension (k,l') (j o h) /\
       x IN ring_carrier l /\ transcendental_over (k,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       ~(ring_of_num k n = ring_0 k) /\ c IN ring_carrier l /\
       ~(c = ring_0 l) /\
       splitting_extension (l,l') j
        (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l c)) /\
       extension_degree (l,l') j = n
       ==> separable_extension (l,l') j /\ curve_over (k,l') (j o h) /\
           (!w. curve_place (k,l') (j o h) w
                ==> curve_place_degree (k,l') (j o h) w = 1) /\
           (!w. curve_place (k,l') (j o h) w
                ==> ramification_index
                     (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                      subring_generated l' w) j
                     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
                    n DIV gcd(n,num_of_int(abs(curve_ord l
                      {y | y IN ring_carrier l /\ j y IN w} c)))) /\
           (!w. curve_place (k,l') (j o h) w
                ==> ~(ring_of_num k (ramification_index
                     (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                      subring_generated l' w) j
                     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
                      ring_0 k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL iag1kg_c4_basic) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `x:B`] iag1kg_tower) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C) x`]
      iag1kg_ff_basic) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w
          ==> ramification_index
               (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                subring_generated l' w) j
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
              n DIV gcd(n,num_of_int(abs(curve_ord l
                {y | y IN ring_carrier l /\ j y IN w} c)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `n:num`; `c:B`; `w:C->bool`]
        CURVE_KUMMER_RAMIFICATION_INDEX_GCD) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `poly_separable l
         (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l (c:B)))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC POLY_SEPARABLE_VAR_POW_SUB_CONST THEN
        ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
        ASM_SMT_TAC[field_extension];
        ALL_TAC] THEN
      MATCH_MP_TAC GALOIS_IMP_SEPARABLE_EXTENSION THEN
      MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`]
        GALOIS_EXTENSION_EQ_SEPARABLE_SPLITTING) THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `~(ring_of_num k n = ring_0 (k:A ring))` THEN
      REWRITE_TAC[RING_OF_NUM_EQ_0; CONTRAPOS_THM] THEN
      MESON_TAC[DIVIDES_TRANS; DIVIDES_DIV_SELF; GCD]]) in
  let iag1kg_c4_fibre = prove
   (`!k l l' (h:A->B) (j:B->C) x n c v.
       algebraically_closed_field k /\ field_extension (k,l) h /\
       field_extension (k,l') (j o h) /\
       x IN ring_carrier l /\ transcendental_over (k,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       ~(ring_of_num k n = ring_0 k) /\ c IN ring_carrier l /\
       ~(c = ring_0 l) /\
       splitting_extension (l,l') j
        (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l c)) /\
       extension_degree (l,l') j = n /\ curve_place (k,l) h v
       ==> FINITE {w | curve_place (k,l') (j o h) w /\
                       {y | y IN ring_carrier l /\ j y IN w} = v} /\
           isum {w | curve_place (k,l') (j o h) w /\
                     {y | y IN ring_carrier l /\ j y IN w} = v}
            (\w. &(ramification_index
                    (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                     subring_generated l' w) j
                    {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) -
                 &1) =
           &n - gcd(&n,curve_ord l v c)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL iag1kg_c4_basic) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL iag1kg_c4_sep) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_place (k,l) (h:A->B) v` THEN
      SIMP_TAC[curve_place; valuation_subring; subring_of; SUBSET];
      ALL_TAC] THEN
    ABBREV_TAC `d = gcd(n,num_of_int(abs(curve_ord l v (c:B))))` THEN
    SUBGOAL_THEN `n DIV d * d = n /\ ~(d = 0) /\ ~(n DIV d = 0)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[GSYM DIVIDES_DIV_MULT; GCD; GCD_ZERO] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`gcd(n,num_of_int(abs(curve_ord l v (c:B))))`; `n:num`]
        DIVIDES_DIV_MULT) THEN
      ASM_REWRITE_TAC[GCD; MULT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `gcd(&n,curve_ord l v (c:B)) = &d` SUBST1_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[NUM_GCD] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
      REWRITE_TAC[iag1kg_c4_arith];
      ALL_TAC] THEN
    ABBREV_TAC
     `fib = {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
               {y | y IN ring_carrier l /\ j y IN w} = v}` THEN
    SUBGOAL_THEN
     `!w. w IN fib
          ==> curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
              (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
              ramification_index
               (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                subring_generated l' w) j
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
              n DIV d`
    ASSUME_TAC THENL
     [EXPAND_TAC "fib" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY_RATIONAL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
           (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))} = fib`
    SUBST1_TAC THENL [EXPAND_TAC "fib" THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN fib ==> {y | y IN ring_carrier l /\ (j:B->C) y IN w} = v`
    ASSUME_TAC THENL [EXPAND_TAC "fib" THEN SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o INST [`(\w:C->bool. n DIV d)`,`g:(C->bool)->num`] o
      PART_MATCH (lhand o rand) NSUM_EQ o lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `w:C->bool` th) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool`) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN DISCH_TAC] THEN
    SUBGOAL_THEN `FINITE (fib:(C->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 iag1kg_c4_arith) THEN
      MAP_EVERY EXISTS_TAC [`(\w. n DIV d):(C->bool)->num`; `n:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `CARD(fib:(C->bool)->bool) = d` ASSUME_TAC THENL
     [UNDISCH_TAC `nsum fib (\w:C->bool. n DIV d) = n` THEN
      ASM_SIMP_TAC[NSUM_CONST] THEN
      UNDISCH_TAC `n DIV d * d = n` THEN UNDISCH_TAC `~(n DIV d = 0)` THEN
      SPEC_TAC(`n DIV d`,`e:num`) THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`CARD(fib:(C->bool)->bool)`; `d:num`; `e:num`]
        EQ_MULT_RCANCEL) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MULT_SYM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `isum fib (\w:C->bool. &(n DIV d) - &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_CONST] THEN
    UNDISCH_TAC `n DIV d * d = n` THEN SPEC_TAC(`n DIV d`,`e:num`) THEN
    GEN_TAC THEN DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o
      RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC) in
  let iag1kg_c4_zero = prove
   (`!k l l' (h:A->B) (j:B->C) x n c.
          algebraically_closed_field k /\ field_extension (k,l) h /\
          field_extension (k,l') (j o h) /\
          x IN ring_carrier l /\ transcendental_over (k,l) h x /\
          finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          ~(ring_of_num k n = ring_0 k) /\ c IN ring_carrier l /\
          splitting_extension (l,l') j
           (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l c)) /\
          extension_degree (l,l') j = n /\
          c = ring_0 l
          ==> n = 1 /\ separable_extension (l,l') j /\
              (!w. curve_place (k,l') (j o h) w
                   ==> ramification_index
                (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
                 subring_generated l' w) j
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `c = ring_0 (l:B ring)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `x:B`; `n:num`; `ring_0 l:B`] iag1kg_c4_basic) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `x:B`] iag1kg_tower) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C) x`]
      iag1kg_ff_basic) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C) /\ field l /\ field l' /\
                  ring_monomorphism (l,l') j` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (j:B->C) (ring_carrier l) = ring_carrier l'`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SPLITTING_EXTENSION_GENERATED) THEN
      SUBGOAL_THEN
       `{y | y IN ring_carrier l' /\
             poly_eval l' ((j:B->C) o poly_sub l (poly_pow l (poly_var l one) n)
                                     (poly_const l (ring_0 l))) y = ring_0 l'}
        SUBSET IMAGE j (ring_carrier l)`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `y:C` THEN
        STRIP_TAC THEN EXISTS_TAC `ring_0 l:B` THEN
        REWRITE_TAC[RING_0] THEN
        SUBGOAL_THEN `(j:B->C)(ring_0 l) = ring_0 l'` ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
        UNDISCH_TAC
         `poly_eval l' ((j:B->C) o poly_sub l (poly_pow l (poly_var l one) n)
                                  (poly_const l (ring_0 l))) y = ring_0 l'` THEN
        ASM_SIMP_TAC[POLY_EVAL_VAR_POW_SUB_CONST; RING_0; RING_SUB_RZERO;
                     RING_POW; FIELD_POW_EQ_0];
        ALL_TAC] THEN
      ASM_SIMP_TAC[SET_RULE `(t:C->bool) SUBSET s ==> s UNION t = s`] THEN
      DISCH_THEN(MP_TAC o AP_TERM `ring_carrier:C ring->C->bool`) THEN
      MP_TAC(ISPECL
       [`l:B ring`; `l':C ring`; `j:B->C`; `ring_carrier l:B->bool`]
        SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[SUBSET_REFL; SUBFIELD_GENERATED_RING_CARRIER] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `n = 1` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `extension_degree (l,l') (j:B->C) = n`)) THEN
      ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_1];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SEPARABLE_EXTENSION_ISOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM; ring_epimorphism];
      ALL_TAC] THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
      ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `{y | y IN ring_carrier l /\ (j:B->C) y IN w}`; `w:C->bool`]
      CURVE_RAMIFICATION_INERTIA_LE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `{y | y IN ring_carrier l /\ (j:B->C) y IN w}`; `w:C->bool`]
      CURVE_INERTIA_DEGREE_RATIONAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `{y | y IN ring_carrier l /\ (j:B->C) y IN w}`; `w:C->bool`]
      CURVE_RAMIFICATION_INDEX_POS) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN ARITH_TAC) in
  prove
   (`!k l l' (h:A->B) (j:B->C) x n c s.
          algebraically_closed_field k /\ field_extension (k,l) h /\
          field_extension (k,l') (j o h) /\
          x IN ring_carrier l /\ transcendental_over (k,l) h x /\
          finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          ~(ring_of_num k n = ring_0 k) /\ c IN ring_carrier l /\
          splitting_extension (l,l') j
           (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l c)) /\
          extension_degree (l,l') j = n /\
          FINITE s /\ (!v. v IN s ==> curve_place (k,l) h v)
          ==> (&n:int) * (&2 * (&(curve_genus (k,l) h) - &1)) +
              isum s (\v. &n - gcd(&n,curve_ord l v c)) <=
              &2 * (&(curve_genus (k,l') (j o h)) - &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `x:B`; `n:num`; `c:B`] iag1kg_c4_basic) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `c = ring_0 (l:B ring)` THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `x:B`; `n:num`; `c:B`] iag1kg_c4_zero) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `x:B`] CURVE_GENUS_RIEMANN_HURWITZ_TAME) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ISUM_EQ_0 o find_term (fun t ->
        is_comb t && aconv (rator t) `isum {w | curve_place (k,l') ((j:B->C) o
          (h:A->B)) w}`) o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[INT_SUB_REFL]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ISUM_EQ_0 o find_term (fun t ->
        is_comb t && aconv (rator t) `isum (s:(B->bool)->bool)`) o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[iag1kg_gcd1; INT_SUB_REFL];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `x:B`; `n:num`; `c:B`] iag1kg_c4_sep) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `x:B`] CURVE_GENUS_RIEMANN_HURWITZ_TAME) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w}`;
      `\w. {y | y IN ring_carrier l /\ (j:B->C) y IN w}`;
      `s:(B->bool)->bool`;
      `{v | curve_place (k,l) (h:A->B) v /\ ~(curve_ord l v (c:B) = &0)}`;
      `\w. (&(ramification_index
              (subring_generated l {y | y IN ring_carrier l /\ (j:B->C) y IN w},
               subring_generated l' w) j
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) -
            &1):int`;
      `\v. (&n - gcd(&n,curve_ord l v (c:B))):int`] iag1kg_isum_fibres_le) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNION] THEN BETA_TAC THEN
    ANTS_TAC THENL
     [ALL_TAC;
      W(fun (_,w) -> SPEC_TAC(find_term (fun t -> is_comb t &&
        aconv (rator t)
        `isum {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w}`) w,
        `tt:int`)) THEN
      INT_ARITH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC iag1kg_ord_support THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `x:B`; `n:num`; `c:B`; `v:B->bool`] iag1kg_c4_fibre) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
      ASSUME_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
        ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `curve_ord l {y | y IN ring_carrier l /\ (j:B->C) y IN w} (c:B) = &0`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; NUMBER_RULE `gcd(n,0) = n`;
                   DIV_REFL; INT_SUB_REFL];
      X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
      ASSUME_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
        ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `{y | y IN ring_carrier l /\ (j:B->C) y IN w}`;
                     `w:C->bool`]
        CURVE_RAMIFICATION_INDEX_POS) THEN
      ASM_SIMP_TAC[IN_ELIM_THM] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `x:B`; `n:num`; `c:B`; `v:B->bool`] iag1kg_c4_fibre) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;
