(* ========================================================================= *)
(* Two-chart models of a curve: the chart algebras two_chart_chart_alg (r,f) *)
(* h s (the integral closure in f of r[s]) and their finiteness.             *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 99 theorems of this file are kept.  *)

needs "FLT/integralfinite.ml";;
needs "FLT/valuationext.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/metric_lemmas.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "FLT/valuation_algebra_lemmas.ml";;
needs "FLT/fibreproducts.ml";;
needs "FLT/exterior.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/flatness.ml";;
needs "Algebra/hopf.ml";;

let two_chart_chart_alg = new_definition
 `two_chart_chart_alg (r:A ring,f:B ring) (h:A->B) (s:B->bool) =
        subring_generated f
         {x | integral_element
               (subring_generated f (IMAGE h (ring_carrier r) UNION s),f)
               I x}`;;

let TWO_CHART_CHART_ALGS_INTER = prove
 (`!r f (h:A->B) j.
        field f /\ ring_homomorphism(r,f) h /\
        j IN ring_carrier f /\ ~(j = ring_0 f)
        ==> ring_carrier(two_chart_chart_alg (r,f) h {j}) INTER
            ring_carrier(two_chart_chart_alg (r,f) h {ring_inv f j}) =
            {x | integral_element (r,f) h x}`,
  let tc_hinc = REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION in
  let tc_car = prove
   (`!r f (h:A->B) s.
        ring_carrier(two_chart_chart_alg (r,f) h s) =
        {x | integral_element
              (subring_generated f (IMAGE h (ring_carrier r) UNION s),f)
              I x}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN REWRITE_TAC[tc_hinc]) in
  let tc_up = prove
   (`!(f:B ring) s t x.
        s SUBSET ring_carrier(subring_generated f t) /\
        integral_element (subring_generated f s,f) I x
        ==> integral_element (subring_generated f t,f) I x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated f (s:B->bool)`; `f:B ring`; `I:B->B`;
                   `t:B->bool`; `x:B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_REWRITE_TAC[tc_hinc; IMAGE_I] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED]) in
  let tc_fin t =
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `f:B ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC tc_up THEN EXISTS_TAC t THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN ASM SET_TAC[]
  and tc_sub t =
    MP_TAC(ISPECL [`f:B ring`; t] SUBRING_GENERATED_SUBSET_CARRIER_SUBSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; SET_TAC[]] in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tc_car; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier r) subring_of f` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    ASM_MESON_TAC[CARRIER_SUBRING_OF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier r) SUBSET ring_carrier f /\
    ring_inv f j IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated f (IMAGE (h:A->B) (ring_carrier r))) =
    IMAGE h (ring_carrier r)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. integral_element (r,f) (h:A->B) x <=>
        integral_element (subring_generated f (IMAGE h (ring_carrier r)),f) I x`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:B` THEN EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN
      EXISTS_TAC `r:A ring` THEN EXISTS_TAC `h:A->B` THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      MP_TAC(ISPECL [`r:A ring`;
                     `subring_generated f (IMAGE (h:A->B) (ring_carrier r))`;
                     `f:B ring`; `h:A->B`; `I:B->B`; `x:B`]
       INTEGRAL_ELEMENT_TRANS) THEN
      ASM_REWRITE_TAC[tc_hinc; I_O_ID; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                      SUBSET_REFL; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; SUBSET_REFL]];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`f:B ring`; `IMAGE (h:A->B) (ring_carrier r)`]
      INTEGRAL_CLOSURE_EQ_INTERS_VALUATION_SUBRINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[REWRITE_RULE[EXTENSION; IN_ELIM_THM] th]) THEN
    REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN
    X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [tc_fin `IMAGE (h:A->B) (ring_carrier r) UNION {j}`;
      tc_fin `IMAGE (h:A->B) (ring_carrier r) UNION {ring_inv f j}`];
    DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC tc_up THEN
    EXISTS_TAC `IMAGE (h:A->B) (ring_carrier r)` THEN ASM_REWRITE_TAC[] THENL
     [tc_sub `IMAGE (h:A->B) (ring_carrier r) UNION {j}`;
      tc_sub `IMAGE (h:A->B) (ring_carrier r) UNION {ring_inv f j}`]]);;

let TWO_CHART_CHART_ALG_SUBSET_VALUATION_SUBRING = prove
 (`!r f (h:A->B) j w.
        ring_homomorphism(r,f) h /\ valuation_subring f w /\
        IMAGE h (ring_carrier r) SUBSET w /\ j IN w
        ==> ring_carrier(two_chart_chart_alg (r,f) h {j}) SUBSET w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  REWRITE_TAC[two_chart_chart_alg] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
  EXISTS_TAC `f:B ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})`;
    `f:B ring`; `I:B->B`; `w:B->bool`; `x:B`]
   INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION;
                  IMAGE_I] THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET]);;

let TWO_CHART_CHART_ALG_FRACTION_RING = prove
 (`!r f (h:A->B) s.
        field f /\ ring_monomorphism(r,f) h /\ s SUBSET ring_carrier f /\
        (!x. x IN ring_carrier f
             ==> algebraic_over
                  (subfield_generated f (IMAGE h (ring_carrier r) UNION s),f)
                  I x)
        ==> field_of_fractions (two_chart_chart_alg (r,f) h s,f) I`,
  let tc_r0 = prove
   (`!r (t:B->bool). ring_0(subring_generated r t) = ring_0 r`,
    REWRITE_TAC[SUBRING_GENERATED])
  and tc_incm = REWRITE_RULE[GSYM I_DEF] RING_MONOMORPHISM_INCLUSION
  and tc_inch = REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION in
  REPEAT GEN_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
  ABBREV_TAC `X = IMAGE (h:A->B) (ring_carrier r) UNION s` THEN STRIP_TAC THEN
  REWRITE_TAC[field_of_fractions; tc_incm; I_THM; tc_r0] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated f (X:B->bool)`;
                 `subfield_generated f (X:B->bool)`; `f:B ring`;
                 `I:B->B`; `I:B->B`; `x:B`] INTEGRAL_ELEMENT_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_OF_FRACTIONS_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN `field_extension (subfield_generated f (X:B->bool),f) I`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC] THEN
    ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[I_O_ID; I_THM; tc_r0] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`ring_mul f d (x:B)`; `d:B`] THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBRING_GENERATED_INC_GEN) THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER; tc_inch; REWRITE_RULE[I_THM]
   (ISPECL [`subring_generated f (X:B->bool)`; `f:B ring`; `I:B->B`]
     INTEGRAL_ELEMENT_IMAGE)]);;

let TWO_CHART_SUBFIELD_CARRIER = prove
 (`!(f:B ring) s.
        field f /\ s SUBSET ring_carrier f
        ==> subfield_generated f (ring_carrier(subring_generated f s)) =
            subfield_generated f s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
  ASM_REWRITE_TAC[SUBRING_SUBSET_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `ring_carrier(subring_generated f (s:B->bool))` THEN
  ASM_MESON_TAC[SUBSET_CARRIER_SUBFIELD_GENERATED;
                SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET;
                RING_CARRIER_SUBRING_GENERATED_SUBSET;
                SUBRING_GENERATED_SUBSET_CARRIER_SUBSET; SUBSET_TRANS]);;

let TWO_CHART_POLY_ISOMORPHISM = prove
 (`!r f (h:A->B) j.
        ring_homomorphism(r,f) h /\ transcendental_over (r,f) h j
        ==> ring_isomorphism
             (poly_ring r (:1),
              subring_generated f (IMAGE h (ring_carrier r) UNION {j}))
             (poly_extend (r,f) h (\v:1. j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(j:B) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:1),f)
      (poly_extend(r,f) (h:A->B) (\v:1. j))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (poly_extend(r,f) (h:A->B) (\v:1. j))
          (ring_carrier(poly_ring r (:1))) =
    ring_carrier(subring_generated f (IMAGE h (ring_carrier r) UNION {j}))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IMAGE_POLY_EXTEND_1] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM; ring_monomorphism;
              ring_epimorphism; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `q:(1->num)->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `j:B`;
                 `p:(1->num)->A`; `q:(1->num)->A`]
    POLY_EXTEND_TRANSCENDENTAL_EQ) THEN
  ASM_REWRITE_TAC[]);;

let TWO_CHART_SUBRING_FINITE = prove
 (`!r f (h:A->B) j.
        noetherian_ring r /\ UFD r /\ field f /\ ring_homomorphism(r,f) h /\
        transcendental_over (r,f) h j /\
        finite_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
        separable_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I
        ==> finite_algebra
             (subring_generated f (IMAGE h (ring_carrier r) UNION {j}),
              two_chart_chart_alg (r,f) h {j}) I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier r) UNION {j} SUBSET ring_carrier f`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism]; ASM_MESON_TAC[transcendental_over]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_ring (r:A ring) (:1) isomorphic_ring
    subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})`
  ASSUME_TAC THENL
   [REWRITE_TAC[isomorphic_ring] THEN
    ASM_MESON_TAC[TWO_CHART_POLY_ISOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`;
    `ring_carrier(subring_generated f
       (IMAGE (h:A->B) (ring_carrier r) UNION {j}))`]
   INTEGRAL_CLOSURE_FINITE_SEPARABLE_SUBRING) THEN
  ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED;
               TWO_CHART_SUBFIELD_CARRIER; SUBRING_SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[ISOMORPHIC_RING_NOETHERIANNESS; ISOMORPHIC_RING_UFDNESS;
                NOETHERIAN_POLY_RING_1; UFD_POLY_RING;
                UFD_IMP_INTEGRALLY_CLOSED]);;

let TWO_CHART_CHART_FINITE = prove
 (`!r f (h:A->B) j.
        noetherian_ring r /\ UFD r /\ field f /\ ring_homomorphism(r,f) h /\
        transcendental_over (r,f) h j /\
        finite_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
        separable_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I
        ==> finite_algebra (poly_ring r (:1),two_chart_chart_alg (r,f) h {j})
             (poly_extend (r,two_chart_chart_alg (r,f) h {j}) h (\v:1. j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`]
    TWO_CHART_SUBRING_FINITE) THEN
  MP_TAC(SPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`]
    TWO_CHART_POLY_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[two_chart_chart_alg] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier r) UNION {j} SUBSET ring_carrier f`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism]; ASM_SMT_TAC[transcendental_over]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  REWRITE_TAC[ring_homomorphism; IMAGE_I] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> poly_extend (r,subring_generated f
              {x | integral_element
                    (subring_generated f (IMAGE h (ring_carrier r) UNION {j}),
                     f) I x}) (h:A->B) (\v:1. j) p =
            poly_extend (r,f) h (\v:1. j) p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; IN_UNIV] THEN
    MP_TAC(ISPECL [`f:B ring`; `IMAGE (h:A->B) (ring_carrier r) UNION {j}`]
      SUBRING_GENERATED_SUBSET_CARRIER_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[I_O_ID]
   `!r t (g:X->Y). finite_algebra (r,t) (I o g)
                   ==> finite_algebra (r,t) g`) THEN
  MATCH_MP_TAC FINITE_ALGEBRA_TRANS THEN
  EXISTS_TAC
   `subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHISM THEN
  MATCH_MP_TAC RING_EPIMORPHISM_EQ THEN
  EXISTS_TAC `poly_extend (r,f) (h:A->B) (\v:1. j)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EPIMORPHISM]; ASM_SIMP_TAC[]]);;

let TWO_CHART_INV_TRANSCENDENTAL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) j.
        field f /\ ring_homomorphism(r,f) h /\ transcendental_over (r,f) h j
        ==> transcendental_over (r,f) h (ring_inv f j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(j:B) IN ring_carrier f /\
    !Q. Q IN ring_carrier(poly_ring r (:1)) /\ ~(Q = poly_0 r)
        ==> ~(poly_extend(r,f) (h:A->B) (\u. j) Q = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (r,f) (h:A->B) j` THEN
    REWRITE_TAC[transcendental_over; algebraic_over; POLY_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM POLY_RING_CLAUSES] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(j = ring_0(f:B ring))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `poly_extend(r,f) (h:A->B) (\u:1. j) (poly_var r one) = j`
    (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[POLY_EXTEND_VAR]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[POLY_VAR_UNIV] THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_VAR; COEFF_POLY_0;
                NOT_FORALL_THM] THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f (j:B) IN ring_carrier f /\ ~(ring_inv f j = ring_0 f) /\
    ring_inv f (ring_inv f j) = j`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RING_INV_INV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ring_carrier(poly_ring r (:1)) /\ ~(P = poly_0 r)
        ==> ~(poly_extend(r,f) (h:A->B) (\u:1. ring_inv f j) P = ring_0 f)`
  MP_TAC THENL
   [X_GEN_TAC `P:(1->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:(1->num)->A`; `poly_deg r (P:(1->num)->A)`]
      POLY_REVERSE_EXISTS) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`h:A->B`; `f:B ring`; `ring_inv f (j:B)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:(1->num)->A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=)
        `poly_extend:(A ring#B ring)->(A->B)->(1->B)->((1->num)->A)->B`))
          (concl th))) THEN
    ASM_REWRITE_TAC[RING_MUL_RZERO] THEN
    SUBGOAL_THEN
     `ring_mul f
       (ring_inv f (ring_pow f (ring_inv f j) (poly_deg r (P:(1->num)->A))))
                 (ring_0 f) = ring_0 (f:B ring)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[RING_INV; RING_POW];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_0; NOT_FORALL_THM] THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LE_0; SUB_0] THEN
    MATCH_MP_TAC POLY_TOP_NONZERO THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ring_inv f (j:B) IN ring_carrier f` THEN
    REWRITE_TAC[transcendental_over; algebraic_over; POLY_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM POLY_RING_CLAUSES] THEN MESON_TAC[]]);;

let TWO_CHART_SUBFIELD_INV = prove
 (`!(f:B ring) s j.
        field f /\ s SUBSET ring_carrier f /\ j IN ring_carrier f /\
        ~(j = ring_0 f)
        ==> subfield_generated f (s UNION {ring_inv f j}) =
            subfield_generated f (s UNION {j})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t SUBSET ring_carrier f
        ==> t SUBSET ring_carrier(subfield_generated f (t:B->bool)) /\
            (!x. x IN ring_carrier(subfield_generated f t) /\
                 ~(x = ring_0 f)
                 ==> ring_inv f x IN ring_carrier(subfield_generated f t))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM_MESON_TAC[SUBSET_CARRIER_SUBFIELD_GENERATED;
                    SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET];
      ASM_MESON_TAC[RING_INV_IN_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f (j:B) IN ring_carrier f /\ ~(ring_inv f j = ring_0 f) /\
    ring_inv f (ring_inv f j) = j`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RING_INV_INV; FIELD_UNIT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `(s:B->bool) UNION {j}` th) THEN
    MP_TAC(SPEC `(s:B->bool) UNION {ring_inv f j}` th)) THEN
  ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
  ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN ASM_MESON_TAC[]);;

let TWO_CHART_CHART_ALGS_FINITE_POLYNOMIAL = prove
 (`!r f (h:A->B) j.
        noetherian_ring r /\ UFD r /\ field f /\ ring_monomorphism(r,f) h /\
        transcendental_over (r,f) h j /\
        finite_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
        separable_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I
        ==> finite_algebra (poly_ring r (:1),two_chart_chart_alg (r,f) h {j})
             (poly_extend (r,two_chart_chart_alg (r,f) h {j}) h (\v:1. j)) /\
            finite_algebra
             (poly_ring r (:1),two_chart_chart_alg (r,f) h {ring_inv f j})
             (poly_extend (r,two_chart_chart_alg (r,f) h {ring_inv f j}) h
               (\v:1. ring_inv f j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier r) SUBSET ring_carrier f /\
    (j:B) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. transcendental_over (r,f) (h:A->B) k /\
        finite_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {k}),f) I /\
        separable_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {k}),f) I
        ==> finite_algebra (poly_ring r (:1),two_chart_chart_alg (r,f) h {k})
             (poly_extend (r,two_chart_chart_alg (r,f) h {k}) h (\v:1. k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TWO_CHART_CHART_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_CASES_TAC `j = ring_0(f:B ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[RING_INV_0];
    ASM_SIMP_TAC[TWO_CHART_INV_TRANSCENDENTAL; TWO_CHART_SUBFIELD_INV]]);;

let TWO_CHART_CHART_ALGS_FINITE_TYPE = prove
 (`!r f (h:A->B) j.
        noetherian_ring r /\ UFD r /\ field f /\ ring_monomorphism(r,f) h /\
        transcendental_over (r,f) h j /\
        finite_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
        separable_extension
         (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I
        ==> finite_type_algebra (r,two_chart_chart_alg (r,f) h {j}) h /\
            finite_type_algebra
             (r,two_chart_chart_alg (r,f) h {ring_inv f j}) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TWO_CHART_CHART_ALGS_FINITE_POLYNOMIAL) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!k. finite_algebra (poly_ring r (:1),two_chart_chart_alg (r,f) h {k})
          (poly_extend (r,two_chart_chart_alg (r,f) (h:A->B) {k}) h (\v:1. k))
        ==> finite_type_algebra (r,two_chart_chart_alg (r,f) h {k}) h`
  (fun th -> MESON_TAC[th]) THEN
  X_GEN_TAC `k:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,two_chart_chart_alg (r,f) h {k}) (h:A->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {k})`;
      `f:B ring`; `I:B->B`; `(h:A->B) c`] INTEGRAL_ELEMENT_IMAGE) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THEN
      ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_TYPE_ALGEBRA_EQ THEN
  EXISTS_TAC
   `poly_extend (r,two_chart_chart_alg (r,f) h {k}) (h:A->B) (\v:1. k) o
    poly_const r` THEN
  ASM_SIMP_TAC[o_THM; POLY_EXTEND_CONST] THEN
  MATCH_MP_TAC FINITE_TYPE_ALGEBRA_TRANS THEN
  EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
  ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA; FINITE_TYPE_ALGEBRA_POLY_RING;
               FINITE_1]);;

(* ------------------------------------------------------------------------- *)
(* Base change of the base ring: R' an R-algebra via g and an R'-algebra F   *)
(* via h' with h' o g = h on R.                                              *)
(* ------------------------------------------------------------------------- *)

let TWO_CHART_CHART_ALG_BASE_CHANGE = prove
 (`!r f r' (h:A->B) (g:A->C) (h':C->B) s.
        ring_homomorphism(r,r') g /\ ring_homomorphism(r',f) h' /\
        (!x. x IN ring_carrier r ==> h'(g x) = h x)
        ==> ring_carrier(two_chart_chart_alg (r,f) h s) SUBSET
            ring_carrier(two_chart_chart_alg (r',f) h' s) /\
            ring_homomorphism(two_chart_chart_alg (r,f) h s,
                              two_chart_chart_alg (r',f) h' s) I`,
  let tc_hinc = REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION in
  let tc_car = prove
   (`!r f (h:A->B) s.
        ring_carrier(two_chart_chart_alg (r,f) h s) =
        {x | integral_element
              (subring_generated f (IMAGE h (ring_carrier r) UNION s),f)
              I x}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN REWRITE_TAC[tc_hinc]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[tc_car; SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION s)`;
      `f:B ring`; `I:B->B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_REWRITE_TAC[tc_hinc; IMAGE_I] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `(s:B->bool) SUBSET t ==> s UNION u SUBSET t UNION u`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(g:A->C) a` THEN
    MP_TAC(ASSUME `ring_homomorphism(r:A ring,r':C ring) g`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o REWRITE_RULE[two_chart_chart_alg]) THEN
    REWRITE_TAC[two_chart_chart_alg; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                IMAGE_I; tc_hinc]]);;

let TWO_CHART_CHART_ALG_LOCALIZATION = prove
 (`!r f r' (h:A->B) (g:A->C) (h':C->B) m s.
        field f /\ ring_homomorphism(r,r') g /\ ring_homomorphism(r',f) h' /\
        (!x. x IN ring_carrier r ==> h'(g x) = h x) /\
        ring_multsys r m /\ (!x. x IN m ==> ring_unit r' (g x)) /\
        (!y. y IN ring_carrier r'
             ==> ?a b. a IN ring_carrier r /\ b IN m /\
                       ring_mul r' (g b) y = g a)
        ==> (!x. x IN m
                 ==> ring_unit (two_chart_chart_alg (r',f) h' s) (h x)) /\
            ring_carrier(two_chart_chart_alg (r',f) h' s) =
            {y | ?x b. x IN ring_carrier(two_chart_chart_alg (r,f) h s) /\
                       b IN m /\ y = ring_mul f x (ring_inv f (h b))}`,
  let tc_hinc = REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION in
  let tc_car = prove
   (`!r f (h:A->B) s.
        ring_carrier(two_chart_chart_alg (r,f) h s) =
        {x | integral_element
              (subring_generated f (IMAGE h (ring_carrier r) UNION s),f)
              I x}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN REWRITE_TAC[tc_hinc]) in
  let tc6_den = prove
   (`!r f r' (h:A->B) (g:A->C) (h':C->B) m s.
        ring_homomorphism(r,f) h /\ ring_homomorphism(r,r') g /\
        ring_homomorphism(r',f) h' /\
        (!x. x IN ring_carrier r ==> h'(g x) = h x) /\
        ring_multsys r m /\
        (!y. y IN ring_carrier r'
             ==> ?a b. a IN ring_carrier r /\ b IN m /\
                       ring_mul r' (g b) y = g a)
        ==> !y. y IN ring_carrier
                     (subring_generated f (IMAGE h' (ring_carrier r') UNION s))
                ==> y IN ring_carrier f /\
                    ?b. b IN m /\
                        ring_mul f (h b) y IN
                        ring_carrier
                         (subring_generated f
                           (IMAGE h (ring_carrier r) UNION s))`,
    REPEAT GEN_TAC THEN INTRO_TAC "hh hg hh1 heq hm hsurj" THEN
    USE_THEN "hm" (STRIP_ASSUME_TAC o REWRITE_RULE[ring_multsys; SUBSET]) THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier f) /\
      (!x. x IN ring_carrier r ==> (g:A->C) x IN ring_carrier r') /\
      (!x. x IN ring_carrier r' ==> (h':C->B) x IN ring_carrier f) /\
      (h:A->B) (ring_1 r) = ring_1 f /\
      (!x y. x IN ring_carrier r /\ y IN ring_carrier r
             ==> (h:A->B) (ring_mul r x y) = ring_mul f (h x) (h y))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_1;
                    RING_HOMOMORPHISM_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN m
          ==> (h:A->B) b IN
              ring_carrier
               (subring_generated f (IMAGE h (ring_carrier r) UNION s))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC)
        ASSUME_TAC) THENL
       [USE_THEN "hsurj" (MP_TAC o SPEC `c:C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
        EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_mul f ((h:A->B) b) (h' (c:C)) = h a`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`r':C ring`; `f:B ring`; `h':C->B`]
            RING_HOMOMORPHISM_MUL) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o SPECL [`(g:A->C) b`; `c:C`]) THEN
          ASM_SIMP_TAC[];
          MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
          ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE]];
        EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[RING_MUL_LID] THEN
        MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_UNION]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_0] THEN EXISTS_TAC `ring_1 r:A` THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_0; RING_0_IN_SUBRING_GENERATED];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_1] THEN EXISTS_TAC `ring_1 r:A` THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_1_IN_SUBRING_GENERATED];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `b:A` THEN
      ASM_SIMP_TAC[RING_MUL_RNEG; RING_NEG_IN_SUBRING_GENERATED];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `ring_mul r b d:A` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) b IN ring_carrier f /\ h d IN ring_carrier f`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul f (ring_mul f ((h:A->B) b) (h d)) (ring_add f y z) =
        ring_add f (ring_mul f (h d) (ring_mul f (h b) y))
                   (ring_mul f (h b) (ring_mul f (h d) z))`
      SUBST1_TAC THENL
       [RING_TAC THEN ASM_SIMP_TAC[RING_1];
        ASM_SIMP_TAC[RING_ADD_IN_SUBRING_GENERATED;
                     RING_MUL_IN_SUBRING_GENERATED]];
      MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `ring_mul r b d:A` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) b IN ring_carrier f /\ h d IN ring_carrier f`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul f (ring_mul f ((h:A->B) b) (h d)) (ring_mul f y z) =
        ring_mul f (ring_mul f (h b) y) (ring_mul f (h d) z)`
      SUBST1_TAC THENL
       [RING_TAC THEN ASM_SIMP_TAC[RING_1];
        ASM_SIMP_TAC[RING_MUL_IN_SUBRING_GENERATED]]]) in
  let tc6_comden = prove
   (`!f (X:B->bool) Y (P:B->bool) (n:num) c.
        (!y. y IN ring_carrier(subring_generated f Y)
             ==> ?t. P t /\
                     ring_mul f t y IN ring_carrier(subring_generated f X)) /\
        (!t u. P t /\ P u ==> P(ring_mul f t u)) /\ P(ring_1 f) /\
        (!t. P t ==> t IN ring_carrier(subring_generated f X)) /\
        (!i. i < n ==> c i IN ring_carrier(subring_generated f Y))
        ==> ?t. P t /\
                !i. i < n
                    ==> ring_mul f t (c i) IN
                        ring_carrier(subring_generated f X)`,
    REPEAT GEN_TAC THEN INTRO_TAC "hd hp hp1 hpa hc" THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(subring_generated f (X:B->bool)) \/
          x IN ring_carrier(subring_generated f (Y:B->bool))
          ==> x IN ring_carrier f`
    (LABEL_TAC "hcar") THENL
     [MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k <= n
          ==> ?t. (P:B->bool) t /\
                  !i. i < k
                      ==> ring_mul f t ((c:num->B) i) IN
                          ring_carrier(subring_generated f X)`
    (fun th -> MESON_TAC[th; LE_REFL]) THEN
    INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `ring_1 f:B` THEN ASM_REWRITE_TAC[LT];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "hd" (MP_TAC o SPEC `(c:num->B) k`) THEN ANTS_TAC THENL
     [USE_THEN "hc" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul f t u:B` THEN CONJ_TAC THENL
     [USE_THEN "hp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:B) IN ring_carrier(subring_generated f X) /\
      (u:B) IN ring_carrier(subring_generated f X)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:B) IN ring_carrier f /\ (u:B) IN ring_carrier f /\
      (!i. i < SUC k ==> (c:num->B) i IN ring_carrier f)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `i < SUC k /\ SUC k <= n ==> i < n`];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->B) i IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o
                  REWRITE_RULE[LT]) THENL
     [SUBGOAL_THEN
       `ring_mul f (ring_mul f t u) ((c:num->B) k) =
        ring_mul f t (ring_mul f u (c k))`
      SUBST1_TAC THENL
       [RING_TAC; ASM_SIMP_TAC[RING_MUL_IN_SUBRING_GENERATED]];
      SUBGOAL_THEN
       `ring_mul f (ring_mul f t u) ((c:num->B) i) =
        ring_mul f u (ring_mul f t (c i))`
      SUBST1_TAC THENL
       [RING_TAC; ASM_SIMP_TAC[RING_MUL_IN_SUBRING_GENERATED]]]) in
  let tc6_key = prove
   (`!f (X:B->bool) Y (P:B->bool) z.
        (!y. y IN ring_carrier(subring_generated f Y)
             ==> ?t. P t /\
                     ring_mul f t y IN ring_carrier(subring_generated f X)) /\
        (!t u. P t /\ P u ==> P(ring_mul f t u)) /\ P(ring_1 f) /\
        (!t. P t ==> t IN ring_carrier(subring_generated f X)) /\
        integral_element (subring_generated f Y,f) I z
        ==> ?t. P t /\
                integral_element (subring_generated f X,f) I
                 (ring_mul f t z)`,
    let tc_hinc = REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION in
    REPEAT GEN_TAC THEN INTRO_TAC "hd hp hp1 hpa hz" THEN
    MP_TAC(ISPECL [`subring_generated f (Y:B->bool)`; `f:B ring`; `I:B->B`;
                   `z:B`] INTEGRAL_ELEMENT_RELATION) THEN
    ASM_REWRITE_TAC[tc_hinc; I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num`
     (X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`f:B ring`; `X:B->bool`; `Y:B->bool`; `P:B->bool`;
                  `n:num`; `c:num->B`] tc6_comden) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier(subring_generated f X)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:B) IN ring_carrier f /\ (z:B) IN ring_carrier f /\
      (!i. i < n ==> (c:num->B) i IN ring_carrier f)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET;
                    INTEGRAL_ELEMENT_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`subring_generated f (X:B->bool)`; `f:B ring`; `I:B->B`;
      `ring_mul f t z:B`; `n:num`;
      `\i. ring_mul f (ring_pow f t (n - i)) ((c:num->B) i)`]
     INTEGRAL_ELEMENT_FROM_RELATION) THEN
    ASM_SIMP_TAC[tc_hinc; I_THM; RING_MUL] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f t (n - i)) ((c:num->B) i) =
        ring_mul f (ring_pow f t (n - SUC i)) (ring_mul f t (c i))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `n - i = SUC(n - SUC i)` SUBST1_TAC THENL
         [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]] THEN
        MP_TAC(ISPECL [`f:B ring`; `t:B`; `n - SUC i`] RING_POW) THEN
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN RING_TAC THEN
        ASM_SIMP_TAC[RING_SUM; RING_POW; RING_MUL];
        ASM_SIMP_TAC[RING_MUL_IN_SUBRING_GENERATED;
                     RING_POW_IN_SUBRING_GENERATED]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum f {i | i < n}
       (\i. ring_mul f (ring_mul f (ring_pow f t (n - i)) ((c:num->B) i))
                       (ring_pow f (ring_mul f t z) i)) =
      ring_mul f (ring_pow f t n)
       (ring_sum f {i | i < n} (\i. ring_mul f (c i) (ring_pow f z i)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum f {i | i < n}
         (\i. ring_mul f (ring_pow f t n)
                         (ring_mul f ((c:num->B) i) (ring_pow f z i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_pow f (t:B) n =
          ring_mul f (ring_pow f t (n - i)) (ring_pow f t i)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_POW] THEN
        MP_TAC(ISPECL [`f:B ring`; `t:B`; `n - i:num`] RING_POW) THEN
        MP_TAC(ISPECL [`f:B ring`; `t:B`; `i:num`] RING_POW) THEN
        MP_TAC(ISPECL [`f:B ring`; `z:B`; `i:num`] RING_POW) THEN
        ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN RING_TAC THEN
        ASM_SIMP_TAC[RING_SUM; RING_POW; RING_MUL];
        MATCH_MP_TAC RING_SUM_LMUL THEN
        ASM_SIMP_TAC[RING_POW; RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM]];
      ASM_SIMP_TAC[RING_MUL_POW; GSYM RING_ADD_LDISTRIB; RING_POW; RING_SUM;
                   RING_MUL_RZERO]]) in
  REPEAT GEN_TAC THEN INTRO_TAC "hf hg hh1 heq hm hu hsurj" THEN
  SUBGOAL_THEN `ring_homomorphism(r,f) (h:A->B)` (LABEL_TAC "hh") THENL
   [MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `(h':C->B) o (g:A->C)`; `h:A->B`]
      RING_HOMOMORPHISM_EQ) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN m
        ==> b IN ring_carrier r /\ (g:A->C) b IN ring_carrier r' /\
            (h:A->B) b = h'(g b) /\ h b IN ring_carrier f /\
            ?y. y IN ring_carrier r' /\ ring_mul f (h b) (h' y) = ring_1 f`
  (LABEL_TAC "hb") THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
    USE_THEN "hu" (MP_TAC o C MATCH_MP (ASSUME `(b:A) IN m`)) THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "heq" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(b:A) IN ring_carrier r`))]) THEN
    MP_TAC(ISPECL [`r':C ring`; `f:B ring`; `h':C->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(g:A->C) b`; `y:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier r'
        ==> (h':C->B) y IN ring_carrier(two_chart_chart_alg (r',f) h' s)`
  (LABEL_TAC "hb2") THENL
   [REWRITE_TAC[tc_car; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated f (IMAGE (h':C->B) (ring_carrier r') UNION s)`;
      `f:B ring`; `I:B->B`; `(h':C->B) y`] INTEGRAL_ELEMENT_IMAGE) THEN
    REWRITE_TAC[tc_hinc; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; FUN_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    USE_THEN "hb" (MP_TAC o C MATCH_MP (ASSUME `(b:A) IN m`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hhb") (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))))) THEN
    SUBGOAL_THEN
     `ring_mul (two_chart_chart_alg (r',f) (h':C->B) s) = ring_mul f /\
      ring_1 (two_chart_chart_alg (r',f) h' s) = ring_1 f`
    (fun th -> REWRITE_TAC[ring_unit; th]) THENL
     [REWRITE_TAC[two_chart_chart_alg; SUBRING_GENERATED]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "hhb" SUBST1_TAC THEN USE_THEN "hb2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `(h':C->B) y` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:B` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:B ring`; `IMAGE (h:A->B) (ring_carrier r) UNION s`;
                   `IMAGE (h':C->B) (ring_carrier r') UNION s`;
                   `\t:B. ?b. b IN m /\ t = (h:A->B) b`; `z:B`] tc6_key) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`r:A ring`; `f:B ring`; `r':C ring`; `h:A->B`;
                      `g:A->C`; `h':C->B`; `m:A->bool`; `s:B->bool`]
          tc6_den) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)
          (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `ring_mul r b d:A` THEN
        ASM_SMT_TAC[RING_MULTSYS; RING_HOMOMORPHISM_MUL];
        EXISTS_TAC `ring_1 r:A` THEN
        ASM_SMT_TAC[RING_MULTSYS; RING_HOMOMORPHISM_1];
        GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        REWRITE_TAC[IN_UNION] THEN
        ASM_SMT_TAC[RING_MULTSYS; RING_HOMOMORPHISM_IN_CARRIER;
                      FUN_IN_IMAGE];
        UNDISCH_TAC
         `z IN ring_carrier(two_chart_chart_alg (r',f) (h':C->B) s)` THEN
        REWRITE_TAC[tc_car; IN_ELIM_THM]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    USE_THEN "hb" (MP_TAC o C MATCH_MP (ASSUME `(b:A) IN m`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`ring_mul f ((h:A->B) b) z`; `b:A`] THEN
    ASM_REWRITE_TAC[tc_car; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier f /\ (h':C->B) y IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[tc_car; IN_ELIM_THM; INTEGRAL_ELEMENT_IN_CARRIER;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv f ((h:A->B) b) = h' (y:C)` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul f z (ring_mul f ((h:A->B) b) (h' (y:C)))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:B ring`; `z:B`; `(h:A->B) b`; `(h':C->B) y`]
      RING_MUL_ASSOC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    USE_THEN "hb" (MP_TAC o C MATCH_MP (ASSUME `(b:A) IN m`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))))) THEN
    SUBGOAL_THEN `ring_inv f ((h:A->B) b) = h' (y:C)` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:B) IN ring_carrier(two_chart_chart_alg (r',f) (h':C->B) s)`
    MP_TAC THENL
     [MP_TAC(SPECL [`r:A ring`; `f:B ring`; `r':C ring`; `h:A->B`;
                    `g:A->C`; `h':C->B`; `s:B->bool`]
        TWO_CHART_CHART_ALG_BASE_CHANGE) THEN
      ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[two_chart_chart_alg] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL_IN_SUBRING_GENERATED THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM two_chart_chart_alg] THEN USE_THEN "hb2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two-chart scheme: Spec of the chart algebras {j} (INL) and {1/j}     *)
(* (INR), glued along D(1/j) ~ D(j) through Spec of the chart algebra       *)
(* {j,1/j}, with its morphism to Spec r.                                    *)
(* ------------------------------------------------------------------------- *)

(* Elements of r[h,j,1/j] times a suitable power of j lie in r[h,j].       *)
let TWO_CHART_SUBRING_INV_POW_MUL = prove
 (`!r f (h:A->B) j.
        field f /\ ring_homomorphism(r,f) h /\
        j IN ring_carrier f /\ ~(j = ring_0 f)
        ==> !y. y IN ring_carrier
                 (subring_generated f
                   (IMAGE h (ring_carrier r) UNION {j, ring_inv f j}))
                ==> ?n. ring_mul f (ring_pow f j n) y IN
                        ring_carrier
                         (subring_generated f
                           (IMAGE h (ring_carrier r) UNION {j}))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld hom j jnz" THEN
  ABBREV_TAC `t = ring_carrier(subring_generated f
                    (IMAGE (h:A->B) (ring_carrier r) UNION {j}))` THEN
  SUBGOAL_THEN `t subring_of (f:B ring)` MP_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:B) IN t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow f (j:B) n IN t` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier
          (subring_generated f
            (IMAGE (h:A->B) (ring_carrier r) UNION {j, ring_inv f j}))
        ==> y IN ring_carrier f /\ ?n. ring_mul f (ring_pow f j n) y IN t`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  REWRITE_TAC[RING_0; RING_1] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN REWRITE_TAC[IN_UNION; IN_INSERT; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `0:num` THEN ASM_SIMP_TAC[ring_pow; RING_MUL_LID] THEN
      EXPAND_TAC "t" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_UNION; IN_INSERT];
      EXISTS_TAC `0:num` THEN ASM_SIMP_TAC[ring_pow; RING_MUL_LID];
      EXISTS_TAC `1:num` THEN ASM_SIMP_TAC[RING_POW_1; FIELD_MUL_RINV]];
    EXISTS_TAC `0:num` THEN ASM_SIMP_TAC[ring_pow; RING_MUL_RZERO; RING_1];
    EXISTS_TAC `0:num` THEN ASM_SIMP_TAC[ring_pow; RING_MUL_LID; RING_1];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[RING_MUL_RNEG; RING_POW];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:num`))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `m + n:num` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f (j:B) (m + n)) (ring_add f x y) =
      ring_add f (ring_mul f (ring_pow f j n) (ring_mul f (ring_pow f j m) x))
                 (ring_mul f (ring_pow f j m) (ring_mul f (ring_pow f j n) y))`
    SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ASM_SIMP_TAC[RING_POW_ADD] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r (ring_mul r p q) (ring_add r x y) =
      ring_add r (ring_mul r q (ring_mul r p x))
                 (ring_mul r p (ring_mul r q (y:B)))`)) THEN
    ASM_SIMP_TAC[RING_POW];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:num`))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `m + n:num` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f (j:B) (m + n)) (ring_mul f x y) =
      ring_mul f (ring_mul f (ring_pow f j m) x)
                 (ring_mul f (ring_pow f j n) y)`
    SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ASM_SIMP_TAC[RING_POW_ADD] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r (ring_mul r p q) (ring_mul r x y) =
      ring_mul r (ring_mul r p x) (ring_mul r q (y:B))`)) THEN
    ASM_SIMP_TAC[RING_POW]]);;

(* The chart algebra {j,1/j} is the chart algebra {j} with j inverted.    *)
let TWO_CHART_CHART_ALG_OVERLAP = prove
 (`!r f (h:A->B) j.
        field f /\ ring_homomorphism(r,f) h /\
        j IN ring_carrier f /\ ~(j = ring_0 f)
        ==> ring_homomorphism(two_chart_chart_alg (r,f) h {j},
                              two_chart_chart_alg (r,f) h {j, ring_inv f j})
                             I /\
            j IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
            ring_unit (two_chart_chart_alg (r,f) h {j, ring_inv f j}) j /\
            (!y. y IN ring_carrier
                       (two_chart_chart_alg (r,f) h {j, ring_inv f j})
                 ==> ?x n. x IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                           ring_mul
                            (two_chart_chart_alg (r,f) h {j, ring_inv f j}) y
                            (ring_pow
                             (two_chart_chart_alg (r,f) h {j, ring_inv f j})
                             j n) = x)`,
  let tz_hinc = REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION in
  let tz_sgops = CONJUNCT2 SUBRING_GENERATED in
  let tz_sgcar = prove
   (`!r s (x:B). x IN ring_carrier (subring_generated r s)
                 ==> x IN ring_carrier r`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`r:B ring`; `s:B->bool`] SUBRING_SUBRING_GENERATED) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[]) in
  let tz_car = prove
   (`!r f (h:A->B) s.
        ring_carrier(two_chart_chart_alg (r,f) h s) =
        {x | integral_element
              (subring_generated f (IMAGE h (ring_carrier r) UNION s),f)
              I x}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN REWRITE_TAC[tz_hinc]) in
  let tz_ops = prove
   (`!r f (h:A->B) s.
        ring_mul (two_chart_chart_alg (r,f) h s) = ring_mul f /\
        ring_pow (two_chart_chart_alg (r,f) h s) = ring_pow f`,
    REWRITE_TAC[two_chart_chart_alg; tz_sgops; RING_POW_SUBRING_GENERATED]) in
  let tz_cha0 = prove
   (`!r f (h:A->B) s.
        two_chart_chart_alg
         (subring_generated f (IMAGE h (ring_carrier r) UNION s),f) I {} =
        two_chart_chart_alg (r,f) h s`,
    REWRITE_TAC[two_chart_chart_alg; IMAGE_I; UNION_EMPTY;
                SUBRING_GENERATED_BY_SUBRING_GENERATED]) in
  REPEAT GEN_TAC THEN INTRO_TAC "fld hom j jnz" THEN
  SUBGOAL_THEN `ring_inv f (j:B) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:B) IN ring_carrier
             (subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION
                                    {j, ring_inv f j})) j`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit; tz_sgops] THEN CONJ_TAC THENL
     [ALL_TAC; EXISTS_TAC `ring_inv f (j:B)` THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV]] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})`;
    `f:B ring`;
    `subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION
                          {j, ring_inv f j})`;
    `I:B->B`; `I:B->B`; `I:B->B`;
    `{ring_pow (subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j}))
                j n | n IN (:num)}`;
    `{}:B->bool`] TWO_CHART_CHART_ALG_LOCALIZATION) THEN
  REWRITE_TAC[tz_cha0; I_THM; RING_POW_SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tz_hinc] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_BETWEEN_SUBRINGS THEN
      REWRITE_TAC[RING_HOMOMORPHISM_I; IMAGE_I] THEN SET_TAC[];
      SUBGOAL_THEN
       `ring_pow f (j:B) =
        ring_pow (subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION
                                       {j})) j`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_POW_SUBRING_GENERATED]; ALL_TAC] THEN
      MATCH_MP_TAC RING_MULTSYS_POWERS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN
       `ring_pow f (j:B) n =
        ring_pow (subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION
                                       {j, ring_inv f j})) j n`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_POW_SUBRING_GENERATED];
        ASM_SIMP_TAC[RING_UNIT_POW]];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`]
          TWO_CHART_SUBRING_INV_POW_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f (ring_pow f j n) (y:B)`; `ring_pow f (j:B) n`] THEN
      ASM_REWRITE_TAC[tz_sgops; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_BETWEEN_SUBRINGS THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I; IMAGE_I; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})`;
      `f:B ring`; `I:B->B`;
      `IMAGE (h:A->B) (ring_carrier r) UNION {j, ring_inv f j}`; `x:B`]
     INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    REWRITE_TAC[tz_hinc; IMAGE_I] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[];
    REWRITE_TAC[tz_car; IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})`;
      `f:B ring`; `I:B->B`; `j:B`] INTEGRAL_ELEMENT_IMAGE) THEN
    ASM_REWRITE_TAC[tz_hinc; I_THM];
    FIRST_X_ASSUM(MP_TAC o SPEC `1:num`) THEN REWRITE_TAC[RING_POW_1] THEN
    ASM_SIMP_TAC[RING_POW_1];
    X_GEN_TAC `y:B` THEN ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNIV; tz_ops] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `b:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier f` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:B) IN ring_carrier(two_chart_chart_alg (r,f) (h:A->B) {j})` THEN
      REWRITE_TAC[two_chart_chart_alg] THEN
      MESON_TAC[tz_sgcar]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow f (j:B) n = ring_0 f)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_POW; FIELD_MUL_LINV;
                 RING_MUL_RID]]);;

(* h is a ring homomorphism from r into each chart algebra.               *)
let TWO_CHART_CHART_ALG_HOMOMORPHISM = prove
 (`!r f (h:A->B) s.
        ring_homomorphism(r,f) h
        ==> ring_homomorphism(r,two_chart_chart_alg (r,f) h s) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION s)`;
    `f:B ring`; `I:B->B`; `(h:A->B) c`] INTEGRAL_ELEMENT_IMAGE) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; FUN_IN_IMAGE]]);;
