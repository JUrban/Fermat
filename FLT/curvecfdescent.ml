(* ========================================================================= *)
(* Descent of a curve over an algebraically closed field k of characteristic *)
(* 0 to a countable algebraically closed subfield k0 of k:                   *)
(* CURVE_CONSTANT_FIELD_DESCENT_FINSET (plus the canonical divisor),         *)
(* CURVE_CONSTANT_FIELD_DESCENT and _CORRESPONDENCE (a finite family of      *)
(* algebraic and finite extensions descends with it). The subfields are k0 = *)
(* subfield_generated k s0, l0 = subfield_generated l t0, subfield_generated *)
(* (m i) (u0 i). Route: a finite generating set b of l over k(x); finitely   *)
(* many constants c in k make b UNION t algebraic over k_c(x); s0 = the      *)
(* algebraic closure of k_c in k (countable, embeds in complex_ring by       *)
(* COUNTABLE_FIELD_COMPLEX_EMBEDDING); t0 = x, h(k0), b, t.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

needs "Multivariate/complex_field.ml";;
needs "Library/fieldtheory.ml";;
needs "FLT/fieldcomplexembed.ml";;
needs "FLT/curvecfext.ml";;
needs "FLT/curvebasechange.ml";;

(* ------------------------------------------------------------------------- *)
(* Helpers: algebraic generators, finitely many constants, the algebraic     *)
(* closure of the constants, and the descent core.                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_CONSTANT_FIELD_DESCENT_ALGEBRAIC_MONO = prove
 (`!l s t (y:B).
        field l /\ s SUBSET t /\
        algebraic_over (subfield_generated l s,l) I y
        ==> algebraic_over (subfield_generated l t,l) I y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,l) I` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; RING_MONOMORPHISM_I]; ALL_TAC] THEN
  ASM_SIMP_TAC[ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED] THEN
  MATCH_MP_TAC ALGEBRAIC_OVER_SUBRING_GENERATED_MONO THEN
  EXISTS_TAC `s:B->bool` THEN
  ASM_MESON_TAC[ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED]);;

let CURVE_CONSTANT_FIELD_DESCENT_FINITE_CONSTANTS =
  let algebraic_finite_constants = prove
   (`!k l (h:A->B) x y.
          field_extension (k,l) h /\ x IN ring_carrier l /\
          algebraic_over
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y
          ==> ?c. FINITE c /\ c SUBSET ring_carrier k /\
                  algebraic_over
                   (subfield_generated l (x INSERT IMAGE h c),l) I y`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {x:B}`; `l:B ring`;
                   `IMAGE (h:A->B) (ring_carrier k)`; `y:B`]
           ALGEBRAIC_SPAN_FINITARY) THEN
    ASM_SIMP_TAC[ALGEBRAIC_SPAN_FIELD; IMAGE_I; SUBFIELD_GENERATED_UNION_LEFT;
                 IN_ELIM_THM; SET_RULE `{a:B} UNION s = a INSERT s`] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `ring_carrier k:A->bool`; `t:B->bool`]
           FINITE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:A->bool` THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!k l (h:A->B) x u.
          field_extension (k,l) h /\ x IN ring_carrier l /\ FINITE u /\
          (!y. y IN u
               ==> algebraic_over
                    (subfield_generated l (x INSERT IMAGE h (ring_carrier
                        k)),l)
                    I y)
          ==> ?c. FINITE c /\ c SUBSET ring_carrier k /\
                  !y. y IN u
                      ==> algebraic_over
                           (subfield_generated l (x INSERT IMAGE h c),l) I y`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN
     `!y. ?c. y IN u
              ==> FINITE c /\ c SUBSET ring_carrier k /\
                  algebraic_over
                   (subfield_generated l (x INSERT IMAGE (h:A->B) c),l) I y`
    MP_TAC THENL
     [ASM_SMT_TAC[algebraic_finite_constants]; ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:B->A->bool`) THEN
    EXISTS_TAC `UNIONS (IMAGE (c:B->A->bool) u)` THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; UNIONS_SUBSET]
        THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_CONSTANT_FIELD_DESCENT_ALGEBRAIC_MONO THEN
    EXISTS_TAC `x INSERT IMAGE (h:A->B) (c(y:B))` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> (x:B) INSERT IMAGE (f:A->B) s SUBSET x INSERT IMAGE f t`)
         THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_IMAGE] THEN ASM_MESON_TAC[]);;

let CURVE_CONSTANT_FIELD_DESCENT_ALGEBRAIC_CLOSURE =
  let countable_subfield_generated = prove
   (`!r (s:A->bool).
          field r /\ COUNTABLE s
          ==> COUNTABLE(ring_carrier(subfield_generated r s))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(prove_recursive_functions_exist num_RECURSION
     `(f:num->A->bool) 0 = ring_0 r INSERT ring_1 r INSERT s /\
      (!n. f(SUC n) =
           f n UNION IMAGE (ring_neg r) (f n) UNION IMAGE (ring_inv r) (f n)
               UNION
           IMAGE (\z. ring_add r (FST z) (SND z)) (f n CROSS f n) UNION
           IMAGE (\z. ring_mul r (FST z) (SND z)) (f n CROSS f n))`) THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!n. COUNTABLE((f:num->A->bool) n)` ASSUME_TAC THENL
     [INDUCT_TAC THEN
      ASM_SIMP_TAC[COUNTABLE_INSERT; COUNTABLE_UNION; COUNTABLE_IMAGE;
                   COUNTABLE_CROSS];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m n. m <= n ==> (f:num->A->bool) m SUBSET f n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC `UNIONS (IMAGE (f:num->A->bool) (:num))` THEN
    ASM_SIMP_TAC[COUNTABLE_UNIONS; COUNTABLE_IMAGE; NUM_COUNTABLE;
                 FORALL_IN_IMAGE] THEN
    REWRITE_TAC[SUBSET] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INDUCT THEN
    REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN
     `!m n a b. (a:A) IN f m /\ (b:A) IN f n
                ==> a IN f(MAX m n) /\ b IN f(MAX m n)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(f:num->A->bool) m SUBSET f(MAX m n) /\
                    f n SUBSET f(MAX m n)`
      MP_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
        ASM SET_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[IN_INSERT];
      EXISTS_TAC `0` THEN ASM_REWRITE_TAC[IN_INSERT];
      EXISTS_TAC `0` THEN ASM_REWRITE_TAC[IN_INSERT];
      X_GEN_TAC `a:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
      EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))) THEN
      EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `a:A` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) (X_CHOOSE_TAC `n:num`)))) THEN
      EXISTS_TAC `SUC(MAX m n)` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `n:num`; `a:A`; `b:A`] o
        check (fun th -> length(fst(strip_forall(concl th))) = 4)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC `(a:A,b:A)` THEN ASM_REWRITE_TAC[IN_CROSS; FST; SND];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) (X_CHOOSE_TAC `n:num`)))) THEN
      EXISTS_TAC `SUC(MAX m n)` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `n:num`; `a:A`; `b:A`] o
        check (fun th -> length(fst(strip_forall(concl th))) = 4)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC `(a:A,b:A)` THEN ASM_REWRITE_TAC[IN_CROSS; FST; SND]]) in
  prove
   (`!k (c:A->bool) s0.
          algebraically_closed_field k /\ ring_char k = 0 /\
          FINITE c /\ c SUBSET ring_carrier k /\
          s0 = {z | algebraic_over (subfield_generated k c,k) I z}
          ==> c SUBSET s0 /\ s0 SUBSET ring_carrier k /\
              algebraically_closed_field (subfield_generated k s0) /\
              COUNTABLE (ring_carrier (subfield_generated k s0)) /\
              ring_char (subfield_generated k s0) = 0 /\
              (?e. ring_monomorphism (subfield_generated k s0,complex_ring)
                  e)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    SUBGOAL_THEN `field_extension (subfield_generated k c,k) (I:A->A)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN s0 <=> algebraic_over (subfield_generated k c,k) I z`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `ring_carrier(subfield_generated k c) SUBSET (s0:A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k (c:A->bool)`; `k:A ring`]
        ALGEBRAIC_OVER_IMAGE_SUBSET) THEN
      ASM_REWRITE_TAC[IMAGE_I; SUBSET; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) SUBSET s0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `c:A->bool`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s0:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[ALGEBRAIC_OVER_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subfield_generated k s0) SUBSET (s0:A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k (c:A->bool)`; `k:A ring`;
                     `s0:A->bool`]
        ALGEBRAIC_OVER_SUBFIELD_GENERATED_ALGEBRAIC) THEN
      ASM_REWRITE_TAC[IMAGE_I] THEN
      ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> s UNION t = t`] THEN
      ASM_REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `COUNTABLE(ring_carrier(subfield_generated k (s0:A->bool)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated k (c:A->bool)`;
                     `subfield_generated k (s0:A->bool)`; `I:A->A`]
        ALGEBRAIC_EXTENSION_COUNTABLE) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[countable_subfield_generated;
                   FINITE_IMP_COUNTABLE] THEN
      REWRITE_TAC[algebraic_extension] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
        ASM_SIMP_TAC[SUBFIELD_GENERATED_MONO];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRAIC_OVER_SUBFIELD_GENERATED
            THEN
        ASM_REWRITE_TAC[IMAGE_I] THEN
        UNDISCH_TAC `(x:A) IN ring_carrier(subfield_generated k s0)` THEN
        UNDISCH_TAC
         `ring_carrier(subfield_generated k s0) SUBSET (s0:A->bool)` THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `s0 = {z | algebraic_over (subfield_generated k c,k) I (z:A)}`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM]; ALL_TAC] THEN
      MATCH_MP_TAC ALGEBRAIC_CLOSURE_SUBFIELD_ALGCLOSED THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC COUNTABLE_FIELD_COMPLEX_EMBEDDING THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_CHAR_SUBFIELD_GENERATED]]);;

let CURVE_CONSTANT_FIELD_DESCENT_FINITE_GENERATORS = prove
 (`!l (s:B->bool) u.
        field l /\ s SUBSET ring_carrier l /\
        FINITE u /\ u SUBSET ring_carrier l /\
        (!y. y IN u ==> algebraic_over (subfield_generated l s,l) I y)
        ==> finite_extension
             (subfield_generated (subfield_generated l (s UNION u)) s,
              subfield_generated l (s UNION u)) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(s UNION u) SUBSET ring_carrier(subfield_generated l (s UNION u:B->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[UNION_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l s) SUBSET
    ring_carrier(subfield_generated l (s UNION u:B->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l (s UNION u)) s =
    subfield_generated l (s:B->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated l (s:B->bool)`;
    `subfield_generated l (s UNION u:B->bool)`; `u:B->bool`]
   FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`I:B->B`; `subfield_generated l (s:B->bool)`; `l:B ring`;
      `ring_carrier(subfield_generated l (s UNION u:B->bool))`; `y:B`]
     ALGEBRAIC_OVER_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN ASM SET_TAC[];
    REWRITE_TAC[IMAGE_I] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `field(subring_generated (subfield_generated l (s UNION u))
           (ring_carrier(subfield_generated l s) UNION u:B->bool))`
  MP_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED) THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l (s UNION u))
     (ring_carrier(subfield_generated l s) UNION u) =
    subfield_generated l (s UNION u:B->bool)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `ring_carrier(subfield_generated l s) UNION u:B->bool`;
      `s UNION u:B->bool`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_UNION_LEFT];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let CURVE_CONSTANT_FIELD_DESCENT_CORE = prove
 (`!k l (h:A->B) x b t c s0 t0.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        FINITE b /\ b SUBSET ring_carrier l /\
        subfield_generated l (x INSERT IMAGE h (ring_carrier k) UNION b) = l /\
        FINITE t /\ t SUBSET ring_carrier l /\
        c SUBSET s0 /\ s0 SUBSET ring_carrier k /\
        (!y. y IN b UNION t
             ==> algebraic_over
                  (subfield_generated l (x INSERT IMAGE h c),l) I y) /\
        t0 = x INSERT
             (IMAGE h (ring_carrier (subfield_generated k s0)) UNION b UNION t)
        ==> t0 SUBSET ring_carrier l /\
            field_extension
             (subfield_generated k s0,subfield_generated l t0) h /\
            transcendental_over
             (subfield_generated k s0,subfield_generated l t0) h x /\
            finite_extension
             (subfield_generated (subfield_generated l t0)
               (x INSERT IMAGE h (ring_carrier (subfield_generated k s0))),
              subfield_generated l t0) I /\
            subfield_generated l
             (IMAGE h (ring_carrier k) UNION
              ring_carrier (subfield_generated l t0)) = l /\
            t SUBSET ring_carrier (subfield_generated l t0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
  SUBGOAL_THEN `field_extension(subfield_generated k s0,k) (I:A->A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated k s0) SUBSET ring_carrier(k:A ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
    REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->bool) SUBSET ring_carrier(subfield_generated k s0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `s0:A->bool` THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(subfield_generated k s0,l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_FROM_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier(subfield_generated k s0)) SUBSET
    ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[IMAGE_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (subfield_generated l t0)
       (x INSERT IMAGE (h:A->B) (ring_carrier (subfield_generated k s0))),
      subfield_generated l t0) (I:B->B)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      `(x:B) INSERT IMAGE (h:A->B) (ring_carrier(subfield_generated k s0))`;
      `b UNION t:B->bool`] CURVE_CONSTANT_FIELD_DESCENT_FINITE_GENERATORS) THEN
    REWRITE_TAC[SET_RULE `((x:B) INSERT s) UNION t = x INSERT (s UNION t)`]
        THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; INSERT_SUBSET] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_CONSTANT_FIELD_DESCENT_ALGEBRAIC_MONO THEN
    EXISTS_TAC `x INSERT IMAGE (h:A->B) c` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> (x:B) INSERT s SUBSET x INSERT t`) THEN
    ASM_SIMP_TAC[IMAGE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN t0 /\
    IMAGE (h:A->B) (ring_carrier(subfield_generated k s0)) SUBSET t0 /\
    b SUBSET t0 /\ t SUBSET t0 /\ t0 SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:B) IN ring_carrier l`; `(b:B->bool) SUBSET ring_carrier l`;
      `(t:B->bool) SUBSET ring_carrier l`;
      `IMAGE (h:A->B) (ring_carrier(subfield_generated k s0)) SUBSET
       ring_carrier l`] THEN
    SET_TAC[];
    FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl))] THEN
  SUBGOAL_THEN `t0 SUBSET ring_carrier(subfield_generated l t0:B ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(subfield_generated l t0,l) (I:B->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l t0) SUBSET ring_carrier(l:B ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
    REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier(subfield_generated l t0)` ASSUME_TAC
  THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated k s0,subfield_generated l t0)
                   (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[transcendental_over] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `I:B->B`; `subfield_generated k s0:A ring`;
      `subfield_generated l t0:B ring`; `l:B ring`; `x:B`]
     ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 FIELD_EXTENSION_IMP_MONOMORPHISM; I_THM; I_O_ID] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`I:A->A`; `h:A->B`; `subfield_generated k s0:A ring`; `k:A ring`;
      `l:B ring`; `x:B`] ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[I_O_ID];
    TRANS_TAC EQ_TRANS
     `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k) UNION b)`
    THEN CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN REWRITE_TAC[GSYM UNION_SUBSET] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `IMAGE (h:A->B) (ring_carrier k) UNION
      ring_carrier(subfield_generated l t0)` THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(x:B) IN ring_carrier(subfield_generated l t0)`;
        `(b:B->bool) SUBSET t0`;
        `t0 SUBSET ring_carrier(subfield_generated l t0:B ring)`] THEN
      SET_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_REWRITE_TAC[UNION_SUBSET]];
    ASM_MESON_TAC[SUBSET_TRANS]]);;

let CURVE_CONSTANT_FIELD_DESCENT_FINSET = prove
 (`!k l (h:A->B) t.
      algebraically_closed_field k /\ ring_char k = 0 /\
      field_extension (k,l) h /\ curve_over (k,l) h /\
      (?x. transcendental_over (k,l) h x /\
           finite_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) /\
      FINITE t /\ t SUBSET ring_carrier l
      ==> ?s0 t0.
            s0 SUBSET ring_carrier k /\ t0 SUBSET ring_carrier l /\
            algebraically_closed_field (subfield_generated k s0) /\
            COUNTABLE (ring_carrier (subfield_generated k s0)) /\
            (?e. ring_monomorphism (subfield_generated k s0,complex_ring) e) /\
            field_extension
             (subfield_generated k s0,subfield_generated l t0) h /\
            curve_over (subfield_generated k s0,subfield_generated l t0) h /\
            curve_has_canonical_divisor
             (subfield_generated k s0,subfield_generated l t0) h /\
            (?x. transcendental_over
                  (subfield_generated k s0,subfield_generated l t0) h x /\
                 finite_extension
                  (subfield_generated (subfield_generated l t0)
                    (x INSERT
                     IMAGE h (ring_carrier (subfield_generated k s0))),
                   subfield_generated l t0) I) /\
            subfield_generated l
             (IMAGE h (ring_carrier k) UNION
              ring_carrier (subfield_generated l t0)) = l /\
            t SUBSET ring_carrier (subfield_generated l t0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))
    SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:B->B`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`] FIELD_EXTENSION_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `ring_carrier l:B->bool`]
   FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  REWRITE_TAC[IMAGE_I] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF; SUBFIELD_GENERATED_RING_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k) UNION b) =
    l`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SUBFIELD_GENERATED_UNION_LEFT] THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN b UNION t
        ==> algebraic_over
             (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),
              l) I y`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MAP_EVERY UNDISCH_TAC
     [`(b:B->bool) SUBSET ring_carrier l`; `(t:B->bool) SUBSET ring_carrier l`]
    THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b UNION t:B->bool`]
   CURVE_CONSTANT_FIELD_DESCENT_FINITE_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_UNION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A->bool`]
    CURVE_CONSTANT_FIELD_DESCENT_ALGEBRAIC_CLOSURE) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{z | algebraic_over (subfield_generated k c,k) (I:A->A) z}`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`{z | algebraic_over (subfield_generated k c,k) (I:A->A) z}`,
           `s0:A->bool`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:B->bool`; `t:B->bool`;
    `c:A->bool`; `s0:A->bool`;
    `x INSERT
     (IMAGE (h:A->B) (ring_carrier (subfield_generated k s0)) UNION b UNION
         t)`]
   CURVE_CONSTANT_FIELD_DESCENT_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`x INSERT
     (IMAGE (h:A->B) (ring_carrier (subfield_generated k s0)) UNION b UNION
         t)`,
           `t0:B->bool`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `separable_extension
     (subfield_generated (subfield_generated l t0)
       (x INSERT IMAGE (h:A->B) (ring_carrier (subfield_generated k s0))),
      subfield_generated l t0) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                 RING_CHAR_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (subfield_generated k s0,subfield_generated l t0) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`s0:A->bool`; `t0:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN
    ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; FIELD_SUBFIELD_GENERATED];
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]);;

let CURVE_CONSTANT_FIELD_DESCENT = prove
 (`!k l (h:A->B).
      algebraically_closed_field k /\ ring_char k = 0 /\
      field_extension (k,l) h /\ curve_over (k,l) h /\
      (?x. transcendental_over (k,l) h x /\
           finite_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I)
      ==> ?s0 t0.
            s0 SUBSET ring_carrier k /\ t0 SUBSET ring_carrier l /\
            algebraically_closed_field (subfield_generated k s0) /\
            COUNTABLE (ring_carrier (subfield_generated k s0)) /\
            (?e. ring_monomorphism (subfield_generated k s0,complex_ring) e) /\
            field_extension
             (subfield_generated k s0,subfield_generated l t0) h /\
            curve_over (subfield_generated k s0,subfield_generated l t0) h /\
            curve_has_canonical_divisor
             (subfield_generated k s0,subfield_generated l t0) h /\
            (?x. transcendental_over
                  (subfield_generated k s0,subfield_generated l t0) h x /\
                 finite_extension
                  (subfield_generated (subfield_generated l t0)
                    (x INSERT
                     IMAGE h (ring_carrier (subfield_generated k s0))),
                   subfield_generated l t0) I) /\
            subfield_generated l
             (IMAGE h (ring_carrier k) UNION
              ring_carrier (subfield_generated l t0)) = l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{}:B->bool`]
    CURVE_CONSTANT_FIELD_DESCENT_FINSET) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;
