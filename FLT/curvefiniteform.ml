(* ========================================================================= *)
(* Finite constant field forms of curves: a curve over an algebraic          *)
(* extension k' of F_p descends to a curve over a finite field k inside k',  *)
(* with function field l inside l', so that each place of a given finite set *)
(* is the only place over its restriction and keeps its degree.              *)
(* ========================================================================= *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "ANT/integral.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/valuation_ring.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "FLT/curveconstgenus.ml";;

let curvefiniteform_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two distinct places of a curve are separated by a function; over a finite *)
(* base field the algebraic constants of a function field are finite; the    *)
(* fibre of a place under an algebraic constant field extension is finite.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_SEPARATING_ELEMENT = prove
 (`!k l (h:A->B) v w.
        curve_place (k,l) h v /\ curve_place (k,l) h w /\ ~(v = w)
        ==> ?y. y IN ring_carrier l /\ y IN w /\ ~(y IN v)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(w:B->bool) SUBSET v` THENL
   [ASM_MESON_TAC[CURVE_PLACE_SUBSET_EQ]; ALL_TAC] THEN
  UNDISCH_TAC `~((w:B->bool) SUBSET v)` THEN
  REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` MP_TAC THENL
   [ASM_SMT_TAC[curve_place; valuation_subring; subring_of];
    ASM SET_TAC[]]);;

let CURVE_ALGEBRAIC_CONSTANTS_FINITE = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> FINITE {y | y IN ring_carrier l /\ algebraic_over (k,l) h y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_LSPACE_ZERO_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module k (algebra_module (k,l) (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h frag_0)`] CARD_MODULE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[field_extension];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET) o CONJUNCT1)] THEN
  ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED] THEN
  REWRITE_TAC[algebra_module] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `group_carrier(ring_additive_group l) INTER
              curve_lspace (k,l) (h:A->B) frag_0` THEN
  REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; RING_ADDITIVE_GROUP;
              curve_lspace] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_ORD_ALGEBRAIC) THEN
  ASM_SIMP_TAC[DEST_FRAG_0] THEN INT_ARITH_TAC);;

let CURVE_CONSTANT_EXTENSION_PLACE_FIBRE_FINITE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraic_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        curve_place (k,l) h v
        ==> FINITE {w | curve_place (k',l') h' w /\
                        {y | y IN ring_carrier l /\ j y IN w} = v}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_CONSTANT_EXTENSION_FIBRE_DEGREE_SUM) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\w:D->bool. curve_place_degree (k',l') (h':C->D) w`;
    `{w | curve_place (k',l') (h':C->D) w /\
          {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}`]
   NSUM_DEGENERATE) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; BETA_THM] THEN
    ASM_SMT_TAC[CURVE_PLACE_DEGREE_GE_1; ARITH_RULE `1 <=
      (n:num) ==> ~(n = 0)`];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_PLACE_DEGREE_GE_1) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A finite constant field level: the subfield generated by finitely many    *)
(* functions (one transcendental) is a curve over the finite field of        *)
(* constants it contains, with finite constants, algebraic over the          *)
(* subfield, and generating the function field with the constants.           *)
(* ------------------------------------------------------------------------- *)

let CURVE_CONSTANT_FIELD_FINITE_LEVEL =
  let LEVEL_KC = prove
   (`!k' l' (h':A->B) ts k l.
          field_extension (k',l') h' /\ ts SUBSET ring_carrier l' /\
          l = subfield_generated l' ts /\
          k = subfield_generated k'
               {a | a IN ring_carrier k' /\ h' a IN ring_carrier l}
          ==> ring_carrier k =
              {a | a IN ring_carrier k' /\ h' a IN ring_carrier l} /\
              {a | a IN ring_carrier k' /\ h' a IN ring_carrier l} subfield_of
                k' /\
              field_extension (k,k') I /\ field_extension (k,l) h' /\
              field_extension (l,l') I /\ ts SUBSET ring_carrier l`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k':A ring) /\ field (l':B ring) /\
                  ring_monomorphism (k',l') (h':A->B)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier (l:B ring) subfield_of l'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (h':A->B) (ring_carrier k') subfield_of l'` ASSUME_TAC
      THENL
     [MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `k':A ring` THEN ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier k' /\
       (h':A->B) a IN ring_carrier l} subfield_of k'`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`;
       `ring_carrier (l:B ring) INTER IMAGE (h':A->B) (ring_carrier k')`]
       SUBFIELD_OF_MONOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[SUBFIELD_OF_INTER; INTER_SUBSET] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier (k:A ring) =
      {a | a IN ring_carrier k' /\ (h':A->B) a IN ring_carrier l}`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\ field_extension (k,k') (I:A->A) /\
      field_extension (l,l') (I:B->B) /\ ts SUBSET ring_carrier l /\
      ring_0 k = ring_0 k' /\ ring_1 k = ring_1 k' /\ ring_neg k = ring_neg k'
        /\
      ring_add k = ring_add k' /\ ring_mul (k:A ring) = ring_mul k' /\
      ring_0 l = ring_0 l' /\ ring_1 l = ring_1 l' /\ ring_neg l = ring_neg l'
        /\
      ring_add l = ring_add l' /\ ring_mul (l:B ring) = ring_mul l'`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
                   CONJUNCT2 SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th))))) THEN
    ASM_REWRITE_TAC[field_extension] THEN
    UNDISCH_TAC `ring_monomorphism (k',l') (h':A->B)` THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[]) in
  let LEVEL_POW_FIXED_ALGEBRAIC = prove
   (`!k l (h:A->B) x n.
          field_extension (k,l) h /\ x IN ring_carrier l /\ 2 <= n /\
          ring_pow l x n = x
          ==> algebraic_over (k,l) h x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    ASM_CASES_TAC `x:B = ring_0 l` THENL
     [ASM_MESON_TAC[ALGEBRAIC_OVER_0]; ALL_TAC] THEN
    SUBGOAL_THEN `?m. n = SUC m /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `(n:num) - 1` THEN UNDISCH_TAC `2 <= (n:num)` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`; `m:num`]
      ALGEBRAIC_OVER_POW_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_pow l (x:B) m = ring_1 l` SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      EXISTS_TAC `l:B ring` THEN EXISTS_TAC `x:B` THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1;
                   RING_MUL_RID] THEN
      UNDISCH_TAC `ring_pow l (x:B) n = x` THEN
      ASM_REWRITE_TAC[ring_pow];
      ASM_SIMP_TAC[ALGEBRAIC_OVER_1]]) in
  let LEVEL_ALG = prove
   (`!k' l' (h':A->B) p ts k l.
          field_extension (k',l') h' /\ prime p /\
          (!a. a IN ring_carrier k' ==> ?n. 0 < n /\ ring_pow k' a
            (p EXP n) = a) /\
          ts SUBSET ring_carrier l' /\
          subfield_generated l' (IMAGE h' (ring_carrier k') UNION ts) = l' /\
          l = subfield_generated l' ts /\ field_extension (k,k') I
          ==> algebraic_extension (k,k') I /\
              (!s a. a IN ring_carrier k'
                     ==> algebraic_over (subfield_generated l' s,l') I
                       (h' a)) /\
              algebraic_extension (l,l') I /\
              subring_generated l'
               (ring_carrier l UNION IMAGE h' (ring_carrier k')) = l'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k':A ring) /\ field (l':B ring) /\
                  ring_homomorphism (k',l') (h':A->B)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k'
                      ==> ?m. 2 <= m /\ ring_pow k' a m = a`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN EXISTS_TAC `p EXP n` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `p EXP 1` THEN
      ASM_SIMP_TAC[EXP_1; PRIME_GE_2; LE_EXP] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!s a. a IN ring_carrier k'
                        ==> algebraic_over (subfield_generated l' s,l') I
                                           ((h':A->B) a)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC LEVEL_POW_FIXED_ALGEBRAIC THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW
        th)]) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[algebraic_extension] THEN X_GEN_TAC `a:A` THEN
      DISCH_TAC THEN
      UNDISCH_TAC `!a:A. a IN ring_carrier k'
                      ==> ?m. 2 <= m /\ ring_pow k' a m = a` THEN
      DISCH_THEN(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC LEVEL_POW_FIXED_ALGEBRAIC THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (subfield_generated l' ts,l') (I:B->B)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[algebraic_extension] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_carrier(subfield_generated l'
          (IMAGE (h':A->B) (ring_carrier k') UNION ts)) SUBSET
        {y | algebraic_over (subfield_generated l' ts,l') I y}`
      MP_TAC THENL
       [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[SUBFIELD_OF_ALGEBRAIC_OVER] THEN
        REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`I:B->B`; `subfield_generated l' (ts:B->bool)`;
          `l':B ring`; `z:B`] ALGEBRAIC_OVER_IMAGE) THEN
        ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`l':B ring`; `ts:B->bool`]
          SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THEN
        ASM SET_TAC[];
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l' (ts:B->bool)`; `l':B ring`;
      `IMAGE (h':A->B) (ring_carrier k')`] FIELD_ALGEBRAIC_EXTENSION) THEN
    ASM_SIMP_TAC[IMAGE_I; FORALL_IN_IMAGE] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_UNION_LEFT] THEN
    ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[]) in
  let LEVEL_FINITE_GENERATORS = prove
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
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]) in
  let LEVEL_FINITE = prove
   (`!k' l' (h':A->B) k0 x ts l.
          field_extension (k',l') h' /\ field_extension (k0,k') I /\
          (!s a. a IN ring_carrier k'
                 ==> algebraic_over (subfield_generated l' s,l') I (h' a)) /\
          transcendental_over (k',l') h' x /\
          finite_extension
           (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l') I /\
          FINITE ts /\ ts SUBSET ring_carrier l' /\ x IN ts /\
          l = subfield_generated l' ts /\
          IMAGE h' (ring_carrier k0) SUBSET ring_carrier l /\
          field_extension (k0,l) h'
          ==> transcendental_over (k0,l) h' x /\
              finite_extension
               (subfield_generated l (x INSERT IMAGE h'
                 (ring_carrier k0)),l) I`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k':A ring) /\ field (l':B ring)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (l:B ring,l') I /\ ts SUBSET ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[transcendental_over] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
      UNDISCH_TAC `transcendental_over (k',l') (h':A->B) x` THEN
      REWRITE_TAC[transcendental_over] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC ALGEBRAIC_OVER_FIELD_EXTENSION THEN
      MAP_EVERY EXISTS_TAC [`I:A->A`; `k0:A ring`] THEN
      ASM_REWRITE_TAC[I_O_ID] THEN
      MP_TAC(ISPECL [`h':A->B`; `I:B->B`; `k0:A ring`; `l:B ring`; `l':B ring`;
        `x:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ABBREV_TAC `s = (x:B) INSERT IMAGE (h':A->B) (ring_carrier k0)` THEN
    SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier (l:B ring) SUBSET ring_carrier l'` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier (k0:A ring) SUBSET ring_carrier k'` ASSUME_TAC
      THENL
     [UNDISCH_TAC `field_extension (k0,k') (I:A->A)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
      SIMP_TAC[ring_homomorphism; IMAGE_I];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier(subfield_generated l' s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated l' s) SUBSET
      ring_carrier(subfield_generated l'
        ((x:B) INSERT IMAGE (h':A->B) (ring_carrier k')))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN EXPAND_TAC "s" THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated l'
        ((x:B) INSERT IMAGE (h':A->B) (ring_carrier k'))) SUBSET
      ring_carrier(subfield_generated l'
        (ring_carrier(subfield_generated l' s) UNION
         IMAGE (h':A->B) (ring_carrier k')))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
      SUBGOAL_THEN `(x:B) IN s` MP_TAC THENL
       [EXPAND_TAC "s" THEN SET_TAC[]; ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:B. t IN ts ==> algebraic_over (subfield_generated l' s,l') I t`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `algebraic_over (subfield_generated l'
          ((x:B) INSERT IMAGE (h':A->B) (ring_carrier k')),l') I t`
      ASSUME_TAC THENL
       [UNDISCH_TAC `finite_extension
           (subfield_generated l' ((x:B) INSERT IMAGE (h':A->B)
             (ring_carrier k')),l') I` THEN
        DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
        REWRITE_TAC[algebraic_extension] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `subfield_generated l' (s:B->bool)`;
        `subfield_generated l' ((x:B) INSERT IMAGE (h':A->B)
          (ring_carrier k'))`;
        `l':B ring`; `t:B`] ALGEBRAIC_OVER_TRANS) THEN
      REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      REWRITE_TAC[algebraic_extension] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l' (s:B->bool)`; `l':B ring`;
        `ring_carrier(subfield_generated l'
           ((x:B) INSERT IMAGE (h':A->B) (ring_carrier k')))`; `y:B`]
        ALGEBRAIC_OVER_SUBFIELD_GENERATED) THEN
      REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL [`I:B->B`; `subfield_generated l' (s:B->bool)`; `l':B ring`;
        `IMAGE (h':A->B) (ring_carrier k')`]
        ALGEBRAIC_OVER_SUBFIELD_GENERATED_ALGEBRAIC) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FORALL_IN_IMAGE;
        IMAGE_I] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l':B ring`; `s:B->bool`; `ts:B->bool`]
      LEVEL_FINITE_GENERATORS) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `subfield_generated l' ((s:B->bool) UNION ts) = l`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l':B ring`; `ts:B->bool`; `s:B->bool`]
        SUBFIELD_GENERATED_UNION_LEFT) THEN
      SUBGOAL_THEN `ring_carrier(subfield_generated l' ts) UNION s =
                    ring_carrier(subfield_generated l' (ts:B->bool))`
      SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[UNION_COMM];
      ASM_REWRITE_TAC[]]) in
  let LEVEL_PRIME_SUBFIELD_FINITE = prove
   (`!r:A ring.
          prime(ring_char r)
          ==> FINITE(ring_carrier(subfield_generated r {}))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PRIME_SUBFIELD_EQ_SUBRING] THEN
    SUBGOAL_THEN `~(ring_char(r:A ring) = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (ring_of_int (r:A ring))
                      {n:int | &0 <= n /\ n < &(ring_char r)}` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_INT_SEG] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `n:int` THEN EXISTS_TAC `n rem &(ring_char(r:A ring))` THEN
    REWRITE_TAC[RING_OF_INT_REM] THEN
    MP_TAC(ISPECL [`n:int`; `&(ring_char(r:A ring)):int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN SIMP_TAC[]) in
  let LEVEL_PRIME = prove
   (`!k' l' (h':A->B) ts k l.
          field_extension (k',l') h' /\ ts SUBSET ring_carrier l' /\
          l = subfield_generated l' ts /\
          k = subfield_generated k'
               {a | a IN ring_carrier k' /\ h' a IN ring_carrier l}
          ==> ring_carrier (subfield_generated k' {}) SUBSET
              ring_carrier k /\
              field_extension (subfield_generated k' {},k') I /\
              field_extension (subfield_generated k' {},l) h' /\
              IMAGE h' (ring_carrier (subfield_generated k' {})) SUBSET
              ring_carrier l`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `ts:B->bool`;
      `k:A ring`; `l:B ring`] LEVEL_KC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ring_carrier (subfield_generated k' {}) SUBSET
                  ring_carrier (k:A ring)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ASSUME `ring_carrier (k:A ring) =
         {a | a IN ring_carrier k' /\ (h':A->B) a IN ring_carrier l}`] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_ELIM_THM; RING_0] THEN
      SUBGOAL_THEN `ring_homomorphism (k',l') (h':A->B) /\ field (l:B ring) /\
                    ring_0 l = ring_0 l'` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; field_extension;
                      CONJUNCT2 SUBFIELD_GENERATED];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h':A->B) (ring_0 k') = ring_0 l` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; REWRITE_TAC[RING_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `subfield_generated k' {} =
                  subfield_generated (k:A ring) {}` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      UNDISCH_TAC `k = subfield_generated k'
               {a | a IN ring_carrier k' /\ (h':A->B) a IN ring_carrier l}` THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; ASSUME
       `{a | a IN ring_carrier k' /\ (h':A->B) a IN ring_carrier l}
        subfield_of k'`] THEN
      REWRITE_TAC[GSYM(ASSUME `ring_carrier (k:A ring) =
         {a | a IN ring_carrier k' /\ (h':A->B) a IN ring_carrier l}`)] THEN
      MP_TAC(ISPEC `subfield_generated k' {}:A ring` RING_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (subfield_generated k {},k)
                  (I:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET_TRANS];
      MATCH_MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
       [`I:A->A`; `I:A->A`; `subfield_generated k {}:A ring`;
        `k:A ring`; `k':A ring`] FIELD_EXTENSION_TRANS)) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
       [`I:A->A`; `h':A->B`; `subfield_generated k {}:A ring`;
        `k:A ring`; `l:B ring`] FIELD_EXTENSION_TRANS)) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `{}:A->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      ASM SET_TAC[]]) in
  prove
   (`!k' l' (h':A->B) p x ts k l.
          field_extension (k',l') h' /\ prime p /\ ring_char k' = p /\
          (!a. a IN ring_carrier k' ==> ?n. 0 < n /\ ring_pow k' a
            (p EXP n) = a) /\
          transcendental_over (k',l') h' x /\
          finite_extension
           (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l') I /\
          curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k') /\
          FINITE ts /\ ts SUBSET ring_carrier l' /\ x IN ts /\
          subfield_generated l' (IMAGE h' (ring_carrier k') UNION ts) = l' /\
          l = subfield_generated l' ts /\
          k = subfield_generated k'
               {a | a IN ring_carrier k' /\ h' a IN ring_carrier l}
          ==> ring_carrier k =
              {a | a IN ring_carrier k' /\ h' a IN ring_carrier l} /\
              FINITE (ring_carrier k) /\
              field_extension (k,k') I /\ field_extension (k,l) h' /\
              field_extension (l,l') I /\ perfect_field k /\
              algebraic_extension (k,k') I /\ algebraic_extension (l,l') I /\
              transcendental_over (k,l) h' x /\
              finite_extension
               (subfield_generated l (x INSERT IMAGE h'
                 (ring_carrier k)),l) I /\
              finitely_generated_extension (k,l) h' /\ curve_over (k,l) h' /\
              subring_generated l'
               (ring_carrier l UNION IMAGE h' (ring_carrier k')) = l' /\
              (!y. algebraic_over (k,l) h' y ==> y IN IMAGE h'
                (ring_carrier k)) /\
              curve_lspace (k,l) h' frag_0 = IMAGE h' (ring_carrier k) /\
              ts SUBSET ring_carrier l`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `ts:B->bool`;
      `k:A ring`; `l:B ring`] LEVEL_KC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `ts:B->bool`;
      `k:A ring`; `l:B ring`] LEVEL_PRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `p:num`; `ts:B->bool`;
      `k:A ring`; `l:B ring`] LEVEL_ALG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `k:A ring`; `x:B`;
      `ts:B->bool`; `l:B ring`] LEVEL_FINITE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`;
      `subfield_generated k' {}:A ring`; `x:B`;
      `ts:B->bool`; `l:B ring`] LEVEL_FINITE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated k' {}:A ring`; `l:B ring`;
        `h':A->B`; `x:B`] CURVE_ALGEBRAIC_CONSTANTS_FINITE) THEN
      ASM_SIMP_TAC[LEVEL_PRIME_SUBFIELD_FINITE] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `IMAGE (h':A->B) (ring_carrier k) SUBSET
        {y | y IN ring_carrier l /\
             algebraic_over (subfield_generated k' {},l) h' y}`
      MP_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(h':A->B) a IN ring_carrier l /\ a IN ring_carrier k'`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
        MP_TAC(SPEC `a:A` (ASSUME `!a. a IN ring_carrier k'
                           ==> ?n. 0 < n /\ ring_pow k' (a:A) (p EXP n) = a`))
                             THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
        MATCH_MP_TAC LEVEL_POW_FIXED_ALGEBRAIC THEN EXISTS_TAC `p EXP n` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `p:num` THEN
          ASM_SIMP_TAC[PRIME_GE_2] THEN
          GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
          REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        TRANS_TAC EQ_TRANS `(h':A->B)(ring_pow k a (p EXP n))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h':A->B`]
            RING_HOMOMORPHISM_POW) THEN
          ANTS_TAC THENL
           [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          AP_TERM_TAC THEN
          MP_TAC(ISPECL [`k:A ring`; `k':A ring`; `I:A->A`]
            RING_HOMOMORPHISM_POW) THEN
          ANTS_TAC THENL
           [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o SPECL [`a:A`; `p EXP n`]) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
          FINITE_SUBSET)) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
        MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN
        ASM_SMT_TAC[field_extension; ring_monomorphism]];
      ALL_TAC] THEN
    SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_FIELD_IMP_PERFECT; field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_over (k,l) (h':A->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `finitely_generated_extension (k,l) (h':A->B)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. algebraic_over (k,l) (h':A->B) y ==> y IN IMAGE h' (ring_carrier k)`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
      SUBGOAL_THEN `algebraic_over (k',l') (h':A->B) y` MP_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
         [`I:A->A`; `h':A->B`; `k:A ring`; `k':A ring`; `l':B ring`; `y:B`]
         ALGEBRAIC_OVER_FIELD_EXTENSION)) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`h':A->B`; `I:B->B`; `k:A ring`; `l:B ring`;
          `l':B ring`; `y:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
        ASM_SIMP_TAC[I_O_ID; I_THM; FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
        ASM_SMT_TAC[field_extension];
        DISCH_TAC] THEN
      MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `y:B`]
        CURVE_CONSTANTS_BASE_ALGEBRAIC) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_lspace (k,l) (h':A->B) frag_0 = IMAGE h' (ring_carrier k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [ALL_TAC;
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; curve_lspace; IN_ELIM_THM;
                    DEST_FRAG_0; BETA_THM; INT_ADD_RID] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(h':A->B) a IN ring_carrier l` ASSUME_TAC THENL
         [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
        DISJ2_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h':A->B`; `w:B->bool`;
          `(h':A->B) a`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SMT_TAC[curve_place]] THEN
      REWRITE_TAC[SUBSET; curve_lspace; IN_ELIM_THM; DEST_FRAG_0; BETA_THM;
                  INT_ADD_RID] THEN
      X_GEN_TAC `y:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 k:A` THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0;
                      FIELD_EXTENSION_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier l'` ASSUME_TAC THENL
       [MP_TAC(ASSUME `field_extension (l,l') (I:B->B)`) THEN
        REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    IMAGE_I] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(y:B) IN curve_lspace (k',l') (h':A->B) frag_0` MP_TAC THENL
       [REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; BETA_THM;
                    INT_ADD_RID] THEN
        ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
        X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `{z | z IN ring_carrier l /\ (z:B) IN w}`)
          THEN
        ANTS_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h':A->B`;
            `I:B->B`; `w:B->bool`] CURVE_PLACE_RESTRICT) THEN
          ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
          UNDISCH_TAC `curve_place (k',l') (h':A->B) w` THEN
          REWRITE_TAC[curve_place] THEN ASM SET_TAC[];
          DISCH_TAC] THEN
        MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `w:B->bool`;
          `y:B`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h':A->B`;
          `{z | z IN ring_carrier l /\ (z:B) IN w}`; `y:B`]
          CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_ELIM_THM]] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h':A->B`;
            `I:B->B`; `w:B->bool`] CURVE_PLACE_RESTRICT) THEN
        ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        UNDISCH_TAC `curve_place (k',l') (h':A->B) w` THEN
        REWRITE_TAC[curve_place] THEN ASM SET_TAC[];
        ASM_REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
        X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM SET_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Every curve over an algebraic extension of a prime field has a form over  *)
(* a finite field in which a given finite set of places has singleton fibres *)
(* with the same degrees.                                                    *)
(* ------------------------------------------------------------------------- *)

(* k' algebraic over F_p (every a has a^(p^n) = a, n > 0), l' a function     *)
(* field over k' (finite over k'(x), x transcendental), constants of l' are  *)
(* k'; for a finite set W of places there are a finite subfield k of k' and  *)
(* a subfield l of l' over k with l' integral over l and generated by l and  *)
(* k', l a curve over k with constants k, and for w in W the places of l'    *)
(* over the restriction of w to l are just w, of the same degree. The rings  *)
(* k, l are on the types of k', l' (inclusions I); the restriction of w to l *)
(* is {y | y IN ring_carrier l /\ y IN w}; the fibre over it is the set of   *)
(* places w' of (k',l') with the same restriction.                           *)
let EXISTS_FINITE_CONSTANTFIELD_FORM_FIBERCONSTANTS_EQ_SINGLETON = prove
 (`!(k':A ring) (l':B ring) (h':A->B) p W.
        field_extension (k',l') h' /\ prime p /\ ring_char k' = p /\
        (!a. a IN ring_carrier k' ==> ?n. 0 < n /\ ring_pow k' a
          (p EXP n) = a) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h'
                (ring_carrier k')),l') I) /\
        curve_over (k',l') h' /\
        curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k') /\
        FINITE W /\ (!w. w IN W ==> curve_place (k',l') h' w)
        ==> ?k l. FINITE (ring_carrier k) /\
                  field_extension (k,k') I /\ field_extension (k,l) h' /\
                  field_extension (l,l') I /\ algebraic_extension (l,l') I /\
                  curve_over (k,l) h' /\ finitely_generated_extension
                    (k,l) h' /\
                  subring_generated l'
                   (ring_carrier l UNION IMAGE h' (ring_carrier k')) = l' /\
                  curve_lspace (k,l) h' frag_0 = IMAGE h' (ring_carrier k) /\
                  !w. w IN W
                      ==> {w' | curve_place (k',l') h' w' /\
                                {y | y IN ring_carrier l /\ y IN w'} =
                                {y | y IN ring_carrier l /\ y IN w}} = {w} /\
                          curve_place_degree (k,l) h'
                            {y | y IN ring_carrier l /\ y IN w} =
                          curve_place_degree (k',l') h' w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_extension (k',l') (h':A->B)` MP_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC o CONJUNCT2 o
      REWRITE_RULE[finitely_generated_extension])] THEN
  SUBGOAL_THEN
   `!s. (x:B) INSERT t SUBSET s /\ s SUBSET ring_carrier l'
        ==> subfield_generated l'
             (IMAGE (h':A->B) (ring_carrier k') UNION s) = l'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ring_carrier(subfield_generated l'
                 (IMAGE (h':A->B) (ring_carrier k') UNION t))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL];
      MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `l1 = subfield_generated l' ((x:B) INSERT t)` THEN
  ABBREV_TAC `k1 = subfield_generated k'
     {a | a IN ring_carrier k' /\ (h':A->B) a IN ring_carrier l1}` THEN
  MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `p:num`; `x:B`;
    `(x:B) INSERT t`; `k1:A ring`; `l1:B ring`]
    CURVE_CONSTANT_FIELD_FINITE_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT; INSERT_SUBSET] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> curve_place (k1,l1) (h':A->B)
             {y | y IN ring_carrier l1 /\ y IN w}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k1:A ring`; `l1:B ring`; `l':B ring`; `h':A->B`;
      `I:B->B`; `w:B->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `curve_place (k',l') (h':A->B) w` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[curve_place] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> FINITE {w' | curve_place (k',l') (h':A->B) w' /\
                         {y | y IN ring_carrier l1 /\ y IN w'} =
                         {y | y IN ring_carrier l1 /\ y IN w}}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k1:A ring`; `l1:B ring`; `k':A ring`; `l':B ring`;
      `h':A->B`; `h':A->B`; `I:A->A`; `I:B->B`;
      `{y | y IN ring_carrier l1 /\ (y:B) IN w}`]
      CURVE_CONSTANT_EXTENSION_PLACE_FIBRE_FINITE) THEN
    ASM_SIMP_TAC[I_THM; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w. ?y. curve_place (k',l') (h':A->B) v /\ curve_place (k',l') h' w /\
              ~(v = w)
              ==> y IN ring_carrier l' /\ y IN w /\ ~(y IN v)`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    MESON_TAC[CURVE_PLACE_SEPARATING_ELEMENT];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `sep:(B->bool)->(B->bool)->B` THEN DISCH_TAC] THEN
  ABBREV_TAC
   `sepset = UNIONS (IMAGE (\w. IMAGE ((sep:(B->bool)->(B->bool)->B) w)
      ({w' | curve_place (k',l') (h':A->B) w' /\
             {y | y IN ring_carrier l1 /\ y IN w'} =
             {y | y IN ring_carrier l1 /\ y IN w}} DELETE w)) W)` THEN
  SUBGOAL_THEN `FINITE (sepset:B->bool) /\ sepset SUBSET ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sepset" THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; FINITE_IMAGE;
                 FINITE_DELETE; UNIONS_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `l = subfield_generated l' (((x:B) INSERT t) UNION sepset)` THEN
  ABBREV_TAC `k = subfield_generated k'
     {a | a IN ring_carrier k' /\ (h':A->B) a IN ring_carrier l}` THEN
  MP_TAC(ISPECL [`k':A ring`; `l':B ring`; `h':A->B`; `p:num`; `x:B`;
    `((x:B) INSERT t) UNION sepset`; `k:A ring`; `l:B ring`]
    CURVE_CONSTANT_FIELD_FINITE_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION; IN_INSERT; IN_UNION;
                    INSERT_SUBSET; UNION_SUBSET] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `ring_carrier l1 SUBSET ring_carrier (l:B ring)` ASSUME_TAC
  THENL
   [MAP_EVERY EXPAND_TAC ["l"; "l1"] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `k:A ring` THEN EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k',l') (h':A->B) w` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h':A->B) {y | y IN ring_carrier l /\ y IN w}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h':A->B`;
      `I:B->B`; `w:B->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `curve_place (k',l') (h':A->B) w` THEN
    REWRITE_TAC[curve_place] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `w':B->bool` THEN EQ_TAC THENL
     [STRIP_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `w':B->bool = w` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(w:B->bool = w')` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`w:B->bool`; `w':B->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(sep:(B->bool)->(B->bool)->B) w w' IN sepset`
    ASSUME_TAC THENL
     [EXPAND_TAC "sepset" THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
      EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM SET_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':A ring`; `l':B ring`;
    `h':A->B`; `h':A->B`; `I:A->A`; `I:B->B`;
    `{y | y IN ring_carrier l /\ (y:B) IN w}`]
    CURVE_CONSTANT_EXTENSION_FIBRE_DEGREE_SUM) THEN
  ASM_SIMP_TAC[I_THM; IMAGE_I; NSUM_SING] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

the_interface := curvefiniteform_saved_interface;;
