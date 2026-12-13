(* ========================================================================= *)
(* Unipotent slices of test functions. Part 1: the decay sum over a          *)
(* fractional ideal at infinity balanced by a unit and the uniform           *)
(* derivative bounds of a compactly supported smooth function composed with  *)
(* a compact family of injective affine maps. Part 2: the unipotent slice x  *)
(* |-> f(g1 u(x) g2) of a factorizable test function is an adelic pure       *)
(* tensor, with its archimedean and finite factors. General lemmas are       *)
(* top-level theorems.                                                       *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: real, pinned    *)
(* after the needs; the interface is restored at the end.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 15 theorems of this file are kept.  *)

needs "Multivariate/gamma.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/binomial.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "FLT/cinfinity.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/adelicschwartz.ml";;
needs "FLT/adele_gltopology.ml";;

let unipotentslice_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Finite sets of index lists of bounded length (a top-level copy of a       *)
(* local lemma of FLT/cinfinity.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_LISTS_LENGTH_LE_ALL = prove
 (`!(s:A->bool) n. FINITE s ==> FINITE {l | LENGTH l <= n /\ ALL (\x. x IN s)
   l}`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{[]:A list}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; LE; LENGTH_EQ_NIL]
      THEN
    MESON_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `([]:A list) INSERT
                IMAGE (\p:A#(A list). CONS (FST p) (SND p))
                 (s CROSS {l | LENGTH l <= n /\ ALL (\x:A. x IN s) l})` THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; FST; SND] THEN
    LIST_INDUCT_TAC THEN
    REWRITE_TAC[LENGTH; ALL; NOT_CONS_NIL; CONS_11; LE_SUC] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A unit of the ring of integers balances a positive weight y on the        *)
(* infinite places up to a bounded factor.                                   *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_UNIT_BALANCE =
  let lemma0 = prove
   (`!(P:B->bool) (m:B->num) (y:B->real).
       FINITE P /\ ~(P = {}) /\ (!w. w IN P ==> 1 <= m w /\ &0 < y w)
       ==> sum P (\w. &(m w) *
                      (log(product P (\w. y w pow m w)) / &(nsum P m) -
                       log(y w))) = &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (&(nsum P (m:B->num)):real)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_SUM] THEN
      TRANS_TAC REAL_LTE_TRANS `sum (P:B->bool) (\w. &1)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[SUM_CONST; REAL_MUL_RID; REAL_OF_NUM_LT; LT_NZ;
                     CARD_EQ_0];
        MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[REAL_OF_NUM_LE]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_LDISTRIB] THEN ASM_SIMP_TAC[SUM_SUB; SUM_RMUL] THEN
    ASM_SIMP_TAC[LOG_PRODUCT; REAL_POW_LT; LOG_POW] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ; REAL_SUB_REFL]) in
  let lemma1 = prove
   (`!(P:B->bool) (m:B->num) (y:B->real) (z:B->real) r0.
       (!w. w IN P ==> 1 <= m w /\ &0 < y w /\ &0 < z w) /\
       (!w. w IN P
            ==> abs(&(m w) *
                    (log(product P (\w. y w pow m w)) / &(nsum P m) -
                     log(y w)) -
                    &(m w) * log(z w)) <= r0)
       ==> !w. w IN P
               ==> exp(log(product P (\w. y w pow m w)) / &(nsum P m) -
                       max (&0) r0) <= y w * z w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B`)) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `q = log(product P (\w:B. y w pow m w)) / &(nsum P (m:B->num))` THEN
    ABBREV_TAC `(c:real) = &((m:B->num) w)` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= (c:real)` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:B->real) w * z w = exp(log(y w) + log(z w))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM LOG_MUL; EXP_LOG; REAL_LT_MUL]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    ASM_CASES_TAC `q - log((y:B->real) w) - log((z:B->real) w) <= &0` THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`(c:real) - &1`;
                  `q - log((y:B->real) w) - log((z:B->real) w)`]
      REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC) in
  prove
   (`!k:A ring.
       number_field k
       ==> ?r. &0 <= r /\
               !y:(A->real)->real.
                 (!w. w IN infinite_places k ==> &0 < y w)
                 ==> ?u. ring_unit (ring_of_integers k) u /\
                         !w. w IN infinite_places k
                             ==> exp(log(product (infinite_places k)
                                      (\w. y w pow
                                        CARD {g | g IN complex_embeddings k /\
                                                  (\x. norm(g x)) = w})) /
                                     &(nsum (infinite_places k)
                                        (\w. CARD
                                          {g | g IN complex_embeddings k /\
                                               (\x. norm(g x)) = w})) - r)
                                 <= y w * w u`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
    SUBGOAL_THEN `~(infinite_places(k:A ring) = {})` ASSUME_TAC THENL
     [REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_UNIT_LOG_APPROXIMATION) THEN
    DISCH_THEN(X_CHOOSE_THEN `r0:real` (LABEL_TAC "app")) THEN
    EXISTS_TAC `max (&0) (r0:real)` THEN
    REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN
    X_GEN_TAC `y:(A->real)->real` THEN DISCH_TAC THEN
    REMOVE_THEN "app" (MP_TAC o SPEC
     `\w:A->real.
        &(CARD {g | g IN complex_embeddings (k:A ring) /\
                    (\x. norm(g x)) = w}) *
        (log(product (infinite_places k)
               (\w. (y:(A->real)->real) w pow
                    CARD {g | g IN complex_embeddings k /\
                              (\x. norm(g x)) = w})) /
         &(nsum (infinite_places k)
              (\w. CARD {g | g IN complex_embeddings k /\
                             (\x. norm(g x)) = w})) -
         log(y w))`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`infinite_places(k:A ring)`;
        `\w:A->real. CARD {g | g IN complex_embeddings (k:A ring) /\
                                (\x. norm(g x)) = w}`;
        `y:(A->real)->real`] lemma0) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[INFINITE_PLACES_DEGREE];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!w:A->real. w IN infinite_places k ==> &0 < w u`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_PLACES_POS THEN
      EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        DISCH_TAC THEN
        UNDISCH_TAC `ring_unit (ring_of_integers k) (u:A)` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPEC
          `subring_generated k (ring_carrier(ring_of_integers k)):A ring`
          RING_UNIT_0) THEN
        REWRITE_TAC[SUBRING_GENERATED; TRIVIAL_RING_SUBRING_GENERATED;
                    CONJUNCT2 RING_OF_INTEGERS_SUBRING] THEN
        ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; NUMBER_FIELD_IMP_FIELD]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
       [`infinite_places(k:A ring)`;
        `\w:A->real. CARD {g | g IN complex_embeddings (k:A ring) /\
                                (\x. norm(g x)) = w}`;
        `y:(A->real)->real`; `\w:A->real. w(u:A)`; `r0:real`] lemma1) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INFINITE_PLACES_DEGREE]);;

(* ------------------------------------------------------------------------- *)
(* For s a nonzero integer, the sum over nonzero x with s x integral of      *)
(* the products of inv((1 + y w * w x) pow M) is bounded by C times the      *)
(* inverse of the weighted product of y, for weights y of product >= 1.      *)
(* ------------------------------------------------------------------------- *)

let EXISTS_SUM_PROD_INV_ONE_ADD_MUL_POW_LE =
  let lemma_rt = prove
   (`!B S ws wu wx wa yv.
       &0 < S /\ &0 < ws /\ ws <= S /\ &0 < wu /\ &0 <= wx /\ &0 <= B /\
       &0 < yv /\ B <= yv * wu /\ wu * wa = ws * wx
       ==> B / S * wa <= yv * wx`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(wa:real) = inv wu * (ws * wx)` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(wu:real) * wa = ws * wx`; `&0 < (wu:real)`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(B:real) / S * (inv wu * (ws * wx)) = (B / wu) * ((ws / S) * wx)`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(yv:real) * ((ws / S) * wx)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ];
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID]]) in
  let lemma_f = prove
   (`!a b n m. &0 <= a /\ a <= b /\ m <= n
               ==> inv((&1 + b) pow n) <= inv((&1 + a) pow m)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `(&1 + (b:real)) pow m` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]]]) in
  prove
   (`!(k:A ring) s N.
       number_field k /\ s IN ring_carrier(ring_of_integers k) /\
       ~(s = ring_0 k)
       ==> ?M C. &0 <= C /\
                 !y. (!w. w IN infinite_places k ==> &0 < y w) /\
                     &1 <= product (infinite_places k)
                            (\w. y w pow
                                 CARD {g | g IN complex_embeddings k /\
                                           (\x. norm(g x)) = w})
                     ==> !t. FINITE t /\
                             (!x. x IN t
                                  ==> x IN ring_carrier k /\
                                      ~(x = ring_0 k) /\
                                      ring_mul k s x IN
                                      ring_carrier(ring_of_integers k))
                             ==> sum t (\x. product (infinite_places k)
                                              (\w. inv((&1 + y w * w x) pow
                                                       M)))
                                 <= C * inv(product (infinite_places k)
                                     (\w. y w pow
                                          CARD {g | g IN complex_embeddings k /\
                                                    (\x. norm(g x)) = w})
                                     pow N)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `m = \w:A->real. CARD {g | g IN complex_embeddings (k:A ring) /\
                                          (\x. norm(g x)) = w}` THEN
    SUBGOAL_THEN
     `!w:A->real. CARD {g | g IN complex_embeddings (k:A ring) /\
                            (\x. norm(g x)) = w} = m w`
    (LABEL_TAC "mfold") THENL
     [EXPAND_TAC "m" THEN REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mfold" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
    SUBGOAL_THEN `~(infinite_places(k:A ring) = {})` ASSUME_TAC THENL
     [REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w:A->real. w IN infinite_places k ==> 1 <= m w`
    ASSUME_TAC THENL
     [USE_THEN "mfold" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[INFINITE_PLACES_DEGREE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!w:A->real. w IN infinite_places k ==> &0 < w s`
    ASSUME_TAC THENL [ASM_SMT_TAC[INFINITE_PLACES_POS]; ALL_TAC] THEN
    ABBREV_TAC `S = sum (infinite_places k) (\w:A->real. w s)` THEN
    SUBGOAL_THEN `!w:A->real. w IN infinite_places k ==> w s <= S`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\w:A->real. w(s:A)`; `S:real`;
                     `infinite_places(k:A ring)`] SUM_POS_BOUND) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (S:real)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY] o
        check (is_neg o concl)) THEN
      DISCH_THEN(X_CHOOSE_TAC `w0:A->real`) THEN
      TRANS_TAC REAL_LTE_TRANS `(w0:A->real) s` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP NUMBER_FIELD_UNIT_BALANCE
      (ASSUME `number_field (k:A ring)`)) THEN
    USE_THEN "mfold" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bal"))) THEN
    ABBREV_TAC `t0 = exp(--r) / S` THEN
    SUBGOAL_THEN `&0 < (t0:real)` ASSUME_TAC THENL
     [EXPAND_TAC "t0" THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_EXP_POS_LT];
      ALL_TAC] THEN
    ABBREV_TAC `D = nsum (infinite_places k) (m:(A->real)->num)` THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`;
                   `0:num`; `D * N:num`; `t0:real`]
           MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
                    FRACTIONAL_IDEAL_CARRIER) THEN
      REWRITE_TAC[IMAGE_I] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_FRACTION_FIELD];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N0:num` (MP_TAC o SPEC `N0:num`)) THEN
    REWRITE_TAC[LE_REFL; CONJUNCT1 real_pow; REAL_MUL_LID] THEN
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "wt")) THEN
    MAP_EVERY EXISTS_TAC
     [`2 * N0`; `max (&0) C1 * (exp r * S) pow (D * N)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    X_GEN_TAC `y:(A->real)->real` THEN STRIP_TAC THEN
    X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
    ABBREV_TAC `Y = product (infinite_places k) (\w:A->real. y w pow m w)` THEN
    REMOVE_THEN "bal" (MP_TAC o SPEC `y:(A->real)->real`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uw"))) THEN
    REMOVE_THEN "uw" (MP_TAC o REWRITE_RULE[ETA_AX]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "uw") THEN
    SUBGOAL_THEN `(&0:real) < &D` ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN ASM_SIMP_TAC[REAL_OF_NUM_SUM] THEN
      TRANS_TAC REAL_LTE_TRANS `sum (infinite_places(k:A ring)) (\w. &1)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[SUM_CONST; REAL_MUL_RID; REAL_OF_NUM_LT; LT_NZ;
                     CARD_EQ_0];
        MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[REAL_OF_NUM_LE]];
      ALL_TAC] THEN
    ABBREV_TAC `A = exp(log Y / &D)` THEN
    SUBGOAL_THEN `&1 <= (A:real) /\ A pow D = Y` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "A" THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_DIV THEN
        ASM_SIMP_TAC[LOG_POS; REAL_LT_IMP_LE];
        REWRITE_TAC[GSYM REAL_EXP_N] THEN
        ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
        MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w:A->real. w IN infinite_places k
                  ==> A * exp(--r) <= y w * w(u:A)`
    (LABEL_TAC "uw2") THENL
     [EXPAND_TAC "A" THEN REWRITE_TAC[GSYM REAL_EXP_ADD; GSYM real_sub] THEN
      USE_THEN "uw" ACCEPT_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `ui = ring_inv (ring_of_integers k) (u:A)` THEN
    SUBGOAL_THEN
     `(u:A) IN ring_carrier(ring_of_integers k) /\ u IN ring_carrier k /\
      ui IN ring_carrier(ring_of_integers k) /\ ui IN ring_carrier k /\
      ring_mul k u ui = ring_1 k /\ ~(u = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r /\ s /\ t /\ u)
                         ==> p /\ q /\ r /\ s /\ t /\ u`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; DISCH_TAC] THEN
      EXPAND_TAC "ui" THEN ASM_SIMP_TAC[RING_INV] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `u:A`] RING_MUL_RINV) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_unit (ring_of_integers k) (u:A)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC
        `subring_generated k (ring_carrier(ring_of_integers k)):A ring`
        RING_UNIT_0) THEN
      REWRITE_TAC[SUBRING_GENERATED; TRIVIAL_RING_SUBRING_GENERATED;
                  CONJUNCT2 RING_OF_INTEGERS_SUBRING] THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN t
            ==> ring_mul k ui (ring_mul k s x) IN
                ring_carrier(ring_of_integers k) /\
                ring_mul k ui (ring_mul k s x) IN ring_carrier k /\
                ~(ring_mul k ui (ring_mul k s x) = ring_0 k) /\
                ring_mul k u (ring_mul k ui (ring_mul k s x)) =
                ring_mul k s x`
    (LABEL_TAC "ax") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ s /\ (s ==> r)
                         ==> p /\ q /\ r /\ s`) THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ui:A`;
                       `ring_mul k s (x:A)`] RING_MUL) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL; RING_MUL_LID];
        DISCH_TAC THEN DISCH_TAC THEN
        UNDISCH_TAC
         `ring_mul k u (ring_mul k ui (ring_mul k s x)) =
          ring_mul k s (x:A)` THEN
        ASM_SIMP_TAC[RING_MUL_RZERO] THEN
        CONV_TAC(RAND_CONV SYM_CONV) THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]];
      ALL_TAC] THEN
    ABBREV_TAC `tq = (A:real) * t0` THEN
    SUBGOAL_THEN `t0 <= tq /\ &0 <= (tq:real)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "tq" THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(x:A) (w:A->real).
        x IN t /\ w IN infinite_places k
        ==> &0 <= tq * w(ring_mul k ui (ring_mul k s x)) /\
            tq * w(ring_mul k ui (ring_mul k s x)) <=
            (y:(A->real)->real) w * w x`
    (LABEL_TAC "key") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "ax" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `(x:A) IN ring_carrier k /\ ~(x = ring_0 k) /\
        ring_mul k s x IN ring_carrier(ring_of_integers k)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `&0 < (w:A->real) u /\ &0 < w x /\
        &0 < w(ring_mul k ui (ring_mul k s x))`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[INFINITE_PLACES_POS]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`A * exp(--r)`; `S:real`; `(w:A->real) s`;
                     `(w:A->real) u`; `(w:A->real) x`;
                     `(w:A->real)(ring_mul k ui (ring_mul k s x))`;
                     `(y:(A->real)->real) w`] lemma_rt) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT CONJ_TAC THEN
        FIRST
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE] THEN
          ASM_REAL_ARITH_TAC;
          USE_THEN "uw2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `u:A`;
                         `ring_mul k ui (ring_mul k s (x:A))`]
                        INFINITE_PLACES_MUL) THEN
          MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `s:A`; `x:A`]
                        INFINITE_PLACES_MUL) THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REFL_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MAP_EVERY EXPAND_TAC ["tq"; "t0"] THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(real_infinite_places(k:A ring)) /\
      FINITE(complex_infinite_places k) /\
      DISJOINT (real_infinite_places k) (complex_infinite_places k) /\
      real_infinite_places k UNION complex_infinite_places k =
      infinite_places k`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET]; ASM_SMT_TAC[FINITE_SUBSET];
        REWRITE_TAC[complex_infinite_places] THEN SET_TAC[];
        REWRITE_TAC[complex_infinite_places] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:(A->real)->real.
        product (infinite_places k) f =
        product (real_infinite_places k) f *
        product (complex_infinite_places k) f`
    (LABEL_TAC "psplit") THENL
     [GEN_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check
        (is_eq o concl)) THEN
      ASM_SIMP_TAC[PRODUCT_UNION];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum t (\x:A.
        product (real_infinite_places k)
          (\v. inv((&1 + tq * v(ring_mul k ui (ring_mul k s x))) pow N0)) *
        product (complex_infinite_places k)
          (\v. inv((&1 + tq * v(ring_mul k ui (ring_mul k s x))) pow
                   (2 * N0))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "psplit" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN
      FIRST
       [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) ==> &0 <= &1 + a`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        SUBGOAL_THEN `(w:A->real) IN infinite_places k` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SMT_TAC[INFINITE_PLACES_POS];
        MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(w:A->real) IN infinite_places k` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        USE_THEN "key" (MP_TAC o SPECL [`x:A`; `w:A->real`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        SUBGOAL_THEN `&0 <= (y:(A->real)->real) w * w x` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC lemma_f THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(C1:real) * inv(tq pow (D * N))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\x:A. ring_mul k ui (ring_mul k s x)`;
        `\x:A. product (real_infinite_places k)
                 (\v. inv((&1 + tq * v x) pow N0)) *
               product (complex_infinite_places k)
                 (\v. inv((&1 + tq * v x) pow (2 * N0)))`;
        `t:A->bool`] SUM_IMAGE) THEN
      ANTS_TAC THENL
       [MAP_EVERY X_GEN_TAC [`x1:A`; `x2:A`] THEN STRIP_TAC THEN
        MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `s:A`] THEN
        ASM_SIMP_TAC[] THEN
        USE_THEN "ax" (fun th -> MP_TAC(SPEC `x1:A` th) THEN
                                 MP_TAC(SPEC `x2:A` th)) THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "wt" MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      USE_THEN "ax" (fun th -> MESON_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `inv((tq:real) pow (D * N)) = (exp r * S) pow (D * N) * inv(Y pow N)`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["tq"; "t0"] THEN
      REWRITE_TAC[REAL_POW_MUL] THEN
      SUBGOAL_THEN `(A:real) pow (D * N) = Y pow N` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM REAL_POW_POW]; ALL_TAC] THEN
      REWRITE_TAC[real_div; REAL_POW_MUL; REAL_INV_MUL; REAL_POW_INV;
                  REAL_INV_INV; REAL_EXP_NEG] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. The unipotent slice s |-> fq(g1 u(s) g2) over a topological       *)
(* ring: compact support set, and Schwartz-Bruhat when fq is locally         *)
(* constant with compact support (the finite factor).                        *)
(* ------------------------------------------------------------------------- *)

let GL2_UNIPOTENT_SLICE_COMPACT_SUPPORT = prove
 (`!(r:A ring) (top:A topology) (fq:A^2^2->B) c z g1 g2.
     topspace top = ring_carrier r /\
     continuous_map (prod_topology top top,top)
                    (\x. ring_add r (FST x) (SND x)) /\
     continuous_map (top,top) (ring_neg r) /\
     continuous_map (prod_topology top top,top)
                    (\x. ring_mul r (FST x) (SND x)) /\
     compact_in (general_linear_topology r top:(A^2^2)topology) c /\
     (!g. g IN group_carrier(general_linear_group r) /\ ~(g IN c)
          ==> fq g = z) /\
     g1 IN group_carrier(general_linear_group r) /\
     g2 IN group_carrier(general_linear_group r)
     ==> ?K. compact_in top K /\
             !s. s IN ring_carrier r /\ ~(s IN K)
                 ==> fq(group_mul (general_linear_group r)
                          (group_mul (general_linear_group r) g1
                            (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)))
                          g2) = z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group r:(A^2^2)group)
                      (general_linear_topology r top)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN ring_carrier r
        ==> ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r:(A^2^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `top:A topology`]
      CONTINUOUS_MAP_GL2_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET;
                    FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `G = general_linear_group (r:A ring):(A^2^2)group` THEN
  EXISTS_TAC
   `IMAGE (\M:A^2^2. (group_mul G (group_mul G (group_inv G g1) M)
                                  (group_inv G g2))$1$2) c` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology r top:(A^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_topology r top:(A^2^2)topology`; `r:A ring`;
      `top:A topology`;
      `\M:A^2^2. group_mul G (group_mul G (group_inv G g1) M)
                             (group_inv G g2)`; `1`; `2`]
     CONTINUOUS_MAP_GENERAL_LINEAR_COMPONENTS) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    EXPAND_TAC "G" THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
      ALL_TAC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SMT_TAC[GROUP_INV];
    ALL_TAC] THEN
  X_GEN_TAC `s:A` THEN STRIP_TAC THEN
  ABBREV_TAC `u = ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r):A^2^2` THEN
  SUBGOAL_THEN `(u:A^2^2) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~((s:A) IN IMAGE (\M:A^2^2. (group_mul G (group_mul G (group_inv G g1) M)
                                  (group_inv G g2))$1$2) c)` THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `group_mul G (group_mul G g1 u) (g2:A^2^2)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_inv G g1)
       (group_mul G (group_mul G g1 u) g2)) (group_inv G g2) = (u:A^2^2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                 GROUP_MUL_RID] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    EXPAND_TAC "u" THEN REWRITE_TAC[RING_MAT2_COMPONENT]]);;

let GL2_UNIPOTENT_SLICE_SCHWARTZ_BRUHAT = prove
 (`!(r:A ring) (top:A topology) (fq:A^2^2->complex) g1 g2.
     topological_ring r top /\ hausdorff_space top /\
     (!g. g IN topspace(general_linear_topology r top:(A^2^2)topology)
          ==> ?v. open_in (general_linear_topology r top) v /\ g IN v /\
                  !h. h IN v ==> fq h = fq g) /\
     (?c. compact_in (general_linear_topology r top:(A^2^2)topology) c /\
          !g. g IN topspace(general_linear_topology r top) /\ ~(g IN c)
              ==> fq g = Cx(&0)) /\
     g1 IN group_carrier(general_linear_group r) /\
     g2 IN group_carrier(general_linear_group r)
     ==> schwartz_bruhat top
          (\s. fq(group_mul (general_linear_group r)
                    (group_mul (general_linear_group r) g1
                      (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)))
                    g2))`,
  REWRITE_TAC[topological_ring; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `top:A topology`; `fq:A^2^2->complex`;
                 `c:A^2^2->bool`; `Cx(&0)`; `g1:A^2^2`; `g2:A^2^2`]
    GL2_UNIPOTENT_SLICE_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `continuous_map (top,general_linear_topology r top:(A^2^2)topology)
      (\s. group_mul (general_linear_group r)
             (group_mul (general_linear_group r) g1
                (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))) g2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `topological_group (general_linear_group r:(A^2^2)group)
                        (general_linear_topology r top)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GL2_UNIPOTENT] THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET;
                  FORALL_IN_IMAGE] THEN
  DISCH_TAC THEN
  REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:complex->bool` THEN
    SUBGOAL_THEN
     `open_in (general_linear_topology r top:(A^2^2)topology)
        {g | g IN group_carrier(general_linear_group (r:A ring)) /\
             (fq:A^2^2->complex) g IN (w:complex->bool)}`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `g:A^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?v. open_in (general_linear_topology r top:(A^2^2)topology) v /\
            g IN v /\ !h. h IN v ==> (fq:A^2^2->complex) h = fq g`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `v:A^2^2->bool` THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `h:A^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(fq:A^2^2->complex) h = fq g` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "continuous_map")) THEN
    DISCH_THEN(MP_TAC o SPEC
     `{g | g IN group_carrier(general_linear_group (r:A ring)) /\
           (fq:A^2^2->complex) g IN (w:complex->bool)}`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `K:A->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Matrices over a product ring: the components of g1 u(s) g2.               *)
(* ------------------------------------------------------------------------- *)

let GL2_PROD_RING_MUL_FST_SND = prove
 (`!(r1:A ring) (r2:B ring) g1 g2 s.
     g1 IN group_carrier(general_linear_group(prod_ring r1 r2)) /\
     g2 IN group_carrier(general_linear_group(prod_ring r1 r2)) /\
     s IN ring_carrier(prod_ring r1 r2)
     ==> ring_matrix_map FST
          (group_mul (general_linear_group(prod_ring r1 r2))
            (group_mul (general_linear_group(prod_ring r1 r2)) g1
              (ring_mat2 (ring_1(prod_ring r1 r2)) s
                         (ring_0(prod_ring r1 r2)) (ring_1(prod_ring r1 r2))))
            g2) =
         ring_matrix_mul r1
          (ring_matrix_mul r1 (ring_matrix_map FST g1)
            (ring_mat2 (ring_1 r1) (FST s) (ring_0 r1) (ring_1 r1)))
          (ring_matrix_map FST g2) /\
         ring_matrix_map SND
          (group_mul (general_linear_group(prod_ring r1 r2))
            (group_mul (general_linear_group(prod_ring r1 r2)) g1
              (ring_mat2 (ring_1(prod_ring r1 r2)) s
                         (ring_0(prod_ring r1 r2)) (ring_1(prod_ring r1 r2))))
            g2) =
         ring_matrix_mul r2
          (ring_matrix_mul r2 (ring_matrix_map SND g1)
            (ring_mat2 (ring_1 r2) (SND s) (ring_0 r2) (ring_1 r2)))
          (ring_matrix_map SND g2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (prod_ring (r1:A ring) (r2:B ring))
      (ring_mat2 (ring_1(prod_ring r1 r2)) s (ring_0(prod_ring r1 r2))
                 (ring_1(prod_ring r1 r2)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[REWRITE_RULE[RING_HOMOMORPHISM_FST]
                (ISPECL [`prod_ring (r1:A ring) (r2:B ring)`; `r1:A ring`;
                         `FST:A#B->A`] RING_MATRIX_MAP_MUL);
               REWRITE_RULE[RING_HOMOMORPHISM_SND]
                (ISPECL [`prod_ring (r1:A ring) (r2:B ring)`; `r2:B ring`;
                         `SND:A#B->B`] RING_MATRIX_MAP_MUL);
               RING_MATRIX_MUL; RING_MATRIX_MAP_MAT2] THEN
  REWRITE_TAC[PROD_RING; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* A compact-support criterion for mixed_schwartz: a derivative system       *)
(* of continuous functions along lines, vanishing off a compact set.         *)
(* ------------------------------------------------------------------------- *)

let MIXED_SCHWARTZ_COMPACT_SUPPORT = prove
 (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex)
    (d:(((A->real)->real)#((A->real)->complex))list->
       ((A->real)->real)#((A->real)->complex)->complex) c.
     compact_in (mixed_space_topology k) c /\
     d [] = g /\
     (!x. x IN ring_carrier(mixed_space_ring k) /\ ~(x IN c)
          ==> g x = Cx(&0)) /\
     (!l. continuous_map (mixed_space_topology k,euclidean) (d l)) /\
     (!l e x. e IN ring_carrier(mixed_space_ring k) /\
              x IN ring_carrier(mixed_space_ring k)
              ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION (complex_infinite_places k)
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0)))
     ==> mixed_schwartz k g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "D"))))) THEN
  SUBGOAL_THEN
   `!(x:((A->real)->real)#((A->real)->complex)) e.
      x IN ring_carrier(mixed_space_ring k) /\
      e IN ring_carrier(mixed_space_ring k) /\ ~(x IN c)
      ==> ?r. &0 < r /\
              !s:real^1. dist(s,vec 0) < r
                ==> (RESTRICTION (real_infinite_places k)
                       (\v. FST x v + drop s * FST e v),
                     RESTRICTION (complex_infinite_places k)
                       (\v. SND x v + Cx(drop s) * SND e v)) IN
                    ring_carrier(mixed_space_ring k) /\
                    ~((RESTRICTION (real_infinite_places k)
                        (\v. FST x v + drop s * FST e v),
                       RESTRICTION (complex_infinite_places k)
                        (\v. SND x v + Cx(drop s) * SND e v)) IN c)`
  (LABEL_TAC "L") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (euclidean,mixed_space_topology k)
       (\s:real^1. (RESTRICTION (real_infinite_places k)
                     (\v. FST (x:((A->real)->real)#((A->real)->complex)) v +
                          drop s * FST
                            (e:((A->real)->real)#((A->real)->complex)) v),
                    RESTRICTION (complex_infinite_places k)
                     (\v. SND x v + Cx(drop s) * SND e v)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF;
                  CONTINUOUS_MAP_COMPONENTWISE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN
        REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
        REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_DROP];
        MP_TAC(ISPECL
         [`\s:real^1. SND (x:((A->real)->real)#((A->real)->complex)) v +
                      Cx(drop s) * SND
                        (e:((A->real)->real)#((A->real)->complex)) v`;
          `(:real^1)`] CONTINUOUS_MAP_EUCLIDEAN) THEN
        REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST]
          THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
        MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s:real^1. (RESTRICTION (real_infinite_places k)
                   (\v. FST (x:((A->real)->real)#((A->real)->complex)) v +
                        drop s * FST
                          (e:((A->real)->real)#((A->real)->complex)) v),
                  RESTRICTION (complex_infinite_places k)
                   (\v. SND x v + Cx(drop s) * SND e v)) IN
                 ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_space_ring; PROD_RING; IN_CROSS; PRODUCT_RING;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(RESTRICTION (real_infinite_places k)
        (\v. FST (x:((A->real)->real)#((A->real)->complex)) v +
             drop(vec 0:real^1) * FST
               (e:((A->real)->real)#((A->real)->complex)) v),
       RESTRICTION (complex_infinite_places k)
        (\v. SND x v + Cx(drop(vec 0:real^1)) * SND e v)) = x`
    ASSUME_TAC THENL
     [REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_RID; ETA_AX] THEN
      MP_TAC(ISPEC `x:((A->real)->real)#((A->real)->complex)` PAIR) THEN
      DISCH_THEN(fun th ->
        UNDISCH_TAC `(x:((A->real)->real)#((A->real)->complex)) IN
                     ring_carrier(mixed_space_ring k)` THEN
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM th]) THEN
      PURE_REWRITE_TAC[mixed_space_ring; PROD_RING; IN_CROSS; PRODUCT_RING;
                       IN_CARTESIAN_PRODUCT] THEN
      STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
      ASM_REWRITE_TAC[PAIR_EQ; RESTRICTION_FIXPOINT] THEN ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\s:real^1. (RESTRICTION (real_infinite_places k)
                    (\v. FST (x:((A->real)->real)#((A->real)->complex)) v +
                         drop s * FST
                           (e:((A->real)->real)#((A->real)->complex)) v),
                   RESTRICTION (complex_infinite_places k)
                    (\v. SND x v + Cx(drop s) * SND e v))`;
      `euclidean:(real^1)topology`; `mixed_space_topology (k:A ring)`;
      `topspace(mixed_space_topology (k:A ring)) DIFF c`]
     OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_IN_DIFF THEN
      REWRITE_TAC[OPEN_IN_TOPSPACE] THEN MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN
        THEN
      ASM_REWRITE_TAC[mixed_space_topology; HAUSDORFF_SPACE_PROD_TOPOLOGY;
                      HAUSDORFF_SPACE_PRODUCT_TOPOLOGY;
                      HAUSDORFF_SPACE_EUCLIDEANREAL; HAUSDORFF_SPACE_EUCLIDEAN];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM OPEN_IN; TOPSPACE_EUCLIDEAN; IN_UNIV; IN_DIFF;
                TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `vec 0:real^1`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_BALL] THEN
    ASM_SMT_TAC[DIST_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l (x:((A->real)->real)#((A->real)->complex)).
      ALL (\e. e IN ring_carrier(mixed_space_ring k)) l /\
      x IN ring_carrier(mixed_space_ring k) /\ ~(x IN c)
      ==> d l x = Cx(&0)`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN STRIP_TAC THEN
    USE_THEN "D" (MP_TAC o SPECL
     [`t:(((A->real)->real)#((A->real)->complex))list`;
      `h:((A->real)->real)#((A->real)->complex)`;
      `x:((A->real)->real)#((A->real)->complex)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "L" (MP_TAC o SPECL
     [`x:((A->real)->real)#((A->real)->complex)`;
      `h:((A->real)->real)#((A->real)->complex)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `((\s:real^1. Cx(&0)) has_vector_derivative
       (d:(((A->real)->real)#((A->real)->complex))list->
          ((A->real)->real)#((A->real)->complex)->complex)
       (CONS h t) x) (at (vec 0))`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
        (REWRITE_RULE[CONJ_ASSOC] HAS_VECTOR_DERIVATIVE_TRANSFORM_AT))) THEN
      DISCH_THEN(MP_TAC o SPECL [`\s:real^1. Cx(&0)`; `r:real`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
      MAP_EVERY EXISTS_TAC [`\s:real^1. Cx(&0)`; `vec 0:real^1`] THEN
      ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:((A->real)->real)#((A->real)->complex)->real.
        continuous_map (mixed_space_topology (k:A ring),euclideanreal) q /\
        (!x. x IN ring_carrier(mixed_space_ring k) /\ ~(x IN c) ==> q x = &0)
        ==> ?B. !x. x IN ring_carrier(mixed_space_ring k) ==> q x <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `compact_in euclideanreal
        (IMAGE (q:((A->real)->real)#((A->real)->complex)->real) c)`
    MP_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `mixed_space_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM real_compact_def] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `B:real` THEN
    X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:((A->real)->real)#((A->real)->complex)) IN c` THENL
     [ASM_SMT_TAC[REAL_ABS_LE; REAL_LE_TRANS];
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[mixed_schwartz] THEN
  EXISTS_TAC
   `\l. (d:(((A->real)->real)#((A->real)->complex))list->
           ((A->real)->real)#((A->real)->complex)->complex)
        (FILTER (\e. e IN ring_carrier(mixed_space_ring k)) l)` THEN
  REWRITE_TAC[FILTER] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`l:(((A->real)->real)#((A->real)->complex))list`; `n:num`; `v:A->real`] THEN
  ABBREV_TAC
   `l' = FILTER (\e. e IN ring_carrier(mixed_space_ring (k:A ring)))
                (l:(((A->real)->real)#((A->real)->complex))list)` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(mixed_space_ring k) /\ ~(x IN c)
        ==> (d:(((A->real)->real)#((A->real)->complex))list->
               ((A->real)->real)#((A->real)->complex)->complex) l' x =
            Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check
      (fun th -> is_forall(concl th) &&
                 can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "ALL")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "l'" THEN
    REWRITE_TAC[ALL_FILTER] THEN
    SPEC_TAC(`l:(((A->real)->real)#((A->real)->complex))list`,
             `l:(((A->real)->real)#((A->real)->complex))list`) THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b1. !x. x IN ring_carrier(mixed_space_ring k)
             ==> v IN real_infinite_places k
                 ==> abs(FST x v) pow n *
                     norm((d:(((A->real)->real)#((A->real)->complex))list->
                             ((A->real)->real)#((A->real)->complex)->complex)
                          l' x) <= b1`
  (X_CHOOSE_TAC `b1:real`) THENL
   [ASM_CASES_TAC `(v:A->real) IN real_infinite_places k` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SPACE_PROJ];
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[ETA_AX]];
      ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b2. !x. x IN ring_carrier(mixed_space_ring k)
             ==> v IN complex_infinite_places k
                 ==> norm(SND x v) pow n *
                     norm((d:(((A->real)->real)#((A->real)->complex))list->
                             ((A->real)->real)#((A->real)->complex)->complex)
                          l' x) <= b2`
  (X_CHOOSE_TAC `b2:real`) THENL
   [ASM_CASES_TAC `(v:A->real) IN complex_infinite_places k` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SPACE_PROJ];
        MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[ETA_AX]];
      ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  EXISTS_TAC `max (b1:real) (b2:real)` THEN ASM_SMT_TAC[REAL_LE_MAX]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of the mixed space map is real-affine along lines, and        *)
(* g1 u(a + t b) g2 is the pointwise line through g1 u(a) g2 in the          *)
(* direction g1 E12(b) g2 over the infinite adeles.                          *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_MAP_INVERSE_AFFINE = prove
 (`!(k:A ring)
    (Gi:((A->real)->real)#((A->real)->complex)->(A->complex)->complex)
    x e t.
     (!p. p IN ring_carrier(mixed_space_ring k)
          ==> Gi p IN ring_carrier(infinite_adele_ring k) /\
              mixed_space_map k (Gi p) = p) /\
     x IN ring_carrier(mixed_space_ring k) /\
     e IN ring_carrier(mixed_space_ring k)
     ==> Gi(RESTRICTION (real_infinite_places k)
              (\v. FST x v + t * FST e v),
            RESTRICTION (complex_infinite_places k)
              (\v. SND x v + Cx t * SND e v)) =
         RESTRICTION (complex_embeddings k) (\w. Gi x w + Cx t * Gi e w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(y:((A->real)->real)#((A->real)->complex)) v.
      y IN ring_carrier(mixed_space_ring k)
      ==> (v IN real_infinite_places k
           ==> FST y v = Re(Gi y (infinite_place_embedding k v))) /\
          (v IN complex_infinite_places k
           ==> SND y v = Gi y (infinite_place_embedding k v))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(CONJUNCT2(MP
      (SPEC `y:((A->real)->real)#((A->real)->complex)` th)
      (ASSUME `y IN ring_carrier(mixed_space_ring (k:A ring))`)))) THEN
    ABBREV_TAC
     `a = (Gi:((A->real)->real)#((A->real)->complex)->(A->complex)->complex)
          y` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[mixed_space_map; RESTRICTION] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Gi:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) x IN
      ring_carrier(infinite_adele_ring k) /\
    mixed_space_map k (Gi x) = x /\
    Gi e IN ring_carrier(infinite_adele_ring k) /\
    mixed_space_map k (Gi e) = e`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `z = RESTRICTION (complex_embeddings k)
          (\w. (Gi:((A->real)->real)#((A->real)->complex)->
                 (A->complex)->complex)
                 x w + Cx t * Gi e w)` THEN
  SUBGOAL_THEN `(z:(A->complex)->complex) IN
                ring_carrier(infinite_adele_ring k)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_CNJ; CNJ_ADD; CNJ_MUL; CNJ_CX];
    ALL_TAC] THEN
  ABBREV_TAC
   `p:((A->real)->real)#((A->real)->complex) =
    (RESTRICTION (real_infinite_places k) (\v. FST x v + t * FST e v),
     RESTRICTION (complex_infinite_places k)
       (\v. SND x v + Cx t * SND e v))` THEN
  SUBGOAL_THEN `p IN ring_carrier(mixed_space_ring (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; IN_CROSS; PRODUCT_RING;
                RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `mixed_space_map k (z:(A->complex)->complex) = p`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "z"] THEN
    REWRITE_TAC[mixed_space_map; PAIR_EQ; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS; RESTRICTION] THEN
    ASM_SIMP_TAC[RE_ADD; RE_MUL_CX];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_INJECTIVE_MAP o CONJUNCT2) THEN
  REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (rand o rand) th o snd)) THEN
  ASM_SIMP_TAC[]);;

let GL2_INFINITE_ADELE_UNIPOTENT_LINE = prove
 (`!(k:A ring) (A1:((A->complex)->complex)^2^2)
    (A2:((A->complex)->complex)^2^2) a b t.
     ring_matrix (infinite_adele_ring k) A1 /\
     ring_matrix (infinite_adele_ring k) A2 /\
     a IN ring_carrier(infinite_adele_ring k) /\
     b IN ring_carrier(infinite_adele_ring k)
     ==> ring_matrix_mul (infinite_adele_ring k)
          (ring_matrix_mul (infinite_adele_ring k) A1
            (ring_mat2 (ring_1(infinite_adele_ring k))
               (RESTRICTION (complex_embeddings k) (\w. a w + Cx t * b w))
               (ring_0(infinite_adele_ring k))
               (ring_1(infinite_adele_ring k))))
          A2 =
         (lambda i j. RESTRICTION (complex_embeddings k)
            (\w. ((ring_matrix_mul (infinite_adele_ring k)
                    (ring_matrix_mul (infinite_adele_ring k) A1
                      (ring_mat2 (ring_1(infinite_adele_ring k)) a
                         (ring_0(infinite_adele_ring k))
                         (ring_1(infinite_adele_ring k)))) A2)$i$j) w +
                 Cx t *
                 ((ring_matrix_mul (infinite_adele_ring k)
                    (ring_matrix_mul (infinite_adele_ring k) A1
                      (ring_mat2 (ring_0(infinite_adele_ring k)) b
                         (ring_0(infinite_adele_ring k))
                         (ring_0(infinite_adele_ring k)))) A2)$i$j) w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (complex_embeddings k) (\w. a w + Cx t * b w) IN
    ring_carrier(infinite_adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_CNJ; CNJ_ADD; CNJ_MUL; CNJ_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(X:((A->complex)->complex)^2^2) (Y:((A->complex)->complex)^2^2).
      ring_matrix (infinite_adele_ring k) X /\
      ring_matrix (infinite_adele_ring k) Y
      ==> ring_matrix_mul (infinite_adele_ring k) X Y =
          (lambda i j. RESTRICTION (complex_embeddings k)
             (\e. (X$i$1) e * (Y$1$j) e + (X$i$2) e * (Y$2$j) e))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; ring_matrix_mul] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; ARITH] THEN
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING] THEN
    REWRITE_TAC[RESTRICTION; FUN_EQ_THM; BETA_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_MAT2; RING_0; RING_1] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[RESTRICTION; FUN_EQ_THM; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `w:A->complex` THEN
  ASM_CASES_TAC `(w:A->complex) IN complex_embeddings k` THEN
  ASM_REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The archimedean factor: the unipotent slice of an archimedean test        *)
(* factor, read on the mixed space through an inverse of the mixed space     *)
(* map, is a mixed Schwartz function.                                        *)
(* ------------------------------------------------------------------------- *)

let ARCH_TEST_FACTOR_UNIPOTENT_SLICE_MIXED_SCHWARTZ = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex)
    (A1:((A->complex)->complex)^2^2) (A2:((A->complex)->complex)^2^2)
    (Gi:((A->real)->real)#((A->real)->complex)->(A->complex)->complex).
     is_arch_test_factor k fa /\
     A1 IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     A2 IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     continuous_map (mixed_space_topology k,infinite_adele_topology k) Gi /\
     (!p. p IN ring_carrier(mixed_space_ring k)
          ==> Gi p IN ring_carrier(infinite_adele_ring k) /\
              mixed_space_map k (Gi p) = p)
     ==> mixed_schwartz k
          (\y. fa(ring_matrix_mul (infinite_adele_ring k)
                   (ring_matrix_mul (infinite_adele_ring k) A1
                     (ring_mat2 (ring_1(infinite_adele_ring k)) (Gi y)
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                   A2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `D:(((A->complex)->complex)^2^2->complex)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cls")))
     (X_CHOOSE_THEN `c:(((A->complex)->complex)^2^2)->bool`
        STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
  MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
  REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k) (A1:((A->complex)->complex)^2^2) /\
    ring_matrix (infinite_adele_ring k) (A2:((A->complex)->complex)^2^2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(ASSUME t))
     [`(A1:((A->complex)->complex)^2^2) IN
       group_carrier(general_linear_group(infinite_adele_ring k))`;
      `(A2:((A->complex)->complex)^2^2) IN
        group_carrier(general_linear_group(infinite_adele_ring k))`]
    THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group (infinite_adele_ring k):(((A->
     complex)->complex)^2^2)group)
                      (general_linear_topology (infinite_adele_ring k)
                         (infinite_adele_topology k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN ring_carrier(infinite_adele_ring k)
        ==> ring_mat2 (ring_1(infinite_adele_ring k)) s
              (ring_0(infinite_adele_ring k)) (ring_1(infinite_adele_ring k))
            IN group_carrier(general_linear_group(infinite_adele_ring k):
                               (((A->complex)->complex)^2^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                   `infinite_adele_topology (k:A ring)`]
      CONTINUOUS_MAP_GL2_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET;
                    FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`; `infinite_adele_topology (k:A ring)`;
    `fa:((A->complex)->complex)^2^2->complex`; `c:((A->complex)->complex)^2^2->
      bool`; `Cx(&0)`; `A1:((A->complex)->complex)^2^2`; `A2:((A->complex)->
        complex)^2^2`]
   GL2_UNIPOTENT_SLICE_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:((A->complex)->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "K"))) THEN
  ABBREV_TAC
   `M = \y:((A->real)->real)#((A->real)->complex). ring_matrix_mul
     (infinite_adele_ring k)
          (ring_matrix_mul (infinite_adele_ring k) (A1:((A->complex)->
            complex)^2^2)
            (ring_mat2 (ring_1(infinite_adele_ring k)) (Gi y)
               (ring_0(infinite_adele_ring k))
               (ring_1(infinite_adele_ring k))))
          (A2:((A->complex)->complex)^2^2)` THEN
  MATCH_MP_TAC(MESON[]
   `!g g':((A->real)->real)#((A->real)->complex)->complex.
       g = g' /\ mixed_schwartz k g' ==> mixed_schwartz k g`) THEN
  EXISTS_TAC `\y. (fa:((A->complex)->complex)^2^2->complex) ((M:((A->real)->
    real)#((A->real)->complex)->((A->complex)->complex)^2^2) y)` THEN
  CONJ_TAC THENL [EXPAND_TAC "M" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `U = \e:((A->real)->real)#((A->real)->complex). ring_matrix_mul
     (infinite_adele_ring k)
          (ring_matrix_mul (infinite_adele_ring k) (A1:((A->complex)->
            complex)^2^2)
            (ring_mat2 (ring_0(infinite_adele_ring k)) (Gi e)
               (ring_0(infinite_adele_ring k))
               (ring_0(infinite_adele_ring k))))
          (A2:((A->complex)->complex)^2^2)` THEN
  ABBREV_TAC
   `Q = \l:(((A->real)->real)#((A->real)->complex))list.
          ITLIST (\(e:((A->real)->real)#((A->real)->complex)) (q:((A->
            complex)->complex)^2^2->complex).
                    if e IN ring_carrier(mixed_space_ring k)
                    then (\x:((A->complex)->complex)^2^2. vector_derivative
                           (\t:real^1. q((lambda i j.
                              RESTRICTION (complex_embeddings k)
                               (\w. (x$i$j) w +
                                    Cx(drop t) * (((U:((A->real)->real)#((A->
                                      real)->complex)->((A->complex)->
                                        complex)^2^2) e)$i$j) w))
                              :((A->complex)->complex)^2^2))
                           (at (lift(&0:real))))
                    else q) l fa` THEN
  SUBGOAL_THEN
   `(Q:(((A->real)->real)#((A->real)->complex))list->((A->complex)->
     complex)^2^2->complex) [] = fa /\
    (!(e:((A->real)->real)#((A->real)->complex)) l. e IN
      ring_carrier(mixed_space_ring k)
           ==> Q (CONS e l) =
               (\x:((A->complex)->complex)^2^2. vector_derivative
                  (\t:real^1. Q l ((lambda i j.
                     RESTRICTION (complex_embeddings k)
                      (\w. (x$i$j) w + Cx(drop t) * (((U:((A->real)->
                        real)#((A->real)->complex)->((A->complex)->
                          complex)^2^2) e)$i$j) w))
                     :((A->complex)->complex)^2^2))
                  (at (lift(&0:real))))) /\
    (!(e:((A->real)->real)#((A->real)->complex)) l. ~(e IN
      ring_carrier(mixed_space_ring k))
           ==> Q (CONS e l) = Q l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[ITLIST] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:((A->real)->real)#((A->real)->complex). e IN
     ring_carrier(mixed_space_ring k)
          ==> !i j. ((U:((A->real)->real)#((A->real)->complex)->((A->complex)->
            complex)^2^2) e)$i$j IN ring_carrier(infinite_adele_ring k)`
  (LABEL_TAC "Uc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `i:num` (INST_TYPE [`:((A->complex)->complex)^2`,`:A`;
                                     `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `j:num` (INST_TYPE [`:(A->complex)->complex`,`:A`;
                                     `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "U" THEN BETA_TAC THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring k:((A->complex)->complex)ring`;
      `ring_matrix_mul (infinite_adele_ring k) (A1:((A->complex)->complex)^2^2)
         (ring_mat2 (ring_0(infinite_adele_ring k)) ((Gi:((A->real)->
           real)#((A->real)->complex)->(A->complex)->complex) e)
            (ring_0(infinite_adele_ring k))
            (ring_0(infinite_adele_ring k)))`;
      `A2:((A->complex)->complex)^2^2`] RING_MATRIX_MUL) THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. (Q:(((A->real)->real)#((A->real)->complex))list->((A->
    complex)->complex)^2^2->complex) l IN D` (LABEL_TAC "QD") THENL
   [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(h:((A->real)->real)#((A->real)->complex)) IN
      ring_carrier(mixed_space_ring k)` THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "cls" (MP_TAC o SPEC `(Q:(((A->real)->real)#((A->real)->
      complex))list->((A->complex)->complex)^2^2->complex) t`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(U:((A->real)->real)#((A->real)->complex)->((A->
      complex)->complex)^2^2) h` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:((A->real)->real)#((A->real)->complex). y IN
     ring_carrier(mixed_space_ring k)
          ==> (M:((A->real)->real)#((A->real)->complex)->((A->complex)->
            complex)^2^2) y IN
              group_carrier(general_linear_group(infinite_adele_ring k))`
  (LABEL_TAC "MG") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "M" THEN BETA_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (mixed_space_topology k,
                    general_linear_topology (infinite_adele_ring k)
                      (infinite_adele_topology k)) (M:((A->real)->real)#((A->
                        real)->complex)->((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\y:((A->real)->real)#((A->real)->complex). ring_mat2
       (ring_1(infinite_adele_ring k)) (Gi y)
               (ring_0(infinite_adele_ring k))
               (ring_1(infinite_adele_ring k)):((A->complex)->complex)^2^2) =
      (\x. ring_mat2 (ring_1(infinite_adele_ring k)) x
              (ring_0(infinite_adele_ring k))
              (ring_1(infinite_adele_ring k))) o Gi`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GL2_UNIPOTENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:((A->real)->real)#((A->real)->complex)) (e:((A->real)->real)#((A->
     real)->complex)) t.
      x IN ring_carrier(mixed_space_ring k) /\
      e IN ring_carrier(mixed_space_ring k)
      ==> (M:((A->real)->real)#((A->real)->complex)->((A->complex)->
        complex)^2^2) (RESTRICTION (real_infinite_places k)
                       (\v. FST x v + t * FST e v),
                     RESTRICTION (complex_infinite_places k)
                       (\v. SND x v + Cx t * SND e v)) =
          (lambda i j. RESTRICTION (complex_embeddings k)
             (\w. ((M x)$i$j) w + Cx t * (((U:((A->real)->real)#((A->real)->
               complex)->((A->complex)->complex)^2^2) e)$i$j) w))`
  (LABEL_TAC "Mline") THENL
   [REPEAT STRIP_TAC THEN
    EXPAND_TAC "M" THEN BETA_TAC THEN
    EXPAND_TAC "U" THEN BETA_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Gi:((A->real)->real)#((A->real)->complex)->(A->
      complex)->complex`; `x:((A->real)->real)#((A->real)->complex)`; `e:((A->
        real)->real)#((A->real)->complex)`;
                   `t:real`] MIXED_SPACE_MAP_INVERSE_AFFINE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GL2_INFINITE_ADELE_UNIPOTENT_LINE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MIXED_SCHWARTZ_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`\l y. (Q:(((A->real)->real)#((A->real)->complex))list->((A->complex)->
     complex)^2^2->complex) l ((M:((A->real)->real)#((A->real)->complex)->((A->
       complex)->complex)^2^2) y)`;
    `IMAGE (mixed_space_map (k:A ring)) K`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_MIXED_SPACE_MAP];
    REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN STRIP_TAC THEN
      BETA_TAC THEN
    EXPAND_TAC "M" THEN BETA_TAC THEN
    USE_THEN "K" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((y:((A->real)->real)#((A->real)->complex)) IN IMAGE
      (mixed_space_map k) K)` THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(Gi:((A->real)->real)#((A->real)->
      complex)->(A->complex)->complex) y` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `l:(((A->real)->real)#((A->real)->complex))list` THEN BETA_TAC
      THEN
    SUBGOAL_THEN `(\y. (Q:(((A->real)->real)#((A->real)->complex))list->((A->
      complex)->complex)^2^2->complex) l ((M:((A->real)->real)#((A->real)->
        complex)->((A->complex)->complex)^2^2) y)) = Q l o M`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k):(((A->complex)->
                    complex)^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "cls" (MP_TAC o SPEC `(Q:(((A->real)->real)#((A->real)->
      complex))list->((A->complex)->complex)^2^2->complex) l`) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`l:(((A->real)->real)#((A->real)->complex))list`;
      `e:((A->real)->real)#((A->real)->complex)`; `x:((A->real)->real)#((A->
        real)->complex)`] THEN STRIP_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[LIFT_NUM; GSYM VECTOR_DERIVATIVE_WORKS] THEN
    USE_THEN "cls" (MP_TAC o SPEC `(Q:(((A->real)->real)#((A->real)->
      complex))list->((A->complex)->complex)^2^2->complex) l`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(U:((A->real)->real)#((A->real)->complex)->((A->
      complex)->complex)^2^2) e` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(M:((A->real)->real)#((A->real)->complex)->((A->
      complex)->complex)^2^2) x` o CONJUNCT1) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; LIFT_NUM] THEN
    ANTS_TAC THENL
     [USE_THEN "MG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The unipotent slice s |-> f(g1 u(s) g2) of a factorizable test function   *)
(* is an adelic pure tensor.                                                 *)
(* ------------------------------------------------------------------------- *)

let COMP_MUL_UNIPOTENT_GL2_MUL_MEM_PURE_TENSOR_SET = prove
 (`!(k:A ring) f g1 g2.
     number_field k /\
     is_factorizable_test_fn k f /\
     g1 IN group_carrier(general_linear_group(adele_ring k)) /\
     g2 IN group_carrier(general_linear_group(adele_ring k))
     ==> adelic_pure_tensor k
          (\s. f(group_mul (general_linear_group(adele_ring k))
                  (group_mul (general_linear_group(adele_ring k)) g1
                    (ring_mat2 (ring_1(adele_ring k)) s
                               (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                  g2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[is_factorizable_test_fn; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`fa:((A->complex)->complex)^2^2->complex`;
    `ff:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `Gi:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`adele_ring (k:A ring)`; `finite_adele_ring(ring_of_integers (k:A ring))`;
    `SND:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[adele_ring]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(prod_ring (infinite_adele_ring k)
                   (finite_adele_ring (ring_of_integers (k:A ring))))
        ==> ring_mat2 (ring_1(prod_ring (infinite_adele_ring k)
                   (finite_adele_ring (ring_of_integers k)))) x
                 (ring_0(prod_ring (infinite_adele_ring k)
                   (finite_adele_ring (ring_of_integers k))))
                 (ring_1(prod_ring (infinite_adele_ring k)
                   (finite_adele_ring (ring_of_integers k)))) IN
            group_carrier(general_linear_group(prod_ring
              (infinite_adele_ring k)
              (finite_adele_ring (ring_of_integers k))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
    ASM_REWRITE_TAC[adele_ring; adele_topology; topological_ring] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`prod_ring (infinite_adele_ring k)
                     (finite_adele_ring (ring_of_integers (k:A ring)))`;
                   `prod_topology (infinite_adele_topology k)
                     (finite_adele_topology (ring_of_integers (k:A ring)))`]
      CONTINUOUS_MAP_GL2_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET;
                    FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[adelic_pure_tensor] THEN
  EXISTS_TAC
   `\y. (fa:((A->complex)->complex)^2^2->complex)
         (ring_matrix_mul (infinite_adele_ring k)
          (ring_matrix_mul (infinite_adele_ring k)
            (ring_matrix_map FST (g1:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
            (ring_mat2 (ring_1(infinite_adele_ring k))
               ((Gi:((A->real)->real)#((A->real)->complex)->(A->complex)->
                    complex) y)
               (ring_0(infinite_adele_ring k)) (ring_1(infinite_adele_ring k))))
          (ring_matrix_map FST (g2:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))` THEN
  EXISTS_TAC
   `\t. (ff:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex)
         (group_mul (general_linear_group(finite_adele_ring
                       (ring_of_integers (k:A ring))))
          (group_mul (general_linear_group(finite_adele_ring
                       (ring_of_integers k)))
            (ring_matrix_map SND (g1:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
            (ring_mat2 (ring_1(finite_adele_ring (ring_of_integers k))) t
               (ring_0(finite_adele_ring (ring_of_integers k)))
               (ring_1(finite_adele_ring (ring_of_integers k)))))
          (ring_matrix_map SND (g2:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ARCH_TEST_FACTOR_UNIPOTENT_SLICE_MIXED_SCHWARTZ THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC GL2_UNIPOTENT_SLICE_SCHWARTZ_BRUHAT THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                 HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY;
                 DEDEKIND_RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[adele_ring] THEN X_GEN_TAC `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FST(x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
                ring_carrier(infinite_adele_ring k)` ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ring_carrier(prod_ring (infinite_adele_ring k)
                   (finite_adele_ring (ring_of_integers (k:A ring))))` THEN
    REWRITE_TAC[PROD_RING] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[IN_CROSS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  W(fun (_,w) -> ABBREV_TAC (mk_eq(mk_var("M",type_of(rand(lhand w))),
                                     rand(lhand w)))) THEN
  SUBGOAL_THEN
   `(M:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(prod_ring (infinite_adele_ring k)
              (finite_adele_ring (ring_of_integers k))))`
  ASSUME_TAC THENL [EXPAND_TAC "M" THEN ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM ring_matrix_map] THEN
  EXPAND_TAC "M" THEN ASM_SIMP_TAC[GL2_PROD_RING_MUL_FST_SND] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

the_interface := unipotentslice_saved_interface;;
