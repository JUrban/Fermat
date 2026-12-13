(* ========================================================================= *)
(* Finite extensions from a degree bound, descent of linear relations, and   *)
(* Lagrange interpolation of complex polynomial functions.                   *)
(*                                                                           *)
(* The algebra part of the finiteness of the q-expansion function field over *)
(* Q(j); the modular part is FLT/jonefinite.ml. Generic results with no      *)
(* modular forms:                                                            *)
(* FINITE_EXTENSION_POLY_DEGREE_BOUND, FIELD_EXTENSION_RELATION_DESCENT,     *)
(* CPRODUCT_LINEAR_POLYFUN and COMPLEX_POLYFUN_LAGRANGE_COEFF. The local     *)
(* lemmas QHJ3_* stay with their single user.                                *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;

(* ------------------------------------------------------------------------- *)
(* A field extension of characteristic 0 is finite when every element is a   *)
(* root of a nonzero polynomial over the base field of degree at most D.     *)
(* ------------------------------------------------------------------------- *)

let FINITE_EXTENSION_POLY_DEGREE_BOUND =
  let QHJ3_RING_INDEPENDENT_SUBRING_GENERATED = prove
   (`!(h:A->B) k l s t.
          IMAGE h (ring_carrier k) SUBSET ring_carrier(subring_generated l s) /\
          t SUBSET ring_carrier(subring_generated l s) /\
          ring_independent (k,l) h t
          ==> ring_independent (k,subring_generated l s) h t`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_independent; ring_dependent] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!a:B. t DELETE a SUBSET ring_carrier(subring_generated l s)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SPAN_SUBRING_GENERATED] THEN ASM_MESON_TAC[]) in
  let QHJ3_RING_INDEPENDENT_CARD_LE = prove
   (`!(h:A->B) k l D t.
          algebraic_extension (k,l) h /\ ring_char k = 0 /\
          (!x. x IN ring_carrier l
               ==> poly_deg k (minimal_polynomial (k,l) h x) <= D) /\
          FINITE t /\ ring_independent (k,l) h t
          ==> CARD t <= D`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `separable_extension (k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SEPARABLE_EXTENSION_CHAR0]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_independent]) THEN
    SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
    ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      SIMP_TAC[ring_homomorphism];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B->bool`]
      PRIMITIVE_ELEMENT_GENSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:B`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `subfield_generated l (a INSERT IMAGE (h:A->B) (ring_carrier k)) =
      subring_generated l (a INSERT IMAGE h (ring_carrier k))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`;
      `subring_generated l (a INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `t:B->bool`] RING_INDEPENDENT_CARD_LE_EXTENSION_DEGREE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC QHJ3_RING_INDEPENDENT_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:B`]
      EXTENSION_DEGREE_SIMPLE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `(b:num) <= D ==> (a:num) <= b ==> a <= D`) THEN
    ASM_SIMP_TAC[]) in
  let QHJ3_FINITE_EXTENSION_BOUNDED_DEGREE = prove
   (`!(h:A->B) k l D.
          algebraic_extension (k,l) h /\ ring_char k = 0 /\
          (!x. x IN ring_carrier l
               ==> poly_deg k (minimal_polynomial (k,l) h x) <= D)
          ==> finite_extension (k,l) h`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    ASM_REWRITE_TAC[FINITE_EXTENSION_RING_MATROID] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPEC `ring_matroid (k,l) (h:A->B)` MATROID_BASIS_EXISTS) THEN
    DISCH_THEN(X_CHOOSE_TAC `b:B->bool`) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP MATROID_FINITE_DIMENSIONAL_ANY th]) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`D + 1`; `b:B->bool`] CHOOSE_SUBSET_STRONG) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_independent (k,l) (h:A->B) c` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MATROID_INDEPENDENT] THEN
      MATCH_MP_TAC MATROID_INDEPENDENT_MONO THEN
      EXISTS_TAC `b:B->bool` THEN ASM_MESON_TAC[matroid_basis];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `D:num`; `c:B->bool`]
      QHJ3_RING_INDEPENDENT_CARD_LE) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC) in
  prove
   (`!(h:A->B) k l D.
          field_extension (k,l) h /\ ring_char k = 0 /\
          (!x. x IN ring_carrier l
               ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\
                       ~(p = ring_0(poly_ring k (:1))) /\
                       poly_deg k p <= D /\
                       poly_extend(k,l) h (\v. x) p = ring_0 l)
          ==> finite_extension (k,l) h`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QHJ3_FINITE_EXTENSION_BOUNDED_DEGREE THEN
    EXISTS_TAC `D:num` THEN
    SUBGOAL_THEN `algebraic_extension (k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[algebraic_extension; algebraic_over] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `poly_deg k (p:(1->num)->A)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES]) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SMT_TAC[algebraic_extension]);;

(* ------------------------------------------------------------------------- *)
(* Descent of linear relations: vectors with entries in the base field k     *)
(* that satisfy a nontrivial linear relation over the extension l satisfy    *)
(* a nontrivial linear relation over k.                                      *)
(* ------------------------------------------------------------------------- *)

let FIELD_EXTENSION_RELATION_DESCENT =
  let QHJ3_RING_SUM_EXCHANGE = prove
   (`!(h:A->B) k l (t:K->bool) (B:B->bool) (s:K->B->A) (w:K->A).
          ring_homomorphism(k,l) h /\ FINITE t /\ FINITE B /\
          B SUBSET ring_carrier l /\
          (!i b. i IN t /\ b IN B ==> s i b IN ring_carrier k) /\
          (!i. i IN t ==> w i IN ring_carrier k)
          ==> ring_sum l t (\i. ring_mul l
                 (ring_sum l B (\b. ring_mul l (h(s i b)) b)) (h(w i))) =
              ring_sum l B (\b. ring_mul l
                 (h(ring_sum k t (\i. ring_mul k (s i b) (w i)))) b)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (l:B ring) (t:K->bool)
        (\i. ring_sum l (B:B->bool) (\b. ring_mul l
         (ring_mul l ((h:A->B)((s:K->B->A) i b)) b) (h((w:K->A) i))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
      lhand o rand o snd)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(s:K->B->A) i b IN ring_carrier k /\ (w:K->A) i IN ring_carrier k /\
      (h:A->B)(s i b) IN ring_carrier l /\ h(w i) IN ring_carrier l /\
      b IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN AP_TERM_TAC THEN
    ASM_MESON_TAC[RING_MUL_SYM]) in
  prove
   (`!(h:A->B) k l (t:K->bool) (v:K->C->A) (a:K->B).
          field_extension (k,l) h /\ FINITE t /\
          (!i c. i IN t ==> v i c IN ring_carrier k) /\
          (!i. i IN t ==> a i IN ring_carrier l) /\
          (?i. i IN t /\ ~(a i = ring_0 l)) /\
          (!c. ring_sum l t (\i. ring_mul l (a i) (h(v i c))) = ring_0 l)
          ==> ?r. (!i. i IN t ==> r i IN ring_carrier k) /\
                  (?i. i IN t /\ ~(r i = ring_0 k)) /\
                  (!c. ring_sum k t (\i. ring_mul k (r i) (v i c)) = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`ring_matroid (k,l) (h:A->B)`; `IMAGE (a:K->B) t`]
      MATROID_SUBSET_CONTAINS_BASIS) THEN
    ASM_SIMP_TAC[RING_MATROID; RING_MATROID_INDEPENDENT] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(B:B->bool) /\ B SUBSET ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_IMAGE; ring_independent];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?s:K->B->A. !i. i IN t
          ==> (!b. b IN B ==> s i b IN ring_carrier k) /\
              a i = ring_sum l B (\b. ring_mul l ((h:A->B)(s i b)) b)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:K` THEN
      ASM_CASES_TAC `(j:K) IN t` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(a:K->B) j IN ring_span (k,l) (h:A->B) B` MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `IMAGE (a:K->B) t`]
          RING_SPAN_SUPERSET_GEN) THEN ASM SET_TAC[];
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `B:B->bool`]
          RING_SPAN_FINITE) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM]] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SUBGOAL_THEN
     `!(c:C) b. b IN B
            ==> ring_sum k t (\i. ring_mul k ((s:K->B->A) i b) (v i c)) =
                ring_0 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:C` THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `B:B->bool`]
        RING_INDEPENDENT_FINITE_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`\b. ring_sum k t (\i. ring_mul k ((s:K->B->A) i b) (v i (c:C)))`;
        `\b:B. ring_0 (k:A ring)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_SUM; RING_0] THEN
      W(MP_TAC o PART_MATCH (rand o rand) QHJ3_RING_SUM_EXCHANGE o
        lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (l:B ring) (t:K->bool)
          (\i. ring_mul l ((a:K->B) i) ((h:A->B)(v i (c:C))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS `ring_sum (l:B ring) (B:B->bool) (\b:B. ring_0 l)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_MUL_LZERO; SUBSET];
        REWRITE_TAC[RING_SUM_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?b0:B. b0 IN B /\ ~((s:K->B->A) i b0 = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `!b0:B. b0 IN B ==> (s:K->B->A) i b0 = ring_0 k`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~((a:K->B) i = ring_0 l)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(a:K->B) i =
        ring_sum l B (\b. ring_mul l ((h:A->B)((s:K->B->A) i b)) b)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `ring_sum (l:B ring) (B:B->bool) (\b:B. ring_0 l)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN ASM SET_TAC[];
        REWRITE_TAC[RING_SUM_0]];
      ALL_TAC] THEN
    EXISTS_TAC `\j. (s:K->B->A) j b0` THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[]; GEN_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A finite product of linear factors t * a x - b x is a polynomial          *)
(* function of t of degree CARD s with leading coefficient cproduct s a.     *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_LINEAR_POLYFUN =
  let QHJ3_POLYFUN_MUL_LINEAR =
    let QHJ3_VSUM_SHIFT_UP = prove
     (`!(c:num->complex) t n.
         vsum(0..SUC n) (\i. (if i = 0 then Cx(&0) else c(i - 1)) * t pow i) =
         t * vsum(0..n) (\i. c i * t pow i)`,
      REPEAT GEN_TAC THEN
      CONV_TAC(LAND_CONV(SIMP_CONV[VSUM_CLAUSES_LEFT; LE_0])) THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
      REWRITE_TAC[ADD1; VSUM_OFFSET] THEN
      REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM ADD1; complex_pow] THEN CONV_TAC COMPLEX_RING)
    and QHJ3_VSUM_TOP_ZERO = prove
     (`!(c:num->complex) t n.
         vsum(0..SUC n) (\i. (if i <= n then c i else Cx(&0)) * t pow i) =
         vsum(0..n) (\i. c i * t pow i)`,
      REPEAT GEN_TAC THEN
      SIMP_TAC[VSUM_CLAUSES_NUMSEG; LE_0; ARITH_RULE `~(SUC n <= n)`] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[]) in
    prove
     (`!(c:num->complex) n a b.
          ?d. (!t. (t * a - b) * vsum(0..n) (\i. c i * t pow i) =
                   vsum(0..SUC n) (\i. d i * t pow i)) /\
              d(SUC n) = a * c n`,
      REPEAT GEN_TAC THEN
      EXISTS_TAC `\i. a * (if i = 0 then Cx(&0) else (c:num->complex)(i - 1)) -
                      b * (if i <= n then c i else Cx(&0))` THEN
      REWRITE_TAC[NOT_SUC; SUC_SUB1; ARITH_RULE `~(SUC n <= n)`] THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
      X_GEN_TAC `t:complex` THEN
      REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
      SIMP_TAC[VSUM_SUB; FINITE_NUMSEG; GSYM COMPLEX_MUL_ASSOC] THEN
      SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      REWRITE_TAC[QHJ3_VSUM_SHIFT_UP; QHJ3_VSUM_TOP_ZERO] THEN
      CONV_TAC COMPLEX_RING) in
  prove
   (`!(a:A->complex) b s.
          FINITE s
          ==> ?c. (!t. cproduct s (\x. t * a x - b x) =
                       vsum(0..CARD s) (\i. c i * t pow i)) /\
                  c(CARD s) = cproduct s a`,
    GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; VSUM_SING_NUMSEG] THEN
      EXISTS_TAC `\i:num. Cx(&1)` THEN
      REWRITE_TAC[complex_pow; COMPLEX_MUL_RID];
      MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES] THEN
      MP_TAC(ISPECL [`c:num->complex`; `CARD(s:A->bool)`;
                     `(a:A->complex) x`; `(b:A->complex) x`]
             QHJ3_POLYFUN_MUL_LINEAR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num->complex` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `d:num->complex` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lagrange interpolation: the coefficients of a complex polynomial of       *)
(* degree at most n are fixed linear combinations of its values at the       *)
(* nodes 0, ..., n.                                                          *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POLYFUN_LAGRANGE_COEFF =
  let QHJ3_LAGRANGE_BASIS_AT_NODE = prove
   (`!n j m. m <= n
             ==> cproduct ((0..n) DELETE j)
                   (\k. Cx(&m) * inv(Cx(&j) - Cx(&k)) -
                        Cx(&k) * inv(Cx(&j) - Cx(&k))) =
                 if m = j then Cx(&1) else Cx(&0)`,
    REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(Cx(&j) = Cx(&k))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      SIMP_TAC[CPRODUCT_EQ_0; FINITE_DELETE; FINITE_NUMSEG] THEN
      EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[IN_DELETE; IN_NUMSEG; LE_0; COMPLEX_SUB_REFL]]) in
  let QHJ3_LAGRANGE_SUM_AT_NODE = prove
   (`!n (e:num->num->complex) (c:num->complex) m.
       (!j. j <= n
            ==> !t. cproduct ((0..n) DELETE j)
                      (\k. t * inv(Cx(&j) - Cx(&k)) -
                           Cx(&k) * inv(Cx(&j) - Cx(&k))) =
                    vsum(0..n) (\i. e j i * t pow i)) /\
       m <= n
       ==> vsum(0..n) (\i. vsum(0..n) (\j. e j i *
                            vsum(0..n) (\k. c k * Cx(&j) pow k)) *
                           Cx(&m) pow i) =
           vsum(0..n) (\k. c k * Cx(&m) pow k)`,
    REPEAT STRIP_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    GEN_REWRITE_TAC LAND_CONV [VSUM_SWAP_NUMSEG] THEN
    TRANS_TAC EQ_TRANS
     `vsum(0..n) (\j. if j = m then vsum(0..n) (\k. c k * Cx(&m) pow k)
                      else Cx(&0))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA; IN_NUMSEG; LE_0] THEN
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `vsum(0..n) (\i. vsum(0..n) (\k. c k * Cx(&j) pow k) *
                      ((e:num->num->complex) j i * Cx(&m) pow i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&m)`) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[QHJ3_LAGRANGE_BASIS_AT_NODE] THEN
    ASM_CASES_TAC `j:num = m` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_RID];
      SUBGOAL_THEN `~(m:num = j)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]]]) in
  prove
   (`!n. ?L:num->num->complex.
          !c i. i <= n
                ==> c i = vsum(0..n) (\j. L i j *
                                         vsum(0..n) (\k. c k * Cx(&j) pow k))`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `?e:num->num->complex.
        !j. j <= n
            ==> !t. cproduct ((0..n) DELETE j)
                      (\k. t * inv(Cx(&j) - Cx(&k)) -
                           Cx(&k) * inv(Cx(&j) - Cx(&k))) =
                    vsum(0..n) (\i. e j i * t pow i)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\k. inv(Cx(&j) - Cx(&k))`;
                     `\k. Cx(&k) * inv(Cx(&j) - Cx(&k))`;
                     `(0..n) DELETE j`] CPRODUCT_LINEAR_POLYFUN) THEN
      ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG; CARD_DELETE; IN_NUMSEG; LE_0;
                   CARD_NUMSEG; SUB_0; ADD_SUB] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `\i j. (e:num->num->complex) j i` THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i IN 0..n
          ==> (\i. c i - vsum(0..n) (\j. (e:num->num->complex) j i *
                       vsum(0..n) (\k. c k * Cx(&j) pow k))) i = Cx(&0)`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0; COMPLEX_SUB_0]] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_POLYFUN_ROOTBOUND) THEN
    MATCH_MP_TAC(MESON[CARD_SUBSET;
                       ARITH_RULE `a <= b /\ b <= n /\ a = n + 1 ==> F`]
     `!t:complex->bool. t SUBSET s /\ CARD t = n + 1
                        ==> FINITE s /\ CARD s <= n ==> F`) THEN
    EXISTS_TAC `IMAGE (\m. Cx(&m)) (0..n)` THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG] THEN
      MP_TAC(ISPECL [`n:num`; `e:num->num->complex`; `c:num->complex`;
                     `m:num`] QHJ3_LAGRANGE_SUM_AT_NODE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; COMPLEX_SUB_REFL]);
      SIMP_TAC[CARD_IMAGE_INJ; FINITE_NUMSEG; CX_INJ; REAL_OF_NUM_EQ;
               CARD_NUMSEG; SUB_0]]);;
