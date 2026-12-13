(* ========================================================================= *)
(* Poisson summation for the lattice of a fractional ideal of a number field *)
(* k in the mixed space mixed_space_ring k of FLT/infinite_adele_mixed.ml.   *)
(* MIXED_SPACE_LATTICE_POISSON: for a Haar measure mu on the mixed space, a  *)
(* mixed Schwartz function g, a fractional ideal J of k, its trace dual Jd   *)
(* and a measurable fundamental domain D of the image L of J, mu D > 0, the  *)
(* translates g(t + a) (a IN J) and the twisted Fourier transform values     *)
(* FT g(b) * e(<t,b>) (b IN Jd) are summable, and                            *)
(*   sum_{a IN J} g(t + a) = (1 / mu D) * sum_{b IN Jd} FT g(b) * e(<t,b>).  *)
(* Proof: a Z-basis of J gives a group isomorphism and homeomorphism of the  *)
(* mixed space onto a shape ring carrying L onto the integer points (the     *)
(* local let MIXED_SPACE_IDEAL_BASIS_ISOMORPHISM), SHAPE_POISSON_SUMMATION   *)
(* of FLT/shapepoisson.ml gives the identity with some constant, and the     *)
(* constant is 1 / mu D by the covolume computation with the tent function   *)
(* (the local lets AU3C_MIXED_COVOLUME and AU3C_MIXED_POISSON_CONSTANT).     *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/fundomain.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/tatelocal_fourier.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adelicinversion.ml";;
needs "FLT/shapepoisson.ml";;

(* ------------------------------------------------------------------------- *)
(* Poisson summation for the lattice of a fractional ideal.                  *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_LATTICE_POISSON =
  let AU3C_FRAC_IDEAL_BASIS = prove
   (`!(k:A ring) J.
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J
       ==> ?d v v'.
             d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
             free_basis (subfield_generated k {},k) I
               (extension_degree (subfield_generated k {},k) I) v /\
             (!i. i < extension_degree (subfield_generated k {},k) I
                  ==> v i IN ring_carrier k /\ v' i IN ring_carrier k) /\
             {ring_sum k
                {i | i < extension_degree (subfield_generated k {},k) I}
                (\i. ring_mul k (ring_of_int k (c i)) (v i)) | c IN (:num->int)}
                    =
             IMAGE (ring_mul k d) J /\
             (!i j. i < extension_degree (subfield_generated k {},k) I
                 /\
                    j < extension_degree (subfield_generated k {},k) I
                    ==> algebra_trace (subfield_generated k {},k) I
                          (ring_mul k (v i) (v' j)) =
                        if i = j then ring_1 k else ring_0 k)`,
    (REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM; IMAGE_I] o
      GEN_REWRITE_RULE I [fractional_ideal]) THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I`) THEN
    (SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0 (k:A ring)`
      ASSUME_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [GSYM(CONJUNCT2 RING_OF_INTEGERS_SUBRING)] THEN
      REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(CONJUNCT1 RING_OF_INTEGERS_SUBRING) THEN
    DISCH_THEN(MP_TAC o SPEC `k:A ring`) THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `ring_carrier(ring_of_integers k) subring_of (k:A ring)`
    ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS_SUBRING]; ALL_TAC] THEN
    ABBREV_TAC `S = ring_carrier(ring_of_integers (k:A ring))` THEN
    SUBGOAL_THEN `ring_of_integers (k:A ring) = subring_generated k S`
    ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[RING_OF_INTEGERS_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN J ==> x IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN S ==> x IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_neg k (ring_1 k):A IN S` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers k) (IMAGE (ring_mul k (d:A)) J)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[];
        EXISTS_TAC `ring_0 k:A` THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        EXISTS_TAC `ring_mul k (ring_neg k (ring_1 k)) x:A` THEN
        ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_MUL_RNEG];
        REPEAT STRIP_TAC THEN EXISTS_TAC `ring_add k x' x'':A` THEN
        ASM_SIMP_TAC[RING_ADD_LDISTRIB];
        REPEAT STRIP_TAC THEN EXISTS_TAC `ring_mul k x x':A` THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_MUL_AC]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `~(IMAGE (ring_mul k (d:A)) J = {ring_0 k})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(J = {ring_0 (k:A ring)})` THEN
      REWRITE_TAC[EXTENSION; IN_SING; NOT_IN_EMPTY; IN_IMAGE;
                  NOT_FORALL_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `x:A`) THEN EXISTS_TAC `ring_mul k d x:A` THEN
      SUBGOAL_THEN `(x:A) IN J /\ ~(x = ring_0 k)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `IMAGE (ring_mul k (d:A)) J`]
      NUMBER_FIELD_IDEAL_INTEGRAL_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!i. i < n ==> (v:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!i. i < n ==> (v:num->A) i IN IMAGE (ring_mul k d) J`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `IMAGE (ring_mul k (d:A)) J`)) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
      EXISTS_TAC `\m:num. if m = i then &1 else &0:int` THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k {m | m < n} (\m. if m = i then (v:num->A) i else ring_0 k)`
      THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM];
        MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID;
                     RING_MUL_LZERO]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `ring_unit (subfield_generated k {})
        (basis_discriminant (subfield_generated k {},k) I n
           (v:num->A))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `IMAGE (ring_mul k (d:A)) J`; `n:num`;
                     `v:num->A`]
        NUMBER_FIELD_IDEAL_INTEGRAL_BASIS_DISCRIMINANT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
                   RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
      REWRITE_TAC[SUBFIELD_GENERATED; RING_OF_INT_EQ_0] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INTEGER_RULE `!x:int. &0 divides x <=> x = &0`;
                  INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ;
                  ARITH_EQ; DE_MORGAN_THM] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO] THEN
      MATCH_MP_TAC(ARITH_RULE `1 <= (m:num) ==> ~(m = 0)`) THEN
      MATCH_MP_TAC IDEAL_NORM_POS THEN
      UNDISCH_TAC `ring_of_integers (k:A ring) = subring_generated k S` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `n:num`; `v:num->A`]
      ALGEBRA_TRACE_DUAL_BASIS_EXISTS) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
    DISCH_THEN(X_CHOOSE_THEN `v':num->A`
      (STRIP_ASSUME_TAC o REWRITE_RULE[SUBFIELD_GENERATED])) THEN
    MAP_EVERY EXISTS_TAC [`d:A`; `v:num->A`; `v':num->A`] THEN
    ASM_SIMP_TAC[])) in
  let AU3C_IDEAL_ZBASIS = prove
   (`!(k:A ring) J.
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J
       ==> ?w w'.
             (!i. i < extension_degree (subfield_generated k {},k) I
                  ==> w i IN J /\ w' i IN ring_carrier k) /\
             {ring_sum k
                {i | i < extension_degree (subfield_generated k {},k) I}
                (\i. ring_mul k (ring_of_int k (c i)) (w i)) | c IN (:num->int)}
                    =
             J /\
             (!i j. i < extension_degree (subfield_generated k {},k) I
                 /\
                    j < extension_degree (subfield_generated k {},k) I
                    ==> algebra_trace (subfield_generated k {},k) I
                          (ring_mul k (w i) (w' j)) =
                        if i = j then ring_1 k else ring_0 k)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AU3C_FRAC_IDEAL_BASIS) THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `v:num->A`
      (X_CHOOSE_THEN `v':num->A` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k d:A IN ring_carrier k /\
                  ring_mul k (ring_inv k d) d = ring_1 k` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> (v:num->A) i IN IMAGE (ring_mul k d) J`
    (LABEL_TAC "vi") THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `IMAGE (ring_mul k (d:A)) J`)) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
      EXISTS_TAC `\m:num. if m = i then &1 else &0:int` THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k {m | m < n} (\m. if m = i then (v:num->A) i else ring_0 k)`
      THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM];
        MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID;
                     RING_MUL_LZERO]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`\i. ring_mul k (ring_inv k d) ((v:num->A) i)`;
                          `\i. ring_mul k d ((v':num->A) i)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "vi"
          (fun th -> MP_TAC(MP (SPEC `i:num` th) (ASSUME `(i:num) < n`))) THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
        ASM_SIMP_TAC[RING_MUL]];
      TRANS_TAC EQ_TRANS
       `IMAGE (ring_mul k (ring_inv k d))
          {ring_sum k {i | i < n}
             (\i. ring_mul k (ring_of_int k (c i)) ((v:num->A) i)) |
           c IN (:num->int)}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF] THEN
        MATCH_MP_TAC(SET_RULE
        `(!x:num->int. (f:(num->int)->A) x = g x) ==> IMAGE f s = IMAGE g s`)
            THEN
        X_GEN_TAC `c:num->int` THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT; IN_ELIM_THM;
                     RING_MUL; RING_OF_INT] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_INT] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_SMT_TAC[RING_MUL_SYM; RING_OF_INT];
        ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
        MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN s ==> (f:A->A) x = x) ==> IMAGE f s = s`) THEN
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul k (ring_mul k (ring_inv k d) ((v:num->A) i))
                   (ring_mul k d ((v':num->A) j)) =
        ring_mul k (v i) (v' j)`
       (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN
       `(v:num->A) i IN ring_carrier k /\ (v':num->A) j IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
      ASM_SMT_TAC[RING_MUL_SYM; RING_MUL_RID; RING_MUL_ASSOC]]) in
  let AU3C_MIXED_TRACE_INT = prove
   (`!(k:A ring) (x:A) (m:int).
       number_field k /\ x IN ring_carrier k /\
       algebra_trace (subfield_generated k {},k) I x = ring_of_int k m
       ==> algebra_trace(real_ring,mixed_space_ring k)
             (\a. RESTRICTION (real_infinite_places k) (\v. a),
                  RESTRICTION (complex_infinite_places k) (\v. Cx a))
             (mixed_space_map k (infinite_adele_map k x)) =
           real_of_int m`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:A->complex`) THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `x:A`]
      MIXED_EMBEDDING_ALGEBRA_TRACE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g:A->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT; CX_INJ]) in
  let AU3C_MIXED_DUAL_DELTA = prove
   (`!(k:A ring) J.
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J
       ==> ?w w'.
             (!i. i < extension_degree (subfield_generated k {},k) I
                  ==> w i IN J /\ w' i IN ring_carrier k) /\
             {ring_sum k
                {i | i < extension_degree (subfield_generated k {},k) I}
                (\i. ring_mul k (ring_of_int k (c i)) (w i)) | c IN (:num->int)}
                    =
             J /\
             (!i j. i < extension_degree (subfield_generated k {},k) I
                 /\
                    j < extension_degree (subfield_generated k {},k) I
                    ==> algebra_trace(real_ring,mixed_space_ring k)
                          (\a. RESTRICTION (real_infinite_places k) (\v. a),
                               RESTRICTION (complex_infinite_places k)
                                           (\v. Cx a))
                          (ring_mul (mixed_space_ring k)
                            (mixed_space_map k (infinite_adele_map k (w i)))
                            (mixed_space_map k (infinite_adele_map k (w' j)))) =
                        if i = j then &1 else &0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AU3C_IDEAL_ZBASIS) THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:num->A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w':num->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      REWRITE_TAC[ring_homomorphism; o_THM] THEN STRIP_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(w:num->A) i IN ring_carrier k /\ (w':num->A) j IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[fractional_ideal; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (mixed_space_ring k)
        (mixed_space_map k (infinite_adele_map k ((w:num->A) i)))
        (mixed_space_map k (infinite_adele_map k ((w':num->A) j))) =
      mixed_space_map k (infinite_adele_map k (ring_mul k (w i) (w' j)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_mul k ((w:num->A) i) ((w':num->A) j)`;
                     `&1:int`] AU3C_MIXED_TRACE_INT) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_INT_1; int_of_num_th];
      MP_TAC(ISPECL [`k:A ring`; `ring_mul k ((w:num->A) i) ((w':num->A) j)`;
                     `&0:int`] AU3C_MIXED_TRACE_INT) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_INT_0; int_of_num_th]]) in
  let AU3C_EMB_HOM = prove
   (`!k:A ring.
       ring_homomorphism(real_ring,mixed_space_ring k)
         (\a. RESTRICTION (real_infinite_places k) (\v. a),
              RESTRICTION (complex_infinite_places k) (\v. Cx a))`,
    GEN_TAC THEN REWRITE_TAC[mixed_space_ring; RING_HOMOMORPHISM_PAIRWISE] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; o_DEF] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION] THEN
    REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                SUBSET_UNIV; IN_UNIV; CX_ADD; CX_MUL; CX_NEG]) in
  let AU3C_MIXED_COORD = prove
   (`!(k:A ring) n (w:num->A) (w':num->A) (x:num->real) (j:num).
       number_field k /\
       (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
       (!i j. i < n /\ j < n
              ==> algebra_trace(real_ring,mixed_space_ring k)
                    (\a. RESTRICTION (real_infinite_places k) (\v. a),
                         RESTRICTION (complex_infinite_places k) (\v. Cx a))
                    (ring_mul (mixed_space_ring k)
                      (mixed_space_map k (infinite_adele_map k (w i)))
                      (mixed_space_map k (infinite_adele_map k (w' j)))) =
                  if i = j then &1 else &0) /\
       j < n
       ==> algebra_trace(real_ring,mixed_space_ring k)
             (\a. RESTRICTION (real_infinite_places k) (\v. a),
                  RESTRICTION (complex_infinite_places k) (\v. Cx a))
             (ring_mul (mixed_space_ring k)
               (ring_sum (mixed_space_ring k) {i | i < n}
                 (\i. ring_mul (mixed_space_ring k)
                        (RESTRICTION (real_infinite_places k) (\v. x i),
                         RESTRICTION (complex_infinite_places k) (\v. Cx(x i)))
                        (mixed_space_map k (infinite_adele_map k (w i)))))
               (mixed_space_map k (infinite_adele_map k (w' j)))) =
           x j`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:A. y IN ring_carrier k
            ==> mixed_space_map k (infinite_adele_map k y) IN
                ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    W(fun (_,w) ->
      let t = rand(lhand w) in
      SUBGOAL_THEN (mk_eq(t,mk_comb(mk_comb(rator(rator t),rand t),
                                    rand(rator t))))
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_SUM]; ALL_TAC]) THEN
    MP_TAC(ISPECL
     [`\a. RESTRICTION (real_infinite_places (k:A ring)) (\v. a:real),
           RESTRICTION (complex_infinite_places k) (\v. Cx a)`;
      `real_ring`; `mixed_space_ring(k:A ring)`; `{i:num | i < n}`;
      `x:num->real`;
      `\i:num. mixed_space_map k (infinite_adele_map k ((w:num->A) i))`;
      `mixed_space_map k (infinite_adele_map k ((w':num->A) j))`]
     ALGEBRA_TRACE_MUL_LINCOMB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[AU3C_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
                  REAL_RING_CLAUSES; IN_UNIV] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `sum {i:num | i < n} (\i. if i = j then (x:num->real) j else &0)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul (mixed_space_ring k)
          (mixed_space_map k (infinite_adele_map k ((w':num->A) j)))
          (mixed_space_map k (infinite_adele_map k ((w:num->A) i))) =
        ring_mul (mixed_space_ring k)
          (mixed_space_map k (infinite_adele_map k (w i)))
          (mixed_space_map k (infinite_adele_map k (w' j)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_MESON_TAC[]; ASM_SIMP_TAC[]] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO];
      ASM_REWRITE_TAC[SUM_DELTA; IN_ELIM_THM]]) in
  let AU3C_MIXED_ORTH_SPAN = prove
   (`!(k:A ring) n (w:num->A) u (c:num->int).
       number_field k /\ (!i. i < n ==> w i IN ring_carrier k) /\
       u IN ring_carrier(mixed_space_ring k) /\
       (!i. i < n
            ==> algebra_trace(real_ring,mixed_space_ring k)
                  (\a. RESTRICTION (real_infinite_places k) (\v. a),
                       RESTRICTION (complex_infinite_places k) (\v. Cx a))
                  (ring_mul (mixed_space_ring k) u
                    (mixed_space_map k (infinite_adele_map k (w i)))) = &0)
       ==> algebra_trace(real_ring,mixed_space_ring k)
             (\a. RESTRICTION (real_infinite_places k) (\v. a),
                  RESTRICTION (complex_infinite_places k) (\v. Cx a))
             (ring_mul (mixed_space_ring k) u
               (mixed_space_map k (infinite_adele_map k
                 (ring_sum k {i | i < n}
                    (\i. ring_mul k (ring_of_int k (c i)) (w i)))))) = &0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN ring_carrier k
            ==> mixed_space_map k (infinite_adele_map k y) IN
                ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `mixed_space_map k (infinite_adele_map k
        (ring_sum k {i | i < n}
           (\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)))) =
      ring_sum (mixed_space_ring k) {i | i < n}
        (\i. ring_mul (mixed_space_ring k)
               ((\a. RESTRICTION (real_infinite_places k) (\v. a),
                     RESTRICTION (complex_infinite_places k) (\v. Cx a))
                (real_of_int(c i)))
               (mixed_space_map k (infinite_adele_map k (w i))))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o ISPECL
       [`\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)`;
        `{i:num | i < n}`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT] THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
        (SPEC `k:A ring` AU3C_EMB_HOM)) THEN
      REWRITE_TAC[REAL_RING_OF_INT] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])
          THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
      REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (free_in `mixed_space_map (k:A ring)` o concl)) THEN
      REWRITE_TAC[o_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\a. RESTRICTION (real_infinite_places (k:A ring)) (\v. a:real),
           RESTRICTION (complex_infinite_places k) (\v. Cx a)`;
      `real_ring`; `mixed_space_ring(k:A ring)`; `{i:num | i < n}`;
      `\i:num. real_of_int((c:num->int) i)`;
      `\i:num. mixed_space_map k (infinite_adele_map k ((w:num->A) i))`;
      `u:((A->real)->real)#((A->real)->complex)`]
     ALGEBRA_TRACE_MUL_LINCOMB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[AU3C_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
                  REAL_RING_CLAUSES; IN_UNIV] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
    MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[IN_ELIM_THM; REAL_MUL_RZERO]) in
  (* copy of the local let IAM_L50_REAL_SPAN of FLT/infinite_adele_mixed.ml *)
  let IAM_L50_REAL_SPAN = prove
   (`!(k:A ring) w z.
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
        (extension_degree (subfield_generated k {},k) I) w /\
       z IN ring_carrier(infinite_adele_ring k)
       ==> ?t. (!j. j < extension_degree (subfield_generated k {},k) I
                    ==> real(t j)) /\
               !g. g IN complex_embeddings k
                   ==> z g =
                       vsum {j | j < extension_degree
                                      (subfield_generated k {},k) I}
                            (\j. g(w j) * t j)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
        check (free_in `w:num->A` o concl)) THEN
      MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_det complex_ring {i | i < n}
         (\i j. (e:num->A->complex) i ((w:num->A) j)) = Cx(&0))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `e:num->A->complex`]
        NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      UNDISCH_TAC
       `ring_det complex_ring {i | i < n}
         (\i j. (e:num->A->complex) i ((w:num->A) j)) pow 2 =
        Cx(real_of_int(number_field_discriminant (k:A ring)))` THEN
      ASM_REWRITE_TAC[COMPLEX_POW_ZERO; ARITH_EQ; CX_INJ] THEN
      REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(number_field_discriminant (k:A ring) = &0)` THEN
      REWRITE_TAC[int_eq; int_of_num_th] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{i:num | i < n}`;
                   `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                   `\i. (z:(A->complex)->complex) ((e:num->A->complex) i)`]
      COMPLEX_MATRIX_SOLVE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `t:num->complex`) THEN
    SUBGOAL_THEN
     `!i. ?i'. i < n
               ==> i' < n /\
                   (e:num->A->complex) i' =
                   RESTRICTION (ring_carrier k) (cnj o e i)`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < (n:num)` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `RESTRICTION (ring_carrier k) (cnj o (e:num->A->complex) i) IN
        complex_embeddings k`
      MP_TAC THENL [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `p:num->num`)] THEN
    SUBGOAL_THEN
     `!i j. i < n /\ j < n
            ==> (e:num->A->complex) (p i) ((w:num->A) j) = cnj(e i (w j))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> (z:(A->complex)->complex) ((e:num->A->complex) (p i)) =
              cnj(z (e i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(z:(A->complex)->complex) IN
                   ring_carrier(infinite_adele_ring k)` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> vsum {j | j < n}
               (\j. (e:num->A->complex) i ((w:num->A) j) *
                    cnj((t:num->complex) j)) =
              (z:(A->complex)->complex) (e i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(p:num->num) i` o check
       (free_in `t:num->complex` o concl)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
      ASM_SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_CNJ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
      ASM_SIMP_TAC[IN_ELIM_THM; CNJ_CNJ; RESTRICTION; o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. j < n ==> real((t:num->complex) j)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_CNJ] THEN
      MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`;
                     `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                     `\j. cnj((t:num->complex) j) - t j`]
        RING_DET_DEPENDENT_COLUMNS) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                   FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
                   IN_UNIV; IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `!i. i < n
            ==> vsum {j | j < n}
                 (\j. (e:num->A->complex) i ((w:num->A) j) *
                      (cnj((t:num->complex) j) - t j)) = Cx(&0)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
        ASM_SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT; COMPLEX_SUB_REFL];
        REWRITE_TAC[NOT_EXISTS_THM; COMPLEX_SUB_0] THEN MESON_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `t:num->complex` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?i. i < n /\ (e:num->A->complex) i = g` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[]) in
  (* copy of the local let IAM_L50_TRACE_MUL of FLT/infinite_adele_mixed.ml *)
  let IAM_L50_TRACE_MUL = prove
   (`!(k:A ring) p q.
       number_field k /\
       p IN ring_carrier(mixed_space_ring k) /\
       q IN ring_carrier(mixed_space_ring k)
       ==> algebra_trace(real_ring,mixed_space_ring k)
            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                 RESTRICTION (complex_infinite_places k) (\v. Cx a))
            (ring_mul (mixed_space_ring k) p q) =
           sum (real_infinite_places k) (\v. FST p v * FST q v) +
           sum (complex_infinite_places k)
               (\v. &2 * Re(SND p v * SND q v))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE; RING_MUL] THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,t))
     [`q:((A->real)->real)#((A->real)->complex)`;
      `p:((A->real)->real)#((A->real)->complex)`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING] THEN
    REPEAT GEN_TAC THEN BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    SIMP_TAC[RESTRICTION; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES]) in
  (* copy of the local let IAM_L50_TRACE_ORTHOGONAL of
      FLT/infinite_adele_mixed.ml *)
  let IAM_L50_TRACE_ORTHOGONAL = prove
   (`!(k:A ring) w u.
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
        (extension_degree (subfield_generated k {},k) I) w /\
       u IN ring_carrier(mixed_space_ring k) /\
       (!j. j < extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k)
                  (\a. RESTRICTION (real_infinite_places k) (\v. a),
                       RESTRICTION (complex_infinite_places k) (\v. Cx a))
                  (ring_mul (mixed_space_ring k) u
                     (mixed_space_map k (infinite_adele_map k (w j)))) = &0)
       ==> u = ring_0(mixed_space_ring k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
    SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
        check (free_in `w:num->A` o concl)) THEN
      MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> mixed_space_map k (infinite_adele_map k ((w:num->A) j)) IN
              ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IAM_L50_TRACE_MUL] THEN DISCH_TAC THEN
    MATCH_MP_TAC MIXED_SPACE_TRACE_FORM_NONDEGENERATE THEN ASM_REWRITE_TAC[]
      THEN
    X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IAM_L50_TRACE_MUL] THEN
    MP_TAC(ISPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
    DISCH_THEN(X_CHOOSE_THEN
     `G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`
     STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) y IN
      ring_carrier(infinite_adele_ring k) /\
      y = mixed_space_map k (G y)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `Y = (G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) y`
       THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `Y:(A->complex)->complex`]
      IAM_L50_REAL_SPAN) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_EXISTS; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->complex`
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `r:num->real`) MP_TAC)) THEN
    DISCH_THEN(fun th ->
     SUBGOAL_THEN
      `!g. g IN complex_embeddings k
           ==> (Y:(A->complex)->complex) g =
               vsum {j | j < n} (\j. g((w:num->A) j) * Cx(r j))`
     ASSUME_TAC THENL
      [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[th] THEN MATCH_MP_TAC VSUM_EQ THEN
       ASM_SIMP_TAC[IN_ELIM_THM];
       ALL_TAC]) THEN
    SUBGOAL_THEN
     `FINITE(real_infinite_places(k:A ring)) /\
      FINITE(complex_infinite_places k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!v. v IN real_infinite_places k
           ==> FST(mixed_space_map k (Y:(A->complex)->complex)) v =
               sum {j | j < n}
                 (\j. r j * FST(mixed_space_map k
                                 (infinite_adele_map k ((w:num->A) j))) v)) /\
      (!v. v IN complex_infinite_places k
           ==> SND(mixed_space_map k Y) v =
               vsum {j | j < n}
                 (\j. Cx(r j) * SND(mixed_space_map k
                                     (infinite_adele_map k (w j))) v))`
    STRIP_ASSUME_TAC THENL
     [    REWRITE_TAC[mixed_space_map; infinite_adele_map] THEN
      ASM_SIMP_TAC[RESTRICTION; INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS;
                   RE_VSUM; FINITE_NUMSEG_LT; RE_MUL_CX] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC SUM_EQ; MATCH_MP_TAC VSUM_EQ] THEN
      REWRITE_TAC[REAL_MUL_SYM; COMPLEX_MUL_SYM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum {j | j < n}
       (\j. r j *
            (sum (real_infinite_places k)
               (\v. FST(u:((A->real)->real)#((A->real)->complex)) v *
                    FST(mixed_space_map k
                         (infinite_adele_map k ((w:num->A) j))) v) +
             sum (complex_infinite_places k)
               (\v. &2 * Re(SND u v *
                            SND(mixed_space_map k
                                 (infinite_adele_map k (w j))) v))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[IN_ELIM_THM; REAL_MUL_RZERO]] THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
    ASM_SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN BINOP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `sum (real_infinite_places k)
         (\v. sum {j | j < n}
            (\j. r j *
                 (FST(u:((A->real)->real)#((A->real)->complex)) v *
                  FST(mixed_space_map k
                       (infinite_adele_map k ((w:num->A) j))) v)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[GSYM SUM_LMUL] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
        REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
        W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(fun th ->
          REWRITE_TAC[th])];
      TRANS_TAC EQ_TRANS
       `sum (complex_infinite_places k)
         (\v. sum {j | j < n}
            (\j. r j *
                 (&2 * Re(SND(u:((A->real)->real)#((A->real)->complex)) v *
                          SND(mixed_space_map k
                               (infinite_adele_map k ((w:num->A) j))) v))))`
                                 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN
        ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT; RE_VSUM;
                     GSYM SUM_LMUL] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
        REPEAT STRIP_TAC THEN
        REWRITE_TAC[COMPLEX_RING `a * Cx r * b = Cx r * (a * b)`; RE_MUL_CX]
          THEN
        REAL_ARITH_TAC;
        W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(fun th ->
          REWRITE_TAC[th])]]) in
  let AU3C_MIXED_SPAN_DUAL = prove
   (`!(k:A ring) J (w:num->A) (w':num->A) z.
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
           IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) =
                  if i = j then &1 else &0) /\
       z IN ring_carrier (mixed_space_ring (k:A ring))
       ==> z = ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
           (subfield_generated k {},k) I}
                 (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
                     (real_infinite_places k) (\v.
                         algebra_trace(real_ring,mixed_space_ring k) (\a.
                             RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k (w j))))),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k (w j)))))))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j))))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      STRIP_TAC] THEN
    ABBREV_TAC
     `S = ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
            (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
                (real_infinite_places k) (\v.
                    algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                        (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w:num->A) j))))),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w:num->A) j))))))))
                   (mixed_space_map (k:A ring) (infinite_adele_map k
                       ((w':num->A) j))))` THEN
    SUBGOAL_THEN `S IN ring_carrier (mixed_space_ring (k:A ring))` ASSUME_TAC
        THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
         (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_sub (mixed_space_ring (k:A ring))
               z S) (mixed_space_map (k:A ring) (infinite_adele_map k
                   ((w:num->A) i)))) = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul (mixed_space_ring (k:A ring)) (ring_sub (mixed_space_ring (k:A
           ring)) z S) (mixed_space_map (k:A ring) (infinite_adele_map k
               ((w:num->A) i))) =
        ring_sub (mixed_space_ring (k:A ring)) (ring_mul (mixed_space_ring (k:A
            ring)) z (mixed_space_map (k:A ring) (infinite_adele_map k (w i))))
                (ring_mul (mixed_space_ring (k:A ring)) S (mixed_space_map (k:A
                    ring) (infinite_adele_map k (w i))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\a. RESTRICTION (real_infinite_places (k:A ring)) (\v. a:real),
             RESTRICTION (complex_infinite_places k) (\v. Cx a)`;
        `real_ring`; `mixed_space_ring(k:A ring)`;
        `ring_mul (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
            (infinite_adele_map k ((w:num->A) i)))`; `ring_mul (mixed_space_ring
                (k:A ring)) S (mixed_space_map (k:A ring) (infinite_adele_map k
                    ((w:num->A) i)))`]
       ALGEBRA_TRACE_SUB) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[AU3C_EMB_HOM; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[REAL_RING_CLAUSES] THEN EXPAND_TAC "S" THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`; `w':num->A`; `w:num->A`;
                     `\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                         RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w:num->A) j))))`; `i:num`]
        AU3C_MIXED_COORD) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_mul (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) p))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k ((w:num->A) q))) =
          ring_mul (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
              (infinite_adele_map k (w q))) (mixed_space_map (k:A ring)
                  (infinite_adele_map k (w' p)))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]] THEN
        REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN
        SIMP_TAC[RING_SUB_REFL; REAL_RING_CLAUSES; IN_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?a:A. a IN J /\ ~(a = ring_0 k)` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fractional_ideal] o
        check (free_in `J:A->bool` o concl)) THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_OF_INTEGERS_FREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:num->A`) THEN
    SUBGOAL_THEN `!m. m < n ==> (b:num->A) m IN ring_carrier(ring_of_integers k)
        /\
                                b m IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (mixed_space_ring (k:A ring)) (ring_sub
        (mixed_space_ring (k:A ring)) z S) (mixed_space_map (k:A ring)
            (infinite_adele_map k (a:A))) = ring_0 (mixed_space_ring (k:A
                ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IAM_L50_TRACE_ORTHOGONAL THEN EXISTS_TAC `b:num->A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul (mixed_space_ring (k:A ring)) (ring_mul (mixed_space_ring (k:A
           ring)) (ring_sub (mixed_space_ring (k:A ring)) z S) (mixed_space_map
               (k:A ring) (infinite_adele_map k (a:A)))) (mixed_space_map (k:A
                   ring) (infinite_adele_map k ((b:num->A) m))) =
        ring_mul (mixed_space_ring (k:A ring)) (ring_sub (mixed_space_ring (k:A
            ring)) z S) (mixed_space_map (k:A ring) (infinite_adele_map k
                (ring_mul k a (b m))))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_SUB]; ALL_TAC] THEN
      SUBGOAL_THEN
       `?c. ring_mul k (a:A) ((b:num->A) m) =
            ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_int k (c i)) ((w:num->A) i))`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_mul k (a:A) ((b:num->A) m) IN J` MP_TAC THENL
         [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
            CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [fractional_ideal] o
            check (free_in `J:A->bool` o concl)) THEN
          REWRITE_TAC[I_THM] THEN
          DISCH_THEN(MP_TAC o SPECL [`(b:num->A) m`; `a:A`]) THEN
          ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_MUL_SYM];
          UNDISCH_TAC
           `{ring_sum k {i | i < n}
               (\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i))
                   |
             c IN (:num->int)} = J` THEN
          SET_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC AU3C_MIXED_ORTH_SPAN THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (mixed_space_ring (k:A ring)) (mixed_space_map (k:A
        ring) (infinite_adele_map k (a:A))) (mixed_space_map (k:A ring)
            (infinite_adele_map k (ring_inv k a))) = ring_1 (mixed_space_ring
                (k:A ring))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `mixed_space_map (k:A ring) (infinite_adele_map k (ring_mul k
         (a:A) (ring_inv k a))) = ring_1 (mixed_space_ring (k:A ring))` MP_TAC
             THENL
       [ASM_SIMP_TAC[RING_MUL_RINV; FIELD_UNIT];
        ASM_SIMP_TAC[RING_INV; FIELD_UNIT]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub (mixed_space_ring (k:A ring)) z S = ring_0
        (mixed_space_ring (k:A ring))` MP_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_mul (mixed_space_ring (k:A ring)) (ring_mul (mixed_space_ring (k:A
           ring)) (ring_sub (mixed_space_ring (k:A ring)) z S) (mixed_space_map
               (k:A ring) (infinite_adele_map k (a:A)))) (mixed_space_map (k:A
                   ring) (infinite_adele_map k (ring_inv k a)))`
      THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_SUB; RING_MUL_RID; RING_INV;
                     FIELD_UNIT];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
        ASM_SIMP_TAC[RING_INV; FIELD_UNIT]];
      ASM_SIMP_TAC[RING_SUB_EQ_0]]) in
  let AU3C_MIXED_SPAN = prove
   (`!(k:A ring) J (w:num->A) (w':num->A) z.
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
           IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) =
                  if i = j then &1 else &0) /\
       z IN ring_carrier (mixed_space_ring (k:A ring))
       ==> z = ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
           (subfield_generated k {},k) I}
                 (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
                     (real_infinite_places k) (\v.
                         algebra_trace(real_ring,mixed_space_ring k) (\a.
                             RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k (w' j))))),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k (w' j)))))))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w j))))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      STRIP_TAC] THEN
    ABBREV_TAC
     `S = ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
            (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
                (real_infinite_places k) (\v.
                    algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                        (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))))))
                   (mixed_space_map (k:A ring) (infinite_adele_map k ((w:num->A)
                       j))))` THEN
    SUBGOAL_THEN `S IN ring_carrier (mixed_space_ring (k:A ring))` ASSUME_TAC
        THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
         (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_sub (mixed_space_ring (k:A ring))
               z S) (mixed_space_map (k:A ring) (infinite_adele_map k
                   ((w':num->A) i)))) = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul (mixed_space_ring (k:A ring)) (ring_sub (mixed_space_ring (k:A
           ring)) z S) (mixed_space_map (k:A ring) (infinite_adele_map k
               ((w':num->A) i))) =
        ring_sub (mixed_space_ring (k:A ring)) (ring_mul (mixed_space_ring (k:A
            ring)) z (mixed_space_map (k:A ring) (infinite_adele_map k (w' i))))
                (ring_mul (mixed_space_ring (k:A ring)) S (mixed_space_map (k:A
                    ring) (infinite_adele_map k (w' i))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\a. RESTRICTION (real_infinite_places (k:A ring)) (\v. a:real),
             RESTRICTION (complex_infinite_places k) (\v. Cx a)`;
        `real_ring`; `mixed_space_ring(k:A ring)`;
        `ring_mul (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
            (infinite_adele_map k ((w':num->A) i)))`; `ring_mul
                (mixed_space_ring (k:A ring)) S (mixed_space_map (k:A ring)
                    (infinite_adele_map k ((w':num->A) i)))`]
       ALGEBRA_TRACE_SUB) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[AU3C_EMB_HOM; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[REAL_RING_CLAUSES] THEN EXPAND_TAC "S" THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                     `\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                         RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))`; `i:num`]
        AU3C_MIXED_COORD) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC THEN
        SIMP_TAC[RING_SUB_REFL; REAL_RING_CLAUSES; IN_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub (mixed_space_ring (k:A ring)) z S = ring_0
        (mixed_space_ring (k:A ring))` MP_TAC THENL
     [MATCH_MP_TAC MIXED_SPACE_TRACE_FORM_NONDEGENERATE THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                     `y:((A->real)->real)#((A->real)->complex)`]
        AU3C_MIXED_SPAN_DUAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
        [th]) THEN
      MP_TAC(ISPECL
       [`\a. RESTRICTION (real_infinite_places (k:A ring)) (\v. a:real),
             RESTRICTION (complex_infinite_places k) (\v. Cx a)`;
        `real_ring`; `mixed_space_ring(k:A ring)`; `{j:num | j < n}`;
        `\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
            (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) y (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w:num->A) j))))`;
        `\j:num. mixed_space_map (k:A ring) (infinite_adele_map k ((w':num->A)
            j))`; `ring_sub (mixed_space_ring (k:A ring)) z S`]
       ALGEBRA_TRACE_MUL_LINCOMB) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[AU3C_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
                    REAL_RING_CLAUSES; IN_UNIV] THEN
        ASM_SMT_TAC[RING_SUB];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
      MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[IN_ELIM_THM; REAL_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUB_EQ_0]]) in
  let AU3C_MIXED_BASIS_GROUP_ISO = prove
   (`!(k:A ring) J (w:num->A) (w':num->A).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
           IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) =
                  if i = j then &1 else &0)
       ==> group_isomorphism
            (ring_additive_group(mixed_shape_ring {j:num | j < extension_degree
                (subfield_generated k {},k) I} ({}:num->bool)),
             ring_additive_group (mixed_space_ring (k:A ring)))
            (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
                extension_degree (subfield_generated k {},k) I}
                   (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
                       (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      STRIP_TAC] THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_SUM];
      SUBGOAL_THEN
       `!p q. FST(ring_add (mixed_shape_ring {j:num | j < n} ({}:num->bool)) p
           q) =
              RESTRICTION {j | j < n} (\i. FST p i + FST q i)`
      ASSUME_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING]
           THEN
        CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
        REWRITE_TAC[FST; REAL_RING_CLAUSES];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`p:(num->real)#(num->complex)`;
                           `q:(num->real)#(num->complex)`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `k:A ring` AU3C_EMB_HOM) THEN
      REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; IN_UNIV; SUBSET;
                  FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`mixed_space_ring(k:A ring)`;
        `\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
            (real_infinite_places k) (\v. FST (p:(num->real)#(num->complex)) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST
            (p:(num->real)#(num->complex)) j))))
                         (mixed_space_map (k:A ring) (infinite_adele_map k
                             ((w:num->A) j)))`;
        `\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
            (real_infinite_places k) (\v. FST (q:(num->real)#(num->complex)) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST
            (q:(num->real)#(num->complex)) j))))
                         (mixed_space_map (k:A ring) (infinite_adele_map k
                             ((w:num->A) j)))`;
        `{j:num | j < n}`] RING_SUM_ADD) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_ADD_RDISTRIB];
      GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_SUM]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      EXISTS_TAC
       `(RESTRICTION {j:num | j < n}
          (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
              (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
         RESTRICTION ({}:num->bool) (\j. Cx(&0)))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FST] THEN
        MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                       `z:((A->real)->real)#((A->real)->complex)`]
          AU3C_MIXED_SPAN) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION];
        REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                    RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                    COMPLEX_RING_CLAUSES; IN_UNIV]];
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; FORALL_PAIR_THM;
                  IN_CROSS; FST; SND; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`x1:num->real`; `x2:num->complex`;
                           `y1:num->real`; `y2:num->complex`] THEN
      STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM; EXTENSIONAL;
                                  NOT_IN_EMPTY]) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j < (n:num)` THENL
         [MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                         `x1:num->real`; `j:num`] AU3C_MIXED_COORD) THEN
          MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                         `y1:num->real`; `j:num`] AU3C_MIXED_COORD) THEN
          ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
          ASM_SMT_TAC[]];
        ASM_SMT_TAC[]]]) in
  let AU3C_MIXED_TRACE_CONT = prove
   (`!(k:A ring) (c:((A->real)->real)#((A->real)->complex)).
       number_field k /\ c IN ring_carrier (mixed_space_ring (k:A ring))
       ==> continuous_map (mixed_space_topology k,euclideanreal)
             (\z. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                 (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z c))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p q. FST(ring_mul (mixed_space_ring (k:A ring)) p q) =
            RESTRICTION (real_infinite_places k) (\v. FST p v * FST q v) /\
            SND(ring_mul (mixed_space_ring (k:A ring)) p q) =
            RESTRICTION (complex_infinite_places k) (\v. SND p v * SND q v)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING]
         THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[FST; SND; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\z:((A->real)->real)#((A->real)->complex).
        sum (real_infinite_places k) (\v. FST z v * FST c v) +
        sum (complex_infinite_places k) (\v. &2 * Re(SND z v * SND c v))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE] THEN
      X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE; RING_MUL] THEN
      BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:A->real` THEN DISCH_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SPACE_PROJ];
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN REWRITE_TAC[RE_DEF] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SPACE_PROJ; CONTINUOUS_MAP_CONST;
                     TOPSPACE_EUCLIDEAN; IN_UNIV]]]) in
  let AU3C_MIXED_LINCOMB_CONT = prove
   (`!(k:A ring) (n:num) (c:num->((A->real)->real)#((A->real)->complex)).
       (!j. j < n ==> c j IN ring_carrier (mixed_space_ring (k:A ring)))
       ==> continuous_map
            (mixed_shape_topology {j:num | j < n} ({}:num->bool),
             mixed_space_topology k)
            (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                   (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                       (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j))) (c j)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:(num->real)#(num->complex).
        ring_sum (mixed_space_ring (k:A ring)) {j | j < n} (\j. ring_mul
            (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places k)
                (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j))) (c j)) =
        (RESTRICTION (real_infinite_places k)
           (\v. sum {j | j < n} (\j. FST x j * FST (c j) v)),
         RESTRICTION (complex_infinite_places k)
           (\v. vsum {j | j < n} (\j. Cx(FST x j) * SND (c j) v)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `x:(num->real)#(num->complex)` THEN
      SUBGOAL_THEN
       `!p q. FST(ring_mul (mixed_space_ring (k:A ring)) p q) =
              RESTRICTION (real_infinite_places k) (\v. FST p v * FST q v) /\
              SND(ring_mul (mixed_space_ring (k:A ring)) p q) =
              RESTRICTION (complex_infinite_places k) (\v. SND p v * SND q v)`
      ASSUME_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING]
           THEN
        CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
        REWRITE_TAC[FST; SND; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!j. j < n ==> ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
           (real_infinite_places k) (\v. FST (x:(num->real)#(num->complex)) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST
            (x:(num->real)#(num->complex)) j)))
                        (c j) IN ring_carrier (mixed_space_ring (k:A ring))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPEC `k:A ring` AU3C_EMB_HOM) THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                    REAL_RING_CLAUSES; IN_UNIV] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]);
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`product_ring (real_infinite_places (k:A ring)) (\v:A->real.
           real_ring)`;
        `product_ring (complex_infinite_places (k:A ring))
                      (\v:A->real. complex_ring)`;
        `\j:num. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
            (real_infinite_places k) (\v. FST (x:(num->real)#(num->complex)) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST
            (x:(num->real)#(num->complex)) j)))
                   ((c:num->((A->real)->real)#((A->real)->complex)) j)`;
        `{j:num | j < (n:num)}`] RING_SUM_PROD_RING) THEN
      REWRITE_TAC[GSYM mixed_space_ring] THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[o_DEF; PAIR_EQ; FST; SND] THEN
      SIMP_TAC[RING_SUM_PRODUCT_RING; FINITE_NUMSEG_LT; PRODUCT_RING;
               IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
               REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
               REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; REAL_RING_SUM; COMPLEX_RING_SUM;
                   FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
                CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_SUM; MATCH_MP_TAC CONTINUOUS_MAP_VSUM] THEN
    (REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `continuous_map (mixed_shape_topology {j:num | j < n} ({}:num->bool),
                      euclideanreal)
                     (\x:(num->real)#(num->complex). FST x j)`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_shape_topology] THEN
      SUBGOAL_THEN `(\x:(num->real)#(num->complex). FST x j) = (\y. y j) o FST`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology {j:num | j < n} (\v:num. euclideanreal)` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
      MP_TAC(ISPECL [`\v:num. euclideanreal`; `{j:num | j < (n:num)}`; `j:num`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_CX_EUCLIDEANREAL; CONTINUOUS_MAP_CONST;
                   TOPSPACE_EUCLIDEAN; IN_UNIV]])) in
  let AU3C_MIXED_DUALCOORD_CONT = prove
   (`!(k:A ring) (n:num) (d:num->((A->real)->real)#((A->real)->complex)).
       number_field k /\ (!j. j < n ==> d j IN ring_carrier (mixed_space_ring
           (k:A ring)))
       ==> continuous_map
            (mixed_space_topology k,
             mixed_shape_topology {j:num | j < n} ({}:num->bool))
            (\z. RESTRICTION {j:num | j < n} (\j.
                algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                    (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (d j))),
                 RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
                CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC AU3C_MIXED_TRACE_CONT THEN ASM_SIMP_TAC[]) in
  let AU3C_MIXED_BASIS_HOMEO = prove
   (`!(k:A ring) J (w:num->A) (w':num->A).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
           IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
       ==> homeomorphic_map
            (mixed_shape_topology {j:num | j < extension_degree
                (subfield_generated k {},k) I} ({}:num->bool),
             mixed_space_topology k)
            (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
                extension_degree (subfield_generated k {},k) I}
                   (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                       (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      STRIP_TAC] THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    EXISTS_TAC
     `\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION {j:num | j < n} (\j.
            algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AU3C_MIXED_LINCOMB_CONT THEN ASM_SMT_TAC[];
      MATCH_MP_TAC AU3C_MIXED_DUALCOORD_CONT THEN ASM_SMT_TAC[];
      REWRITE_TAC[TOPSPACE_MIXED_SHAPE; mixed_shape_ring; PROD_RING;
                  PRODUCT_RING; FORALL_PAIR_THM; IN_CROSS; FST; SND; PAIR_EQ]
                      THEN
      MAP_EVERY X_GEN_TAC [`x1:num->real`; `x2:num->complex`] THEN
      STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM; EXTENSIONAL;
                                  NOT_IN_EMPTY]) THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j < (n:num)` THEN
        ASM_REWRITE_TAC[] THENL
         [MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                         `x1:num->real`; `j:num`] AU3C_MIXED_COORD) THEN
          ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
          ASM_SMT_TAC[]];
        ASM_SMT_TAC[]];
      REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE; FST; SND] THEN
      X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                     `z:((A->real)->real)#((A->real)->complex)`]
        AU3C_MIXED_SPAN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION]]) in
  let AU3C_MIXED_BASIS_LATTICE = prove
   (`!(k:A ring) (n:num) (w:num->A) (J:A->bool).
       number_field k /\ (!i. i < n ==> w i IN ring_carrier k) /\
       {ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J
       ==> IMAGE (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                        (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                            (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))
                 {x | x IN ring_carrier(mixed_shape_ring {j:num | j < n}
                                                         ({}:num->bool)) /\
                      (!j. j < n ==> integer(FST x j))} =
           IMAGE (mixed_space_map k o infinite_adele_map k) J`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
         infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:num->int.
        (mixed_space_map k o infinite_adele_map (k:A ring))
          (ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)))
              =
        ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
          (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
              (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:num->int` THEN
      MP_TAC(ISPECL [`k:A ring`; `(mixed_space_ring (k:A ring))`;
                     `mixed_space_map k o infinite_adele_map (k:A ring)`;
                     `{i:num | i < n}`; `\i:num. ring_of_int (k:A ring) (c i)`;
                     `w:num->A`] RING_HOMOMORPHISM_SUM_MUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism(k,(mixed_space_ring (k:A ring)))
                  (mixed_space_map k o infinite_adele_map (k:A ring))`)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
        (ISPEC `k:A ring` AU3C_EMB_HOM)) THEN
      REWRITE_TAC[REAL_RING_OF_INT] THEN
      REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
      REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:(num->real)#(num->complex)`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC
       `ring_sum k {i:num | i < n}
          (\i. ring_mul k
                 (ring_of_int k (int_of_real(FST (x:(num->real)#(num->complex))
                     i)))
                 ((w:num->A) i))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> REWRITE_TAC[BETA_RULE(ISPEC
          `\i:num. int_of_real(FST (x:(num->real)#(num->complex)) i)` th)]) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[IN_ELIM_THM; REAL_OF_INT_OF_REAL];
        EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
        EXISTS_TAC `\i:num. int_of_real(FST (x:(num->real)#(num->complex)) i)`
            THEN
        REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC
       `(RESTRICTION {j:num | j < n} (\j. real_of_int((c:num->int) j)),
         RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))` THEN
      REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION];
        REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                    RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                    COMPLEX_RING_CLAUSES; IN_UNIV];
        SIMP_TAC[RESTRICTION; IN_ELIM_THM; INTEGER_REAL_OF_INT]]]) in
  let MIXED_SPACE_IDEAL_BASIS_ISOMORPHISM = prove
   (`!(k:A ring) J.
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J
       ==> ?w w'.
             (!i. i < extension_degree (subfield_generated k {},k) I ==>
                 w i IN J /\ w' i IN ring_carrier k) /\
             {ring_sum k {i | i < extension_degree (subfield_generated k {},k) I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
              c IN (:num->int)} = J /\
             (!i j. i < extension_degree (subfield_generated k {},k) I
                 /\ j < extension_degree (subfield_generated k {},k) I
                    ==> algebra_trace(real_ring,mixed_space_ring k) (\a.
                        RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) =
                        if i = j then &1 else &0) /\
             group_isomorphism
              (ring_additive_group
                (mixed_shape_ring {j:num | j < extension_degree
                    (subfield_generated k {},k) I} ({}:num->bool)),
               ring_additive_group (mixed_space_ring (k:A ring)))
              (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
                  extension_degree (subfield_generated k {},k) I}
                     (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                         (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))) /\
             homeomorphic_map
              (mixed_shape_topology {j:num | j < extension_degree
                  (subfield_generated k {},k) I} ({}:num->bool),
               mixed_space_topology k)
              (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
                  extension_degree (subfield_generated k {},k) I}
                     (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                         (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))) /\
             IMAGE (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
                 extension_degree (subfield_generated k {},k) I}
                          (\j. ring_mul (mixed_space_ring (k:A ring))
                              (RESTRICTION (real_infinite_places k) (\v. FST x
                                  j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))
                   {x | x IN ring_carrier(mixed_shape_ring {j:num | j <
                       extension_degree (subfield_generated k {},k) I}
                                                           ({}:num->bool)) /\
                        (!j. j < extension_degree (subfield_generated k {},k) I ==> integer(FST x j))} =
             IMAGE (mixed_space_map k o infinite_adele_map k) J`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`] AU3C_MIXED_DUAL_DELTA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->A`
      (X_CHOOSE_THEN `w':num->A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `w:num->A` THEN EXISTS_TAC `w':num->A` THEN ASM_REWRITE_TAC[]
        THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AU3C_MIXED_BASIS_GROUP_ISO THEN
      MAP_EVERY EXISTS_TAC [`J:A->bool`; `w':num->A`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC AU3C_MIXED_BASIS_HOMEO THEN
      MAP_EVERY EXISTS_TAC [`J:A->bool`; `w':num->A`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC AU3C_MIXED_BASIS_LATTICE THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` MP_TAC THENL
       [ASM_SMT_TAC[fractional_ideal]; ASM SET_TAC[]]]) in
  (* copy of the local let afp_cmeas of FLT/shapepoisson.ml *)
  let afp_cmeas = prove
   (`!(top:A topology) m (q:A->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) q
       ==> measure_measurable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
    STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in
  (* copy of the local let AU3_CONT_COMPACT_INTEGRABLE of FLT/shapepoisson.ml
      *)
  let AU3_CONT_COMPACT_INTEGRABLE =
    let au3_l51_l2 = prove
   (`!m (f:A->real) k C.
          measure_measurable m (lift o f) /\ k IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN k ==> abs(f x) <= C) /\
          (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = &0)
          ==> measure_real_integrable m f /\
              abs(measure_real_integral m f) <= C * measure_value m k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `C:real`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`;
                   `\x:A. if x IN k then (C:real) else &0`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ABS_0; REAL_LE_REFL];
      STRIP_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (f:A->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_REAL_INTEGRAL_POS_LE)) SUBST1_TAC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REAL_ARITH_TAC; DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC) in
    let au3_l3 = prove
   (`!m (f:A->complex) k C.
          measure_measurable m f /\ k IN measure_finite m /\
          (!x. x IN measure_carrier m /\ x IN k ==> norm(f x) <= C) /\
          (!x. x IN measure_carrier m /\ ~(x IN k) ==> f x = Cx(&0))
          ==> measure_integrable m f /\
              norm(measure_integral m f) <= &2 * C * measure_value m k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> measure_real_integrable m (\x:A. (f:A->complex) x$i) /\
              abs(measure_real_integral m (\x. f x$i)) <=
              C * measure_value m k`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC au3_l51_l2 THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `lift o (\x:A. f x$i) = (\v:complex. lift(v$i)) o f`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
        ASM_MESON_TAC[COMPONENT_LE_NORM; REAL_LE_TRANS];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (f:A->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `measure_integral m (f:A->complex)` COMPLEX_NORM_LE_RE_IM) THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `2:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `1:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `1:num` th) THEN MP_TAC(SPEC `2:num` th)) THEN
    REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC) in
    prove
     (`!(top:A topology) (m:A measure_space) (f:A->complex) k.
         radon_measure top m /\ continuous_map (top,euclidean) f /\
         compact_in top k /\
         (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
         ==> measure_integrable m f`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `?B. !x:A. x IN k ==> norm((f:A->complex) x) <= B`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `compact(IMAGE (f:A->complex) k)` MP_TAC THENL
         [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
          MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
          REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `k:A->bool`; `B:real`]
                    au3_l3) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[afp_cmeas];
        ASM_SMT_TAC[radon_measure];
        ASM_MESON_TAC[];
        ASM_SMT_TAC[radon_measure]]) in
  (* copy of the local let au3_cmul of FLT/shapepoisson.ml *)
  let au3_cmul = prove
   (`!top1 (f:A->complex) (h:A->complex).
          continuous_map (top1,euclidean) f /\ continuous_map (top1,euclidean) h
          ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; complex_mul; RE; IM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_ADD;
                 CONTINUOUS_MAP_REAL_MUL]) in
  (* copy of the local let au3_ccx of FLT/shapepoisson.ml *)
  let au3_ccx = prove
   (`!top (w:A->real).
          continuous_map (top,euclideanreal) w
          ==> continuous_map (top,euclidean) (\x. Cx(w x))`,
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX] THEN
    SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV; ETA_AX]) in
  (* copy of the local let au3_cexpc of FLT/shapepoisson.ml *)
  let au3_cexpc = prove
   (`!top (r:A->real).
       continuous_map (top,euclideanreal) r
       ==> continuous_map (top,(euclidean:complex topology))
            (\x. cexp(--(Cx(&2 * pi) * ii * Cx(r x))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:A. cexp(--(Cx(&2 * pi) * ii * Cx(r x)))) =
      (\z. cexp(--(Cx(&2 * pi) * ii * z))) o (\x. Cx(r x))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `(euclidean:complex topology)` THEN
    ASM_SIMP_TAC[au3_ccx; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
    SUBGOAL_THEN
     `(\z. cexp(--(Cx(&2 * pi) * ii * z))) =
      cexp o (\z. --(Cx(&2 * pi) * ii * z))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
    SIMP_TAC[CONTINUOUS_ON_NEG; CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_CONST;
             CONTINUOUS_ON_ID]) in
  (* copy of the local let au3_projc of FLT/shapepoisson.ml *)
  let au3_projc = prove
   (`!(rpl:I->bool) (cpl:I->bool) v.
       v IN rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
                          (\x. FST x v)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[mixed_shape_topology] THEN
    SUBGOAL_THEN
     `(\x:(I->real)#(I->complex). FST x v) = (\f:I->real. f v) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology rpl (\v:I. euclideanreal)` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL [`\v:I. euclideanreal`; `rpl:I->bool`; `v:I`]
                  CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]) in
  (* copy of the local let au3_econt of FLT/shapepoisson.ml *)
  let au3_econt = prove
   (`!(rpl:I->bool) (cpl:I->bool) (kk:I->real).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,
                           (euclidean:complex topology))
            (\x. cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * kk v)))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC au3_cexpc THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN
    ASM_SIMP_TAC[au3_projc]) in
  (* copy of the local let au3_pcont of FLT/shapepoisson.ml *)
  let au3_pcont = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       FINITE rpl
       ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
            (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_SIMP_TAC[au3_projc]) in
  (* copy of the local let au3_boxc of FLT/shapepoisson.ml *)
  let au3_boxc = prove
   (`!(rpl:I->bool).
       compact_in (mixed_shape_topology rpl {})
        (cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex)))`,
    GEN_TAC THEN REWRITE_TAC[mixed_shape_topology; COMPACT_IN_CROSS] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN
    REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT; NOT_IN_EMPTY;
                COMPACT_IN_EUCLIDEANREAL_INTERVAL]) in
  (* copy of the local let au3_tent0 of FLT/shapepoisson.ml *)
  let au3_tent0 = prove
   (`!(rpl:I->bool) x.
       FINITE rpl /\ x IN topspace(mixed_shape_topology rpl {}) /\
       ~(x IN cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
              cartesian_product {} (\v:I. (:complex)))
       ==> product rpl (\v. max (&0) (&1 - abs(FST x v))) = &0`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY; FST; SND;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                o_DEF; TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                IN_REAL_INTERVAL; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[PRODUCT_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:I` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC) in
  (* copy of the local let AU3_TENT_PARTITION_1 of FLT/shapepoisson.ml *)
  let AU3_TENT_PARTITION_1 = prove
   (`!t:real. ?a:int.
       !u. FINITE u /\ a IN u /\ (a + &1) IN u
           ==> sum u (\i. max (&0) (&1 - abs(t - real_of_int i))) = &1`,
    GEN_TAC THEN EXISTS_TAC `int_of_real(floor t)` THEN
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `a = int_of_real(floor t)` THEN
    SUBGOAL_THEN `real_of_int a = floor t` ASSUME_TAC THENL
    [EXPAND_TAC "a" THEN MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN
        REWRITE_TAC[FLOOR];
     ALL_TAC] THEN
    MP_TAC(SPEC `t:real` FLOOR) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\i:int. max (&0) (&1 - abs(t - real_of_int i))`;
                   `{a:int, a + &1}`; `u:int->bool`] SUM_SUPERSET) THEN
    ANTS_TAC THENL
    [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
     X_GEN_TAC `i:int` THEN BETA_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]
         THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `i <= a - &1 \/ a + &2 <= (i:int)` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[int_le; int_sub_th; int_add_th; int_of_num_th] THEN
     ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
     DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
             INT_ARITH `~((a:int) = a + &1)`] THEN
    REWRITE_TAC[int_add_th; int_of_num_th] THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC) in
  (* copy of the local let AU3_TENT_PARTITION_1Z of FLT/shapepoisson.ml *)
  let AU3_TENT_PARTITION_1Z = prove
   (`!t:real. ?a:int.
       (!u. FINITE u /\ a IN u /\ (a + &1) IN u
            ==> sum u (\i. max (&0) (&1 - abs(t - real_of_int i))) = &1) /\
       (!i. ~(i = a) /\ ~(i = a + &1)
            ==> max (&0) (&1 - abs(t - real_of_int i)) = &0)`,
    GEN_TAC THEN MP_TAC(SPEC `t:real` AU3_TENT_PARTITION_1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN
    DISCH_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:int` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `{a:int, a + &1}`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i:int) INSERT {a:int, a + &1}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
    SUBGOAL_THEN `~((i:int) IN {a, a + &1})` MP_TAC THENL
    [ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]; ALL_TAC] THEN
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REAL_ARITH_TAC) in
  (* copy of the local let AU3_TENT_PARTITION of FLT/shapepoisson.ml *)
  let AU3_TENT_PARTITION = prove
   (`!(rpl:I->bool) (y:I->real).
       FINITE rpl
       ==> ?P. FINITE P /\ P SUBSET cartesian_product rpl (\v:I. (:int)) /\
               !u. FINITE u /\ P SUBSET u /\
                   u SUBSET cartesian_product rpl (\v:I. (:int))
                   ==> sum u (\n. product rpl
                            (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) =
                       &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(GEN `t:real` (SPEC `t:real` AU3_TENT_PARTITION_1Z)) THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
    X_GEN_TAC `a:real->int` THEN STRIP_TAC THEN
    EXISTS_TAC `cartesian_product rpl
                  (\v:I. {(a:real->int)((y:I->real) v), a(y v) + &1})` THEN
    SUBGOAL_THEN
     `FINITE(cartesian_product rpl (\v:I. {(a:real->int)((y:I->real) v), a(y v)
         + &1}))`
    ASSUME_TAC THENL
    [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
     ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
     MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `rpl:I->bool` THEN
     ASM_REWRITE_TAC[] THEN SET_TAC[];
     ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [REWRITE_TAC[SUBSET; IN_CARTESIAN_PRODUCT; IN_UNIV] THEN MESON_TAC[];
     ALL_TAC] THEN
    X_GEN_TAC `u:(I->int)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\n:I->int. product rpl
         (\v. max (&0) (&1 - abs((y:I->real) v - real_of_int(n v))))`;
      `cartesian_product rpl (\v:I. {(a:real->int)((y:I->real) v), a(y v) +
          &1})`;
      `u:(I->int)->bool`] SUM_SUPERSET) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:I->int` THEN STRIP_TAC THEN
     BETA_TAC THEN ASM_SIMP_TAC[PRODUCT_EQ_0] THEN
     UNDISCH_TAC `~((n:I->int) IN cartesian_product rpl
                     (\v:I. {(a:real->int)((y:I->real) v), a(y v) + &1}))` THEN
     SUBGOAL_THEN `(n:I->int) IN cartesian_product rpl (\v:I. (:int))` MP_TAC
     THENL [ASM SET_TAC[]; ALL_TAC] THEN
     REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
     ASM_SMT_TAC[];
     DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`;
                   `\v:I. {(a:real->int)((y:I->real) v), a(y v) + &1}`;
                   `\v:I i:int. max (&0) (&1 - abs((y:I->real) v - real_of_int
                       i))`]
      PRODUCT_SUM_CARTESIAN_PRODUCT) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    BETA_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT]) in
  (* copy of the local let AU3_SHAPE_TRANSL_ADD of FLT/shapepoisson.ml *)
  let AU3_SHAPE_TRANSL_ADD = prove
   (`!(rpl:I->bool) (x:(I->real)#(I->complex)) (n:I->int).
       x IN ring_carrier(mixed_shape_ring rpl {})
       ==> (RESTRICTION rpl (\v. real_of_int(n v)),
            RESTRICTION {} (\v:I. Cx(&0)))
           IN group_carrier(ring_additive_group(mixed_shape_ring rpl {})) /\
           (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) =
           group_mul (ring_additive_group(mixed_shape_ring rpl {}))
            (RESTRICTION rpl (\v. real_of_int(n v)),
             RESTRICTION {} (\v:I. Cx(&0))) x`,
    REWRITE_TAC[FORALL_PAIR_THM; RING_ADDITIVE_GROUP; mixed_shape_ring;
                PROD_RING; PRODUCT_RING; IN_CROSS; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV; NOT_IN_EMPTY;
             REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    SIMP_TAC[REAL_ADD_SYM]) in
  (* copy of the local let AU3_HAAR_TRANSLATE of FLT/shapepoisson.ml *)
  let AU3_HAAR_TRANSLATE = prove
   (`!G (m:A measure_space) a (h:A->real^N).
          left_invariant_measure G m /\ a IN group_carrier G
          ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
               measure_integrable m h) /\
              measure_integral m (\x. h(group_mul G a x)) =
              measure_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral m (\x. h(group_mul G a x)$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                     `\x. (h:A->real^N) x$i`]
             LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
  (* copy of the local let AU3_SHAPE_INT_TRANSL of FLT/shapepoisson.ml *)
  let AU3_SHAPE_INT_TRANSL = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (h:(I->real)#(I->complex)->complex) (n:I->int).
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> (measure_integrable m
             (\x. h(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))
                 <=>
            measure_integrable m h) /\
           measure_integral m
             (\x. h(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) =
           measure_integral m h`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:((I->real)#(I->complex))measure_space) =
                  ring_carrier(mixed_shape_ring rpl {})` ASSUME_TAC THENL
    [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; radon_measure]) THEN
     ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE];
     ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group(mixed_shape_ring (rpl:I->bool) {})`;
      `m:((I->real)#(I->complex))measure_space`;
      `(RESTRICTION rpl (\v. real_of_int((n:I->int) v)),
        RESTRICTION {} (\v:I. Cx(&0)))`;
      `h:(I->real)#(I->complex)->complex`] AU3_HAAR_TRANSLATE) THEN
    ANTS_TAC THENL
    [CONJ_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
     MP_TAC(ISPECL [`rpl:I->bool`; `ring_0(mixed_shape_ring (rpl:I->bool) {})`;
                    `n:I->int`] AU3_SHAPE_TRANSL_ADD) THEN
     SIMP_TAC[RING_0];
     ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m:((I->real)#(I->complex))measure_space`;
      `\x. (h:(I->real)#(I->complex)->complex)
             (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)), SND
                 x)`;
      `\x. (h:(I->real)#(I->complex)->complex)
             (group_mul (ring_additive_group(mixed_shape_ring rpl {}))
               (RESTRICTION rpl (\v. real_of_int((n:I->int) v)),
                RESTRICTION {} (\v:I. Cx(&0))) x)`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(I->real)#(I->complex)` THEN
     DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
     ASM_MESON_TAC[AU3_SHAPE_TRANSL_ADD];
     SIMP_TAC[]]) in
  (* copy of the local let AU3_TENTN_INT of FLT/shapepoisson.ml *)
  let AU3_TENTN_INT = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (g:(I->real)#(I->complex)->complex) (n:I->int).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) g
       ==> measure_integrable m
            (\x. g(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
                 Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) /\
           measure_integrable m
            (\x. g x * Cx(product rpl
                   (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) /\
           measure_integral m
            (\x. g x * Cx(product rpl
                   (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) =
           measure_integral m
            (\x. g(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
                 Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
      `\y:(I->real)#(I->complex). (g:(I->real)#(I->complex)->complex) y *
         Cx(product rpl (\v. max (&0) (&1 - abs(FST y v - real_of_int(n v)))))`;
      `n:I->int`] AU3_SHAPE_INT_TRANSL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!x:(I->real)#(I->complex).
        product rpl (\v. max (&0) (&1 - abs(RESTRICTION rpl
            (\v. FST x v + real_of_int((n:I->int) v)) v -
            real_of_int(n v)))) =
        product rpl (\v. max (&0) (&1 - abs(FST x v)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `v:I` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; FST] THEN
      REWRITE_TAC[REAL_ARITH `(a + b) - b:real = a`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable m
       (\x:(I->real)#(I->complex).
          (g:(I->real)#(I->complex)->complex)
            (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)), SND x) *
          Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC
       [`mixed_shape_topology (rpl:I->bool) {}`;
        `cartesian_product (rpl:I->bool) (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex))`] THEN
      ASM_REWRITE_TAC[au3_boxc] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {})
                    (m:((I->real)#(I->complex))measure_space)` THEN
         SIMP_TAC[haar_measure];
        MATCH_MP_TAC au3_cmul THEN CONJ_TAC THENL
         [SUBGOAL_THEN
           `(\x:(I->real)#(I->complex).
               (g:(I->real)#(I->complex)->complex)
               (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)),
                SND x)) =
            g o (\x. (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))`
          SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `mixed_shape_topology (rpl:I->bool) {}` THEN
          ASM_REWRITE_TAC[SHAPE_TRANSLATION_CONTINUOUS_MAP];
          MATCH_MP_TAC au3_ccx THEN ASM_SIMP_TAC[au3_pcont]];
        X_GEN_TAC `x:(I->real)#(I->complex)` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `x:(I->real)#(I->complex)`] au3_tent0)
            THEN
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th] THEN
                           MP_TAC(CONJUNCT1 th)) THEN
      ASM_REWRITE_TAC[]]) in
  (* copy of the local let AU3_CX_REAL_INTEGRABLE of FLT/shapepoisson.ml *)
  let AU3_CX_REAL_INTEGRABLE = prove
   (`!(m:A measure_space) (r:A->real).
       measure_integrable m (\x. Cx(r x)) ==> measure_real_integrable m r`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx((r:A->real) x)`; `1`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_CX; ETA_AX] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  (* copy of the local let srsi_scr of FLT/shapepoisson.ml *)
  let srsi_scr = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  (* copy of the local let afp_ric of FLT/shapepoisson.ml *)
  let afp_ric = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o MATCH_MP
       REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
  (* copy of the local let afp_pscale of FLT/shapepoisson.ml *)
  let afp_pscale = prove
   (`!(m:B measure_space) m' a (g:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
       (!x. x IN measure_carrier m ==> &0 <= g x)
       ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
           measure_real_integral m' g = a * measure_real_integral m g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. ({x | x IN measure_carrier m /\ t < (g:B->real) x} IN
           measure_finite m' <=>
           {x | x IN measure_carrier m /\ t < g x} IN measure_finite m) /\
          measure_value m' {x | x IN measure_carrier m /\ t < g x} =
          a * measure_value m {x | x IN measure_carrier m /\ t < g x}`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (lift o (g:B->real))`;
                             `measure_measurable m (lift o (g:B->real))`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN measure_carrier m' ==> &0 <= (g:B->real) x`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (g:B->real) <=> measure_real_integrable m g`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[afp_ric];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (g:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (g:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
    MP_TAC(ISPECL [`m:B measure_space`; `g:B->real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  (* copy of the local let afp_rscale of FLT/shapepoisson.ml *)
  let afp_rscale = prove
   (`!(m:B measure_space) m' a (f:B->real).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m (lift o f) /\ measure_measurable m' (lift o f)
       ==> (measure_real_integrable m' f <=> measure_real_integrable m f) /\
           measure_real_integral m' f = a * measure_real_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!g:B->real.
        measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 <= g x)
        ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
            measure_real_integral m' g = a * measure_real_integral m g`
    (LABEL_TAC "pos") THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_pscale THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m' (f:B->real) <=> measure_real_integrable m f`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
       ASM_REWRITE_TAC[] THEN
      USE_THEN "pos" (MP_TAC o SPEC `\x. abs((f:B->real) x)`) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS];
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `measure_real_integrable m (f:B->real)` THENL
     [ALL_TAC;
      ONCE_REWRITE_TAC[measure_real_integral] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
    SUBGOAL_THEN `measure_real_integrable m' (f:B->real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m':B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `f:B->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max (--((f:B->real) x)) (&0)`) THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. max ((f:B->real) x) (&0)`) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                 MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_SUB_LDISTRIB]) in
  (* copy of the local let afp_vscale of FLT/shapepoisson.ml *)
  let afp_vscale = prove
   (`!(m:B measure_space) m' a (f:B->real^N).
       &0 < a /\ measure_carrier m' = measure_carrier m /\
       (!s. s IN measure_sets m /\ s IN measure_sets m'
            ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s) /\
       measure_measurable m f /\ measure_measurable m' f
       ==> (measure_integrable m' f <=> measure_integrable m f) /\
           measure_integral m' f = a % measure_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> measure_measurable m (lift o (\x. (f:B->real^N) x$i)) /\
              measure_measurable m' (lift o (\x. f x$i))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      MAP_EVERY UNDISCH_TAC [`measure_measurable m' (f:B->real^N)`;
                             `measure_measurable m (f:B->real^N)`] THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> (measure_real_integrable m' (\x. (f:B->real^N) x$i) <=>
               measure_real_integrable m (\x. f x$i)) /\
              measure_real_integral m' (\x. f x$i) =
              a * measure_real_integral m (\x. f x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC afp_rscale THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable m' (f:B->real^N) <=> measure_integrable m f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]) in
  (* copy of the local let AU3_TENT_INTEGRAL of FLT/shapepoisson.ml *)
  let AU3_TENT_INTEGRAL =
    let CONT = prove
     (`!q:real->complex s.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x)) continuous_on s`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[CONTINUOUS_AT] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `drop(y:real^1)`) THEN
      REWRITE_TAC[LIM_ATREAL_AT; LIFT_DROP; o_DEF]) in
    let TRANSL = prove
     (`!q:real->complex a b c.
         (!x:real. (q --> q x) (atreal x))
         ==> ((\x:real^1. q(drop x + c)) has_integral
              integral (interval[lift(a + c),lift(b + c)])
                (\y:real^1. q(drop y)))
             (interval[lift a,lift b])`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\x:real^1. (q:real->complex)(drop x + c)) =
                    (\x. (\y:real^1. q(drop y)) (lift c + x))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; DROP_ADD; LIFT_DROP] THEN
        REWRITE_TAC[REAL_ADD_AC];
        ALL_TAC] THEN
      REWRITE_TAC[HAS_INTEGRAL_TRANSLATION; GSYM INTERVAL_TRANSLATION] THEN
      REWRITE_TAC[GSYM LIFT_ADD] THEN
      SUBGOAL_THEN `c + a:real = a + c /\ c + b:real = b + c`
       (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONT THEN ASM_REWRITE_TAC[]) in
    let LINC = prove
     (`!r s x:real. ((\t:real. Cx(r + s * t)) --> Cx(r + s * x)) (atreal x)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[CX_ADD; CX_MUL] THEN
      MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(SPEC `x:real` (GEN `a:real` REALLIM_ATREAL_ID)) THEN
      REWRITE_TAC[REALLIM_COMPLEX; o_DEF; ETA_AX]) in
    let INTQ = prove
     (`!q:real->complex a b.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x)) integrable_on interval[lift a,lift b]`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONT THEN ASM_REWRITE_TAC[]) in
    let INTL = prove
     (`!q:real->complex a b r s.
          (!x:real. (q --> q x) (atreal x))
          ==> (\x:real^1. q(drop x) * Cx(r + s * drop x)) integrable_on
              interval[lift a,lift b]`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`\t:real. (q:real->complex) t * Cx(r + s * t)`;
                     `a:real`; `b:real`] INTQ) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LINC]) in
    prove
     (`!q:real->complex.
         (!x:real. (q --> q x) (atreal x)) /\ (!x:real. q(x + &1) = q x)
         ==> integral (interval[lift(--(&1)),lift(&1)])
               (\x:real^1. q(drop x) * Cx(max (&0) (&1 - abs(drop x)))) =
             integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
               (\x:real^1. q(drop x))`,
      GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!x:real. (q:real->complex)(x + --(&1)) = q x` ASSUME_TAC
        THENL
       [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x + --(&1):real`) THEN
        REWRITE_TAC[REAL_ARITH `(x + --(&1)) + &1 = x:real`] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(--(&1)),lift(&1)])
          (\x:real^1. q(drop x) * Cx(max (&0) (&1 - abs(drop x)))) =
        integral (interval[lift(--(&1)),lift(&0)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop x)) +
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&1 + --(&1) * drop x))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC INTEGRAL_UNIQUE THEN MATCH_MP_TAC HAS_INTEGRAL_COMBINE THEN
        EXISTS_TAC `lift(&0)` THEN REWRITE_TAC[LIFT_DROP] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THEN
        MATCH_MP_TAC HAS_INTEGRAL_EQ THENL
         [EXISTS_TAC `\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop
           x)`;
          EXISTS_TAC
           `\x:real^1. (q:real->complex)(drop x) * Cx(&1 + --(&1) * drop x)`]
             THEN
        REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
        ASM_SIMP_TAC[INTL; IN_INTERVAL_1; LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(--(&1)),lift(&0)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop x)) =
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&0 + &1 * drop x))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
        MP_TAC(ISPECL [`\t:real. (q:real->complex) t * Cx(&1 + &1 * t)`;
                       `&0:real`; `&1:real`; `--(&1):real`] TRANSL) THEN
        ASM_REWRITE_TAC[LINC] THEN ANTS_TAC THENL
         [GEN_TAC THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[LINC];
          ALL_TAC] THEN
        REWRITE_TAC[REAL_ARITH `&0 + --(&1) = --(&1):real /\
          &1 + --(&1) = &0:real`] THEN
        REWRITE_TAC[REAL_ARITH `&1 + &1 * (y + --(&1)) = &0 + &1 * (y:real)`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `integral (interval[lift(&0),lift(&1)])
          (\x:real^1. (q:real->complex)(drop x) * Cx(&0 + &1 * drop x)) +
        integral (interval[lift(&0),lift(&1)])
          (\x:real^1. q(drop x) * Cx(&1 + --(&1) * drop x)) =
        integral (interval[lift(&0),lift(&1)]) (\x:real^1. q(drop x))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM INTEGRAL_ADD; INTL] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
        REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
        REWRITE_TAC[REAL_ARITH `(&0 + &1 * y) +
          (&1 + --(&1) * y) = &1:real`] THEN
        REWRITE_TAC[COMPLEX_MUL_RID];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\x:real^1. (q:real->complex)(drop x)`;
                     `lift(&0)`; `lift(&1)`; `lift(&1 / &2)`] INTEGRAL_COMBINE)
                       THEN
      MP_TAC(ISPECL [`\x:real^1. (q:real->complex)(drop x)`;
                     `lift(--(&1 / &2))`; `lift(&1 / &2)`; `lift(&0)`]
                    INTEGRAL_COMBINE) THEN
      ASM_SIMP_TAC[INTQ; LIFT_DROP] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      MP_TAC(ISPECL [`q:real->complex`; `--(&1 / &2):real`; `&0:real`;
        `&1:real`] TRANSL) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      REWRITE_TAC[REAL_ARITH `--(&1 / &2) + &1 = &1 / &2:real /\
        &0 + &1 = &1:real`] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_ADD_AC]) in
  (* copy of the local let AU3_HAAR_REAL_BRIDGE of FLT/shapepoisson.ml *)
  let AU3_HAAR_REAL_BRIDGE = prove
   (`!m1:real measure_space.
       haar_measure (ring_additive_group real_ring) euclideanreal m1
       ==> ?c. &0 < c /\
               !w:real->complex.
                 (!x:real. (w --> w x) (atreal x)) /\
                 (!x:real. &1 <= abs x ==> w x = Cx(&0))
                 ==> measure_integrable m1 w /\
                     measure_integral m1 w =
                     Cx c * integral (interval[lift(--(&1)),lift(&1)])
                                     (\x:real^1. w(drop x))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `haar_measure (ring_additive_group real_ring) euclideanreal
        (pushforward_measure drop
          (group_carrier(ring_additive_group real_ring))
          (lebesgue_measure:(real^1)measure_space))`
    ASSUME_TAC THENL
     [ABBREV_TAC `G = group((:real^1),vec 0,(\x:real^1. --x),
                              (\x y:real^1. x + y))` THEN
        SUBGOAL_THEN
         `group_carrier G = (:real^1) /\ group_id G = vec 0 /\
          group_inv G = (\x:real^1. --x) /\
          group_mul G = (\x y:real^1. x + y)`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(fst(EQ_IMP_RULE(ISPEC
           `((:real^1),(vec 0:real^1),(\x:real^1. --x),(\x y:real^1. x + y))`
           (CONJUNCT2 group_tybij)))) THEN
          ASM_REWRITE_TAC[IN_UNIV] THEN
          ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
          SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
          ALL_TAC] THEN
        MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
        MAP_EVERY EXISTS_TAC [`G:(real^1)group`;
          `euclidean:(real^1)topology`] THEN
        REPEAT CONJ_TAC THENL
         [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
          REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `lift` THEN
          ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism;
                          RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                          IN_UNIV; LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                          LIFT_NUM; LIFT_NEG; LIFT_ADD];
          REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
          REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                      CONTINUOUS_MAP_DROP; LIFT_DROP]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group real_ring`; `euclideanreal`;
      `pushforward_measure drop (group_carrier(ring_additive_group real_ring))
         (lebesgue_measure:(real^1)measure_space)`;
      `m1:real measure_space`] HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
    ASM_REWRITE_TAC[srsi_scr] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\x:real^1. (w:real->complex)(drop x)) continuous_on
      (:real^1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[CONTINUOUS_AT] THEN
      UNDISCH_THEN `!x:real. ((w:real->complex) --> w x) (atreal x)`
       (MP_TAC o SPEC `drop(y:real^1)`) THEN
      REWRITE_TAC[LIM_ATREAL_AT; LIFT_DROP; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (euclideanreal,euclidean) (w:real->complex)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(w:real->complex) = (\x:real^1. w(drop x)) o lift`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_DEF; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^1)topology` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:real->complex) o drop =
      (\x:real^1. if x IN interval[lift(--(&1)),lift(&1)] then w(drop x)
                  else vec 0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_DEF; IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `x:real^1` THEN COND_CASES_TAC THEN
        REWRITE_TAC[COMPLEX_VEC_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (lebesgue_measure:(real^1)measure_space)
        ((w:real->complex) o drop)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_INTEGRABLE_LEBESGUE;
                      ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`drop`; `group_carrier(ring_additive_group real_ring)`;
      `lebesgue_measure:(real^1)measure_space`; `w:real->complex`]
     MEASURE_INTEGRAL_PUSHFORWARD) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; IN_UNIV] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`pushforward_measure drop (group_carrier(ring_additive_group real_ring))
         (lebesgue_measure:(real^1)measure_space)`;
      `m1:real measure_space`; `a:real`; `w:real->complex`] afp_vscale) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      ASM_SMT_TAC[haar_measure; afp_cmeas];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; REAL_RING_CLAUSES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_CMUL] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `measure_integral lebesgue_measure ((w:real->complex) o drop) =
      integral (:real^1) (w o drop)`
    MP_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_LEBESGUE THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[INTEGRAL_RESTRICT_UNIV]]) in
  (* copy of the local let AU3_SHAPE_HAAR_EXISTS of FLT/shapepoisson.ml *)
  let AU3_SHAPE_HAAR_EXISTS = prove
   (`!(rpl:I->bool) (cpl:I->bool).
       FINITE rpl /\ FINITE cpl
       ==> ?m. haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                            (mixed_shape_topology rpl cpl) m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[mixed_shape_ring; mixed_shape_topology;
                RING_ADDITIVE_GROUP_PROD_RING; RING_ADDITIVE_GROUP_PRODUCT_RING]
    THEN
    X_CHOOSE_TAC `mr:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    X_CHOOSE_TAC `mc:complex measure_space` HAAR_MEASURE_COMPLEX_EXISTS THEN
    MP_TAC(ISPECL [`rpl:I->bool`;
                   `\v:I. ring_additive_group real_ring`;
                   `\v:I. euclideanreal`; `\v:I. mr:real measure_space`]
                  HAAR_MEASURE_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[srsi_scr] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:(I->real)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`cpl:I->bool`;
                   `\v:I. ring_additive_group complex_ring`;
                   `\v:I. (euclidean:complex topology)`;
                   `\v:I. mc:complex measure_space`]
                  HAAR_MEASURE_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN] THEN
    DISCH_THEN(X_CHOOSE_THEN `m2:(I->complex)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    EXISTS_TAC `prod_measure (m1:(I->real)measure_space)
                             (m2:(I->complex)measure_space)` THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; srsi_scr; SECOND_COUNTABLE_EUCLIDEAN]) in
  (* copy of the local let au3_fkint of FLT/shapepoisson.ml *)
  let au3_fkint = prove
   (`!(r:I->bool) (m:((I->real)#(I->complex))measure_space)
      (h:(I->real)#(I->complex)->complex) (kk:I->real).
       FINITE r /\ radon_measure (mixed_shape_topology r {}) m /\
       continuous_map (mixed_shape_topology r {},(euclidean:complex topology)) h
       ==> continuous_map (mixed_shape_topology r {},(euclidean:complex
         topology))
            (\x. h x * cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum r (\v. FST x v * kk v)))) *
                 Cx(product r (\v. max (&0) (&1 - abs(FST x v))))) /\
           measure_integrable m
            (\x. h x * cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum r (\v. FST x v * kk v)))) *
                 Cx(product r (\v. max (&0) (&1 - abs(FST x v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC au3_cmul THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC au3_cmul THEN ASM_SIMP_TAC[au3_econt] THEN
      MATCH_MP_TAC au3_ccx THEN ASM_SIMP_TAC[au3_pcont];
      DISCH_TAC THEN MATCH_MP_TAC AU3_CONT_COMPACT_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC
       [`mixed_shape_topology (r:I->bool) {}`;
        `cartesian_product (r:I->bool) (\v. real_interval[--(&1),&1]) CROSS
         cartesian_product {} (\v:I. (:complex))`] THEN
      ASM_REWRITE_TAC[au3_boxc] THEN
      X_GEN_TAC `x:(I->real)#(I->complex)` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:I->bool`; `x:(I->real)#(I->complex)`] au3_tent0) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]) in
  (* copy of the local let AU3_MI_LMUL_GEN of FLT/shapepoisson.ml *)
  let AU3_MI_LMUL_GEN = prove
   (`!m (f:A->complex) a.
          measure_integral m (\x. a * f x) = a * measure_integral m f`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
     [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
    ASM_CASES_TAC `a = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~measure_integrable m (\x:A. a * f x)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (a:complex) * (f:A->complex)
          x`;
                   `inv a:complex`]
        MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                   ETA_AX];
      ASM_REWRITE_TAC[measure_integral] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]) in
  (* copy of the local let AU3_CEXP_HALF_ZERO of FLT/shapepoisson.ml *)
  let AU3_CEXP_HALF_ZERO = prove
   (`!r:real.
       integer r /\ ~(r = &0)
       ==> integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
             (\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x * r)))) =
           Cx(&0)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    ABBREV_TAC `d = --(Cx(&2 * pi) * ii * Cx r)` THEN
    SUBGOAL_THEN `~(d = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN
      REWRITE_TAC[COMPLEX_NEG_EQ_0; COMPLEX_ENTIRE; CX_INJ; II_NZ] THEN
      MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x * r)))) =
      (\x:real^1. cexp(d * Cx(drop x)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[FUN_EQ_THM; CX_MUL] THEN
      GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `cexp d = Cx(&1)` ASSUME_TAC THENL
     [MP_TAC(SPEC `--r:real` CEXP_INTEGER_2PI) THEN
      ASM_SIMP_TAC[INTEGER_CLOSED] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "d" THEN AP_TERM_TAC THEN
      REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&0) = (\x:real^1. cexp(d * Cx(drop x)) / d) (lift(&1 / &2)) -
               (\x:real^1. cexp(d * Cx(drop x)) / d) (lift(--(&1 / &2)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[LIFT_DROP] THEN
      SUBGOAL_THEN `d * Cx(&1 / &2) = d * Cx(--(&1 / &2)) + d` SUBST1_TAC THENL
       [REWRITE_TAC[CX_NEG; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
        ASM_REWRITE_TAC[CEXP_ADD; COMPLEX_MUL_RID; COMPLEX_SUB_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
    REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(INST [`\z. cexp(d * z) / d`,`f:complex->complex`;
                 `cexp(d * Cx(drop x))`,`f':complex`; `x:real^1`,`a:real^1`]
           HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(d = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD) in
  (* copy of the local let AU3_HAAR_TENT_CHAR_ZERO of FLT/shapepoisson.ml *)
  let AU3_HAAR_TENT_CHAR_ZERO =
    let CLIM = prove
     (`!r x. ((\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r)))) -->
              cexp(--(Cx(&2 * pi) * ii * Cx(x * r)))) (atreal x)`,
      REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`cexp`; `atreal x`;
                     `\t:real. --(Cx(&2 * pi) * ii * Cx(t * r))`;
                     `--(Cx(&2 * pi) * ii * Cx(x * r))`]
                    LIM_CONTINUOUS_FUNCTION) THEN
      REWRITE_TAC[CONTINUOUS_AT_CEXP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC LIM_NEG THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      REWRITE_TAC[LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
      REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(SPEC `x:real` (GEN `a:real` REALLIM_ATREAL_ID)) THEN
      REWRITE_TAC[REALLIM_COMPLEX; o_DEF; ETA_AX]) in
    prove
     (`!(m1:real measure_space) r.
         haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
         integer r /\ ~(r = &0)
         ==> measure_integral m1
               (\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
                         Cx(max (&0) (&1 - abs t))) = Cx(&0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP AU3_HAAR_REAL_BRIDGE) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
                 Cx(max (&0) (&1 - abs t))`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `x:real` THENL
         [MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[CLIM] THEN
          MP_TAC(ISPECL [`atreal x`; `\t:real. &0:real`; `\t:real. &1 - abs t`;
                         `&0:real`; `&1 - abs(x:real)`] REALLIM_MAX) THEN
          REWRITE_TAC[REALLIM_CONST] THEN ANTS_TAC THENL
           [MP_TAC(ISPECL [`atreal x`; `\t:real. &1:real`; `\t:real. abs t`;
                           `&1:real`; `abs(x:real)`] REALLIM_SUB) THEN
            REWRITE_TAC[REALLIM_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
            MP_TAC(ISPECL [`atreal x`; `\t:real. t`; `x:real`] REALLIM_ABS) THEN
            REWRITE_TAC[REALLIM_ATREAL_ID];
            REWRITE_TAC[REALLIM_COMPLEX; o_DEF]];
          DISCH_TAC THEN
          SUBGOAL_THEN `max (&0) (&1 - abs x) = &0:real` SUBST1_TAC THENL
           [ASM_REAL_ARITH_TAC; REWRITE_TAC[COMPLEX_MUL_RZERO]]];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `cexp(--(Cx(&2 * pi) * ii * Cx r)) = Cx(&1)` ASSUME_TAC THENL
       [MP_TAC(SPEC `--r:real` CEXP_INTEGER_2PI) THEN
        ASM_SIMP_TAC[INTEGER_CLOSED] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        AP_TERM_TAC THEN REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MP_TAC(ISPEC `\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r)))`
                   AU3_TENT_INTEGRAL) THEN
      REWRITE_TAC[CLIM] THEN ANTS_TAC THENL
       [X_GEN_TAC `x:real` THEN
        REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; CX_ADD;
                    COMPLEX_ADD_LDISTRIB; COMPLEX_NEG_ADD; CEXP_ADD] THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RID];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[AU3_CEXP_HALF_ZERO; COMPLEX_MUL_RZERO]) in
  (* copy of the local let AU3_SHAPE_TENT_CHAR_ZERO of FLT/shapepoisson.ml *)
  let AU3_SHAPE_TENT_CHAR_ZERO = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space) (j:I->int)
      (i0:I).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       i0 IN rpl /\ ~(j i0 = &0)
       ==> measure_integral m
            (\x. cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(j v))))) *
                 Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
           Cx(&0)`,
    REPEAT STRIP_TAC THEN
    X_CHOOSE_TAC `m1:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    MP_TAC(ISPECL [`rpl DELETE (i0:I)`; `{}:I->bool`] AU3_SHAPE_HAAR_EXISTS)
        THEN
    ASM_REWRITE_TAC[FINITE_DELETE; FINITE_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `m2:((I->real)#(I->complex))measure_space`) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                   `\x:(I->real)#(I->complex). Cx(&1)`;
                   `\v:I. real_of_int((j:I->int) v)`] au3_fkint) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                    COMPLEX_MUL_LID] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `{}:I->bool`; `i0:I`;
                   `m:((I->real)#(I->complex))measure_space`;
                   `m1:real measure_space`;
                   `m2:((I->real)#(I->complex))measure_space`]
                  SHAPE_REAL_SPLIT_INTEGRAL) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (MP_TAC o CONJUNCT2)) THEN
    DISCH_THEN(MP_TAC o SPEC
     `\x:(I->real)#(I->complex).
        cexp(--(Cx(&2 * pi) * ii *
                Cx(sum rpl (\v. FST x v * real_of_int((j:I->int) v))))) *
        Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!f:I->real. sum rpl f = f i0 + sum (rpl DELETE i0) f /\
                  product rpl f = f i0 * product (rpl DELETE i0) f`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`f:I->real`; `rpl:I->bool`; `i0:I`] SUM_DELETE) THEN
      MP_TAC(ISPECL [`f:I->real`; `rpl:I->bool`; `i0:I`] PRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t (y:(I->real)#(I->complex)).
        cexp(--(Cx(&2 * pi) * ii *
                Cx(sum rpl (\v. RESTRICTION rpl
                                 (\v. if v = i0 then t else FST y v) v *
                                real_of_int((j:I->int) v))))) *
        Cx(product rpl (\v. max (&0) (&1 - abs(RESTRICTION rpl
                                 (\v. if v = i0 then t else FST y v) v)))) =
        (cexp(--(Cx(&2 * pi) * ii * Cx(t * real_of_int(j i0)))) *
         Cx(max (&0) (&1 - abs t))) *
        (cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum (rpl DELETE i0) (\v. FST y v * real_of_int(j v))))) *
         Cx(product (rpl DELETE i0) (\v. max (&0) (&1 - abs(FST y v)))))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `sum (rpl DELETE i0) (\v. RESTRICTION rpl
                (\v. if v = i0 then t else FST (y:(I->real)#(I->complex)) v) v *
               real_of_int((j:I->int) v)) =
        sum (rpl DELETE i0) (\v. FST y v * real_of_int(j v)) /\
        product (rpl DELETE i0) (\v. max (&0) (&1 - abs(RESTRICTION rpl
                (\v. if v = i0 then t else FST y v) v))) =
        product (rpl DELETE i0) (\v. max (&0) (&1 - abs(FST y v)))`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ; MATCH_MP_TAC PRODUCT_EQ] THEN
        SIMP_TAC[IN_DELETE; RESTRICTION];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[CX_ADD; CX_MUL; COMPLEX_ADD_LDISTRIB; COMPLEX_NEG_ADD;
                  CEXP_ADD] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[AU3_MI_LMUL_GEN] THEN
    SUBGOAL_THEN
     `!(mm:real measure_space) (g:real->complex) a.
        measure_integral mm (\x. g x * a) = measure_integral mm g * a`
    (fun th -> REWRITE_TAC[th]) THENL
     [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN REWRITE_TAC[AU3_MI_LMUL_GEN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:real measure_space`; `real_of_int((j:I->int) i0)`]
                  AU3_HAAR_TENT_CHAR_ZERO) THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((j:I->int) i0 = &0)` THEN
      REWRITE_TAC[int_eq; int_of_num_th];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]) in
  (* copy of the local let AU3_SHAPE_TENT_INTEGRAL_POS of FLT/shapepoisson.ml
      *)
  let AU3_SHAPE_TENT_INTEGRAL_POS =
    let IR = prove
     (`!r. integer r ==> real_of_int(int_of_real r) = r`,
      MESON_TAC[int_rep]) in
    prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> ?t. &0 < t /\
               measure_integral m
                (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
               Cx t`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `measure_real_integral m
                 (\x:(I->real)#(I->complex).
                    product rpl (\v. max (&0) (&1 - abs(FST x v))))` THEN
    REWRITE_TAC[MEASURE_INTEGRAL_CX; REAL_LT_LE] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                   `\x:(I->real)#(I->complex). Cx(&1)`;
                   `\v:I. &0:real`] au3_fkint) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                    COMPLEX_MUL_LID; REAL_MUL_RZERO; SUM_0; COMPLEX_MUL_RZERO;
                    COMPLEX_NEG_0; CEXP_0] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; STRIP_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP AU3_CX_REAL_INTEGRABLE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                   `\x:(I->real)#(I->complex). Cx(&1)`]
                  SHAPE_PERIODIC_FOURIER_UNIQUE) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                    COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    X_GEN_TAC `k:(I->real)#(I->complex)` THEN STRIP_TAC THEN
    ASM_CASES_TAC `?i0:I. i0 IN rpl /\ ~(FST(k:(I->real)#(I->complex)) i0 = &0)`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                     `\v:I. int_of_real(FST(k:(I->real)#(I->complex)) v)`;
                     `i0:I`] AU3_SHAPE_TENT_CHAR_ZERO) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[int_eq; int_of_num_th] THEN ASM_SIMP_TAC[IR];
        DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:(I->real)#(I->complex)` THEN
        SUBGOAL_THEN
         `sum rpl (\v. FST(x:(I->real)#(I->complex)) v *
                       real_of_int(int_of_real(FST(k:(I->real)#(I->complex))
                           v))) =
          sum rpl (\v. FST x v * FST k v)`
         (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IR]];
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `!x:(I->real)#(I->complex).
          sum rpl (\v. FST x v * FST(k:(I->real)#(I->complex)) v) = &0`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[REAL_MUL_RZERO];
        ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
                        COMPLEX_MUL_LID; MEASURE_INTEGRAL_CX] THEN
        AP_TERM_TAC THEN ASM_MESON_TAC[]]]) in
  let AU3_SHAPE_TRANSL_IN = SHAPE_RING_REPLACE_REAL_IN in
  let AU3_SHAPE_TRANSL_CONT = SHAPE_TRANSLATION_CONTINUOUS_MAP in
  let AU3_SHIFT_DECAY_LE = REAL_DECAY_SHIFT_LE in
  let AU3C_SHIFT_ADD = prove
   (`!(rpl:I->bool) (x:(I->real)#(I->complex)) (t:I->real).
       x IN ring_carrier(mixed_shape_ring rpl {})
       ==> (RESTRICTION rpl t, RESTRICTION {} (\v:I. Cx(&0)))
           IN group_carrier(ring_additive_group(mixed_shape_ring rpl {})) /\
           (RESTRICTION rpl (\v. FST x v + t v), SND x) =
           group_mul (ring_additive_group(mixed_shape_ring rpl {}))
            (RESTRICTION rpl t, RESTRICTION {} (\v:I. Cx(&0))) x`,
    REWRITE_TAC[FORALL_PAIR_THM; RING_ADDITIVE_GROUP; mixed_shape_ring;
                PROD_RING; PRODUCT_RING; IN_CROSS; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV; NOT_IN_EMPTY;
             REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    SIMP_TAC[REAL_ADD_SYM]) in
  let AU3C_NORM_E = prove
   (`!s:real. norm(cexp(Cx(&2 * pi) * ii * Cx s)) = &1`,
    GEN_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING
     `Cx a * ii * Cx(s:real) = ii * (Cx a * Cx s)`] THEN
    REWRITE_TAC[GSYM CX_MUL; NORM_CEXP_II]) in
  let AU3C_FT_SHIFT = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space)
      (f:(I->real)#(I->complex)->complex) (t:I->real) (k:I->int).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> measure_integral m
            (\x. f(RESTRICTION rpl (\v. FST x v + t v),SND x) *
                 cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(k v)))))) =
           measure_integral m
            (\x. f x *
                 cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(k v)))))) *
           cexp(Cx(&2 * pi) * ii *
                Cx(sum rpl (\v. t v * real_of_int(k v))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:((I->real)#(I->complex))measure_space) =
                  ring_carrier(mixed_shape_ring rpl {})` ASSUME_TAC THENL
    [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; radon_measure]) THEN
     ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE];
     ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group(mixed_shape_ring (rpl:I->bool) {})`;
      `m:((I->real)#(I->complex))measure_space`;
      `(RESTRICTION rpl (t:I->real), RESTRICTION {} (\v:I. Cx(&0)))`;
      `\y:(I->real)#(I->complex).
         (f:(I->real)#(I->complex)->complex) y *
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. (FST y v - (t:I->real) v) *
                                 real_of_int((k:I->int) v)))))`]
     AU3_HAAR_TRANSLATE) THEN
    ANTS_TAC THENL
    [CONJ_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
     MP_TAC(ISPECL [`rpl:I->bool`; `ring_0(mixed_shape_ring (rpl:I->bool) {})`;
                    `t:I->real`] AU3C_SHIFT_ADD) THEN
     SIMP_TAC[RING_0];
     ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[]
     `(a:complex) = b /\ c = d ==> a = c ==> b = d`) THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
      `!(m:((I->real)#(I->complex))measure_space)
        (f:(I->real)#(I->complex)->complex) g.
         (!x. x IN measure_carrier m ==> f x = g x)
         ==> measure_integral m f = measure_integral m g`) THEN
     ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`rpl:I->bool`; `x:(I->real)#(I->complex)`;
                    `t:I->real`] AU3C_SHIFT_ADD) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REWRITE_TAC[] THEN
     AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
     AP_TERM_TAC THEN AP_TERM_TAC THEN
     MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `(\y:(I->real)#(I->complex).
         (f:(I->real)#(I->complex)->complex) y *
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. (FST y v - (t:I->real) v) *
                                 real_of_int((k:I->int) v)))))) =
      (\y. cexp(Cx(&2 * pi) * ii *
                Cx(sum rpl (\v. t v * real_of_int(k v)))) *
           (f y * cexp(--(Cx(&2 * pi) * ii *
                          Cx(sum rpl (\v. FST y v * real_of_int(k v)))))))`
    SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:(I->real)#(I->complex)` THEN
     ASM_SIMP_TAC[REAL_SUB_RDISTRIB; SUM_SUB; CX_SUB] THEN
     REWRITE_TAC[COMPLEX_RING
      `--((a:complex) * i * (x - t)) = --(a * i * x) + a * i * t`;
      CEXP_ADD] THEN
     MATCH_ACCEPT_TAC(COMPLEX_RING `!a b c:complex. a * b * c = c * a * b`);
     REWRITE_TAC[AU3_MI_LMUL_GEN] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]) in
  let SHAPE_POISSON_SUMMATION_TRANSLATE = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> ?c. &0 < c /\
               !(f:(I->real)#(I->complex)->complex) (C:real) (t:I->real).
                 continuous_map (mixed_shape_topology rpl {},
                                 (euclidean:complex topology)) f /\
                 (!x. x IN ring_carrier(mixed_shape_ring rpl {})
                      ==> norm(f x) <=
                          C * product rpl
                                (\v. inv((&1 + abs(FST x v)) pow 2))) /\
                 family_summable (cartesian_product rpl (\v:I. (:int)))
                   (\k. measure_integral m
                         (\x. f x *
                              cexp(--(Cx(&2 * pi) * ii *
                                      Cx(sum rpl
                                         (\v. FST x v * real_of_int(k v)))))))
                 ==> family_summable (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. t v + real_of_int(n v)),
                              RESTRICTION {} (\v:I. Cx(&0)))) /\
                     family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. t v + real_of_int(n v)),
                              RESTRICTION {} (\v:I. Cx(&0)))) =
                     Cx c *
                     family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\k. measure_integral m
                             (\x. f x *
                                  cexp(--(Cx(&2 * pi) * ii *
                                          Cx(sum rpl
                                           (\v. FST x v * real_of_int(k v))))))
                                               *
                            cexp(Cx(&2 * pi) * ii *
                                 Cx(sum rpl (\v. t v * real_of_int(k v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`]
      SHAPE_POISSON_SUMMATION) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`f:(I->real)#(I->complex)->complex`; `C:real`;
                         `t:I->real`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\x:(I->real)#(I->complex).
         (f:(I->real)#(I->complex)->complex)
         (RESTRICTION rpl (\v. FST x v + (t:I->real) v),SND x)`;
      `abs(C:real) * product rpl (\v. (&1 + abs((t:I->real) v)) pow 2)`]) THEN
    ASM_SIMP_TAC[AU3C_FT_SHIFT] THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`mixed_shape_topology (rpl:I->bool) {}`;
        `mixed_shape_topology (rpl:I->bool) {}`;
        `euclidean:complex topology`;
        `\x:(I->real)#(I->complex).
           (RESTRICTION rpl (\v. FST x v + (t:I->real) v), SND x)`;
        `f:(I->real)#(I->complex)->complex`] CONTINUOUS_MAP_COMPOSE) THEN
      ASM_REWRITE_TAC[AU3_SHAPE_TRANSL_CONT; o_DEF];
      X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `(RESTRICTION rpl (\v. FST (x:(I->real)#(I->complex)) v +
                              (t:I->real) v), SND x)`) THEN
      ASM_SIMP_TAC[AU3_SHAPE_TRANSL_IN] THEN
      SUBGOAL_THEN
       `product rpl (\v. inv((&1 + abs(RESTRICTION rpl
           (\v. FST (x:(I->real)#(I->complex)) v + (t:I->real) v) v)) pow 2)) =
        product rpl (\v. inv((&1 + abs(t v + FST x v)) pow 2))`
      SUBST1_TAC THENL
      [MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION; REAL_ADD_SYM];
       ALL_TAC] THEN
      SUBGOAL_THEN
       `&0 <= product rpl (\v. inv((&1 + abs((t:I->real) v +
                          FST (x:(I->real)#(I->complex)) v)) pow 2)) /\
        product rpl (\v. inv((&1 + abs(t v + FST x v)) pow 2)) <=
        product rpl (\v. (&1 + abs(t v)) pow 2) *
        product rpl (\v. inv((&1 + abs(FST x v)) pow 2))`
      STRIP_ASSUME_TAC THENL
      [ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE;
                 REAL_ARITH `&0 <= &1 + abs(x:real)`];
        MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `v:I` THEN DISCH_TAC THEN
        SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE;
                 REAL_ARITH `&0 <= &1 + abs(x:real)`] THEN
        MATCH_MP_TAC AU3_SHIFT_DECAY_LE THEN REAL_ARITH_TAC];
       ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `(C:real) * p <= abs C * p /\ abs C * p <= abs C * q
        ==> n <= C * p ==> n <= abs C * q`) THEN
      CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
       MATCH_MP_TAC REAL_LE_LMUL THEN
       ASM_REWRITE_TAC[REAL_ABS_POS]];
      UNDISCH_TAC
       `family_summable (cartesian_product (rpl:I->bool) (\v:I. (:int)))
         (\k. measure_integral (m:((I->real)#(I->complex))measure_space)
               (\x. (f:(I->real)#(I->complex)->complex) x *
                    cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum rpl (\v. FST x v * real_of_int(k v)))))))`
                                THEN
      REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_MUL; AU3C_NORM_E;
                  REAL_MUL_RID]];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!n:I->int. RESTRICTION rpl
         (\v. RESTRICTION rpl (\v. real_of_int(n v)) v + (t:I->real) v) =
       RESTRICTION rpl (\v. t v + real_of_int(n v))`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  let AU3C_SING = prove
   (`!s a f:A->complex.
          a IN s /\ (!x. x IN s /\ ~(x = a) ==> f x = Cx(&0))
          ==> family_summable s f /\ family_sum s f = f a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `{a:A} SUBSET s /\
                  (!x. x IN s /\ ~(x IN {a}) ==> (f:A->complex) x = vec 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SING; NOT_IN_EMPTY;
                      COMPLEX_VEC_0] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:A->bool`; `{a:A}`; `f:A->complex`]
        FAMILY_SUMMABLE_SUPERSET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC FAMILY_SUMMABLE_FINITE THEN REWRITE_TAC[FINITE_SING];
      MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
      MP_TAC(ISPECL [`s:A->bool`; `{a:A}`; `f:A->complex`; `(f:A->complex) a`]
        FAMILY_SUMS_SUPERSET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`{a:A}`; `f:A->complex`] FAMILY_SUMS_FINITE) THEN
      REWRITE_TAC[FINITE_SING; VSUM_SING]]) in
  let AU3C_TENT_LE = prove
   (`!y:real. max (&0) (&1 - abs y) <= &4 * inv((&1 + abs y) pow 2)`,
    GEN_TAC THEN
    SUBGOAL_THEN `&0 < (&1 + abs(y:real)) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ASM_CASES_TAC `abs(y:real) <= &1` THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * (&2:real) pow 2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
        CONV_TAC REAL_RAT_REDUCE_CONV];
      SUBGOAL_THEN `max (&0) (&1 - abs(y:real)) = &0` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]) in
  let AU3C_TENT_DECAY = prove
   (`!(rpl:I->bool) (x:(I->real)#(I->complex)).
       FINITE rpl
       ==> norm(Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) <=
           &4 pow CARD rpl * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN
     `&0 <= product rpl (\v:I. max (&0) (&1 - abs(FST (x:(I->real)#(I->complex))
         v)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= (p:real) ==> abs p = p`] THEN
    ASM_SIMP_TAC[GSYM PRODUCT_CONST; GSYM PRODUCT_MUL] THEN
    MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[AU3C_TENT_LE] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC) in
  let AU3C_TENT_INT_PT =
    let IL = prove
     (`!x:int. ~(x = &0) ==> &1 <= abs(real_of_int x)`,
      GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `&1 <= abs(x:int)` MP_TAC THENL
       [ASM_INT_ARITH_TAC; REWRITE_TAC[int_le; int_abs_th; int_of_num_th]]) in
    prove
   (`!(rpl:I->bool) (n:I->int).
       FINITE rpl /\ n IN cartesian_product rpl (\v. (:int))
       ==> product rpl (\v. max (&0) (&1 - abs(real_of_int(n v)))) =
           if n = RESTRICTION rpl (\v. &0) then &1 else &0`,
    REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ_1 THEN
      ASM_SIMP_TAC[RESTRICTION; int_of_num_th] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[PRODUCT_EQ_0]] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_FORALL_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:I` THEN
    ASM_CASES_TAC `(v:I) IN rpl` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&1 <= abs (x:real) ==> max (&0) (&1 - abs x) =
          &0`) THEN
      MATCH_MP_TAC IL THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(n:I->int) IN cartesian_product rpl (\v. (:int))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
      ASM_MESON_TAC[]]) in
  let AU3C_NZ_COORD = prove
   (`!(rpl:I->bool) (k:I->int).
       k IN cartesian_product rpl (\v. (:int)) /\
       ~(k = RESTRICTION rpl (\v. &0))
       ==> ?i0. i0 IN rpl /\ ~(k i0 = &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_FORALL_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:I` THEN
    ASM_CASES_TAC `(v:I) IN rpl` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(k:I->int) IN cartesian_product rpl (\v. (:int))` THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]) in
  let AU3C_TENT_FT_ZERO = prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space) (k:I->int).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       k IN cartesian_product rpl (\v. (:int)) /\
       ~(k = RESTRICTION rpl (\v. &0))
       ==> measure_integral m
            (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))) *
                 cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(k v)))))) =
           Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `k:I->int`] AU3C_NZ_COORD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`;
                   `k:I->int`; `i0:I`] AU3_SHAPE_TENT_CHAR_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM) in
  let SHAPE_POISSON_CONSTANT_TENT =
    let CCX = prove
     (`!top (w:A->real).
            continuous_map (top,euclideanreal) w
            ==> continuous_map (top,euclidean) (\x. Cx(w x))`,
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX] THEN
      SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV; ETA_AX])
          in
    prove
   (`!(rpl:I->bool) (m:((I->real)#(I->complex))measure_space).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> ?c. &0 < c /\
               c * measure_real_integral m
                    (\x. product rpl (\v. max (&0) (&1 - abs(FST x v)))) =
                        &1 /\
               !(f:(I->real)#(I->complex)->complex) (C:real) (t:I->real).
                 continuous_map (mixed_shape_topology rpl {},
                                 (euclidean:complex topology)) f /\
                 (!x. x IN ring_carrier(mixed_shape_ring rpl {})
                      ==> norm(f x) <=
                          C * product rpl
                                (\v. inv((&1 + abs(FST x v)) pow 2))) /\
                 family_summable (cartesian_product rpl (\v:I. (:int)))
                   (\k. measure_integral m
                         (\x. f x *
                              cexp(--(Cx(&2 * pi) * ii *
                                      Cx(sum rpl
                                         (\v. FST x v * real_of_int(k v)))))))
                 ==> family_summable (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. t v + real_of_int(n v)),
                              RESTRICTION {} (\v:I. Cx(&0)))) /\
                     family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. t v + real_of_int(n v)),
                              RESTRICTION {} (\v:I. Cx(&0)))) =
                     Cx c *
                     family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\k. measure_integral m
                             (\x. f x *
                                  cexp(--(Cx(&2 * pi) * ii *
                                          Cx(sum rpl
                                           (\v. FST x v * real_of_int(k v))))))
                                               *
                            cexp(Cx(&2 * pi) * ii *
                                 Cx(sum rpl (\v. t v * real_of_int(k v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n:I->int.
        product rpl (\v. max (&0) (&1 - abs(RESTRICTION rpl
                                             (\v. real_of_int(n v)) v))) =
        product rpl (\v. max (&0) (&1 - abs(real_of_int(n v))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`]
      SHAPE_POISSON_SUMMATION_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:((I->real)#(I->complex))measure_space`]
      AU3_SHAPE_TENT_INTEGRAL_POS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `measure_real_integral m
       (\x:(I->real)#(I->complex).
          product rpl (\v. max (&0) (&1 - abs(FST x v)))) = t0`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `measure_integral m
         (\x:(I->real)#(I->complex).
            Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) = Cx t0` THEN
      REWRITE_TAC[MEASURE_INTEGRAL_CX; CX_INJ];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CX_INJ; CX_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\x:(I->real)#(I->complex).
         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`;
      `(&4:real) pow CARD(rpl:I->bool)`; `\v:I. (&0:real)`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CCX THEN MATCH_MP_TAC au3_pcont THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC AU3C_TENT_DECAY THEN
        ASM_REWRITE_TAC[];
        W(fun (asl,w) -> MP_TAC(ISPECL
          [`cartesian_product rpl (\v:I. (:int))`;
           `RESTRICTION rpl (\v:I. &0:int)`; rand w] AU3C_SING)) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC AU3C_TENT_FT_ZERO THEN ASM_REWRITE_TAC[];
          SIMP_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[FST; REAL_ADD_LID; REAL_MUL_LZERO; SUM_0; COMPLEX_MUL_RZERO;
                CEXP_0; COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC(MESON[]
     `!a b. a = Cx(&1) /\ b = Cx t0
            ==> a = Cx c * b ==> Cx c * Cx t0 = Cx(&1)`) THEN
    CONJ_TAC THENL
     [W(fun (asl,w) -> MP_TAC(ISPECL
        [`cartesian_product rpl (\v:I. (:int))`;
         `RESTRICTION rpl (\v:I. &0:int)`; rand(lhand w)] AU3C_SING)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
        ASM_SIMP_TAC[AU3C_TENT_INT_PT; CX_INJ];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
        ASM_SIMP_TAC[AU3C_TENT_INT_PT; RESTRICTION_IN_CARTESIAN_PRODUCT;
                     IN_UNIV] THEN
        REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC PRODUCT_EQ_1 THEN
        SIMP_TAC[RESTRICTION; int_of_num_th] THEN REAL_ARITH_TAC];
      W(fun (asl,w) -> MP_TAC(ISPECL
        [`cartesian_product rpl (\v:I. (:int))`;
         `RESTRICTION rpl (\v:I. &0:int)`; rand(lhand w)] AU3C_SING)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC AU3C_TENT_FT_ZERO THEN ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `!x:(I->real)#(I->complex).
            sum rpl (\v. FST x v *
                         real_of_int(RESTRICTION rpl (\v:I. &0:int) v)) = &0`
        (fun th -> REWRITE_TAC[th]) THENL
         [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
          SIMP_TAC[RESTRICTION; int_of_num_th; REAL_MUL_RZERO];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
                        COMPLEX_MUL_RID]]]) in
  let AU3C_MIXED_PAIR_TRACE = prove
   (`!(k:A ring) (x:((A->real)->real)#((A->real)->complex))
      (y:((A->real)->real)#((A->real)->complex)).
       number_field k /\ x IN ring_carrier (mixed_space_ring (k:A ring)) /\ y IN
           ring_carrier (mixed_space_ring (k:A ring))
       ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
           (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) x y) =
           sum (real_infinite_places k) (\v. FST x v * FST y v) +
           sum (complex_infinite_places k) (\v. &2 * Re(SND x v * SND y v))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!p q. FST(ring_mul (mixed_space_ring (k:A ring)) p q) =
            RESTRICTION (real_infinite_places k) (\v. FST p v * FST q v) /\
            SND(ring_mul (mixed_space_ring (k:A ring)) p q) =
            RESTRICTION (complex_infinite_places k) (\v. SND p v * SND q v)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING]
         THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[FST; SND; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE; RING_MUL] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION]) in
  let AU3C_DUAL_PAIR_INTEGER = prove
   (`!(k:A ring) (n:num) (w:num->A) (w':num->A) (J:A->bool)
      (x:(num->real)#(num->complex)) (y:A).
       number_field k /\
       (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < n /\ j < n
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) =
                  if i = j then &1 else &0) /\
       (!j. j < n ==> integer(FST x j)) /\ y IN J
       ==> integer(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
           (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring))
                      (ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                         (\j. ring_mul (mixed_space_ring (k:A ring))
                             (RESTRICTION (real_infinite_places k) (\v. FST x
                                 j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
                      (mixed_space_map (k:A ring) (infinite_adele_map k
                          (y)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
         infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> mixed_space_map (k:A ring)
        (infinite_adele_map k (a)) IN ring_carrier (mixed_space_ring (k:A
            ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:num->int.
        (mixed_space_map k o infinite_adele_map (k:A ring))
          (ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)))
              =
        ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
          (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
              (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:num->int` THEN
      MP_TAC(ISPECL [`k:A ring`; `(mixed_space_ring (k:A ring))`;
                     `mixed_space_map k o infinite_adele_map (k:A ring)`;
                     `{i:num | i < n}`; `\i:num. ring_of_int (k:A ring) (c i)`;
                     `w:num->A`] RING_HOMOMORPHISM_SUM_MUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism(k,(mixed_space_ring (k:A ring)))
                  (mixed_space_map k o infinite_adele_map (k:A ring))`)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
        (ISPEC `k:A ring` AU3C_EMB_HOM)) THEN
      REWRITE_TAC[REAL_RING_OF_INT] THEN
      REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
      REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
    UNDISCH_TAC `(y:A) IN J` THEN EXPAND_TAC "J" THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\a:real. (RESTRICTION (real_infinite_places (k:A ring)) (\v:A->real. a),
                 RESTRICTION (complex_infinite_places k) (\v:A->real. Cx a))`;
      `real_ring`; `(mixed_space_ring (k:A ring))`; `{j:num | j < n}`;
      `\j:num. real_of_int((c:num->int) j)`; `\j:num. mixed_space_map (k:A ring)
          (infinite_adele_map k ((w:num->A) j))`;
      `ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
         (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
             (real_infinite_places k) (\v. FST (x:(num->real)#(num->complex))
                 j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST
            (x:(num->real)#(num->complex)) j)))
                          (mixed_space_map (k:A ring) (infinite_adele_map k
                              ((w':num->A) j))))`]
     ALGEBRA_TRACE_MUL_LINCOMB)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[AU3C_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUM;
                   REAL_RING_CLAUSES; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
    MATCH_MP_TAC INTEGER_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGER_MUL THEN REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w':num->A`; `w:num->A`;
                   `FST(x:(num->real)#(num->complex))`; `i:num`]
      AU3C_MIXED_COORD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `p:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(mixed_space_ring (k:A ring))`; `mixed_space_map (k:A
          ring) (infinite_adele_map k ((w:num->A) q))`; `mixed_space_map (k:A
              ring) (infinite_adele_map k ((w':num->A) p))`]
        RING_MUL_SYM) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_CASES_TAC `p:num = q` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]) in
  let AU3C_MIXED_DUAL_LATTICE = prove
   (`!(k:A ring) J (w:num->A) (w':num->A).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
           IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
       ==> IMAGE (\b. mixed_space_map (k:A ring) (infinite_adele_map k (b)))
             {x | x IN ring_carrier k /\
                  !y. y IN J
                      ==> ?n. algebra_trace (subfield_generated k {},k)
                          I
                                (ring_mul k x y) = ring_of_int k n} =
           IMAGE (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
               extension_degree (subfield_generated k {},k) I}
                        (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                            (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
             {x | x IN ring_carrier(mixed_shape_ring {j:num | j <
                 extension_degree (subfield_generated k {},k) I}
                                                     ({}:num->bool)) /\
                  (!j. j < extension_degree (subfield_generated k {},k)
                      I ==> integer(FST x j))}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`]
      MIXED_SPACE_TRACE_DUAL_IDEAL_LATTICE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC
       `(RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
               RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w:num->A) j))))),
         RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))` THEN
      REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                       `z:((A->real)->real)#((A->real)->complex)`]
          AU3C_MIXED_SPAN_DUAL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION];
        REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                    RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                    COMPLEX_RING_CLAUSES; IN_UNIV];
        SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `x:(num->real)#(num->complex)`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC AU3C_DUAL_PAIR_INTEGER THEN
      MAP_EVERY EXISTS_TAC [`w:num->A`; `J:A->bool`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]]) in
  let AU3C_MIXED_BASIS_PAIRING = prove
   (`!(k:A ring) (n:num) (w:num->A) (w':num->A) (x:num->real) (y:num->real).
       number_field k /\
       (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
       (!i j. i < n /\ j < n
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) =
                  if i = j then &1 else &0)
       ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
           (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring))
               (ring_sum (mixed_space_ring (k:A ring)) {i | i < n} (\i. ring_mul
                   (mixed_space_ring (k:A ring)) (RESTRICTION
                       (real_infinite_places k) (\v. x i),
        RESTRICTION (complex_infinite_places k) (\v. Cx(x i))) (mixed_space_map
            (k:A ring) (infinite_adele_map k (w i)))))
               (ring_sum (mixed_space_ring (k:A ring)) {j | j < n} (\j. ring_mul
                   (mixed_space_ring (k:A ring)) (RESTRICTION
                       (real_infinite_places k) (\v. y j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(y j))) (mixed_space_map
            (k:A ring) (infinite_adele_map k (w' j)))))) =
           sum {j | j < n} (\j. x j * y j)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
         infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> mixed_space_map (k:A ring)
        (infinite_adele_map k (a)) IN ring_carrier (mixed_space_ring (k:A
            ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\a:real. (RESTRICTION (real_infinite_places (k:A ring)) (\v:A->real. a),
                 RESTRICTION (complex_infinite_places k) (\v:A->real. Cx a))`;
      `real_ring`; `(mixed_space_ring (k:A ring))`; `{j:num | j < n}`;
          `y:num->real`;
      `\j:num. mixed_space_map (k:A ring) (infinite_adele_map k ((w':num->A)
          j))`;
      `ring_sum (mixed_space_ring (k:A ring)) {i | i < n}
         (\i. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
             (real_infinite_places k) (\v. (x:num->real) i),
        RESTRICTION (complex_infinite_places k) (\v. Cx((x:num->real) i)))
            (mixed_space_map (k:A ring) (infinite_adele_map k ((w:num->A)
                i))))`]
     ALGEBRA_TRACE_MUL_LINCOMB)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[AU3C_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUM;
                   REAL_RING_CLAUSES; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                   `x:num->real`; `j:num`] AU3C_MIXED_COORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC) in
  (* copy of the local let MPD_AMGM_STEP of FLT/adelicinversion.ml *)
  let AU3D_AMGM_STEP = prove
   (`!a p h b D:real.
       &0 <= a /\ &0 <= p /\ &0 <= h /\ a pow 2 * h <= b /\ p pow 2 * h <= D
       ==> (a * p) * h <= b + D`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `a pow 2 * h + p pow 2 * h:real` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `a - p:real` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`a:real`; `p:real`] REAL_LE_MUL) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC) in
  (* copy of the local let MPD_PRODUCT_DECAY of FLT/adelicinversion.ml *)
  let AU3D_PRODUCT_DECAY = prove
   (`!(c:B->C->real) (h:C->real) (P:C->bool).
       (!y. P y ==> &0 <= h y) /\ (?b. !y. P y ==> h y <= b)
       ==> !S. FINITE S
               ==> (!v y. v IN S /\ P y ==> &0 <= c v y) /\
                   (!v M. v IN S ==> ?b. !y. P y ==> c v y pow M * h y <= b)
                   ==> !M. ?D. !y. P y ==> product S (\v. c v y pow M) * h y <=
                       D`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_CLAUSES; REAL_MUL_LID] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`w:B`; `u:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nn") (LABEL_TAC "pb")) THEN
    X_GEN_TAC `M:num` THEN REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
     [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `D:real` o SPEC `2 * (M:num)`) THEN
    USE_THEN "pb" (MP_TAC o SPECL [`w:B`; `2 * (M:num)`]) THEN
    REWRITE_TAC[IN_INSERT] THEN DISCH_THEN(X_CHOOSE_TAC `b':real`) THEN
    EXISTS_TAC `b' + D:real` THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN MATCH_MP_TAC AU3D_AMGM_STEP THEN
    ASM_SIMP_TAC[REAL_POW_LE; PRODUCT_POS_LE; IN_INSERT] THEN
    REWRITE_TAC[REAL_POW_POW; ARITH_RULE `M * 2 = 2 * M`] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_POW_2; GSYM PRODUCT_MUL; GSYM REAL_POW_ADD] THEN
    REWRITE_TAC[ARITH_RULE `M + M = 2 * M`] THEN ASM_SMT_TAC[]) in
  (* copy of the local let MPD_ONE_PLUS_POW of FLT/adelicinversion.ml *)
  let AU3D_ONE_PLUS_POW = prove
   (`!(t:real) M. &0 <= t ==> (&1 + t) pow M <= &2 pow M * (&1 + t pow M)`,
    REPEAT STRIP_TAC THEN DISJ_CASES_TAC(REAL_ARITH `(t:real) <= &1 \/ &1 <= t`)
        THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2:real) pow M` THEN CONJ_TAC
         THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ARITH `(a:real) <= a * (&1 + x) <=> &0 <= a * x`] THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS]];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * (t:real)) pow M` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        SIMP_TAC[REAL_POW_LE; REAL_POS] THEN REAL_ARITH_TAC]]) in
  let AU3D_SUM_LE_PRODUCT = prove
   (`!(t:B->real) s.
       FINITE s /\ (!v. v IN s ==> &0 <= t v)
       ==> &1 + sum s t <= product s (\v. &1 + t v)`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[SUM_CLAUSES; PRODUCT_CLAUSES] THEN REAL_ARITH_TAC; ALL_TAC]
         THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES] THEN
    SUBGOAL_THEN
     `&1 + sum s (t:B->real) <= product s (\v. &1 + t v) /\
      &0 <= sum s t /\ &0 <= t(a:B)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUM_POS_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&1 + t(a:B)) * (&1 + sum s (t:B->real))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `&0 <= (x:real) * y ==> &1 + (x + y) <= (&1 + x) * (&1 + y)`) THEN
      ASM_SIMP_TAC[REAL_LE_MUL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]) in
  let AU3D_INFINITE_PLACES_NONEMPTY = prove
   (`!k:A ring. number_field k ==> ?v. v IN infinite_places k`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC
        THEN
    MP_TAC(SPEC `k:A ring` CARD_INFINITE_PLACES) THEN
    ASM_REWRITE_TAC[CARD_CLAUSES; MULT_CLAUSES; ADD_EQ_0] THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY]) in
  let AU3D_POW_BOUND = prove
   (`!(t:real) (h:real) (b0:real) (b1:real) (M:num).
       &0 <= t /\ &0 <= h /\ h <= b0 /\ t pow M * h <= b1
       ==> (&1 + t) pow M * h <= &2 pow M * (b0 + b1)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 pow M * (&1 + t pow M)) * (h:real)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[AU3D_ONE_PLUS_POW];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC]) in
  let AU3D_PRODUCT_POW = prove
   (`!(f:B->real) (n:num) s.
       FINITE s ==> product s (\x. f x pow n) = product s f pow n`,
    GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[PRODUCT_CLAUSES; REAL_POW_ONE; REAL_POW_MUL]) in
  let AU3D_MIXED_SCHWARTZ_SUM_DECAY = prove
   (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex).
       number_field k /\ mixed_schwartz k g
       ==> !N. ?D. !z. z IN ring_carrier (mixed_space_ring (k:A ring))
                 ==> (&1 + sum (infinite_places k)
                            (\v. if v IN real_infinite_places k
                                 then abs(FST z v) else norm(SND z v))) pow N *
                     norm(g z) <= D`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[mixed_schwartz]) THEN
    DISCH_THEN(X_CHOOSE_THEN
     `d:(((A->real)->real)#((A->real)->complex))list->
        ((A->real)->real)#((A->real)->complex)->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "d0") (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC
         "B")))) THEN
    SUBGOAL_THEN
     `!v (M:num). v IN infinite_places k
            ==> ?b. !z. z IN ring_carrier (mixed_space_ring (k:A ring))
                        ==> (&1 + (if v IN real_infinite_places k
                                   then abs(FST z v) else norm(SND z v))) pow M
                                       *
                     norm((g:((A->real)->real)#((A->real)->complex)->complex) z)
                            <= b`
    (LABEL_TAC "pv") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "B" (fun th ->
        MP_TAC(SPECL [`[]:(((A->real)->real)#((A->real)->complex))list`; `0`;
                      `v:A->real`] th) THEN
        MP_TAC(SPECL [`[]:(((A->real)->real)#((A->real)->complex))list`;
            `M:num`;
                      `v:A->real`] th)) THEN
      USE_THEN "d0" (fun th -> REWRITE_TAC[th; real_pow; REAL_MUL_LID]) THEN
      DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN DISCH_THEN(X_CHOOSE_TAC `b0:real`)
          THEN
      EXISTS_TAC `&2 pow M * (b0 + b1:real)` THEN
      X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN
      DISCH_TAC THEN MATCH_MP_TAC AU3D_POW_BOUND THEN REWRITE_TAC[NORM_POS_LE]
          THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THENL
       [ASM_SMT_TAC[];
        SUBGOAL_THEN `(v:A->real) IN complex_infinite_places k` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF]; ASM_SMT_TAC[]]];
      ALL_TAC] THEN
    X_GEN_TAC `N:num` THEN
    MP_TAC(ISPECL
     [`\v (z:((A->real)->real)#((A->real)->complex)).
         &1 + (if v IN real_infinite_places k then abs(FST z v)
               else norm(SND z v))`;
      `\z. norm((g:((A->real)->real)#((A->real)->complex)->complex) z)`;
      `\z:((A->real)->real)#((A->real)->complex). z IN ring_carrier
          (mixed_space_ring (k:A ring))`]
     AU3D_PRODUCT_DECAY) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[NORM_POS_LE] THEN
    ANTS_TAC THENL
     [MP_TAC(SPEC `k:A ring` AU3D_INFINITE_PLACES_NONEMPTY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `v0:A->real`) THEN
      USE_THEN "pv" (MP_TAC o SPECL [`v0:A->real`; `0`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `infinite_places (k:A ring)`) THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      MP_TAC(ISPEC `SND(y:((A->real)->real)#((A->real)->complex)) v`
          NORM_POS_LE) THEN
      MP_TAC(SPEC `FST(y:((A->real)->real)#((A->real)->complex)) v`
          REAL_ABS_POS) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `D:real` o SPEC `N:num`) THEN
    EXISTS_TAC `D:real` THEN
    X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `product (infinite_places k)
       (\v. (&1 + (if v IN real_infinite_places k then abs(FST z v)
                   else norm(SND z v))) pow N) *
      norm((g:((A->real)->real)#((A->real)->complex)->complex) z)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_SIMP_TAC[AU3D_PRODUCT_POW; FINITE_INFINITE_PLACES] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`) THEN
      MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE];
      MATCH_MP_TAC AU3D_SUM_LE_PRODUCT THEN
      ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE]]) in
  let AU3D_TERM_LE_SUM = prove
   (`!(f:B->real) s a.
       FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ a IN s ==> f a <= sum s f`,
    (* FLT/localfieldhaar.ml *)
    ACCEPT_TAC LF_SUM_MEMBER) in
  let AU3D_PLACE_SUM_SPLIT = prove
   (`!(k:A ring) (f:(A->real)->real).
       number_field k
       ==> FINITE(real_infinite_places k) /\ FINITE(complex_infinite_places k)
           /\
           sum (infinite_places k) f =
           sum (real_infinite_places k) f + sum (complex_infinite_places k) f`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
    MP_TAC(SPEC `k:A ring` FINITE_INFINITE_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)
        THEN
    SUBGOAL_THEN
     `FINITE(real_infinite_places (k:A ring)) /\
      FINITE(complex_infinite_places k)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]]
        THEN
    SUBGOAL_THEN
     `infinite_places (k:A ring) =
      real_infinite_places k UNION complex_infinite_places k`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_infinite_places] THEN ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUM_UNION THEN ASM_REWRITE_TAC[complex_infinite_places] THEN
    SET_TAC[]) in
  let AU3D_PLACE_TERM_LE = prove
   (`!(k:A ring) (z:((A->real)->real)#((A->real)->complex)).
       number_field k
       ==> &0 <= sum (infinite_places k)
                   (\v. if v IN real_infinite_places k then abs(FST z v)
                        else norm(SND z v)) /\
           (!v. v IN real_infinite_places k
                ==> abs(FST z v) <=
                    sum (infinite_places k)
                      (\v. if v IN real_infinite_places k then abs(FST z v)
                           else norm(SND z v))) /\
           (!v. v IN complex_infinite_places k
                ==> norm(SND z v) <=
                    sum (infinite_places k)
                      (\v. if v IN real_infinite_places k then abs(FST z v)
                           else norm(SND z v)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!v. v IN complex_infinite_places (k:A ring)
          ==> v IN infinite_places k /\ ~(v IN real_infinite_places k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[complex_infinite_places; IN_DIFF] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. v IN infinite_places (k:A ring)
          ==> &0 <= (if v IN real_infinite_places k
                     then abs(FST (z:((A->real)->real)#((A->real)->complex)) v)
                     else norm(SND z v))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[FINITE_INFINITE_PLACES];
      ALL_TAC] THEN
    CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(v:A->real) IN infinite_places k` ASSUME_TAC THENL
      [ASM_MESON_TAC[SUBSET; REAL_COMPLEX_INFINITE_PLACES_SUBSET];
       ALL_TAC]) THEN
    MP_TAC(ISPECL
     [`\v. if v IN real_infinite_places k then abs(FST z v)
           else norm(SND (z:((A->real)->real)#((A->real)->complex)) v)`;
      `infinite_places (k:A ring)`; `v:A->real`] AU3D_TERM_LE_SUM) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES]) in
  let AU3D_PAIR_BOUND = prove
   (`!(k:A ring) (z:((A->real)->real)#((A->real)->complex))
      (y:((A->real)->real)#((A->real)->complex)).
       number_field k
       ==> abs(sum (real_infinite_places k) (\v. FST z v * FST y v) +
               sum (complex_infinite_places k)
                 (\v. &2 * Re(SND z v * SND y v))) <=
           &2 * sum (infinite_places k)
                  (\v. if v IN real_infinite_places k then abs(FST y v)
                       else norm(SND y v)) *
                sum (infinite_places k)
                  (\v. if v IN real_infinite_places k then abs(FST z v)
                       else norm(SND z v))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\v:A->real. (&0:real)`] AU3D_PLACE_SUM_SPLIT)
        THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!v. v IN complex_infinite_places (k:A ring)
          ==> ~(v IN real_infinite_places k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[complex_infinite_places; IN_DIFF] THEN MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `Sz = sum (infinite_places (k:A ring))
            (\v. if v IN real_infinite_places k then abs(FST
                (z:((A->real)->real)#((A->real)->complex)) v)
                 else norm(SND z v))` THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((A->real)->real)#((A->real)->complex)`]
      AU3D_PLACE_TERM_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `abs(sum (real_infinite_places (k:A ring)) (\v. FST
         (z:((A->real)->real)#((A->real)->complex)) v * FST
             (y:((A->real)->real)#((A->real)->complex)) v)) <=
      sum (real_infinite_places k) (\v. abs(FST y v)) * Sz`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum (real_infinite_places (k:A ring))
          (\v. abs(FST (z:((A->real)->real)#((A->real)->complex)) v *
                   FST (y:((A->real)->real)#((A->real)->complex)) v))` THEN
      ASM_SIMP_TAC[SUM_ABS] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL] THEN REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL
          THEN
      ASM_SIMP_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `abs(sum (complex_infinite_places (k:A ring)) (\v. &2 * Re(SND
         (z:((A->real)->real)#((A->real)->complex)) v * SND
             (y:((A->real)->real)#((A->real)->complex)) v))) <=
      &2 * sum (complex_infinite_places k) (\v. norm(SND y v)) * Sz`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_TRANS
         THEN
      EXISTS_TAC
       `sum (complex_infinite_places (k:A ring))
          (\v. abs(&2 * Re(SND (z:((A->real)->real)#((A->real)->complex)) v *
                           SND (y:((A->real)->real)#((A->real)->complex)) v)))`
                               THEN
      ASM_SIMP_TAC[SUM_ABS] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(SND (z:((A->real)->real)#((A->real)->complex)) x *
                       SND (y:((A->real)->real)#((A->real)->complex)) x)` THEN
      REWRITE_TAC[COMPLEX_NORM_GE_RE_IM; COMPLEX_NORM_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL
          THEN
      ASM_SIMP_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\v. if v IN real_infinite_places (k:A ring)
           then abs(FST (y:((A->real)->real)#((A->real)->complex)) v)
           else norm(SND y v)`] AU3D_PLACE_SUM_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `sum (real_infinite_places (k:A ring))
        (\v. if v IN real_infinite_places k
             then abs(FST (y:((A->real)->real)#((A->real)->complex)) v)
             else norm(SND y v)) =
      sum (real_infinite_places k) (\v. abs(FST y v)) /\
      sum (complex_infinite_places k)
        (\v. if v IN real_infinite_places k then abs(FST y v)
             else norm(SND y v)) =
      sum (complex_infinite_places k) (\v. norm(SND y v))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= sum (real_infinite_places (k:A ring))
              (\v. abs(FST (y:((A->real)->real)#((A->real)->complex)) v)) * Sz`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC) in
  let AU3C_MIXED_BASIS_DECAY = prove
   (`!(k:A ring) n (w:num->A) (w':num->A)
      (g:((A->real)->real)#((A->real)->complex)->complex).
       number_field k /\ mixed_schwartz k g /\
       (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
       (!i j. i < n /\ j < n
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
       ==> ?C. !x. x IN ring_carrier(mixed_shape_ring {j:num | j < n}
                                                      ({}:num->bool))
                   ==> norm(g(ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                                (\j. ring_mul (mixed_space_ring (k:A ring))
                                    (RESTRICTION (real_infinite_places k) (\v.
                                        FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))) <=
                       C * product {j | j < n}
                             (\j. inv((&1 + abs(FST x j)) pow 2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
         infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> mixed_space_map (k:A ring)
        (infinite_adele_map k (a)) IN ring_carrier (mixed_space_ring (k:A
            ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `S = \z:((A->real)->real)#((A->real)->complex).
            sum (infinite_places k)
              (\v. if v IN real_infinite_places k then abs(FST z v)
                   else norm(SND z v))` THEN
    SUBGOAL_THEN `!z:((A->real)->real)#((A->real)->complex). &0 <=
        (S:((A->real)->real)#((A->real)->real^2)->real) z`
    ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN ASM_SIMP_TAC[AU3D_PLACE_TERM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z y:((A->real)->real)#((A->real)->complex).
        abs(sum (real_infinite_places k) (\v. FST z v * FST y v) +
            sum (complex_infinite_places k) (\v. &2 * Re(SND z v * SND y v))) <=
        &2 * S y * S z`
    ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN ASM_SIMP_TAC[AU3D_PAIR_BOUND]; ALL_TAC] THEN
    ABBREV_TAC `K = &2 * sum {j | j < n} (\j. S(mixed_space_map (k:A ring)
        (infinite_adele_map k ((w':num->A) j))))` THEN
    SUBGOAL_THEN `&0 <= (K:real) /\ !j. j < n ==> &2 * S(mixed_space_map (k:A
        ring)
        (infinite_adele_map k ((w':num->A) j))) <= K`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC[REAL_POS] THEN
        MP_TAC(ISPECL [`\j. (S:((A->real)->real)#((A->real)->complex)->real)
                              (mixed_space_map (k:A ring) (infinite_adele_map k
                                  ((w':num->A) j)))`;
                       `{j:num | j < n}`; `j:num`] AU3D_TERM_LE_SUM) THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`]
      AU3D_MIXED_SCHWARTZ_SUM_DECAY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:real` o SPEC `2 * n`) THEN
    EXISTS_TAC `(&1 + (K:real)) pow (2 * n) * D` THEN
    X_GEN_TAC `x:(num->real)#(num->complex)` THEN DISCH_TAC THEN
    ABBREV_TAC
     `z = ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
            (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                (real_infinite_places k) (\v. FST (x:(num->real)#(num->complex))
                    j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST
            (x:(num->real)#(num->complex)) j))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j))))` THEN
    SUBGOAL_THEN `(z:((A->real)->real)#((A->real)->complex)) IN ring_carrier
        (mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL [EXPAND_TAC "z" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> abs(FST (x:(num->real)#(num->complex)) j) <=
              K * (S:((A->real)->real)#((A->real)->complex)->real) z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                     `FST (x:(num->real)#(num->complex))`; `j:num`]
        AU3C_MIXED_COORD) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[AU3C_MIXED_PAIR_TRACE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&2 * S(mixed_space_map (k:A ring) (infinite_adele_map k
          ((w':num->A) j))) *
                  (S:((A->real)->real)#((A->real)->complex)->real) z` THEN
      ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `P = product {j | j < n}
            (\j. (&1 + abs(FST (x:(num->real)#(num->complex)) j)) pow 2)` THEN
    SUBGOAL_THEN `&0 < (P:real)` ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `P <= ((&1 + K) * (&1 + (S:((A->real)->real)#((A->real)->complex)->real)
         z))
           pow (2 * n)`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[GSYM REAL_POW_POW] THEN
      MP_TAC(ISPECL [`((&1 + K) * (&1 +
          (S:((A->real)->real)#((A->real)->complex)
                                       ->real) z)) pow 2`;
                     `{j:num | j < n}`] PRODUCT_CONST) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC PRODUCT_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
      DISCH_TAC THEN SIMP_TAC[REAL_POW_LE; REAL_ARITH `&0 <= &1 + abs (x:real)`]
          THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_ARITH `&0 <= &1 + abs
          (x:real)`]
          THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= K /\ &0 <= s /\ (a:real) <= K * s ==> &1 + a <= (&1 + K) * (&1 +
           s)`)
           THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_INV; FINITE_NUMSEG_LT; GSYM real_div; REAL_LE_RDIV_EQ]
        THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `norm((g:((A->real)->real)#((A->real)->complex)->complex) z) *
      ((&1 + K) * (&1 + (S:((A->real)->real)#((A->real)->complex)->real) z))
      pow (2 * n)` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; NORM_POS_LE] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a:real) * b * c = b * c * a`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH
     `&0 <= (K:real) ==> &0 <= &1 + K`] THEN
    EXPAND_TAC "S" THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_SIMP_TAC[]) in
  let AU3C_MIXED_BASIS_MAPS = prove
   (`!(k:A ring) J (w:num->A) (w':num->A).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
           IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
       ==> homeomorphic_maps
            (mixed_shape_topology {j:num | j < extension_degree
                (subfield_generated k {},k) I} ({}:num->bool),
             mixed_space_topology k)
            ((\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
                extension_degree (subfield_generated k {},k) I}
                   (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                       (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))),
             (\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0))))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,mixed_space_ring k)
        (mixed_space_map k o infinite_adele_map (k:A ring))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      STRIP_TAC] THEN
    REWRITE_TAC[homeomorphic_maps] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AU3C_MIXED_LINCOMB_CONT THEN ASM_SMT_TAC[];
      MATCH_MP_TAC AU3C_MIXED_DUALCOORD_CONT THEN ASM_SMT_TAC[];
      REWRITE_TAC[TOPSPACE_MIXED_SHAPE; mixed_shape_ring; PROD_RING;
                  PRODUCT_RING; FORALL_PAIR_THM; IN_CROSS; FST; SND; PAIR_EQ]
                      THEN
      MAP_EVERY X_GEN_TAC [`x1:num->real`; `x2:num->complex`] THEN
      STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM; EXTENSIONAL;
                                  NOT_IN_EMPTY]) THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j < (n:num)` THEN
        ASM_REWRITE_TAC[] THENL
         [MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                         `x1:num->real`; `j:num`] AU3C_MIXED_COORD) THEN
          ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
          ASM_SMT_TAC[]];
        ASM_SMT_TAC[]];
      REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE; FST; SND] THEN
      X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                     `z:((A->real)->real)#((A->real)->complex)`]
        AU3C_MIXED_SPAN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION]]) in
  let AU3C_MIXED_BASIS_SHAPE_HAAR = prove
   (`!(k:A ring) J (w:num->A) (w':num->A)
      (mu:(((A->real)->real)#((A->real)->complex))measure_space).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
           IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                       /\
       haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
           (mixed_space_topology k) mu
       ==> haar_measure
            (ring_additive_group(mixed_shape_ring {j:num | j < extension_degree
                (subfield_generated k {},k) I} ({}:num->bool)))
            (mixed_shape_topology {j:num | j < extension_degree
                (subfield_generated k {},k) I} ({}:num->bool))
            (pushforward_measure
              (\z:((A->real)->real)#((A->real)->complex).
                RESTRICTION {j:num | j < extension_degree (subfield_generated k
                    {},k) I}
                  (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                      RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
                RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))
              (ring_carrier(mixed_shape_ring {j:num | j < extension_degree
                  (subfield_generated k {},k) I} ({}:num->bool)))
              mu)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`]
      AU3C_MIXED_BASIS_MAPS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(mixed_shape_ring
        {j:num | j < extension_degree (subfield_generated (k:A ring) {},k) I}
        ({}:num->bool)) =
      group_carrier(ring_additive_group
        (mixed_shape_ring {j:num | j < extension_degree (subfield_generated k
            {},k) I} ({}:num->bool)))`
    SUBST1_TAC THENL [REWRITE_TAC[RING_ADDITIVE_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`ring_additive_group (mixed_space_ring (k:A ring))`;
        `mixed_space_topology (k:A ring)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC
       `\x:(num->real)#(num->complex).
          ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
              (subfield_generated k {},k) I} (\j. ring_mul
                  (mixed_space_ring (k:A ring)) (RESTRICTION
                      (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC AU3C_MIXED_BASIS_GROUP_ISO THEN
        MAP_EVERY EXISTS_TAC [`J:A->bool`; `w':num->A`] THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                    GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
        REWRITE_TAC[RING_ADDITIVE_GROUP; TOPSPACE_MIXED_SHAPE] THEN
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[]];
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC
       `\x:(num->real)#(num->complex).
          ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
              (subfield_generated k {},k) I} (\j. ring_mul
                  (mixed_space_ring (k:A ring)) (RESTRICTION
                      (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))` THEN
      ONCE_REWRITE_TAC[HOMEOMORPHIC_MAPS_SYM] THEN ASM_REWRITE_TAC[]]) in
  let AU3C_MIXED_BASIS_FT = prove
   (`!(k:A ring) J (w:num->A) (w':num->A)
      (mu:(((A->real)->real)#((A->real)->complex))measure_space)
      (h:((A->real)->real)#((A->real)->complex)->complex) (c:num->real)
      (y:((A->real)->real)#((A->real)->complex)).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
           ==> w i IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated (k:A ring)
           {},k) I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated (k:A ring) {},k)
           I /\ j < extension_degree (subfield_generated (k:A ring) {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                       /\
       haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
           (mixed_space_topology k) mu /\
       y = ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
           (subfield_generated (k:A ring) {},k) I} (\j. ring_mul
               (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                   k) (\v. c j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(c j))) (mixed_space_map
            (k:A ring) (infinite_adele_map k (w' j))))
       ==> measure_integral
            (pushforward_measure (\z:((A->real)->real)#((A->real)->complex).
                RESTRICTION {j:num | j < extension_degree (subfield_generated
                    (k:A ring) {},k) I}
                  (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                      RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
                RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))
              (ring_carrier(mixed_shape_ring {j:num | j < extension_degree
                  (subfield_generated (k:A ring) {},k) I}
                      ({}:num->bool)))
              mu)
            (\x. h(ring_sum (mixed_space_ring (k:A ring)) {j | j <
                extension_degree (subfield_generated (k:A ring) {},k) I}
                     (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                         (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))) *
                 cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum {j | j < extension_degree (subfield_generated
                             (k:A ring) {},k) I} (\v. FST x v * c v)))))
                                 =
           measure_integral mu
            (\z. cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum (real_infinite_places k) (\v. FST z v * FST y v)
                             +
                            sum (complex_infinite_places k)
                              (\v. &2 * Re(SND z v * SND y v))))) * h z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
         infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> mixed_space_map (k:A ring)
        (infinite_adele_map k (a)) IN ring_carrier (mixed_space_ring (k:A
            ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < extension_degree (subfield_generated (k:A ring)
        {},k) I ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
     [SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` MP_TAC THENL
       [ASM_SMT_TAC[fractional_ideal]; ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `topspace(mixed_space_topology (k:A ring)) = ring_carrier
        (mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier (mu:(((A->real)->real)#((A->real)->complex))measure_space)
         =
      ring_carrier (mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
        fst(strip_comb(concl th)) =
  `haar_measure:(((A->real)->real)#((A->real)->complex))group->(((A->real)
  ->real)#((A->real)->complex))topology->(((A->real)->real)#((A->real)->complex)
      )measure_space->bool`)) THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`]
      AU3C_MIXED_BASIS_MAPS) THEN
    ASM_REWRITE_TAC[homeomorphic_maps; TOPSPACE_MIXED_SHAPE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier (mixed_space_ring (k:A ring))
          ==> (\z:((A->real)->real)#((A->real)->complex).
                RESTRICTION {j:num | j < extension_degree (subfield_generated
                    (k:A ring) {},k) I}
                  (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                      RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
                RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) z IN
              ring_carrier(mixed_shape_ring {j:num | j < extension_degree
                  (subfield_generated (k:A ring) {},k) I}
                      ({}:num->bool))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`mixed_space_topology (k:A ring)`;
        `mixed_shape_topology {j:num | j < extension_degree (subfield_generated
            (k:A ring) {},k) I} ({}:num->bool)`;
        `(\z:((A->real)->real)#((A->real)->complex).
                RESTRICTION {j:num | j < extension_degree (subfield_generated
                    (k:A ring) {},k) I}
                  (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                      RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
                RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))`]
                    CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`(\z:((A->real)->real)#((A->real)->complex).
                RESTRICTION {j:num | j < extension_degree (subfield_generated
                    (k:A ring) {},k) I}
                  (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                      RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
                RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))`;
      `ring_carrier(mixed_shape_ring {j:num | j < extension_degree
          (subfield_generated (k:A ring) {},k) I} ({}:num->bool))`;
      `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
      rand(lhs w)] MEASURE_INTEGRAL_PUSHFORWARD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`mu:(((A->real)->real)#((A->real)->complex))measure_space`;
      rand(lhs w); rand(rand w)] MEASURE_INTEGRAL_EQ_ON)) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN
    AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM AU3C_MIXED_PAIR_TRACE; RING_SUM] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\a:real. (RESTRICTION (real_infinite_places (k:A ring)) (\v:A->real. a),
                 RESTRICTION (complex_infinite_places k) (\v:A->real. Cx a))`;
      `real_ring`; `(mixed_space_ring (k:A ring))`; `{j:num | j <
          extension_degree (subfield_generated (k:A ring) {},k) I}`;
      `c:num->real`; `\j:num. mixed_space_map (k:A ring) (infinite_adele_map k
          ((w':num->A) j))`;
      `z:((A->real)->real)#((A->real)->complex)`]
     ALGEBRA_TRACE_MUL_LINCOMB)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[AU3C_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUM;
                   REAL_RING_CLAUSES; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION; FST] THEN
    REWRITE_TAC[REAL_MUL_SYM]) in
  let AU3V_USUMMABLE_ENUM = prove
   (`!(s:A->bool) (f:A->real^N).
       COUNTABLE s /\
       (!E. IMAGE E (:num) = s /\ (!i j. E i = E j ==> i = j)
            ==> real_summable (from 0) (\n. norm(f(E n))))
       ==> family_summable s f`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `FINITE(s:A->bool)` THEN
    ASM_SIMP_TAC[FAMILY_SUMMABLE_FINITE] THEN
    MP_TAC(ISPEC `s:A->bool` COUNTABLE_AS_INJECTIVE_IMAGE) THEN
    ASM_REWRITE_TAC[INFINITE] THEN
    DISCH_THEN(X_CHOOSE_THEN `E:num->A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `E:num->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`E:num->A`; `(:num)`; `f:A->real^N`]
           FAMILY_SUMMABLE_REINDEX) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
    EXISTS_TAC `\n:num. norm((f:A->real^N)((E:num->A) n))` THEN
    ASM_REWRITE_TAC[GSYM FROM_0; o_THM; REAL_LE_REFL]) in
  let AU3C_DUAL_FT_USUMMABLE = prove
   (`!(k:A ring) (mu:(((A->real)->real)#((A->real)->complex))measure_space)
      (g:((A->real)->real)#((A->real)->complex)->complex)
      (J:A->bool) (t:((A->real)->real)#((A->real)->complex)).
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
                    (mixed_space_topology k) mu /\
       mixed_schwartz k g /\
       fractional_ideal (ring_of_integers k,k) I J
       ==> family_summable
            {x | x IN ring_carrier k /\
                 !y. y IN J
                     ==> ?n. algebra_trace (subfield_generated k {},k) I
                               (ring_mul k x y) = ring_of_int k n}
            (\b. measure_integral mu
                  (\x. cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum (real_infinite_places k)
                                   (\v. FST x v * FST (mixed_space_map (k:A
                                       ring) (infinite_adele_map k (b))) v) +
                                 sum (complex_infinite_places k)
                                   (\v. &2 * Re(SND x v * SND (mixed_space_map
                                       (k:A ring) (infinite_adele_map k (b)))
                                           v))))) *
                       g x) *
                 cexp(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places k)
                           (\v. FST t v * FST (mixed_space_map (k:A ring)
                               (infinite_adele_map k (b))) v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND t v * SND (mixed_space_map (k:A
                               ring) (infinite_adele_map k (b))) v))))) /\
           family_summable
            {x | x IN ring_carrier k /\
                 !y. y IN J
                     ==> ?n. algebra_trace (subfield_generated k {},k) I
                               (ring_mul k x y) = ring_of_int k n}
            (\b. measure_integral mu
                  (\x. cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum (real_infinite_places k)
                                   (\v. FST x v * FST (mixed_space_map (k:A
                                       ring) (infinite_adele_map k (b))) v) +
                                 sum (complex_infinite_places k)
                                   (\v. &2 * Re(SND x v * SND (mixed_space_map
                                       (k:A ring) (infinite_adele_map k (b)))
                                           v))))) *
                       g x))`,
    let PH = prove
     (`!r. norm(cexp(Cx(&2 * pi) * ii * Cx r)) = &1`,
      REWRITE_TAC[NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                  REAL_MUL_RZERO; REAL_EXP_0]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC AU3V_USUMMABLE_ENUM THEN CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC `ring_carrier(k:A ring)`
         THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`;
                             `I:A->A`] COUNTABLE_FIELD_OF_FRACTIONS) THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
                     COUNTABLE_RING_OF_INTEGERS];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      X_GEN_TAC `E:num->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
        `g:((A->real)->real)#((A->real)->complex)->complex`;
        `J:A->bool`; `E:num->A`;
        `t:((A->real)->real)#((A->real)->complex)`]
        MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; PH; REAL_MUL_RID];
      MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC `ring_carrier(k:A ring)`
          THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`;
                             `I:A->A`] COUNTABLE_FIELD_OF_FRACTIONS) THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
                     COUNTABLE_RING_OF_INTEGERS];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      X_GEN_TAC `E:num->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
        `g:((A->real)->real)#((A->real)->complex)->complex`;
        `J:A->bool`; `E:num->A`;
        `t:((A->real)->real)#((A->real)->complex)`]
        MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; PH; REAL_MUL_RID]]) in
  let AU3V_PHI_INJ = prove
   (`!(k:A ring) a b.
       number_field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
       mixed_space_map (k:A ring) (infinite_adele_map k (a)) = mixed_space_map
           (k:A ring) (infinite_adele_map k (b))
       ==> a = b`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_INFINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]) in
  let AU3C_DUAL_REINDEX = prove
   (`!(k:A ring) (n:num) (w:num->A) (w':num->A) (Js:A->bool)
      (h:((A->real)->real)#((A->real)->complex)->complex).
       number_field k /\ Js SUBSET ring_carrier k /\
       (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
       (!i j. i < n /\ j < n
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                       /\
       IMAGE (\b. mixed_space_map (k:A ring) (infinite_adele_map k (b))) Js =
       IMAGE (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                    (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                        (real_infinite_places k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
         {x | x IN ring_carrier(mixed_shape_ring {j:num | j < n}
                                                 ({}:num->bool)) /\
              (!j. j < n ==> integer(FST x j))}
       ==>
       (family_summable Js
        (\b. h(mixed_space_map (k:A ring) (infinite_adele_map k
           (b)))) <=>
            family_summable (cartesian_product {j:num | j < n} (\v. (:int)))
              (\c. h(ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                       (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                           (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))))) /\
           family_sum Js
               (\b. h(mixed_space_map (k:A ring) (infinite_adele_map k
               (b)))) =
           family_sum (cartesian_product {j:num | j < n} (\v. (:int)))
             (\c. h(ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                      (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                          (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
         infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> mixed_space_map (k:A ring)
        (infinite_adele_map k (a)) IN ring_carrier (mixed_space_ring (k:A
            ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:num->int.
        (mixed_space_map k o infinite_adele_map (k:A ring))
          (ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w' i)))
              =
        ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
          (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
              (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))`
    MP_TAC THENL
     [X_GEN_TAC `c:num->int` THEN
      MP_TAC(ISPECL [`k:A ring`; `(mixed_space_ring (k:A ring))`;
                     `mixed_space_map k o infinite_adele_map (k:A ring)`;
                     `{i:num | i < n}`; `\i:num. ring_of_int (k:A ring) (c i)`;
                     `w':num->A`] RING_HOMOMORPHISM_SUM_MUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism(k,(mixed_space_ring (k:A ring)))
                  (mixed_space_map k o infinite_adele_map (k:A ring))`)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
        (ISPEC `k:A ring` AU3C_EMB_HOM)) THEN
      REWRITE_TAC[REAL_RING_OF_INT] THEN
      REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
      REWRITE_TAC[o_THM];
      REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "ps")] THEN
    SUBGOAL_THEN
     `Js = IMAGE (\c:num->int. ring_sum k {i | i < n}
                    (\i. ring_mul k (ring_of_int k (c i)) ((w':num->A) i)))
                 (cartesian_product {j:num | j < n} (\v. (:int)))`
    (LABEL_TAC "js") THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `b:A` THEN EQ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `mixed_space_map (k:A ring) (infinite_adele_map k (b)) IN
            IMAGE (\b:A. mixed_space_map (k:A ring) (infinite_adele_map k (b)))
                Js` MP_TAC THENL
         [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
         [UNDISCH_TAC `(Js:A->bool) SUBSET ring_carrier k` THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:(num->real)#(num->complex)`
          STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `RESTRICTION {j:num | j < n}
                     (\j. int_of_real(FST (x:(num->real)#(num->complex)) j))`
                         THEN
        REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
        MATCH_MP_TAC AU3V_PHI_INJ THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[RING_SUM] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION; REAL_OF_INT_OF_REAL];
        DISCH_THEN(X_CHOOSE_THEN `c:num->int`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        SUBGOAL_THEN
         `ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
            (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                (real_infinite_places k) (\v. real_of_int((c:num->int) j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int((c:num->int)
            j)))) (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))) IN
          IMAGE (\b:A. mixed_space_map (k:A ring) (infinite_adele_map k (b)))
              Js`
        MP_TAC THENL
         [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
          EXISTS_TAC
           `(RESTRICTION {j:num | j < n} (\j. real_of_int((c:num->int) j)),
             RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))` THEN
          REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION];
            REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                        RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                        COMPLEX_RING_CLAUSES; IN_UNIV];
            SIMP_TAC[RESTRICTION; IN_ELIM_THM; INTEGER_REAL_OF_INT]];
          ALL_TAC] THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
         [UNDISCH_TAC `(Js:A->bool) SUBSET ring_carrier k` THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_sum k {i | i < n}
            (\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w':num->A) i)) =
                b`
         (fun th -> ASM_REWRITE_TAC[th]) THEN
        MATCH_MP_TAC AU3V_PHI_INJ THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[RING_SUM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c1 c2. c1 IN cartesian_product {j:num | j < n} (\v. (:int)) /\
              c2 IN cartesian_product {j:num | j < n} (\v. (:int)) /\
              ring_sum k {i | i < n}
                (\i. ring_mul k (ring_of_int k (c1 i)) ((w':num->A) i)) =
              ring_sum k {i | i < n}
                (\i. ring_mul k (ring_of_int k (c2 i)) (w' i))
              ==> c1 = c2`
    (LABEL_TAC "inj") THENL
     [MAP_EVERY X_GEN_TAC [`c1:num->int`; `c2:num->int`] THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_UNIV] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o AP_TERM `\a:A. mixed_space_map (k:A ring) (infinite_adele_map
            k (a))`))) THEN
      USE_THEN "ps" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(LABEL_TAC "yeq") THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `(i:num) < n` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      SUBGOAL_THEN
       `!c:num->int.
          algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
              (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring))
              (ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                    (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
              (mixed_space_map (k:A ring) (infinite_adele_map k ((w:num->A)
                  i)))) = real_of_int(c i)`
      (LABEL_TAC "co") THENL
       [X_GEN_TAC `c:num->int` THEN
        MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `n:num`; `w':num->A`; `w:num->A`;
                       `\j:num. real_of_int((c:num->int) j)`; `i:num`]
          AU3C_MIXED_COORD)) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]; ALL_TAC; ASM_REWRITE_TAC[]] THEN
          MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN
          STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `p:num`]) THEN
          ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`(mixed_space_ring (k:A ring))`; `mixed_space_map (k:A
              ring) (infinite_adele_map k ((w:num->A) q))`; `mixed_space_map
                  (k:A ring) (infinite_adele_map k ((w':num->A) p))`]
            RING_MUL_SYM) THEN
          ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC[ISPECL [`q:num`; `p:num`] EQ_SYM_EQ];
          DISCH_THEN(fun th -> REWRITE_TAC[th])];
        ALL_TAC] THEN
      ONCE_REWRITE_TAC[int_eq] THEN
      USE_THEN "co" (fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
      USE_THEN "yeq" SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "js" SUBST1_TAC THEN
    USE_THEN "inj" (fun th ->
      MP_TAC(MATCH_MP (BETA_RULE(ISPECL
        [`\c:num->int. ring_sum k {i | i < n}
                    (\i. ring_mul k (ring_of_int k (c i)) ((w':num->A) i))`;
         `cartesian_product {j:num | j < n} (\v. (:int))`;
         `\b:A. h(mixed_space_map (k:A ring) (infinite_adele_map k
             (b))):complex`] FAMILY_SUM_REINDEX)) th) THEN
      MP_TAC(MATCH_MP (BETA_RULE(ISPECL
        [`\c:num->int. ring_sum k {i | i < n}
                    (\i. ring_mul k (ring_of_int k (c i)) ((w':num->A) i))`;
         `cartesian_product {j:num | j < n} (\v. (:int))`;
         `\b:A. h(mixed_space_map (k:A ring) (infinite_adele_map k
             (b))):complex`] FAMILY_SUMMABLE_REINDEX)) th)) THEN
    REWRITE_TAC[o_DEF] THEN USE_THEN "ps" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th]))) in
  let AU3C_LATTICE_REINDEX = prove
   (`!(k:A ring) (J:A->bool) (w:num->A) (w':num->A)
      (h:((A->real)->real)#((A->real)->complex)->complex).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
           ==> w i IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated (k:A ring)
           {},k) I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated (k:A ring) {},k)
           I /\ j < extension_degree (subfield_generated (k:A ring) {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
       ==>
       (family_summable J
        (\a. h(mixed_space_map (k:A ring) (infinite_adele_map k
           (a)))) <=>
            family_summable (cartesian_product {j:num | j < extension_degree
                (subfield_generated (k:A ring) {},k) I} (\v. (:int)))
              (\c. h(ring_sum (mixed_space_ring (k:A ring)) {j | j <
                  extension_degree (subfield_generated (k:A ring) {},k)
                      I}
                       (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                           (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))))) /\
           family_sum J
               (\a. h(mixed_space_map (k:A ring) (infinite_adele_map k (a))))
               =
           family_sum (cartesian_product {j:num | j < extension_degree
               (subfield_generated (k:A ring) {},k) I} (\v. (:int)))
             (\c. h(ring_sum (mixed_space_ring (k:A ring)) {j | j <
                 extension_degree (subfield_generated (k:A ring) {},k)
                     I}
                      (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                          (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
         ==> (w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `J SUBSET ring_carrier(k:A ring)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
         infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> mixed_space_map (k:A ring)
        (infinite_adele_map k (a)) IN ring_carrier (mixed_space_ring (k:A
            ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i < extension_degree (subfield_generated (k:A ring) {},k) I
         /\ j < extension_degree (subfield_generated (k:A ring) {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) i))) (mixed_space_map (k:A
                   ring) (infinite_adele_map k ((w:num->A) j)))) =
                if i = j then &1 else &0`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `p:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(mixed_space_ring (k:A ring))`; `mixed_space_map (k:A
          ring) (infinite_adele_map k ((w:num->A) q))`; `mixed_space_map (k:A
              ring) (infinite_adele_map k ((w':num->A) p))`]
        RING_MUL_SYM) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ISPECL [`q:num`; `p:num`] EQ_SYM_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
        {},k) I`; `w':num->A`; `w:num->A`; `J:A->bool`;
                   `h:((A->real)->real)#((A->real)->complex)->complex`]
      AU3C_DUAL_REINDEX) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]; ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A
            ring) {},k) I`; `w:num->A`; `J:A->bool`]
          AU3C_MIXED_BASIS_LATTICE) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[];
          REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
  let AU3C_MIXED_BASIS_SHIFT = prove
   (`!(k:A ring) (n:num) (w:num->A) (s:num->real) (c:num->int).
       number_field k /\ (!i. i < n ==> w i IN ring_carrier k)
       ==> ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
             (\j. ring_mul (mixed_space_ring (k:A ring))
                    (RESTRICTION (real_infinite_places k) (\v. FST(RESTRICTION
                        {j:num | j < n}
                             (\v. s v + real_of_int(c v)),
                           RESTRICTION ({}:num->bool) (\v:num. Cx(&0))) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST(RESTRICTION {j:num |
            j < n}
                             (\v. s v + real_of_int(c v)),
                           RESTRICTION ({}:num->bool) (\v:num. Cx(&0))) j)))
                    (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))) =
           ring_add (mixed_space_ring (k:A ring))
             (ring_sum (mixed_space_ring (k:A ring)) {j | j < n} (\j. ring_mul
                 (mixed_space_ring (k:A ring)) (RESTRICTION
                     (real_infinite_places k) (\v. s j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(s j))) (mixed_space_map
            (k:A ring) (infinite_adele_map k (w j)))))
             (ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                    (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> mixed_space_map (k:A ring)
        (infinite_adele_map k (a)) IN ring_carrier (mixed_space_ring (k:A
            ring))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` AU3C_EMB_HOM) THEN
    REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; IN_UNIV; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`(mixed_space_ring (k:A ring))`;
      `\j:num. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
          (real_infinite_places k) (\v. (s:num->real) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx((s:num->real) j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k ((w:num->A) j)))`;
      `\j:num. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
          (real_infinite_places k) (\v. real_of_int((c:num->int) j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int((c:num->int)
            j)))) (mixed_space_map (k:A ring) (infinite_adele_map k ((w:num->A)
                j)))`;
      `{j:num | j < n}`] RING_SUM_ADD) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[]) in
  let AU3C_MIXED_BASIS_PHASE = prove
   (`!(k:A ring) J (w:num->A) (w':num->A)
      (t:((A->real)->real)#((A->real)->complex)) (c:num->real).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
           ==> w i IN J /\ w' i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated (k:A ring)
           {},k) I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated (k:A ring) {},k)
           I /\ j < extension_degree (subfield_generated (k:A ring) {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                       /\
       t IN ring_carrier (mixed_space_ring (k:A ring))
       ==> sum (real_infinite_places k)
             (\v. FST t v *
                  FST (ring_sum (mixed_space_ring (k:A ring)) {j | j <
                      extension_degree (subfield_generated (k:A ring) {},k) I}
                         (\j. ring_mul (mixed_space_ring (k:A ring))
                             (RESTRICTION (real_infinite_places k) (\v. c j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(c j))) (mixed_space_map
            (k:A ring) (infinite_adele_map k (w' j))))) v) +
           sum (complex_infinite_places k)
             (\v. &2 * Re(SND t v *
                          SND (ring_sum (mixed_space_ring (k:A ring)) {j | j <
                              extension_degree (subfield_generated (k:A ring)
                                  {},k) I}
                                 (\j. ring_mul (mixed_space_ring (k:A ring))
                                     (RESTRICTION (real_infinite_places k) (\v.
                                         c j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(c j))) (mixed_space_map
            (k:A ring) (infinite_adele_map k (w' j))))) v)) =
           sum {j | j < extension_degree (subfield_generated (k:A ring) {},k) I}
             (\v. RESTRICTION {j:num | j < extension_degree (subfield_generated
                 (k:A ring) {},k) I}
                    (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                        RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) t (mixed_space_map (k:A ring)
               (infinite_adele_map k (w' j))))) v * c v)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
         ==> (w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `J SUBSET ring_carrier(k:A ring)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `t:((A->real)->real)#((A->real)->complex)`;
      `ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
          (subfield_generated (k:A ring) {},k) I} (\j. ring_mul
              (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                  k) (\v. (c:num->real) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx((c:num->real) j)))
                                       (mixed_space_map (k:A ring)
                                           (infinite_adele_map k ((w':num->A)
                                               j))))`]
      AU3C_MIXED_PAIR_TRACE) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `topspace(mixed_space_topology (k:A ring)) = ring_carrier
        (mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`]
      AU3C_MIXED_BASIS_MAPS) THEN
    ASM_REWRITE_TAC[homeomorphic_maps] THEN
    DISCH_THEN(MP_TAC o SPEC `t:((A->real)->real)#((A->real)->complex)` o
               CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[FST] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [GSYM th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
        {},k) I`; `w:num->A`; `w':num->A`;
      `RESTRICTION {j:num | j < extension_degree (subfield_generated (k:A ring)
          {},k) I}
         (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
             (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) t (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j)))))`;
      `c:num->real`] AU3C_MIXED_BASIS_PAIRING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])])
        in
  (* copy of the local let AP_LINE_BOUND of FLT/adelicinversion.ml *)
  let AU3E_LINE_BOUND = prove
     (`!(f:real^1->real^2) f' b.
         (!t. (f has_vector_derivative f' t) (at t)) /\ (!t. norm(f' t) <= b)
         ==> !s t. norm(f t - f s) <= b * norm(t - s)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:real^1->real^2`; `\t h. drop h % (f':real^1->real^2) t`;
                     `(:real^1)`; `b:real`] DIFFERENTIABLE_BOUND) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_REWRITE_TAC[GSYM has_vector_derivative];
          X_GEN_TAC `t:real^1` THEN
          MP_TAC(ISPEC `\h:real^1. drop h % (f':real^1->real^2) t` ONORM) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
            DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN BETA_TAC THEN
            REWRITE_TAC[NORM_MUL; NORM_REAL; GSYM drop] THEN
            GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
            MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]];
        DISCH_THEN(fun th -> REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC th)]) in
  (* copy of the local let AP_MIXED_LINE of FLT/adelicinversion.ml *)
  let AU3E_MIXED_LINE = prove
     (`!(k:A ring) (d:(((A->real)->real)#((A->real)->complex))list->
                      ((A->real)->real)#((A->real)->complex)->complex) e x b.
         (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                  x IN ring_carrier(mixed_space_ring k)
                  ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                   (\v. FST x v + drop t * FST e v),
                                 RESTRICTION (complex_infinite_places k)
                                   (\v. SND x v + Cx(drop t) * SND e v)))
                       has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
         e IN ring_carrier(mixed_space_ring k) /\
         x IN ring_carrier(mixed_space_ring k) /\
         (!z. z IN ring_carrier(mixed_space_ring k) ==> norm(d [e] z) <= b)
         ==> !t. norm(d [] (RESTRICTION (real_infinite_places k)
                              (\v. FST x v + t * FST e v),
                            RESTRICTION (complex_infinite_places k)
                              (\v. SND x v + Cx t * SND e v)) - d [] x)
                 <= b * abs t`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ABBREV_TAC
       `P = \t. (RESTRICTION (real_infinite_places k)
                   (\v. FST (x:((A->real)->real)#((A->real)->complex)) v +
                        t * FST (e:((A->real)->real)#((A->real)->complex)) v),
                 RESTRICTION (complex_infinite_places k)
                   (\v. SND x v + Cx t * SND e v))` THEN
      SUBGOAL_THEN `!t. (P:real->((A->real)->real)#((A->real)->complex)) t IN
                        ring_carrier(mixed_space_ring k)` ASSUME_TAC THENL
       [EXPAND_TAC "P" THEN
        REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
            REAL_RING_CLAUSES;
                    COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                      IN_ELIM_THM;
                    IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ALL_TAC] THEN
      SUBGOAL_THEN `(P:real->((A->real)->real)#((A->real)->complex)) (&0) = x`
      ASSUME_TAC THENL
       [EXPAND_TAC "P" THEN
        REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_RID; ETA_AX] THEN
        UNDISCH_TAC `(x:((A->real)->real)#((A->real)->complex)) IN
                     ring_carrier(mixed_space_ring k)` THEN
        SPEC_TAC(`x:((A->real)->real)#((A->real)->complex)`,
                 `x:((A->real)->real)#((A->real)->complex)`) THEN
        REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
        REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
            REAL_RING_CLAUSES;
                    COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                      IN_ELIM_THM;
                    IN_UNIV] THEN
        SIMP_TAC[RESTRICTION_FIXPOINT; IN];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!t0. ((\t. (d:(((A->real)->real)#((A->real)->complex))list->
                     ((A->real)->real)#((A->real)->complex)->complex) []
                       ((P:real->((A->real)->real)#((A->real)->complex))
                          (drop t))) has_vector_derivative
              d [e] (P(drop t0))) (at t0)`
      ASSUME_TAC THENL
       [X_GEN_TAC `t0:real^1` THEN
        MP_TAC(ISPECL
         [`\t:real^1. t - t0`;
          `\s:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                     ((A->real)->real)#((A->real)->complex)->complex) []
                       ((P:real->((A->real)->real)#((A->real)->complex))
                             (drop t0 + drop s)):complex`;
          `vec 1:real^1`;
          `(d:(((A->real)->real)#((A->real)->complex))list->
                     ((A->real)->real)#((A->real)->complex)->complex) [e]
          ((P:real->((A->real)->real)#((A->real)->complex)) (drop t0)):complex`;
          `t0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
        REWRITE_TAC[o_DEF; DROP_SUB; VECTOR_SUB_REFL; DROP_VEC; VECTOR_MUL_LID;
                    REAL_SUB_ADD2] THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. t0:real^1`;
                         `vec 0:real^1`; `at(t0:real^1)`]
                 HAS_VECTOR_DERIVATIVE_SUB) THEN
          BETA_TAC THEN
          REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                      VECTOR_SUB_RZERO];
          FIRST_ASSUM(MP_TAC o SPECL
           [`[]:(((A->real)->real)#((A->real)->complex))list`;
            `e:((A->real)->real)#((A->real)->complex)`;
            `(P:real->((A->real)->real)#((A->real)->complex))(drop t0)`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC
            THEN
          ABS_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "P" THEN
          REWRITE_TAC[FST; SND; PAIR_EQ; RESTRICTION_EXTENSION] THEN
          SIMP_TAC[RESTRICTION; CX_ADD] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
          (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING)];
        ALL_TAC] THEN
      X_GEN_TAC `t:real` THEN
      MP_TAC(ISPECL
       [`\t:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                     ((A->real)->real)#((A->real)->complex)->complex) []
                       ((P:real->((A->real)->real)#((A->real)->complex))
                           (drop t)):complex`;
        `\t:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                     ((A->real)->real)#((A->real)->complex)->complex) [e]
                       ((P:real->((A->real)->real)#((A->real)->complex))
                            (drop t)):complex`; `b:real`] AU3E_LINE_BOUND) THEN
      BETA_TAC THEN ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `lift t`]) THEN
      ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_SUB_RZERO; NORM_LIFT] THEN
      EXPAND_TAC "P" THEN REWRITE_TAC[]) in
  (* copy of the local let AP_MIXED_STEP of FLT/adelicinversion.ml *)
  let AU3E_MIXED_STEP = prove
     (`!(k:A ring)
       (d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
         real)->complex)->complex)) B w0 w1 v.
         (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                  x IN ring_carrier(mixed_space_ring k)
                  ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                   (\v. FST x v + drop t * FST e v),
                                 RESTRICTION (complex_infinite_places k)
                                   (\v. SND x v + Cx(drop t) * SND e v)))
                       has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
         (!l v x. x IN ring_carrier(mixed_space_ring k) /\
                  (v IN real_infinite_places k \/ v IN complex_infinite_places
                      k)
                  ==> norm(d l x) <= B l v) /\
         w0 IN ring_carrier(mixed_space_ring k) /\ w1 IN
           ring_carrier(mixed_space_ring k) /\
         (v IN real_infinite_places k \/ v IN complex_infinite_places k) /\
         (!u. ~(u = v) ==> FST w1 u = FST w0 u /\ SND w1 u = SND w0 u)
         ==> norm(d [] w1 - d [] w0) <=
             B [(RESTRICTION (real_infinite_places k) (\u. if u = v then &1 else
               &0),
                RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v *
                    abs(FST
                  w1 v - FST w0 v) +
             B [(RESTRICTION (real_infinite_places k) (\u. &0),
                RESTRICTION (complex_infinite_places k) (\u. if u = v then
                    Cx(&1)
                  else Cx(&0)))] v * abs(Re(SND w1 v - SND w0 v)) +
             B [(RESTRICTION (real_infinite_places k) (\u. &0),
                RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                    else
                  Cx(&0)))] v * abs(Im(SND w1 v - SND w0 v))`,
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      ABBREV_TAC `e1:((A->real)->real)#((A->real)->complex) = (RESTRICTION
        (real_infinite_places k) (\u. if u = v then &1 else &0),
                RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))` THEN
      ABBREV_TAC `e2:((A->real)->real)#((A->real)->complex) = (RESTRICTION
        (real_infinite_places k) (\u. &0),
                RESTRICTION (complex_infinite_places k) (\u. if u = v then
                    Cx(&1)
                  else Cx(&0)))` THEN
      ABBREV_TAC `e3:((A->real)->real)#((A->real)->complex) = (RESTRICTION
        (real_infinite_places k) (\u. &0),
                RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                    else
                  Cx(&0)))` THEN
      ABBREV_TAC `u1:((A->real)->real)#((A->real)->complex) = (RESTRICTION
        (real_infinite_places k) (\u. FST
          (w0:((A->real)->real)#((A->real)->complex)) u + (FST
            (w1:((A->real)->real)#((A->real)->complex)) v - FST
              (w0:((A->real)->real)#((A->real)->complex)) v) * FST
                (e1:((A->real)->real)#((A->real)->complex)) u),
      RESTRICTION (complex_infinite_places k) (\u. SND
        (w0:((A->real)->real)#((A->real)->complex)) u + Cx(FST
          (w1:((A->real)->real)#((A->real)->complex)) v - FST
            (w0:((A->real)->real)#((A->real)->complex)) v) * SND
              (e1:((A->real)->real)#((A->real)->complex)) u))` THEN
      ABBREV_TAC `u2:((A->real)->real)#((A->real)->complex) = (RESTRICTION
        (real_infinite_places k) (\u. FST
          (u1:((A->real)->real)#((A->real)->complex)) u + (Re(SND
            (w1:((A->real)->real)#((A->real)->complex)) v - SND
              (w0:((A->real)->real)#((A->real)->complex)) v)) * FST
                (e2:((A->real)->real)#((A->real)->complex)) u),
      RESTRICTION (complex_infinite_places k) (\u. SND
        (u1:((A->real)->real)#((A->real)->complex)) u + Cx(Re(SND
          (w1:((A->real)->real)#((A->real)->complex)) v - SND
            (w0:((A->real)->real)#((A->real)->complex)) v)) * SND
              (e2:((A->real)->real)#((A->real)->complex)) u))` THEN
      ABBREV_TAC `u3:((A->real)->real)#((A->real)->complex) = (RESTRICTION
        (real_infinite_places k) (\u. FST
          (u2:((A->real)->real)#((A->real)->complex)) u + (Im(SND
            (w1:((A->real)->real)#((A->real)->complex)) v - SND
              (w0:((A->real)->real)#((A->real)->complex)) v)) * FST
                (e3:((A->real)->real)#((A->real)->complex)) u),
      RESTRICTION (complex_infinite_places k) (\u. SND
        (u2:((A->real)->real)#((A->real)->complex)) u + Cx(Im(SND
          (w1:((A->real)->real)#((A->real)->complex)) v - SND
            (w0:((A->real)->real)#((A->real)->complex)) v)) * SND
              (e3:((A->real)->real)#((A->real)->complex)) u))` THEN
      SUBGOAL_THEN `(e1:((A->real)->real)#((A->real)->complex)) IN
        ring_carrier(mixed_space_ring k) /\
          (e2:((A->real)->real)#((A->real)->complex)) IN
            ring_carrier(mixed_space_ring k) /\
                    (e3:((A->real)->real)#((A->real)->complex)) IN
                      ring_carrier(mixed_space_ring k) /\
                        (u1:((A->real)->real)#((A->real)->complex)) IN
                          ring_carrier(mixed_space_ring k) /\
                    (u2:((A->real)->real)#((A->real)->complex)) IN
                      ring_carrier(mixed_space_ring k) /\
                        (u3:((A->real)->real)#((A->real)->complex)) IN
                          ring_carrier(mixed_space_ring k)`
      STRIP_ASSUME_TAC THENL
       [MAP_EVERY EXPAND_TAC ["e1";"e2";"e3";"u1";"u2";"u3"] THEN
        REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
            REAL_RING_CLAUSES;
                    COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                      IN_ELIM_THM;
                    IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ALL_TAC] THEN
      SUBGOAL_THEN `(u3:((A->real)->real)#((A->real)->complex)) = w1`
        SUBST_ALL_TAC THENL
       [UNDISCH_TAC `(w1:((A->real)->real)#((A->real)->complex)) IN
         ring_carrier(mixed_space_ring k)` THEN
        UNDISCH_TAC `!u. ~(u = v) ==> FST
          (w1:((A->real)->real)#((A->real)->complex)) u = FST
            (w0:((A->real)->real)#((A->real)->complex)) u /\
                                      SND w1 u = SND w0 u` THEN
        MAP_EVERY EXPAND_TAC ["u3";"u2";"u1";"e1";"e2";"e3"] THEN
        SPEC_TAC(`w1:((A->real)->real)#((A->real)->complex)`,`w1:((A->real)->
          real)#((A->real)->complex)`) THEN
        REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
        REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
            REAL_RING_CLAUSES;
                    COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                      IN_ELIM_THM;
                    IN_UNIV] THEN
        MAP_EVERY X_GEN_TAC [`y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
        REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN SIMP_TAC[RESTRICTION] THEN
        X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
        ASM_CASES_TAC `u:A->real = v` THEN ASM_SIMP_TAC[] THEN
        REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX;
                    IM_MUL_CX; RE_II; IM_II; RE_SUB; IM_SUB] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
          real)->complex)->complex))`;
            `e1:((A->real)->real)#((A->real)->complex)`;
              `w0:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                       real) [e1] v`] AU3E_MIXED_LINE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `FST
        (w1:((A->real)->real)#((A->real)->complex)) v - FST
          (w0:((A->real)->real)#((A->real)->complex)) v`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
          real)->complex)->complex))`;
            `e2:((A->real)->real)#((A->real)->complex)`;
              `u1:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                       real) [e2] v`] AU3E_MIXED_LINE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Re(SND
        (w1:((A->real)->real)#((A->real)->complex)) v - SND
          (w0:((A->real)->real)#((A->real)->complex)) v)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
          real)->complex)->complex))`;
            `e3:((A->real)->real)#((A->real)->complex)`;
              `u2:((A->real)->real)#((A->real)->complex)`;
                   `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                       real) [e3] v`] AU3E_MIXED_LINE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Im(SND
        (w1:((A->real)->real)#((A->real)->complex)) v - SND
          (w0:((A->real)->real)#((A->real)->complex)) v)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SMT_TAC[NORM_ARITH
       `!a b c x:real^2 w y z.
          norm(a - x) <= w /\ norm(b - a) <= y /\ norm(c - b) <= z
          ==> norm(c - x) <= w + y + z`]) in
  (* copy of the local let AP_MIXED_COORD_INDUCT of FLT/adelicinversion.ml *)
  let AU3E_MIXED_COORD_INDUCT = prove
     (`!(k:A ring)
       (d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
         real)->complex)->complex))
           (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
        (x1:(A->real)->real) (x2:(A->real)->complex) y1 y2.
         (!l e x. e IN ring_carrier(mixed_space_ring k) /\
                  x IN ring_carrier(mixed_space_ring k)
                  ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                                   (\v. FST x v + drop t * FST e v),
                                 RESTRICTION (complex_infinite_places k)
                                   (\v. SND x v + Cx(drop t) * SND e v)))
                       has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
         (!l v x. x IN ring_carrier(mixed_space_ring k) /\
                  (v IN real_infinite_places k \/ v IN complex_infinite_places
                      k)
                  ==> norm(d l x) <= B l v) /\
         x1 IN EXTENSIONAL(real_infinite_places k) /\ x2 IN
           EXTENSIONAL(complex_infinite_places k) /\
         y1 IN EXTENSIONAL(real_infinite_places k) /\ y2 IN
           EXTENSIONAL(complex_infinite_places k)
         ==> !s. FINITE s
                 ==> s SUBSET (real_infinite_places k UNION
                   complex_infinite_places k)
                 ==> norm(d [] (RESTRICTION (real_infinite_places k) (\u. if u
                     IN
                   s then y1 u else x1 u),
             RESTRICTION (complex_infinite_places k) (\u. if u IN s then y2 u
                 else
               x2 u)) - d [] (x1,x2)) <=
                     sum s (\v. B [(RESTRICTION (real_infinite_places k) (\u. if
                         u
                       = v then &1 else &0),
                   RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v *
                     abs(y1 v - x1 v) +
                 B [(RESTRICTION (real_infinite_places k) (\u. &0),
                   RESTRICTION (complex_infinite_places k) (\u. if u = v then
                     Cx(&1) else Cx(&0)))] v * abs(Re(y2 v - x2 v)) +
                 B [(RESTRICTION (real_infinite_places k) (\u. &0),
                   RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                     else Cx(&0)))] v * abs(Im(y2 v - x2 v)))`,
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; ETA_AX] THEN
        ASM_SIMP_TAC[MESON[RESTRICTION_FIXPOINT]
         `!s (f:B->C). f IN EXTENSIONAL s ==> RESTRICTION s f = f`] THEN
        REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_LE_REFL];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`v:A->real`; `s:(A->real)->bool`] THEN
      REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
      MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
          real)->complex)->complex))`;
          `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`;
        `(RESTRICTION (real_infinite_places (k:A ring)) (\u. if u IN
          (s:(A->real)->bool) then (y1:(A->real)->real) u else x1 u),
             RESTRICTION (complex_infinite_places k) (\u. if u IN
               (s:(A->real)->bool) then (y2:(A->real)->complex) u else x2 u))`;
        `(RESTRICTION (real_infinite_places (k:A ring)) (\u. if u IN (v INSERT
          (s:(A->real)->bool)) then (y1:(A->real)->real) u else x1 u),
             RESTRICTION (complex_infinite_places k) (\u. if u IN (v INSERT
               (s:(A->real)->bool)) then (y2:(A->real)->complex) u else x2 u))`;
                 `v:A->real`] AU3E_MIXED_STEP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
           REAL_RING_CLAUSES;
                     COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                       IN_ELIM_THM;
                     IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
          REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
            REAL_RING_CLAUSES;
                     COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                       IN_ELIM_THM;
                     IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
          ASM_REWRITE_TAC[GSYM IN_UNION];
          X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT]];
        ALL_TAC] THEN
      REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
      SUBGOAL_THEN `(if v IN real_infinite_places k then (y1:(A->real)->real) v
        else ARB) -
                    (if v IN real_infinite_places k then x1 v else ARB) = y1 v -
                      x1 v /\
                    (if v IN complex_infinite_places k then
                      (y2:(A->real)->complex) v else ARB) -
                    (if v IN complex_infinite_places k then x2 v else ARB) = y2
                        v
                      - x2 v`
      (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SMT_TAC[NORM_ARITH
       `!a b c:real^2 p q. norm(c - b) <= p /\ norm(b - a) <= q
                           ==> norm(c - a) <= p + q`]) in
  (* copy of the local let AP_MIXED_COORD of FLT/adelicinversion.ml *)
  let AU3E_MIXED_COORD = prove
     (`!(k:A ring) g.
         number_field k /\ mixed_schwartz k g
         ==> ?b1 b2 b3.
               !x y. x IN ring_carrier(mixed_space_ring k) /\ y IN
                 ring_carrier(mixed_space_ring k)
                     ==> norm(g y - g x) <=
                         sum (real_infinite_places k UNION
                             complex_infinite_places
                           k)
                          (\v. b1 v * abs(FST y v - FST x v) +
                               b2 v * abs(Re(SND y v - SND x v)) +
                               b3 v * abs(Im(SND y v - SND x v)))`,
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      REWRITE_TAC[mixed_schwartz] THEN
      DISCH_THEN(X_CHOOSE_THEN
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
          real)->complex)->complex))` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
        FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                      REAL_COMPLEX_INFINITE_PLACES_SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `!l v. ?b. !x. x IN ring_carrier(mixed_space_ring k) /\
                        (v IN real_infinite_places k \/ v IN
                          complex_infinite_places k)
                        ==>
                         norm((d:((((A->real)->real)#((A->real)->complex))list->
                            ((A->real)->real)#((A->real)->complex)->complex)) l
                                x)
                              <= b`
      MP_TAC THENL
       [MAP_EVERY X_GEN_TAC [`l:(((A->real)->real)#((A->real)->complex))list`;
         `v:A->real`] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
          [`l:(((A->real)->real)#((A->real)->complex))list`; `0`; `v:A->real`])
            THEN
        REWRITE_TAC[real_pow; REAL_MUL_LID] THEN MESON_TAC[];
        REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC
         `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`)]
            THEN
      MAP_EVERY EXISTS_TAC
       [`\v:A->real.
         (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
           [(RESTRICTION (real_infinite_places k) (\u. if u = v then &1 else
               &0),
                     RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v`;
        `\v:A->real.
          (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
            [(RESTRICTION (real_infinite_places k) (\u. &0),
                     RESTRICTION (complex_infinite_places k) (\u. if u = v then
                       Cx(&1) else Cx(&0)))] v`;
        `\v:A->real.
          (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
            [(RESTRICTION (real_infinite_places k) (\u. &0),
                     RESTRICTION (complex_infinite_places k) (\u. if u = v then
                         ii
                       else Cx(&0)))] v`] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`x1:(A->real)->real`; `x2:(A->real)->complex`;
                           `y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                      IN_ELIM_THM;
                  IN_UNIV] THEN
      DISCH_THEN(MAP_EVERY (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM IN]) o
                 CONJUNCTS) THEN
      MP_TAC(ISPECL [`k:A ring`;
      `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
          real)->complex)->complex))`;
          `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`;
                     `x1:(A->real)->real`; `x2:(A->real)->complex`;
                     `y1:(A->real)->real`; `y2:(A->real)->complex`]
             AU3E_MIXED_COORD_INDUCT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC
       `real_infinite_places (k:A ring) UNION complex_infinite_places k`) THEN
      ASM_REWRITE_TAC[FINITE_UNION; SUBSET_REFL] THEN
      (SUBGOAL_THEN
        `(RESTRICTION (real_infinite_places (k:A ring))
           (\u. if u IN real_infinite_places k UNION complex_infinite_places k
                then (y1:(A->real)->real) u else x1 u),
          RESTRICTION (complex_infinite_places k)
           (\u. if u IN real_infinite_places k UNION complex_infinite_places k
                then (y2:(A->real)->complex) u else x2 u)) = (y1,y2)`
        (fun th -> REWRITE_TAC[th]) THEN
       REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
       MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
        `!(s:B->bool) (f:B->C) g.
           g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
           ==> RESTRICTION s f = g`) THEN
       ASM_SIMP_TAC[IN_UNION])) in
  (* copy of the local let AP_PROJ_CONT of FLT/adelicinversion.ml *)
  let AU3E_PROJ_CONT = prove
     (`!(s:K->bool) (top:A topology) v.
         ARB IN topspace top
         ==> continuous_map (product_topology s (\v. top),top) (\z. z v)`,
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `(v:K) IN s` THENL
       [MP_TAC(ISPECL [`(\v:K. top:A topology)`; `s:K->bool`; `v:K`]
          CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `(\z:K->A. ARB:A)` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
        REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
                    REWRITE_RULE[IN] IN_EXTENSIONAL] THEN
        ASM_MESON_TAC[IN]]) in
  (* copy of the local let AP_MIXED_CONTINUOUS of FLT/adelicinversion.ml *)
  let AU3E_MIXED_CONTINUOUS = prove
     (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex).
         number_field k /\ mixed_schwartz k g
         ==> continuous_map (mixed_space_topology k,euclidean) g`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP AU3E_MIXED_COORD) THEN
      DISCH_THEN(X_CHOOSE_THEN `b1:(A->real)->real`
       (X_CHOOSE_THEN `b2:(A->real)->real`
        (X_CHOOSE_THEN `b3:(A->real)->real` ASSUME_TAC))) THEN
      SUBGOAL_THEN
       `FINITE(real_infinite_places(k:A ring) UNION complex_infinite_places k)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES; FINITE_UNION;
                      REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!v:A->real. continuous_map (mixed_space_topology k,euclideanreal)
           (\y:((A->real)->real)#((A->real)->complex). FST y v)`
      ASSUME_TAC THENL
       [GEN_TAC THEN
        SUBGOAL_THEN `(\y:((A->real)->real)#((A->real)->complex). FST y v) =
                      (\z. z v) o FST` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `product_topology (real_infinite_places(k:A ring)) (\v. euclideanreal)`
           THEN
        REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_FST] THEN
        MATCH_MP_TAC AU3E_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL;
          IN_UNIV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!v:A->real. continuous_map (mixed_space_topology k,euclidean)
           (\y:((A->real)->real)#((A->real)->complex). SND y v)`
      ASSUME_TAC THENL
       [GEN_TAC THEN
        SUBGOAL_THEN `(\y:((A->real)->real)#((A->real)->complex). SND y v) =
                      (\z. z v) o SND` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `product_topology (complex_infinite_places(k:A ring))
            (\v. (euclidean:(complex)topology))` THEN
        REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_SND] THEN
        MATCH_MP_TAC AU3E_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEAN;
            IN_UNIV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!v:A->real x:((A->real)->real)#((A->real)->complex).
          continuous_map (mixed_space_topology k,euclideanreal)
            (\y. (SND y v - SND x v)$1) /\
          continuous_map (mixed_space_topology k,euclideanreal)
            (\y. (SND y v - SND x v)$2)`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN
        SUBGOAL_THEN `continuous_map (mixed_space_topology k,euclidean)
           (\y:((A->real)->real)#((A->real)->complex).
              SND y v - SND (x:((A->real)->real)#((A->real)->complex)) v)`
        MP_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
          ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
          ALL_TAC] THEN
        REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2]
            THEN
        MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!x:((A->real)->real)#((A->real)->complex).
          continuous_map (mixed_space_topology k,euclideanreal)
           (\y. sum (real_infinite_places k UNION complex_infinite_places k)
                 (\v. b1 v * abs(FST y v - FST x v) +
                      b2 v * abs(Re(SND y v - SND x v)) +
                      b3 v * abs(Im(SND y v - SND x v))))`
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[RE_DEF; IM_DEF]
            THEN
        REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC]
          THEN
      REWRITE_TAC[MBALL_EUCLIDEAN; IN_BALL; TOPSPACE_INFINITE_ADELE_MIXED_SPACE]
        THEN
      X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      EXISTS_TAC
       `{y | y IN ring_carrier(mixed_space_ring k) /\
             sum (real_infinite_places k UNION complex_infinite_places k)
                 (\v. b1 v * abs(FST y v - FST x v) +
                      b2 v * abs(Re(SND y v - SND
                        (x:((A->real)->real)#((A->real)->complex)) v)) +
                      b3 v * abs(Im(SND y v - SND x v))) < r}` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `x:((A->real)->real)#((A->real)->complex)`)
         THEN
        REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT;
                    TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
        SMT_TAC[];
        ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_REFL; COMPLEX_SUB_REFL; RE_CX;
          IM_CX;
                        REAL_ABS_NUM; REAL_MUL_RZERO; REAL_ADD_LID; SUM_0];
        REWRITE_TAC[IN_ELIM_THM; dist] THEN
        X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN STRIP_TAC THEN
        ONCE_REWRITE_TAC[NORM_SUB] THEN POP_ASSUM MP_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> b < r ==> a < r`) THEN
        ASM_SIMP_TAC[]]) in
  let AU3C_MIXED_POISSON_CONSTANT = prove
   (`!(k:A ring) (mu:(((A->real)->real)#((A->real)->complex))measure_space)
      (g:((A->real)->real)#((A->real)->complex)->complex)
      (J:A->bool) (w:num->A) (w':num->A)
      (t:((A->real)->real)#((A->real)->complex)).
       number_field k /\
       haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
           (mixed_space_topology k) mu /\
       mixed_schwartz k g /\
       fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==>
           (w:num->A) i IN J /\ (w':num->A) i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                       /\
       t IN ring_carrier (mixed_space_ring (k:A ring))
       ==> ?c. &0 < c /\
               c * measure_real_integral
                    (pushforward_measure
                        (\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION
            {j:num | j < extension_degree (subfield_generated k {},k) I}
                (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
            (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
                k {},k) I} ({}:num->bool))) mu)
                    (\x. product {j:num | j < extension_degree
                        (subfield_generated k {},k) I}
                           (\v. max (&0) (&1 - abs(FST x v)))) = &1 /\
               family_summable J
                   (\a. g(ring_add (mixed_space_ring (k:A ring)) t
                   (mixed_space_map (k:A ring) (infinite_adele_map k (a))))) /\
               family_sum J (\a. g(ring_add (mixed_space_ring (k:A ring)) t
                   (mixed_space_map (k:A ring) (infinite_adele_map k (a))))) =
               Cx c * family_sum {x | x IN ring_carrier (k:A ring) /\
          !y. y IN J
              ==> ?n. algebra_trace (subfield_generated k {},k) I
                        (ring_mul k x y) = ring_of_int k n} (\b.
                            measure_integral mu
          (\x. cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places (k:A ring))
                           (\v. FST x v * FST (mixed_space_map (k:A ring)
                               (infinite_adele_map k (b))) v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND x v * SND (mixed_space_map (k:A
                               ring) (infinite_adele_map k (b))) v))))) *
               g x) * cexp(Cx(&2 * pi) * ii *
            Cx(sum (real_infinite_places (k:A ring))
                 (\v. FST (t) v * FST (mixed_space_map (k:A ring)
                     (infinite_adele_map k (b))) v) +
               sum (complex_infinite_places k)
                 (\v. &2 * Re(SND (t) v * SND (mixed_space_map (k:A ring)
                     (infinite_adele_map k (b))) v)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < extension_degree (subfield_generated k {},k) I ==>
         (w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `J SUBSET ring_carrier(k:A ring)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `topspace(mixed_space_topology (k:A ring)) = ring_carrier
        (mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier (k:A ring) /\
          !y. y IN J
              ==> ?n. algebra_trace (subfield_generated k {},k) I
                        (ring_mul k x y) = ring_of_int k n} SUBSET ring_carrier
                            (k:A ring) /\
      IMAGE (\b. mixed_space_map (k:A ring) (infinite_adele_map k (b))) {x | x
          IN ring_carrier (k:A ring) /\
          !y. y IN J
              ==> ?n. algebra_trace (subfield_generated k {},k) I
                        (ring_mul k x y) = ring_of_int k n} =
      IMAGE (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
          extension_degree (subfield_generated k {},k) I} (\j. ring_mul
              (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                  k) (\v. FST x j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
        {x | x IN ring_carrier (mixed_shape_ring {j:num | j < extension_degree
            (subfield_generated k {},k) I} ({}:num->bool)) /\ (!j. j <
                extension_degree (subfield_generated k {},k) I ==>
                    integer(FST x j))}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SIMP_TAC[SUBSET; IN_ELIM_THM];
        MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`]
          AU3C_MIXED_DUAL_LATTICE) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
         (subfield_generated k {},k) I} (\j. ring_mul (mixed_space_ring
             (k:A ring)) (RESTRICTION (real_infinite_places k) (\v. RESTRICTION
                 {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k)
                         (\a. RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) t (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(RESTRICTION {j:num | j <
            extension_degree (subfield_generated k {},k) I} (\j.
                algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                    (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) t (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))) j))) (mixed_space_map
                   (k:A ring) (infinite_adele_map k (w j)))) = t`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`]
        AU3C_MIXED_BASIS_MAPS) THEN
      ASM_REWRITE_TAC[homeomorphic_maps] THEN
      DISCH_THEN(MP_TAC o SPEC `t:((A->real)->real)#((A->real)->complex)` o
                 CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[FST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (mixed_shape_topology {j:num | j < extension_degree
         (subfield_generated k {},k) I} ({}:num->bool),
                      (euclidean:complex topology)) (\x. g(ring_sum
                          (mixed_space_ring (k:A ring)) {j | j <
                              extension_degree (subfield_generated k {},k) I} (\j. ring_mul (mixed_space_ring (k:A
                                      ring)) (RESTRICTION (real_infinite_places
                                          k) (\v. FST (x) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST (x) j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      EXISTS_TAC `mixed_space_topology (k:A ring)` THEN
      ASM_SIMP_TAC[AU3E_MIXED_CONTINUOUS] THEN
      MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`]
        AU3C_MIXED_BASIS_MAPS) THEN
      ASM_REWRITE_TAC[homeomorphic_maps] THEN DISCH_THEN(ACCEPT_TAC o
          CONJUNCT1);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                   `mu:(((A->real)->real)#((A->real)->complex))measure_space`]
      AU3C_MIXED_BASIS_SHAPE_HAAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{j:num | j < extension_degree (subfield_generated (k:A ring)
        {},k) I}`;
                   `pushforward_measure
                       (\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
            (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
                k {},k) I} ({}:num->bool))) mu`]
      SHAPE_POISSON_CONSTANT_TENT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tent")))) THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
        {},k) I`; `w:num->A`; `w':num->A`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`]
      AU3C_MIXED_BASIS_DECAY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C0:real`) THEN
    SUBGOAL_THEN
     `!kappa:num->int.
        measure_integral (pushforward_measure
            (\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
            (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
                k {},k) I} ({}:num->bool))) mu)
         (\x. g(ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
             (subfield_generated k {},k) I} (\j. ring_mul
                 (mixed_space_ring (k:A ring)) (RESTRICTION
                     (real_infinite_places k) (\v. FST (x) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST (x) j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))) *
              cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum {j:num | j < extension_degree (subfield_generated k
                          {},k) I}
                           (\v. FST x v * real_of_int(kappa v)))))) =
        measure_integral mu
          (\x. cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places (k:A ring))
                           (\v. FST x v * FST (ring_sum (mixed_space_ring (k:A
                               ring)) {j | j < extension_degree
                                   (subfield_generated k {},k) I} (\j.
                                       ring_mul (mixed_space_ring (k:A ring))
                                           (RESTRICTION (real_infinite_places k)
                                               (\v. real_of_int(kappa j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(kappa j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))) v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND x v * SND (ring_sum
                               (mixed_space_ring (k:A ring)) {j | j <
                                   extension_degree (subfield_generated k
                                       {},k) I} (\j. ring_mul
                                           (mixed_space_ring (k:A ring))
                                               (RESTRICTION
                                                   (real_infinite_places k) (\v.
                                                       real_of_int(kappa j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(kappa j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))) v)))))
                *
               g x)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
        `g:((A->real)->real)#((A->real)->complex)->complex`;
        `\j:num. real_of_int((kappa:num->int) j)`;
        `ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
            (subfield_generated k {},k) I} (\j. ring_mul
                (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                    k) (\v. real_of_int((kappa:num->int) j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((kappa:num->int) j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w' j))))`] AU3C_MIXED_BASIS_FT) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!kappa:num->int.
        sum {j:num | j < extension_degree (subfield_generated k {},k) I}
            (\v. RESTRICTION {j:num | j < extension_degree (subfield_generated k
                {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring
                    k) (\a. RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) t (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))) v * real_of_int(kappa
                   v)) =
        sum (real_infinite_places (k:A ring))
                 (\v. FST (t) v * FST (ring_sum (mixed_space_ring (k:A ring)) {j
                     | j < extension_degree (subfield_generated k {},k)
                         I} (\j. ring_mul (mixed_space_ring (k:A ring))
                             (RESTRICTION (real_infinite_places k) (\v.
                                 real_of_int(kappa j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(kappa j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))) v) +
               sum (complex_infinite_places k)
                 (\v. &2 * Re(SND (t) v * SND (ring_sum (mixed_space_ring (k:A
                     ring)) {j | j < extension_degree (subfield_generated k
                         {},k) I} (\j. ring_mul (mixed_space_ring (k:A
                             ring)) (RESTRICTION (real_infinite_places k) (\v.
                                 real_of_int(kappa j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(kappa j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))) v))`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
        `t:((A->real)->real)#((A->real)->complex)`;
        `\j:num. real_of_int((kappa:num->int) j)`] AU3C_MIXED_BASIS_PHASE) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
                   `g:((A->real)->real)#((A->real)->complex)->complex`;
                   `J:A->bool`; `t:((A->real)->real)#((A->real)->complex)`]
      AU3C_DUAL_FT_USUMMABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
        {},k) I`; `w:num->A`; `w':num->A`; `{x | x IN ring_carrier (k:A
            ring) /\
          !y. y IN J
              ==> ?n. algebra_trace (subfield_generated k {},k) I
                        (ring_mul k x y) = ring_of_int k n}`;
                   `\z:((A->real)->real)#((A->real)->complex). measure_integral
                       mu
          (\x. cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places (k:A ring))
                           (\v. FST x v * FST (z) v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND x v * SND (z) v))))) *
               g x)`]
      AU3C_DUAL_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
        {},k) I`; `w:num->A`; `w':num->A`; `{x | x IN ring_carrier (k:A
            ring) /\
          !y. y IN J
              ==> ?n. algebra_trace (subfield_generated k {},k) I
                        (ring_mul k x y) = ring_of_int k n}`;
                   `\z:((A->real)->real)#((A->real)->complex). measure_integral
                       mu
          (\x. cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places (k:A ring))
                           (\v. FST x v * FST (z) v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND x v * SND (z) v))))) *
               g x) * cexp(Cx(&2 * pi) * ii *
            Cx(sum (real_infinite_places (k:A ring))
                 (\v. FST (t) v * FST (z) v) +
               sum (complex_infinite_places k)
                 (\v. &2 * Re(SND (t) v * SND (z) v))))`]
      AU3C_DUAL_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                   `\z:((A->real)->real)#((A->real)->complex). g(ring_add
                       (mixed_space_ring (k:A ring)) t z):complex`]
      AU3C_LATTICE_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
        {},k) I`; `w:num->A`] AU3C_MIXED_BASIS_SHIFT) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FST] THEN DISCH_TAC THEN
    REMOVE_THEN "tent" (MP_TAC o SPECL
     [`\x:(num->real)#(num->complex). g(ring_sum (mixed_space_ring (k:A ring))
         {j | j < extension_degree (subfield_generated k {},k) I} (\j.
             ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                 (real_infinite_places k) (\v. FST (x) j),
        RESTRICTION (complex_infinite_places k) (\v. Cx(FST (x) j)))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w
                j))))):complex`; `C0:real`; `RESTRICTION {j:num | j <
                    extension_degree (subfield_generated k {},k) I} (\j.
                        algebra_trace(real_ring,mixed_space_ring k) (\a.
                            RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) t (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j)))))`]) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN ACCEPT_TAC) in
  let AU3V_TENT_ENUM_INFSUM = prove
   (`!(rpl:num->bool) (E:num->num->int) (K0:num->bool) (y:num->real).
       FINITE rpl /\ IMAGE E K0 = cartesian_product rpl (\v:num. (:int)) /\
       (!i j. i IN K0 /\ j IN K0 /\ E i = E j ==> i = j)
       ==> real_summable K0
             (\i. product rpl (\v. max (&0) (&1 - abs(y v - real_of_int(E i
                 v))))) /\
           real_infsum K0
             (\i. product rpl (\v. max (&0) (&1 - abs(y v - real_of_int(E i
                 v))))) =
           &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i IN K0 ==> (E:num->num->int) i IN cartesian_product rpl (\v:num.
         (:int))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (E:num->num->int) K0 = cartesian_product rpl (\v:num.
         (:int))` THEN
      SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rpl:num->bool`; `y:num->real`] AU3_TENT_PARTITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(num->int)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n:num->int. n IN cartesian_product rpl (\v:num. (:int)) /\ ~(n IN P)
           ==> product rpl (\v. max (&0) (&1 - abs(y v - real_of_int(n v)))) =
               &0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `sum P (\n:num->int. product rpl
                 (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) = &1 /\
        sum ((n:num->int) INSERT P) (\n:num->int. product rpl
                 (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) = &1`
      MP_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET; SUBSET_REFL] THEN
            SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[MATCH_MP (CONJUNCT2 SUM_CLAUSES)
                   (ASSUME `FINITE (P:(num->int)->bool)`)] THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `f = \i. product rpl
                (\v. max (&0) (&1 - abs(y v - real_of_int((E:num->num->int) i
                    v))))` THEN
    ABBREV_TAC `S = {i | i IN K0 /\ (E:num->num->int) i IN P}` THEN
    SUBGOAL_THEN `FINITE (S:num->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (E:num->num->int) S = P` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN
      UNDISCH_TAC `P SUBSET cartesian_product rpl (\v:num. (:int))` THEN
      UNDISCH_TAC `IMAGE (E:num->num->int) K0 = cartesian_product rpl (\v:num.
          (:int))` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `((f:num->real) real_sums &1) K0` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SUMS_EQ THEN
      EXISTS_TAC `\i. if i IN S then (f:num->real) i else &0` THEN CONJ_TAC
          THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN EXPAND_TAC "f" THEN BETA_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          UNDISCH_TAC `~((i:num) IN S)` THEN EXPAND_TAC "S" THEN
          ASM_REWRITE_TAC[IN_ELIM_THM]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\i. if i IN S then (f:num->real) i else &0`;
          `S:num->bool`;
                     `K0:num->bool`] REAL_SERIES_FINITE_SUPPORT) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_INTER]; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_INTER] THEN BETA_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(i:num) IN S` THEN EXPAND_TAC "S" THEN
            SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN `S INTER K0 = (S:num->bool)` SUBST1_TAC THENL
       [EXPAND_TAC "S" THEN SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      TRANS_TAC EQ_TRANS `sum S (f:num->real)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `sum (IMAGE (E:num->num->int) S)
            (\n. product rpl (\v. max (&0) (&1 - abs(y v - real_of_int(n v)))))`
                THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
        ANTS_TAC THENL
         [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
          UNDISCH_TAC `!i j. i IN K0 /\ j IN K0 /\ (E:num->num->int) i = E j ==>
              i = j` THEN
          MESON_TAC[];
          ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[o_DEF] THEN
        BETA_TAC THEN REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[SUBSET_REFL]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[real_summable] THEN EXISTS_TAC `&1:real` THEN
         ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN ASM_REWRITE_TAC[]]) in
  let AU3C_MIXED_HAAR_FACTS = prove
   (`!(k:A ring) (mu:(((A->real)->real)#((A->real)->complex))measure_space).
       haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
           (mixed_space_topology k) mu
       ==> measure_carrier mu = ring_carrier (mixed_space_ring (k:A ring)) /\
           (!s. borel_in (mixed_space_topology k) s ==> s IN measure_sets mu) /\
           group_action (ring_additive_group (mixed_space_ring (k:A ring)))
               (measure_carrier mu) (ring_add (mixed_space_ring (k:A ring))) /\
           (!z. z IN group_carrier(ring_additive_group (mixed_space_ring (k:A
               ring)))
                ==> pushforward_measure (ring_add (mixed_space_ring (k:A ring))
                    z) (measure_carrier mu) mu =
                    mu) /\
           left_invariant_measure (ring_additive_group (mixed_space_ring (k:A
               ring))) mu`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure; radon_measure; left_invariant_measure] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace(mixed_space_topology (k:A ring)) = ring_carrier
        (mixed_space_ring (k:A ring))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `ring_additive_group (mixed_space_ring (k:A ring))`
        GROUP_ACTION_GROUP_TRANSLATION) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP]) in
  let AU3V_FD_EXACT_COVER = prove
   (`!(G:B group) (L:B->bool) (m:B measure_space) (D:B->bool).
       left_invariant_measure G m /\ L subgroup_of G /\
       fundamental_domain L (group_mul G) m D
       ==> ?D1. fundamental_domain L (group_mul G) m D1 /\
                (D IN measure_finite m <=> D1 IN measure_finite m) /\
                measure_value m D = measure_value m D1 /\
                !(R:num->B) (K0:num->bool).
                  (!z. z IN L ==> ?i. i IN K0 /\ R i = z) /\
                  (!i. i IN K0 ==> R i IN L)
                  ==> UNIONS {IMAGE (group_mul G (group_inv G (R i))) D1 | i IN
                      K0} =
                      group_carrier G`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `L:B->bool`; `m:B measure_space`; `D:B->bool`]
      FUNDAMENTAL_DOMAIN_EXACT_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D1:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "cov") STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `D1:B->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(D1:B->bool) IN measure_sets m /\ (D:B->bool) IN measure_sets
        m`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `D1:B->bool`; `D:B->bool`;
                   `D1 DIFF D:B->bool`] MEASURE_NULL_DIFF_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(D:B->bool) SUBSET D1` THEN SET_TAC[];
        MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN ASM_REWRITE_TAC[]];
      STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `measure_carrier (m:B measure_space) = group_carrier G`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`R:num->B`; `K0:num->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "surj") (LABEL_TAC "inL")) THEN
    REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) MP_TAC)) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[]
          THEN
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_INV THEN ASM_SMT_TAC[subgroup_of; SUBSET];
        ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]];
      DISCH_TAC THEN
      REMOVE_THEN "cov" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(z:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      REMOVE_THEN "surj" (MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `IMAGE (group_mul G (group_inv G ((R:num->B) i))) D1` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_mul G (z:B) x` THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
            GROUP_MUL_LID]]]) in
  let AU3C_MIXED_TENT_PULLBACK = prove
   (`!(k:A ring) J (w:num->A) (w':num->A)
      (mu:(((A->real)->real)#((A->real)->complex))measure_space).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==>
           (w:num->A) i IN J /\ (w':num->A) i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                       /\
       haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
           (mixed_space_topology k) mu
       ==> measure_real_integrable mu
             (\z. product {j:num | j < extension_degree (subfield_generated k
                 {},k) I}
                    (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j <
                        extension_degree (subfield_generated k {},k) I}
                           (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                               RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))) v)))) /\
           measure_real_integral mu
             (\z. product {j:num | j < extension_degree (subfield_generated k
                 {},k) I}
                    (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j <
                        extension_degree (subfield_generated k {},k) I}
                           (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                               RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))) v)))) =
           measure_real_integral (pushforward_measure
               (\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
            (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
                k {},k) I} ({}:num->bool))) mu)
             (\x. product {j:num | j < extension_degree (subfield_generated k
                 {},k) I} (\v. max (&0) (&1 - abs(FST x v))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `mu:(((A->real)->real)#((A->real)->complex))measure_space`]
      AU3C_MIXED_HAAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                   `mu:(((A->real)->real)#((A->real)->complex))measure_space`]
      AU3C_MIXED_BASIS_SHAPE_HAAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{j:num | j < extension_degree (subfield_generated (k:A ring)
        {},k) I}`;
                   `pushforward_measure
                       (\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
            (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
                k {},k) I} ({}:num->bool))) mu`;
                   `\x:(num->real)#(num->complex). Cx(&1)`; `\v:num. &0:int`]
      AU3_TENTN_INT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN;
                    IN_UNIV] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP AU3_CX_REAL_INTEGRABLE) THEN
    MP_TAC(ISPECL [`(\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))`;
            `ring_carrier(mixed_shape_ring {j:num | j < extension_degree
                (subfield_generated (k:A ring) {},k) I}
                    ({}:num->bool))`;
                   `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
                   `\x:(num->real)#(num->complex).
                      product {j:num | j < extension_degree (subfield_generated
                          (k:A ring) {},k) I} (\v. max (&0) (&1 -
                              abs(FST x v)))`]
      MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`]
        AU3C_MIXED_BASIS_MAPS) THEN
      ASM_REWRITE_TAC[homeomorphic_maps] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[continuous_map; TOPSPACE_MIXED_SHAPE;
          MIXED_SPACE_TOPOLOGY_SHAPE;
                  GSYM MIXED_SPACE_RING_SHAPE] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[FST]
        THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[GSYM th])
                               (fun th -> REWRITE_TAC[GSYM th])) THEN
    ASM_REWRITE_TAC[]) in
  let AU3V_ZINT_COUNTABLE = prove
   (`!n:num. COUNTABLE (cartesian_product {j:num | j < n} (\v:num. (:int)))`,
    GEN_TAC THEN REWRITE_TAC[COUNTABLE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    REWRITE_TAC[INT_COUNTABLE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{j:num | j < n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]) in
  let AU3C_MIXED_Y_PHI = prove
   (`!(k:A ring) (n:num) (w:num->A) (c:num->int).
       number_field k /\ (!i. i < n ==> w i IN ring_carrier k)
       ==> mixed_space_map (k:A ring) (infinite_adele_map k (ring_sum k {i | i <
           n} (\i. ring_mul k (ring_of_int k (c i)) (w i)))) =
           ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
             (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                 (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
         infinite_adele_map (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(mixed_space_ring (k:A ring))`;
                   `mixed_space_map k o infinite_adele_map (k:A ring)`;
                   `{i:num | i < n}`; `\i:num. ring_of_int (k:A ring) (c i)`;
                   `w:num->A`] RING_HOMOMORPHISM_SUM_MUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT] THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ASSUME `ring_homomorphism(k,(mixed_space_ring (k:A ring)))
                (mixed_space_map k o infinite_adele_map (k:A ring))`)) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
      (ISPEC `k:A ring` AU3C_EMB_HOM)) THEN
    REWRITE_TAC[REAL_RING_OF_INT; o_THM] THEN
    REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
    REWRITE_TAC[o_THM]) in
  let AU3C_MIXED_LATTICE_ENUM = prove
   (`!(k:A ring) (J:A->bool) (w:num->A) (w':num->A).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==>
           (w:num->A) i IN J /\ (w':num->A) i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
       ==> ?(E:num->num->int) (K0:num->bool).
             IMAGE E K0 = cartesian_product {j:num | j < extension_degree
                 (subfield_generated k {},k) I} (\v:num. (:int)) /\
             (!i j. i IN K0 /\ j IN K0 /\ E i = E j ==> i = j) /\
             (!i. i IN K0 ==> ring_sum (mixed_space_ring (k:A ring)) {j | j <
                 extension_degree (subfield_generated k {},k) I} (\j.
                     ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                         (real_infinite_places k) (\v. real_of_int(E i j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))) IN IMAGE
                (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a))) J)
                    /\
             (!z. z IN IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map
                 k (a))) J ==> ?!i. i IN K0 /\ ring_sum (mixed_space_ring (k:A
                     ring)) {j | j < extension_degree (subfield_generated k
                         {},k) I} (\j. ring_mul (mixed_space_ring (k:A
                             ring)) (RESTRICTION (real_infinite_places k) (\v.
                                 real_of_int(E i j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))) = z) /\
             (!i x j. i IN K0 /\ x IN ring_carrier (mixed_space_ring (k:A ring))
                 /\ j < extension_degree (subfield_generated k {},k) I
                      ==> algebra_trace(real_ring,mixed_space_ring k) (\a.
                          RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
               (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                   (mixed_space_ring (k:A ring)) {j | j < extension_degree
                       (subfield_generated k {},k) I} (\j. ring_mul
                           (mixed_space_ring (k:A ring)) (RESTRICTION
                               (real_infinite_places k) (\v. real_of_int(E i
                                   j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))) x)
                                    (mixed_space_map (k:A ring)
                                        (infinite_adele_map k (w' j)))) =
                          algebra_trace(real_ring,mixed_space_ring k) (\a.
                              RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) x (mixed_space_map (k:A ring)
               (infinite_adele_map k (w' j)))) - real_of_int(E i j))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `J SUBSET ring_carrier(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[fractional_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
         ==> (w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < extension_degree (subfield_generated (k:A ring)
        {},k) I ==> (w:num->A) i IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> mixed_space_map (k:A ring)
        (infinite_adele_map k (a)) IN ring_carrier (mixed_space_ring (k:A
            ring))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_homomorphism(k,(mixed_space_ring (k:A ring))) (mixed_space_map k o
           infinite_adele_map (k:A ring))`
      MP_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
        REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                    RING_HOMOMORPHISM_MIXED_SPACE_MAP];
        DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
            THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:num->int) j. j < extension_degree (subfield_generated (k:A ring)
         {},k) I
         ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
             (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_sum (mixed_space_ring (k:A ring))
               {j | j < extension_degree (subfield_generated k {},k) I}
                   (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                       (real_infinite_places k) (\v. real_of_int(c j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))
                (mixed_space_map (k:A ring) (infinite_adele_map k ((w':num->A)
                    j)))) = real_of_int(c j)`
    (LABEL_TAC "co") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `extension_degree (subfield_generated
          (k:A ring) {},k) I`; `w:num->A`; `w':num->A`;
                       `\j:num. real_of_int((c:num->int) j)`; `j:num`]
        AU3C_MIXED_COORD)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPEC `cartesian_product {j:num | j < extension_degree
        (subfield_generated (k:A ring) {},k) I} (\v:num. (:int))`
      COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET) THEN
    REWRITE_TAC[AU3V_ZINT_COUNTABLE] THEN
    DISCH_THEN(X_CHOOSE_THEN `E:num->num->int`
      (X_CHOOSE_THEN `K0:num->bool` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`E:num->num->int`; `K0:num->bool`] THEN
    SUBGOAL_THEN
     `!i1 i2. i1 IN K0 /\ i2 IN K0 /\ ring_sum (mixed_space_ring (k:A ring)) {j
         | j < extension_degree (subfield_generated k {},k) I} (\j.
             ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                 (real_infinite_places k) (\v. real_of_int((E:num->num->int) i1
                     j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i1 j)))) (mixed_space_map (k:A
                ring) (infinite_adele_map k (w j)))) = ring_sum
                    (mixed_space_ring (k:A ring)) {j | j < extension_degree
                        (subfield_generated k {},k) I} (\j. ring_mul
                            (mixed_space_ring (k:A ring)) (RESTRICTION
                                (real_infinite_places k) (\v. real_of_int(E i2
                                    j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i2 j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))
              ==> i1 = i2`
    (LABEL_TAC "yinj") THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
         THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
      ASM_CASES_TAC `j < extension_degree (subfield_generated (k:A ring) {},k) I` THENL
       [USE_THEN "co" (MP_TAC o SPECL [`(E:num->num->int) i1`; `j:num`]) THEN
        USE_THEN "co" (MP_TAC o SPECL [`(E:num->num->int) i2`; `j:num`]) THEN
        REWRITE_TAC[ASSUME `j < extension_degree (subfield_generated (k:A ring)
            {},k) I`] THEN
        FIRST_ASSUM(fun th -> if is_eq(concl th) &&
            type_of(lhs(concl th)) = `:((A->real)->real)#((A->real)->complex)`
          then REWRITE_TAC[th] else NO_TAC) THEN
        REWRITE_TAC[int_eq] THEN
        DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
          ACCEPT_TAC(TRANS (SYM th2)
            (TRANS (ALPHA (lhs(concl th2)) (lhs(concl th1))) th1))));
        SUBGOAL_THEN
         `(E:num->num->int) i1 IN cartesian_product {j:num | j <
             extension_degree (subfield_generated (k:A ring) {},k) I}
                 (\v:num. (:int)) /\
          E i2 IN cartesian_product {j:num | j < extension_degree
              (subfield_generated (k:A ring) {},k) I} (\v:num. (:int))`
        MP_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
        DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `j:num` o CONJUNCT1)) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A
          ring) {},k) I`; `w:num->A`; `(E:num->num->int) i`]
        AU3C_MIXED_Y_PHI) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        try rhs(concl th) = `J:A->bool` with Failure _ -> false)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_sum k {p | p < extension_degree (subfield_generated (k:A
          ring) {},k) I}
                    (\p. ring_mul k (ring_of_int k ((E:num->num->int) i p))
                                  ((w:num->A) p))` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
      EXISTS_TAC `(E:num->num->int) i` THEN REWRITE_TAC[];
      X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        try rhs(concl th) = `J:A->bool` with Failure _ -> false)) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `c:num->int` SUBST1_TAC))) THEN
      MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A
          ring) {},k) I`; `w:num->A`; `c:num->int`]
        AU3C_MIXED_Y_PHI) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `RESTRICTION {j:num | j < extension_degree (subfield_generated (k:A ring)
           {},k) I} (c:num->int) IN IMAGE (E:num->num->int) K0`
      MP_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          try rhs(concl th) = `IMAGE (E:num->num->int) K0` with Failure _ ->
              false)) THEN
        REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `i0:num`
        (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `i0:num` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION];
        MAP_EVERY X_GEN_TAC [`i1:num`; `i2:num`] THEN STRIP_TAC THEN
        USE_THEN "yinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC
       [`i:num`; `x:((A->real)->real)#((A->real)->complex)`; `j:num`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `mixed_space_map (k:A ring) (infinite_adele_map k
          ((w':num->A) j)) IN ring_carrier (mixed_space_ring (k:A ring))`
              ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A
           ring)) (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
               (mixed_space_ring (k:A ring)) {j | j < extension_degree
                   (subfield_generated k {},k) I} (\j. ring_mul
                       (mixed_space_ring (k:A ring)) (RESTRICTION
                           (real_infinite_places k) (\v.
                               real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j)))))) x)
                  (mixed_space_map (k:A ring) (infinite_adele_map k ((w':num->A)
                      j))) =
        ring_add (mixed_space_ring (k:A ring)) (ring_neg (mixed_space_ring (k:A
            ring)) (ring_mul (mixed_space_ring (k:A ring)) (ring_sum
                (mixed_space_ring (k:A ring)) {j | j < extension_degree
                    (subfield_generated k {},k) I} (\j. ring_mul
                        (mixed_space_ring (k:A ring)) (RESTRICTION
                            (real_infinite_places k) (\v. real_of_int(E i j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))
                (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
                    (ring_mul (mixed_space_ring (k:A ring)) x (mixed_space_map
                        (k:A ring) (infinite_adele_map k (w' j))))`
      SUBST1_TAC THENL
       [SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL_LNEG; RING_NEG; RING_SUM;
                 ASSUME `(x:((A->real)->real)#((A->real)->complex)) IN
                         ring_carrier (mixed_space_ring (k:A ring))`;
                 ASSUME `mixed_space_map (k:A ring) (infinite_adele_map k
                     ((w':num->A) j)) IN ring_carrier (mixed_space_ring (k:A
                         ring))`];
        ALL_TAC] THEN
      SIMP_TAC[ALGEBRA_TRACE_ADD; ALGEBRA_TRACE_NEG; AU3C_EMB_HOM; RING_NEG;
               RING_MUL; RING_SUM;
               ASSUME `(x:((A->real)->real)#((A->real)->complex)) IN
                       ring_carrier (mixed_space_ring (k:A ring))`;
               ASSUME `mixed_space_map (k:A ring) (infinite_adele_map k
                   ((w':num->A) j)) IN ring_carrier (mixed_space_ring (k:A
                       ring))`] THEN
      REWRITE_TAC[REAL_RING_CLAUSES] THEN
      USE_THEN "co" (fun th -> SIMP_TAC[th; ASSUME `j < extension_degree
          (subfield_generated (k:A ring) {},k) I`]) THEN
      REAL_ARITH_TAC]) in
  let AU3V_RESTRICT_ONE_INTEGRAL = prove
   (`!(m:A measure_space) (s:A->bool) (g:A->real).
       s IN measure_sets m /\ (!x. x IN s ==> g x = &1) /\
       measure_real_integrable (restrict_measure m s) g
       ==> s IN measure_finite m /\
           measure_real_integral (restrict_measure m s) g = measure_value m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `g:A->real`]
      MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
      `\x:A. if x IN s then (g:A->real) x else &0`;
      `\x:A. if x IN s then &1 else (&0:real)`] MEASURE_REAL_INTEGRAL_EQ_ON))
          THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:A. if x IN s then &1 else &0)`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[measure_real_integrable] THEN
    DISCH_THEN(MP_TAC o SPEC `&1 / &2` o CONJUNCT1 o CONJUNCT2) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBGOAL_THEN
     `{x:A | x IN measure_carrier m /\ &1 / &2 < abs(if x IN s then &1 else &0)}
         = s`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; SUBSET] THEN DISCH_TAC THEN
      X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_ABS_NUM] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_MESON_TAC[];
      REWRITE_TAC[] THEN DISCH_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST; REAL_MUL_LID]) in
  let AU3C_MIXED_TENT_TRANSLATES = prove
   (`!(k:A ring) (w:num->A) (w':num->A) (E:num->num->int) (K0:num->bool)
      (x:((A->real)->real)#((A->real)->complex)).
       IMAGE E K0 = cartesian_product {j:num | j < extension_degree
           (subfield_generated k {},k) I} (\v:num. (:int)) /\
       (!i j. i IN K0 /\ j IN K0 /\ E i = E j ==> i = j) /\
       (!i x j. i IN K0 /\ x IN ring_carrier (mixed_space_ring (k:A ring)) /\ j
           < extension_degree (subfield_generated k {},k) I
                ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                    (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
               (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                   (mixed_space_ring (k:A ring)) {j | j < extension_degree
                       (subfield_generated k {},k) I} (\j. ring_mul
                           (mixed_space_ring (k:A ring)) (RESTRICTION
                               (real_infinite_places k) (\v. real_of_int(E i
                                   j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))) x)
                              (mixed_space_map (k:A ring) (infinite_adele_map k
                                  (w' j)))) =
                    algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                        (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) x (mixed_space_map (k:A ring)
               (infinite_adele_map k (w' j)))) - real_of_int(E i j)) /\
       x IN ring_carrier (mixed_space_ring (k:A ring))
       ==> real_summable K0 (\i. product {j:num | j < extension_degree
           (subfield_generated (k:A ring) {},k) I}
          (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j < extension_degree
              (subfield_generated (k:A ring) {},k) I}
             (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                 (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
               (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                   (mixed_space_ring (k:A ring)) {j | j < extension_degree
                       (subfield_generated k {},k) I} (\j. ring_mul
                           (mixed_space_ring (k:A ring)) (RESTRICTION
                               (real_infinite_places k) (\v.
                                   real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j))))))
                    (x:((A->real)->real)#((A->real)->complex)))
                             (mixed_space_map (k:A ring) (infinite_adele_map k
                                 ((w':num->A) j))))) v)))) /\
           real_infsum K0 (\i. product {j:num | j < extension_degree
               (subfield_generated (k:A ring) {},k) I}
          (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j < extension_degree
              (subfield_generated (k:A ring) {},k) I}
             (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                 (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
               (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                   (mixed_space_ring (k:A ring)) {j | j < extension_degree
                       (subfield_generated k {},k) I} (\j. ring_mul
                           (mixed_space_ring (k:A ring)) (RESTRICTION
                               (real_infinite_places k) (\v.
                                   real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j))))))
                    (x:((A->real)->real)#((A->real)->complex)))
                             (mixed_space_map (k:A ring) (infinite_adele_map k
                                 ((w':num->A) j))))) v)))) = &1`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "tr") ASSUME_TAC))) THEN
    MP_TAC(BETA_RULE(ISPECL [`{j:num | j < extension_degree (subfield_generated
        (k:A ring) {},k) I}`; `E:num->num->int`; `K0:num->bool`;
       `\v:num. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
           (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring))
               (x:((A->real)->real)#((A->real)->complex)) (mixed_space_map (k:A
                   ring) (infinite_adele_map k ((w':num->A) v))))`]
       AU3V_TENT_ENUM_INFSUM)) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i. i IN K0 ==> (\i. product {j:num | j < extension_degree
        (subfield_generated (k:A ring) {},k) I}
          (\v. max (&0) (&1 - abs(algebra_trace(real_ring,mixed_space_ring k)
              (\a. RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring))
               (x:((A->real)->real)#((A->real)->complex)) (mixed_space_map (k:A
                   ring) (infinite_adele_map k ((w':num->A) v)))) -
                                   real_of_int((E:num->num->int) i v))))) i =
                                       (\i. product {j:num | j <
                                           extension_degree (subfield_generated
                                               (k:A ring) {},k) I}
          (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j < extension_degree
              (subfield_generated (k:A ring) {},k) I}
             (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                 (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
               (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                   (mixed_space_ring (k:A ring)) {j | j < extension_degree
                       (subfield_generated k {},k) I} (\j. ring_mul
                           (mixed_space_ring (k:A ring)) (RESTRICTION
                               (real_infinite_places k) (\v.
                                   real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j))))))
                    (x:((A->real)->real)#((A->real)->complex)))
                             (mixed_space_map (k:A ring) (infinite_adele_map k
                                 ((w':num->A) j))))) v)))) i` (LABEL_TAC "eq")
                                     THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC PRODUCT_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "tr" (fun th -> SIMP_TAC[RESTRICTION; IN_ELIM_THM; th;
        ASSUME `(i:num) IN K0`; ASSUME
            `(x:((A->real)->real)#((A->real)->complex)) IN ring_carrier
                (mixed_space_ring (k:A ring))`;
        ASSUME `v < extension_degree (subfield_generated (k:A ring) {},k) I`]);
      ALL_TAC] THEN
    SUBGOAL_THEN `real_summable K0 (\i. product {j:num | j < extension_degree
        (subfield_generated (k:A ring) {},k) I}
          (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j < extension_degree
              (subfield_generated (k:A ring) {},k) I}
             (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                 (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
               (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                   (mixed_space_ring (k:A ring)) {j | j < extension_degree
                       (subfield_generated k {},k) I} (\j. ring_mul
                           (mixed_space_ring (k:A ring)) (RESTRICTION
                               (real_infinite_places k) (\v.
                                   real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j))))))
                    (x:((A->real)->real)#((A->real)->complex)))
                             (mixed_space_map (k:A ring) (infinite_adele_map k
                                 ((w':num->A) j))))) v))))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_EQ THEN EXISTS_TAC `(\i. product {j:num | j <
         extension_degree (subfield_generated (k:A ring) {},k) I}
          (\v. max (&0) (&1 - abs(algebra_trace(real_ring,mixed_space_ring k)
              (\a. RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring))
               (x:((A->real)->real)#((A->real)->complex)) (mixed_space_map (k:A
                   ring) (infinite_adele_map k ((w':num->A) v)))) -
                                   real_of_int((E:num->num->int) i v)))))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        BETA_TAC THEN USE_THEN "eq" (fun th -> ACCEPT_TAC(BETA_RULE(MP
          (SPEC `i:num` th) (ASSUME `(i:num) IN K0`))));
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `real_infsum K0 (\i. product {j:num | j <
        extension_degree (subfield_generated (k:A ring) {},k) I}
          (\v. max (&0) (&1 - abs(algebra_trace(real_ring,mixed_space_ring k)
              (\a. RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring))
               (x:((A->real)->real)#((A->real)->complex)) (mixed_space_map (k:A
                   ring) (infinite_adele_map k ((w':num->A) v)))) -
                                   real_of_int((E:num->num->int) i v)))))` THEN
                                       CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INFSUM_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN USE_THEN "eq" (fun th -> ACCEPT_TAC(SYM(BETA_RULE(MP
        (SPEC `i:num` th) (ASSUME `(i:num) IN K0`)))));
      FIRST_ASSUM ACCEPT_TAC]) in
  let AU3C_MIXED_IDEAL_SUBGROUP = prove
   (`!(k:A ring) (J:A->bool).
       number_field k /\ fractional_ideal (ring_of_integers k,k) I J
       ==> IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a))) J
           subgroup_of ring_additive_group (mixed_space_ring (k:A ring))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a))) J =
      IMAGE (mixed_space_map k o infinite_adele_map (k:A ring)) J`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_additive_group(k:A ring)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
      ASM_MESON_TAC[FRACTIONAL_IDEAL_IMP_SUBSET; IN_FRACTIONAL_IDEAL_0;
                    IN_FRACTIONAL_IDEAL_NEG; IN_FRACTIONAL_IDEAL_ADD]]) in
  let AU3V_RING_NEG_ADD_SING = prove
   (`!(r:A ring) y z.
       y IN ring_carrier r /\ z IN ring_carrier r
       ==> (ring_add r (ring_neg r y) z IN {ring_0 r} <=> y = z)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
    SUBGOAL_THEN `ring_add r (ring_neg r y) z = ring_sub r z (y:A)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC RING_ADD_SYM THEN
      ASM_SIMP_TAC[RING_NEG];
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN MESON_TAC[]]) in
  let AU3C_MIXED_COVOLUME = prove
   (`!(k:A ring) (mu:(((A->real)->real)#((A->real)->complex))measure_space)
       (J:A->bool) (D:((A->real)->real)#((A->real)->complex)->bool) (w:num->A)
           (w':num->A).
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
                    (mixed_space_topology k) mu /\
       fractional_ideal (ring_of_integers k,k) I J /\
       fundamental_domain (IMAGE (\a. mixed_space_map (k:A ring)
           (infinite_adele_map k (a))) J) (ring_add(mixed_space_ring k)) mu D /\
       (!i. i < extension_degree (subfield_generated k {},k) I ==>
           (w:num->A) i IN J /\ (w':num->A) i IN ring_carrier k) /\
       {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
           I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
        c IN (:num->int)} = J /\
       (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
           extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                   (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
       ==> measure_value mu D =
           measure_real_integral (pushforward_measure
               (\z:((A->real)->real)#((A->real)->complex).
        RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I} (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                RESTRICTION (real_infinite_places k) (\v. a),
       RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
           (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
               (infinite_adele_map k ((w':num->A) j))))),
        RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
            (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
                k {},k) I} ({}:num->bool))) mu)
             (\x. product {j:num | j < extension_degree (subfield_generated k
                 {},k) I} (\v. max (&0) (&1 - abs(FST x v))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP] o
      MATCH_MP AU3C_MIXED_HAAR_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`] AU3C_MIXED_IDEAL_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k
        (a))) (J:A->bool) SUBSET ring_carrier (mixed_space_ring (k:A ring))`
            (LABEL_TAC "Lc") THENL
     [UNDISCH_TAC `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k
         (a))) (J:A->bool) subgroup_of ring_additive_group (mixed_space_ring
             (k:A ring))` THEN
      SIMP_TAC[subgroup_of; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`]
      AU3C_MIXED_TENT_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
      ABBREV_TAC(mk_eq(`uu:((A->real)->real)#((A->real)->complex)->real`,
          rand(concl(CONJUNCT1 th))))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uint") (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`]
      AU3C_MIXED_LATTICE_ENUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `E:num->num->int` (X_CHOOSE_THEN `K0:num->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "im") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
        (CONJUNCTS_THEN2 (LABEL_TAC "inL") (CONJUNCTS_THEN2 (LABEL_TAC "uniq")
          (LABEL_TAC "tr"))))))) THEN
    MP_TAC(ISPECL [`ring_additive_group(mixed_space_ring(k:A ring))`; `IMAGE
        (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a)))
            (J:A->bool)`;
                   `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
                       `D:((A->real)->real)#((A->real)->complex)->bool`]
                           AU3V_FD_EXACT_COVER) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `D1:((A->real)->real)#((A->real)->complex)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC
        (MP_TAC o SPECL [`\i. ring_sum (mixed_space_ring (k:A ring)) {j | j <
            extension_degree (subfield_generated k {},k) I} (\j.
                ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                    (real_infinite_places k) (\v. real_of_int((E:num->num->int)
                        i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j))))`; `K0:num->bool`]))))) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
        USE_THEN "uniq" (fun th -> MP_TAC(MP (SPEC
            `z:((A->real)->real)#((A->real)->complex)` th)
          (ASSUME `(z:((A->real)->real)#((A->real)->complex)) IN IMAGE (\a.
              mixed_space_map (k:A ring) (infinite_adele_map k (a)))
                  (J:A->bool)`))) THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
        USE_THEN "inL" ACCEPT_TAC];
      DISCH_THEN(LABEL_TAC "cov" o BETA_RULE)] THEN
    SUBGOAL_THEN `(D1:((A->real)->real)#((A->real)->complex)->bool) IN
        measure_sets mu` ASSUME_TAC THENL
     [UNDISCH_TAC `fundamental_domain (IMAGE (\a. mixed_space_map (k:A ring)
         (infinite_adele_map k (a))) (J:A->bool)) (ring_add (mixed_space_ring
             (k:A ring))) mu (D1:((A->real)->real)#((A->real)->complex)->bool)`
                 THEN
      SIMP_TAC[fundamental_domain];
      ALL_TAC] THEN
    SUBGOAL_THEN `(D1:((A->real)->real)#((A->real)->complex)->bool) SUBSET
        ring_carrier (mixed_space_ring (k:A ring))` (LABEL_TAC "d1c") THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhand(concl th))))) =
            "measure_carrier"
         with Failure _ -> false))) THEN
      MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable (restrict_measure mu (ring_carrier
         (mixed_space_ring (k:A ring))))
        (uu:((A->real)->real)#((A->real)->complex)->real) /\
      measure_real_integral (restrict_measure mu (ring_carrier (mixed_space_ring
          (k:A ring)))) uu =
      measure_real_integral mu uu`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhand(concl th))))) =
            "measure_carrier"
         with Failure _ -> false))) THEN
      MP_TAC(ISPECL [`mu:(((A->real)->real)#((A->real)->complex))measure_space`;
  `measure_carrier(mu:(((A->real)->real)#((A->real)->complex))measure_space)`;
      `uu:((A->real)->real)#((A->real)->complex)->real`]
        MEASURE_REAL_INTEGRAL_RESTRICT) THEN
      REWRITE_TAC[MEASURE_SETS_CARRIER] THEN DISCH_THEN(fun th ->
          REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`mu:(((A->real)->real)#((A->real)->complex))measure_space`;
        `\x. if x IN measure_carrier mu then
            (uu:((A->real)->real)#((A->real)->complex)->real) x else &0`;
        `uu:((A->real)->real)#((A->real)->complex)->real`]
            MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `{ring_0 (mixed_space_ring (k:A ring))} subgroup_of
        ring_additive_group (mixed_space_ring (k:A ring))` ASSUME_TAC THENL
     [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_SING;
                  NOT_IN_EMPTY] THEN
      MESON_TAC[RING_0; RING_NEG_0; RING_ADD_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `{ring_0 (mixed_space_ring (k:A ring))} SUBSET IMAGE (\a.
        mixed_space_map (k:A ring) (infinite_adele_map k (a))) (J:A->bool)`
            ASSUME_TAC THENL
     [REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      UNDISCH_TAC `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k
          (a))) (J:A->bool) subgroup_of ring_additive_group (mixed_space_ring
              (k:A ring))` THEN
      SIMP_TAC[subgroup_of; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `COUNTABLE (IMAGE (\a. mixed_space_map (k:A ring)
        (infinite_adele_map k (a))) (J:A->bool))` ASSUME_TAC THENL
     [MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `IMAGE (\i. ring_sum (mixed_space_ring (k:A ring)) {j | j <
          extension_degree (subfield_generated k {},k) I} (\j. ring_mul
              (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                  k) (\v. real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j))))) K0` THEN CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
        EXISTS_TAC `(:num)` THEN REWRITE_TAC[NUM_COUNTABLE; SUBSET_UNIV];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC
            `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN
        USE_THEN "uniq" (fun th -> MP_TAC(MP (SPEC
            `z:((A->real)->real)#((A->real)->complex)` th)
          (ASSUME `(z:((A->real)->real)#((A->real)->complex)) IN IMAGE (\a.
              mixed_space_map (k:A ring) (infinite_adele_map k (a)))
                  (J:A->bool)`))) THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:((A->real)->real)#((A->real)->complex). z IN IMAGE (\a. mixed_space_map
         (k:A ring) (infinite_adele_map k (a))) (J:A->bool)
             ==> ?!i. i IN K0 /\
                      ring_add (mixed_space_ring (k:A ring)) (ring_neg
                          (mixed_space_ring (k:A ring)) (ring_sum
                              (mixed_space_ring (k:A ring)) {j | j <
                                  extension_degree (subfield_generated k {},k) I} (\j. ring_mul (mixed_space_ring
                                          (k:A ring)) (RESTRICTION
                                              (real_infinite_places k) (\v.
                                                  real_of_int((E:num->num->int)
                                                      i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j)))))) z IN
                      {ring_0 (mixed_space_ring (k:A ring))}`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!i. ring_add (mixed_space_ring (k:A ring)) (ring_neg (mixed_space_ring
           (k:A ring)) (ring_sum (mixed_space_ring (k:A ring)) {j | j <
               extension_degree (subfield_generated k {},k) I} (\j.
                   ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                       (real_infinite_places k) (\v.
                           real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j)))))) z IN {ring_0 (mixed_space_ring
                    (k:A ring))} <=>
            ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
                (subfield_generated k {},k) I} (\j. ring_mul
                    (mixed_space_ring (k:A ring)) (RESTRICTION
                        (real_infinite_places k) (\v. real_of_int(E i j)),
        RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
            (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))) = z`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC AU3V_RING_NEG_ADD_SING THEN
        REWRITE_TAC[RING_SUM] THEN
        USE_THEN "Lc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "uniq" (fun th -> ACCEPT_TAC(MP (SPEC
          `z:((A->real)->real)#((A->real)->complex)` th)
        (ASSUME `(z:((A->real)->real)#((A->real)->complex)) IN IMAGE (\a.
            mixed_space_map (k:A ring) (infinite_adele_map k (a)))
                (J:A->bool)`)));
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`ring_additive_group(mixed_space_ring(k:A ring))`;
       `ring_add(mixed_space_ring(k:A ring))`;
           `mu:(((A->real)->real)#((A->real)->complex))measure_space`; `IMAGE
               (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a)))
                   (J:A->bool)`;
       `{ring_0(mixed_space_ring(k:A ring))}`;
           `D1:((A->real)->real)#((A->real)->complex)->bool`; `K0:num->bool`;
       `\i. ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
           (subfield_generated k {},k) I} (\j. ring_mul
               (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                   k) (\v. real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j))))`]
      FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ))
          THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `uu:((A->real)->real)#((A->real)->complex)->real` o
        CONJUNCT1) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "uint" (ACCEPT_TAC o CONJUNCT1 o
          REWRITE_RULE[measure_real_integrable]);
        EXPAND_TAC "uu" THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE
            THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; REAL_LE_MAX; REAL_LE_REFL]];
      ALL_TAC] THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`mu:(((A->real)->real)#((A->real)->complex))measure_space`;
        `D1:((A->real)->real)#((A->real)->complex)->bool`;
            `\x:((A->real)->real)#((A->real)->complex). real_infsum K0 (\i.
                (uu:((A->real)->real)#((A->real)->complex)->real)
          (ring_add (mixed_space_ring (k:A ring)) (ring_neg (mixed_space_ring
              (k:A ring)) (ring_sum (mixed_space_ring (k:A ring)) {j | j <
                  extension_degree (subfield_generated k {},k) I} (\j.
                      ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                          (real_infinite_places k) (\v.
                              real_of_int((E:num->num->int) i j)),
        RESTRICTION (complex_infinite_places k) (\v.
            Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
                (infinite_adele_map k (w j)))))) x))`]
                    AU3V_RESTRICT_ONE_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC
         `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      EXPAND_TAC "uu" THEN
      MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `w':num->A`; `E:num->num->int`;
                     `K0:num->bool`; `x:((A->real)->real)#((A->real)->complex)`]
                         AU3C_MIXED_TENT_TRANSLATES) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "im" ACCEPT_TAC; USE_THEN "inj" ACCEPT_TAC;
          USE_THEN "tr" ACCEPT_TAC;
          USE_THEN "d1c" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) (mu:(((A->real)->real)#((A->real)->complex))measure_space)
      (g:((A->real)->real)#((A->real)->complex)->complex)
      (J:A->bool) (D:((A->real)->real)#((A->real)->complex)->bool)
      (t:((A->real)->real)#((A->real)->complex)).
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
                    (mixed_space_topology k) mu /\
       mixed_schwartz k g /\
       fractional_ideal (ring_of_integers k,k) I J /\
       fundamental_domain (IMAGE (\a. mixed_space_map (k:A ring)
           (infinite_adele_map k (a))) J) (ring_add(mixed_space_ring k))
                          mu D /\
       t IN ring_carrier(mixed_space_ring k)
       ==> &0 < measure_value mu D /\
           family_summable J
               (\a. g(ring_add (mixed_space_ring k) t (mixed_space_map
               (k:A ring) (infinite_adele_map k (a))))) /\
           family_summable
            {x | x IN ring_carrier k /\
                 !y. y IN J
                     ==> ?n. algebra_trace (subfield_generated k {},k) I
                               (ring_mul k x y) = ring_of_int k n}
            (\b. measure_integral mu
                  (\x. cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum (real_infinite_places k)
                                   (\v. FST x v * FST (mixed_space_map (k:A
                                       ring) (infinite_adele_map k (b))) v) +
                                 sum (complex_infinite_places k)
                                   (\v. &2 * Re(SND x v * SND (mixed_space_map
                                       (k:A ring) (infinite_adele_map k (b)))
                                           v))))) *
                       g x) *
                 cexp(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places k)
                           (\v. FST t v * FST (mixed_space_map (k:A ring)
                               (infinite_adele_map k (b))) v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND t v * SND (mixed_space_map (k:A
                               ring) (infinite_adele_map k (b))) v))))) /\
           family_sum J
               (\a. g(ring_add (mixed_space_ring k) t (mixed_space_map (k:A
               ring) (infinite_adele_map k (a))))) =
           Cx(inv(measure_value mu D)) *
           family_sum
            {x | x IN ring_carrier k /\
                 !y. y IN J
                     ==> ?n. algebra_trace (subfield_generated k {},k) I
                               (ring_mul k x y) = ring_of_int k n}
            (\b. measure_integral mu
                  (\x. cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum (real_infinite_places k)
                                   (\v. FST x v * FST (mixed_space_map (k:A
                                       ring) (infinite_adele_map k (b))) v) +
                                 sum (complex_infinite_places k)
                                   (\v. &2 * Re(SND x v * SND (mixed_space_map
                                       (k:A ring) (infinite_adele_map k (b)))
                                           v))))) *
                       g x) *
                 cexp(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places k)
                           (\v. FST t v * FST (mixed_space_map (k:A ring)
                               (infinite_adele_map k (b))) v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND t v * SND (mixed_space_map (k:A
                               ring) (infinite_adele_map k (b))) v)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`] MIXED_SPACE_IDEAL_BASIS_ISOMORPHISM)
        THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->A` (X_CHOOSE_THEN `w':num->A`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
            `g:((A->real)->real)#((A->real)->complex)->complex`; `J:A->bool`;
                   `w:num->A`; `w':num->A`;
                       `t:((A->real)->real)#((A->real)->complex)`]
      AU3C_MIXED_POISSON_CONSTANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`; `J:A->bool`;
            `D:((A->real)->real)#((A->real)->complex)->bool`;
                   `w:num->A`; `w':num->A`] AU3C_MIXED_COVOLUME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `measure_value mu
        (D:((A->real)->real)#((A->real)->complex)->bool) = inv c` SUBST1_TAC
            THENL
     [MATCH_MP_TAC(REAL_FIELD `!c x. &0 < c /\ c * x = &1 ==> x = inv c`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_INV_INV; REAL_LT_INV_EQ] THEN
    MP_TAC(ISPECL [`k:A ring`;
        `mu:(((A->real)->real)#((A->real)->complex))measure_space`;
            `g:((A->real)->real)#((A->real)->complex)->complex`; `J:A->bool`;
                   `t:((A->real)->real)#((A->real)->complex)`]
                       AU3C_DUAL_FT_USUMMABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]);;
