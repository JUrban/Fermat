(* ========================================================================= *)
(* Langlands-Tunnell at 3, the global elliptic comparison and the split      *)
(* places: the Haar measure of GL_2 of the adeles of a number field, and     *)
(* a Haar measure of the centralizer of an element, are products of local    *)
(* Haar measures on the boxes that are integral outside a finite set of      *)
(* primes.                                                                   *)
(*                                                                           *)
(* The three statements:                                                     *)
(*   ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT      completions at the primes    *)
(*   ADELE_GL2_HAAR_INTEGRAL_SEMILOCAL_PRODUCT  fibre rings above the primes *)
(*                                              of a subfield                *)
(*   ADELE_GL2_CENTRALIZER_HAAR_LOCAL_PRODUCT   centralizer of an element    *)
(*                                                                           *)
(* Method. The engine HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL of        *)
(* FLT/haarconstruct.ml (nonnegative real functions, a finite family of      *)
(* groups at the "archimedean" end) is first put into the form used here:    *)
(* one group ga in place of the family, complex integrable functions         *)
(* (HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_COMPLEX, end of PART 1).    *)
(* Its hypotheses on a group H with homomorphisms qa to ga and p j to groups *)
(* G j with compact open subgroups U j are: open boxes, gluing, compact      *)
(* boxes. PART 2 derives them for H = GL_2 of a topological ring from the    *)
(* same three properties of the ring (and joint injectivity). PART 3         *)
(* restricts the engine to subgroups given componentwise by closed           *)
(* subgroups; the Haar measure of the subgroup of ga is obtained from the    *)
(* given Haar measure nu: the box of all U j is an open subgroup that maps   *)
(* properly onto it (pushforward of a Haar measure under a proper            *)
(* epimorphism, PART 1). PART 4 proves the ring properties for the adele     *)
(* ring of a number field over the completions at the nonzero primes, and    *)
(* over the fibre rings above the primes of a subfield by an abstract        *)
(* regrouping along finite fibres. PART 5 has the three statements; the      *)
(* constants are fixed by the uniqueness of Haar measures (the archimedean   *)
(* measure up to a scalar c > 0, the local ones by the normalization of the  *)
(* integral units).                                                          *)
(*                                                                           *)
(* GENERAL STATEMENTS (with library names, no prefix):                       *)
(*   RADON_MEASURE_INNER_COMPACT_FINITE, RADON_MEASURE_INNER_COMPACT_        *)
(*   SEQUENCE, OPEN_MAP_COMPACT_SUBSET_IMAGE_EXHAUSTION, MEASURE_INNER_      *)
(*   COMPACT_OF_SEQUENCE, MEASURE_OUTER_OPEN_OF_SEQUENCE, RADON_MEASURE_OF_  *)
(*   INNER_COMPACT_SEQUENCE, RADON_MEASURE_PUSHFORWARD_OPEN_MAP (promoted    *)
(*   from local lemmas of HAAR_QUOTIENT_MEASURE_PUSHFORWARD_IMAGE_HAAR,      *)
(*   FLT/haarquotient.ml), HAAR_MEASURE_PUSHFORWARD_PROPER_EPIMORPHISM,      *)
(*   EXISTS_HAAR_MEASURE_CLOSED_SUBGROUP_COMPACT_OPEN_CHAIN, GENERAL_LINEAR_ *)
(*   ABSOLUTE_VALUE_CLOSED_SUBGROUP_HAAR_EXISTS, GENERAL_LINEAR_ADIC_        *)
(*   COMPLETION_CLOSED_SUBGROUP_HAAR_EXISTS, HOMEOMORPHIC_MAP_PRODUCT_       *)
(*   PROJECTION_SING, HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_COMPLEX,  *)
(*   CLOSED_IN_GROUP_CENTRALIZER_SING, HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_  *)
(*   INTEGRAL_SUBGROUPS. The lemmas with the prefix ORBM_ are tools of this  *)
(*   file; ORBM_HAAR_MEASURE_SETS_SUBSET and ORBM_HAAR_MEASURE_EQ_SCALE are  *)
(*   copies of lemmas of FLT/thetaweyl.ml, which is not loaded here.         *)
(*                                                                           *)
(* Loading: four needs lines and a fifth one, FLT/adele_haargl2.ml,          *)
(* for the existence of Haar measures on GL_2 of the adeles and of the       *)
(* infinite adeles (the chosen measures in the statements are Haar measures  *)
(* because one exists). The file pins the numeral priorities (int, complex,  *)
(* num, real) and restores the interface and type_invention_error at the     *)
(* end.                                                                      *)
(* ========================================================================= *)

let cbd_orb_measure_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/haaropensub.ml";;
type_invention_error := false;;
needs "FLT/adele_haargl2.ml";;
type_invention_error := true;;

let cbd_orb_measure_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. Measures.                                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Scaling a measure by c > 0, and two Haar measures of a second countable   *)
(* group. These seven lemmas repeat theorems of the tree that are not on the *)
(* chain of this file (FLT/weilarch.ml: WARC_MEASURE_INTEGRABLE_SCALE,       *)
(* WARC_MEASURE_INTEGRAL_SCALE; FLT/thetaweyl.ml: TWYL_HAAR_MEASURE_         *)
(* SETS_SUBSET, TWYL_HAAR_MEASURE_EQ_SCALE); the last one is new.            *)
(* ------------------------------------------------------------------------- *)

let ORBM_REAL_INTEGRABLE_ON_LMUL_EQ = prove
 (`!(f:real->real) (s:real->bool) (c:real).
     ~(c = &0)
     ==> ((\t. c * f t) real_integrable_on s <=> f real_integrable_on s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
      MATCH_MP REAL_INTEGRABLE_LMUL) THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
    ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]);;

let ORBM_MEASURE_REAL_INTEGRABLE_SCALE = prove
 (`!(m:A measure_space) (c:real) (f:A->real).
     &0 < c
     ==> (measure_real_integrable (measure_scale c m) f <=>
          measure_real_integrable m f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[measure_real_integrable; measure_measurable;
               MEASURE_SCALE_COMPONENTS;
               ORBM_REAL_INTEGRABLE_ON_LMUL_EQ]);;

let ORBM_MEASURE_INTEGRABLE_SCALE = prove
 (`!(m:A measure_space) (c:real) (f:A->real^N).
     &0 < c
     ==> (measure_integrable (measure_scale c m) f <=>
          measure_integrable m f)`,
  SIMP_TAC[measure_integrable; ORBM_MEASURE_REAL_INTEGRABLE_SCALE]);;

let ORBM_MEASURE_INTEGRAL_SCALE = prove
 (`!(m:A measure_space) (c:real) (f:A->real^N).
     &0 < c
     ==> measure_integral (measure_scale c m) f = c % measure_integral m f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[measure_integral; measure_integrable] THEN
  ASM_SIMP_TAC[ORBM_MEASURE_REAL_INTEGRABLE_SCALE] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT; VEC_COMPONENT;
               MEASURE_REAL_INTEGRAL_MEASURE_SCALE; REAL_MUL_RZERO]);;

let ORBM_HAAR_MEASURE_CARRIER = prove
 (`!(G:A group) top m.
     haar_measure G top m ==> measure_carrier m = group_carrier G`,
  REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[]);;

let ORBM_HAAR_MEASURE_SETS_SUBSET = prove
 (`!(G:A group) top m m' s.
     haar_measure G top m /\ haar_measure G top m' /\
     second_countable top /\ s IN measure_sets m
     ==> s IN measure_sets m'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m':A measure_space`]
    HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U")))) THEN
  SUBGOAL_THEN
   `radon_measure top (m:A measure_space) /\
    radon_measure top (m':A measure_space)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    UNDISCH_TAC `haar_measure (G:A group) top m'` THEN
    REWRITE_TAC[haar_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!b:A->bool. borel_in top b ==> b IN measure_sets m) /\
    (!b:A->bool. borel_in top b ==> b IN measure_sets m')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
    UNDISCH_TAC `radon_measure top (m':A measure_space)` THEN
    REWRITE_TAC[radon_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t:A->bool. borel_in top t /\
                measure_null m ((s DIFF t) UNION (t DIFF s))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->bool` o el 2 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                 `(s DIFF t) UNION (t DIFF s):A->bool`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `measure_null m' (b:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `measure_null m (b:A->bool)` THEN
    REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPEC `b:A->bool`) THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `((s DIFF t) UNION (t DIFF s):A->bool) IN measure_sets m'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN EXISTS_TAC `b:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) IN measure_sets m'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `s:A->bool =
    (t DIFF ((s DIFF t) UNION (t DIFF s))) UNION
    (((s DIFF t) UNION (t DIFF s)) DIFF t)`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_SETS_UNION; MEASURE_SETS_DIFF]);;

let ORBM_HAAR_MEASURE_EQ_SCALE = prove
 (`!(G:A group) top m m'.
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top
     ==> ?a. &0 < a /\ m' = measure_scale a m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m':A measure_space`]
    HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `a:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U"))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `measure_sets (m':A measure_space) = measure_sets (m:A measure_space)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `s:A->bool` THEN EQ_TAC THEN
    DISCH_TAC THEN MATCH_MP_TAC ORBM_HAAR_MEASURE_SETS_SUBSET THENL
     [MAP_EVERY EXISTS_TAC
       [`G:A group`; `top:A topology`; `m':A measure_space`];
      MAP_EVERY EXISTS_TAC
       [`G:A group`; `top:A topology`; `m:A measure_space`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A->bool. (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = a * measure_value m s`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN
    ASM_CASES_TAC `(s:A->bool) IN measure_sets m` THENL
     [USE_THEN "U" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `~((s:A->bool) IN measure_finite m) /\ ~(s IN measure_finite m')`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION]; ASM_REWRITE_TAC[FUN_EQ_THM]]);;

(* Two Haar measures that give one set the measure 1 are equal.              *)

let ORBM_HAAR_MEASURE_EQ_NORMALIZED = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (m':A measure_space)
    (u:A->bool).
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top /\
     measure_value m u = &1 /\ measure_value m' u = &1
     ==> m' = m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m':A measure_space`] ORBM_HAAR_MEASURE_EQ_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `measure_value (m':A measure_space) u = &1` THEN
  ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
  REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  SIMP_TAC[MEASURE_SCALE_COMPONENTS; REAL_LT_01] THEN
  REWRITE_TAC[REAL_MUL_LID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Radon measures: inner regularity by compact sets and the pushforward      *)
(* under a continuous open surjection. These seven lemmas are the local      *)
(* lemmas aut1q_innerfin, aut1q_innerseq, aut1q_cptlift, aut1q_seqinner,     *)
(* aut1q_seqouter, aut1q_radon and aut1q_pushradon of HAAR_QUOTIENT_MEASURE_ *)
(* PUSHFORWARD_IMAGE_HAAR (FLT/haarquotient.ml), promoted to top level       *)
(* with their proofs (three variables renamed).                              *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_INNER_COMPACT_FINITE = prove
 (`!top (m:A measure_space) s k e.
     radon_measure top m /\ hausdorff_space top /\ compact_in top k /\
     s IN measure_sets m /\ s SUBSET k /\ &0 < e
     ==> ?c. compact_in top c /\ c SUBSET s /\
             measure_value m (s DIFF c) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`] radon_measure) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(funpow 3 CONJUNCT2 th)) THEN
    MP_TAC(SPECL [`k DIFF s:A->bool`; `e:real`]
                 (CONJUNCT1(funpow 4 CONJUNCT2 th)))) THEN
  SUBGOAL_THEN `(k:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(k DIFF s:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_DIFF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
      STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `k DIFF u:A->bool` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `k:A->bool` THEN
    ASM_SIMP_TAC[CLOSED_IN_DIFF; COMPACT_IN_IMP_CLOSED_IN] THEN SET_TAC[];
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s DIFF (k DIFF u):A->bool = u INTER s` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(u INTER s:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN
       ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_value (m:A measure_space) (u DIFF (u INTER s)) =
    measure_value m u - measure_value m (u INTER s)` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_VALUE_DIFF_SUBSET THEN ASM_REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_value (m:A measure_space) (k DIFF s) <=
    measure_value m (u DIFF (u INTER s))` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_VALUE_MONO THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; MEASURE_FINITE_DIFF] THEN ASM
        SET_TAC[];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RADON_MEASURE_INNER_COMPACT_SEQUENCE = prove
 (`!top (m:A measure_space) (k:num->A->bool) s.
     radon_measure top m /\ hausdorff_space top /\
     (!n. compact_in top (k n)) /\ (!n. k n SUBSET k (SUC n)) /\
     UNIONS {k n | n IN (:num)} = topspace top /\
     s IN measure_sets m
     ==> ?c:num->A->bool.
           (!n. compact_in top (c n) /\ c n SUBSET s) /\
           measure_null m (s DIFF UNIONS {c n | n IN (:num)})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t:A->bool. compact_in top t ==> t IN measure_finite m`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o funpow 3 CONJUNCT2 o
                GEN_REWRITE_RULE I [radon_measure]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:A->bool. compact_in top t ==> t IN measure_sets m`
  ASSUME_TAC THENL [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  SUBGOAL_THEN `!N n. N <= n ==> (k:num->A->bool) N SUBSET k n` ASSUME_TAC
      THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET_REFL]; MESON_TAC[SUBSET_TRANS]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?c:A->bool. compact_in top c /\ c SUBSET s INTER k n /\
                    measure_value m ((s INTER k n) DIFF c) < inv(&n + &1)`
  MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RADON_MEASURE_INNER_COMPACT_FINITE THEN
    EXISTS_TAC `(k:num->A->bool) n` THEN
    ASM_SIMP_TAC[MEASURE_SETS_INTER; INTER_SUBSET; REAL_LT_INV_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:num->A->bool` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[SUBSET_INTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `u = UNIONS {(c:num->A->bool) n | n IN (:num)}` THEN
  SUBGOAL_THEN `(u:A->bool) IN measure_sets (m:A measure_space)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (c:num->A->bool) n SUBSET u` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. measure_null (m:A measure_space) ((s INTER (k:num->A->bool) N) DIFF
       u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN
    SUBGOAL_THEN
     `((s INTER (k:num->A->bool) N) DIFF u) IN measure_finite (m:A
         measure_space)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(k:num->A->bool) N` THEN
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_INTER] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_null] THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM; MEASURE_VALUE_POS] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPEC `measure_value (m:A measure_space)
                  ((s INTER (k:num->A->bool) N) DIFF u)` REAL_ARCH_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N + p:num` o
                  check (is_conj o snd o dest_forall o concl)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `inv(&(N + p) + &1) <= inv(&p:real)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
      UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_value (m:A measure_space) ((s INTER (k:num->A->bool) N) DIFF u)
         <=
      measure_value m ((s INTER k (N + p)) DIFF c (N + p))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_INTER] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
        EXISTS_TAC `(k:num->A->bool) (N + p)` THEN
        ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_INTER] THEN SET_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `N + p:num`] o
                      check (is_forall o snd o dest_forall o concl)) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `N + p:num` o
                      check (is_comb o snd o dest_forall o concl)) THEN
        REWRITE_TAC[LE_ADD] THEN SET_TAC[]];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s DIFF u =
    UNIONS {(s INTER (k:num->A->bool) N) DIFF u | N IN (:num)}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(s:A->bool) SUBSET UNIONS {k n | n IN (:num)}` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
          THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN SET_TAC[];
    MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN ASM_REWRITE_TAC[]]);;

let OPEN_MAP_COMPACT_SUBSET_IMAGE_EXHAUSTION = prove
 (`!top topb (f:A->B) (u:num->A->bool) v k.
     open_map (top,topb) f /\
     (!n. open_in top (u n) /\ u n SUBSET v n) /\ (!n. v n SUBSET v (SUC n))
         /\
     UNIONS {u n | n IN (:num)} = topspace top /\
     IMAGE f (topspace top) = topspace topb /\ compact_in topb k
     ==> ?N. k SUBSET IMAGE f (v N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i j. i <= j ==> (v:num->A->bool) i SUBSET v j` ASSUME_TAC
      THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET_REFL]; MESON_TAC[SUBSET_TRANS]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `IMAGE (\n. IMAGE (f:A->B) (u n)) (:num)` o
    CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN CONJ_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [open_map])
         THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
      UNDISCH_TAC `IMAGE (f:A->B) (topspace top) = topspace topb` THEN
      UNDISCH_TAC `UNIONS {(u:num->A->bool) n | n IN (:num)} = topspace top`
          THEN
      REWRITE_TAC[UNIONS_GSPEC; UNIONS_IMAGE; IN_UNIV] THEN SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vf:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\n. IMAGE (f:A->B) ((u:num->A->bool) n)`; `(:num)`;
                 `vf:(B->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  UNDISCH_TAC `(k:B->bool) SUBSET UNIONS vf` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
  ASM_SMT_TAC[SUBSET]);;

let MEASURE_INNER_COMPACT_OF_SEQUENCE = prove
 (`!top (nu:A measure_space) t b.
     (!k. compact_in top k ==> k IN measure_finite nu) /\
     (!t. t IN measure_sets nu
          ==> ?c:num->A->bool.
                (!n. compact_in top (c n) /\ c n SUBSET t) /\
                measure_null nu (t DIFF UNIONS {c n | n IN (:num)})) /\
     t IN measure_sets nu /\
     (t IN measure_finite nu ==> b < measure_value nu t)
     ==> ?k. compact_in top k /\ k SUBSET t /\ b < measure_value nu k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ABBREV_TAC `D = UNIONS {(c:num->A->bool) n | n IN (:num)}` THEN DISCH_TAC
      THEN
  ABBREV_TAC `d = \n. UNIONS (IMAGE (c:num->A->bool) {i | i <= n})` THEN
  SUBGOAL_THEN
   `!n. compact_in top ((d:num->A->bool) n) /\ d n SUBSET t /\
        d n SUBSET d (SUC n)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN GEN_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC SUBSET_UNIONS THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (d:num->A->bool) n IN measure_finite nu` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {(d:num->A->bool) n | n IN (:num)} = D` ASSUME_TAC
      THENL
   [EXPAND_TAC "d" THEN EXPAND_TAC "D" THEN
    REWRITE_TAC[UNIONS_GSPEC; UNIONS_IMAGE; IN_UNIV; IN_ELIM_THM; EXTENSION]
        THEN
    MESON_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:A->bool) SUBSET t` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV]
       THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`nu:A measure_space`; `d:num->A->bool`]
                MEASURE_INCREASING_UNIONS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(D:A->bool) IN measure_finite nu` THEN ASM_REWRITE_TAC[]
      THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `(t:A->bool) IN measure_finite nu` ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(D:A->bool) UNION (t DIFF D)` THEN
      ASM_SIMP_TAC[MEASURE_FINITE_UNION; MEASURE_NULL_IMP_FINITE] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `b < measure_value nu (D:A->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`nu:A measure_space`; `D:A->bool`; `t:A->bool`]
                    MEASURE_VALUE_DIFF_SUBSET) THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
      UNDISCH_TAC `measure_null nu (t DIFF D:A->bool)` THEN
      REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
      UNDISCH_TAC `(t:A->bool) IN measure_finite nu ==> b < measure_value nu
          t` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `((\n. measure_value nu ((d:num->A->bool) n)) ---> measure_value nu D)
      sequentially` THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `measure_value nu (D:A->bool) - b`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    EXISTS_TAC `(d:num->A->bool) N` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; REAL_NOT_LE] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num` o SPEC `b:real`) THEN
    EXISTS_TAC `(d:num->A->bool) N` THEN ASM_REWRITE_TAC[]]);;

let MEASURE_OUTER_OPEN_OF_SEQUENCE = prove
 (`!top (nu:A measure_space) (u:num->A->bool) t e.
     measure_carrier nu = topspace top /\ hausdorff_space top /\
     (!k. compact_in top k ==> k IN measure_finite nu) /\
     (!t. t IN measure_sets nu
          ==> ?c:num->A->bool.
                (!n. compact_in top (c n) /\ c n SUBSET t) /\
                measure_null nu (t DIFF UNIONS {c n | n IN (:num)})) /\
     (!n. open_in top (u n) /\ u n IN measure_finite nu) /\
     UNIONS {u n | n IN (:num)} = topspace top /\
     t IN measure_finite nu /\ &0 < e
     ==> ?w. open_in top w /\ t SUBSET w /\ w IN measure_finite nu /\
             measure_value nu w < measure_value nu t + e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n:num. &0 < (e:real) / &4 * inv(&2) pow n` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?k:A->bool. compact_in top k /\ k SUBSET u n DIFF t /\
        measure_value nu ((u n DIFF t) DIFF k) < e / &4 * inv(&2) pow n`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `((u:num->A->bool) n DIFF t) IN measure_finite nu`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_DIFF THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`top:A topology`; `nu:A measure_space`;
                   `(u:num->A->bool) n DIFF t`;
                   `measure_value nu ((u:num->A->bool) n DIFF t) -
                    e / &4 * inv(&2) pow n`]
                  MEASURE_INNER_COMPACT_OF_SEQUENCE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS;
                   REAL_ARITH `&0 < x ==> v - x < (v:real)`];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`nu:A measure_space`; `k:A->bool`;
                   `(u:num->A->bool) n DIFF t`] MEASURE_VALUE_DIFF_SUBSET)
                       THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. (((u:num->A->bool) n DIFF t) DIFF k n) IN measure_finite nu`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_DIFF THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; MEASURE_FINITE_DIFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\n. (e:real) / &4 * inv(&2) pow n) real_sums (e / &2)) (from
      0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(e:real) / &2 = e / &4 * (inv(&2) pow 0 / (&1 - inv(&2)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_pow] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_GP THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 0)
     (\n. measure_value nu (((u:num->A->bool) n DIFF t) DIFF k n))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. (e:real) / &4 * inv(&2) pow n` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_summable] THEN EXISTS_TAC `(e:real) / &2` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`nu:A measure_space`;
                     `((u:num->A->bool) n DIFF t) DIFF k n`]
                         MEASURE_VALUE_POS) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o SPEC `n:num` o
                  check (is_conj o snd o dest_forall o concl)) THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[real_summable] THEN DISCH_THEN(X_CHOOSE_TAC `q:real`)] THEN
  SUBGOAL_THEN `q <= (e:real) / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SERIES_LE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. measure_value nu (((u:num->A->bool) n DIFF t) DIFF k n)`;
      `\n. (e:real) / &4 * inv(&2) pow n`; `from 0`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`nu:A measure_space`;
                 `\n. ((u:num->A->bool) n DIFF t) DIFF k n`; `q:real`]
                MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ex = UNIONS {((u:num->A->bool) n DIFF t) DIFF k n | n IN (:num)}` THEN
  STRIP_TAC THEN
  EXISTS_TAC `UNIONS {(u:num->A->bool) n DIFF k n | n IN (:num)}` THEN
  SUBGOAL_THEN
   `UNIONS {(u:num->A->bool) n DIFF k n | n IN (:num)} SUBSET t UNION ex`
  ASSUME_TAC THENL
   [EXPAND_TAC "ex" THEN REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `UNIONS {(u:num->A->bool) n DIFF k n | n IN (:num)} IN measure_sets nu`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN GEN_TAC THEN
    MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t UNION ex:A->bool) IN measure_finite nu` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_UNION]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV]
       THEN
    GEN_TAC THEN MATCH_MP_TAC OPEN_IN_DIFF THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN];
    SUBGOAL_THEN `(t:A->bool) SUBSET UNIONS {u n | n IN (:num)}` MP_TAC THENL
     [ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (is_conj o snd o dest_forall o concl) o
                check (can (find_term ((=) `k:num->A->bool`)) o concl)) THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN SET_TAC[];
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `t UNION ex:A->bool` THEN ASM_REWRITE_TAC[];
    TRANS_TAC REAL_LET_TRANS `measure_value nu (t UNION ex:A->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`nu:A measure_space`; `t:A->bool`; `ex:A->bool`]
                    MEASURE_VALUE_SUBADDITIVE) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]]);;

let RADON_MEASURE_OF_INNER_COMPACT_SEQUENCE = prove
 (`!top (nu:A measure_space) (u:num->A->bool).
     measure_carrier nu = topspace top /\ hausdorff_space top /\
     (!s. borel_in top s ==> s IN measure_sets nu) /\
     (!k. compact_in top k ==> k IN measure_finite nu) /\
     (!t. t IN measure_sets nu
          ==> ?c:num->A->bool.
                (!n. compact_in top (c n) /\ c n SUBSET t) /\
                measure_null nu (t DIFF UNIONS {c n | n IN (:num)})) /\
     (!n. open_in top (u n) /\ u n IN measure_finite nu) /\
     UNIONS {u n | n IN (:num)} = topspace top
     ==> radon_measure top nu`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[radon_measure] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:A->bool` o
      check (can (find_term ((=) `measure_null:A
          measure_space->(A->bool)->bool`))
             o concl)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `UNIONS {(c:num->A->bool) n | n IN (:num)}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_IN_UNIONS THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
      ASM_MESON_TAC[CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN];
      MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `s DIFF UNIONS {(c:num->A->bool) n | n IN (:num)}` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN ASM SET_TAC[]]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_OUTER_OPEN_OF_SEQUENCE THEN
    EXISTS_TAC `u:num->A->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_INNER_COMPACT_OF_SEQUENCE THEN
    ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]]);;

let RADON_MEASURE_PUSHFORWARD_OPEN_MAP = prove
 (`!top topb (m0:A measure_space) (f:A->B).
     measure_carrier m0 = topspace top /\
     second_countable top /\ locally_compact_space top /\
     hausdorff_space topb /\
     continuous_map (top,topb) f /\ open_map (top,topb) f /\
     IMAGE f (topspace top) = topspace topb /\
     (!s. borel_in top s ==> s IN measure_sets m0) /\
     (!t. t IN measure_sets m0
          ==> ?c:num->A->bool.
                (!n. compact_in top (c n) /\ c n SUBSET t) /\
                measure_null m0 (t DIFF UNIONS {c n | n IN (:num)})) /\
     (!k. compact_in top k
          ==> {x | x IN topspace top /\ f x IN IMAGE f k} IN measure_finite
              m0)
     ==> radon_measure topb (pushforward_measure f (topspace topb) m0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `top:A topology`
      SECOND_COUNTABLE_LOCALLY_COMPACT_OPEN_EXHAUSTION) THEN ASM_REWRITE_TAC[]
      THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool`
   (X_CHOOSE_THEN `v:num->A->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A->B`; `topspace topb:B->bool`; `m0:A measure_space`]
                PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `nu = pushforward_measure (f:A->B) (topspace topb) m0` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!s. borel_in topb s ==> (s:B->bool) IN measure_sets nu`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]
       THEN
    CONJ_TAC THENL [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `topb:B topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. compact_in topb k ==> (k:B->bool) IN measure_finite nu`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `topb:B topology`; `f:A->B`;
                   `u:num->A->bool`; `v:num->A->bool`; `k:B->bool`]
                  OPEN_MAP_COMPACT_SUBSET_IMAGE_EXHAUSTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `{x | x IN topspace top /\ (f:A->B) x IN IMAGE f (v(N:num))}`
        THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `topb:B topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN];
      ASM_SIMP_TAC[];
      UNDISCH_TAC `(k:B->bool) SUBSET IMAGE (f:A->B) ((v:num->A->bool) N)`
          THEN SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC RADON_MEASURE_OF_INNER_COMPACT_SEQUENCE THEN
  EXISTS_TAC `\n. IMAGE (f:A->B) ((u:num->A->bool) n)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `t:B->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC
        THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{x | x IN topspace top /\ (f:A->B) x IN t}` o
      check (can (find_term
        ((=) `measure_null:A measure_space->(A->bool)->bool`)) o concl)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\n. IMAGE (f:A->B) ((c:num->A->bool) n)` THEN REWRITE_TAC[]
        THEN CONJ_TAC THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_null m0 {x | x IN topspace top /\
        (f:A->B) x IN t DIFF UNIONS {IMAGE f (c n) | n IN (:num)}}`
    MP_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `{x | x IN topspace top /\ (f:A->B) x IN t} DIFF
                  UNIONS {c n | n IN (:num)}` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN
          SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `t DIFF UNIONS {IMAGE (f:A->B) (c n) | n IN (:num)} SUBSET topspace topb`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [open_map]) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (f:A->B) (v(n:num))` THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
        FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [open_map]) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[] THEN
    UNDISCH_TAC `IMAGE (f:A->B) (topspace top) = topspace topb` THEN
    UNDISCH_TAC `UNIONS {(u:num->A->bool) n | n IN (:num)} = topspace top`
        THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pushforward of a Haar measure under a proper continuous epimorphism   *)
(* (the preimages of compact sets are compact) is a Haar measure. The map is *)
(* open by the open mapping theorem for sigma compact groups; then RADON_    *)
(* MEASURE_PUSHFORWARD_OPEN_MAP.                                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PUSHFORWARD_PROPER_EPIMORPHISM = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (H:B group)
    (top':B topology) (f:A->B).
     haar_measure G top m /\ second_countable top /\
     topological_group H top' /\ locally_compact_space top' /\
     hausdorff_space top' /\
     group_epimorphism (G,H) f /\ continuous_map (top,top') f /\
     (!e. compact_in top' e
          ==> compact_in top {x | x IN group_carrier G /\ f x IN e})
     ==> haar_measure H top' (pushforward_measure f (group_carrier H) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) (top:A topology) /\
    locally_compact_space top /\ hausdorff_space top /\
    radon_measure top (m:A measure_space) /\
    left_invariant_measure G m /\
    ~measure_null m (group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace top = group_carrier (G:A group) /\
    topspace top' = group_carrier (H:B group)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,H) (f:A->B) /\
    IMAGE f (group_carrier G) = group_carrier H`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o GEN_REWRITE_RULE I [group_epimorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:A->B) x IN group_carrier H) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> f(group_mul G x y) = group_mul H (f x) (f y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,H) (f:A->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPEC `top:A topology`
    SECOND_COUNTABLE_LOCALLY_COMPACT_OPEN_EXHAUSTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool`
   (X_CHOOSE_THEN `v:num->A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!n. (v:num->A->bool) n SUBSET group_carrier G` ASSUME_TAC
  THENL [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `UNIONS {(v:num->A->bool) n | n IN (:num)} = group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `UNIONS {(u:num->A->bool) n | n IN (:num)} = group_carrier G` THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_UNIV; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_map (top,top') (f:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_MAP_SIGMA_COMPACT_GROUP_EPIMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `H:B group`] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `IMAGE (v:num->A->bool) (:num)` THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
    ASM_REWRITE_TAC[GSYM SIMPLE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure top' (pushforward_measure (f:A->B) (topspace top') m)`
  MP_TAC THENL
   [MATCH_MP_TAC RADON_MEASURE_PUSHFORWARD_OPEN_MAP THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [radon_measure]);
      X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC RADON_MEASURE_INNER_COMPACT_SEQUENCE THEN
      EXISTS_TAC `v:num->A->bool` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `k:A->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2 o
                  GEN_REWRITE_RULE I [radon_measure]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (f:A->B) k`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `group_carrier H:B->bool`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[haar_measure] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`b:B`; `t:B->bool`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUBSET_RESTRICT] THEN
    SUBGOAL_THEN `?a:A. a IN group_carrier G /\ (f:A->B) a = b`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(b:B) IN group_carrier H` THEN
      UNDISCH_TAC `IMAGE (f:A->B) (group_carrier G) = group_carrier H` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\ (f:A->B) x IN group_carrier H /\
           group_mul H b (f x) IN t} =
      {x | x IN group_carrier G /\
           group_mul G a x IN {x | x IN group_carrier G /\ f x IN t}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`a:A`; `{x:A | x IN group_carrier G /\ (f:A->B) x IN t}`] o
     CONJUNCT2 o GEN_REWRITE_RULE I [LEFT_INVARIANT_MEASURE_PREIMAGE]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_RESTRICT];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    REWRITE_TAC[measure_null] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\ (f:A->B) x IN group_carrier H} =
      group_carrier G`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[GSYM measure_null]]]);;

(* ------------------------------------------------------------------------- *)
(* A closed subgroup of a group with a decreasing sequence of compact open   *)
(* subgroups that is a neighbourhood base of 1 has a Haar measure (HAAR_     *)
(* MEASURE_INDEX_CONTENT on the subgroup). Hence the closed subgroups of     *)
(* GL_N over a field with a nonarchimedean absolute value and compact unit   *)
(* ball, and over the completion of a Dedekind domain at a prime with finite *)
(* residue field (the proofs follow GENERAL_LINEAR_ABSOLUTE_VALUE_HAAR_      *)
(* EXISTS and GENERAL_LINEAR_ADIC_COMPLETION_HAAR_EXISTS, localhaar.ml).     *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAAR_MEASURE_CLOSED_SUBGROUP_COMPACT_OPEN_CHAIN = prove
 (`!(G:A group) (top:A topology) (u:num->A->bool) (z:A->bool).
     topological_group G top /\ hausdorff_space top /\
     second_countable top /\
     (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n)) /\
     (!n. u(SUC n) SUBSET u n) /\
     (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v) /\
     z subgroup_of G /\ closed_in top z
     ==> ?m. haar_measure (subgroup_generated G z) (subtopology top z) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (z:A->bool)`; `subtopology top (z:A->bool)`;
    `\n:num. (u:num->A->bool) n INTER z`] HAAR_MEASURE_INDEX_CONTENT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP; HAUSDORFF_SPACE_SUBTOPOLOGY;
               SECOND_COUNTABLE_SUBTOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ; SUBGROUP_OF_INTER;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP; INTER_SUBSET];
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      EXISTS_TAC `(u:num->A->bool) n` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
      MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN ASM_REWRITE_TAC[]];
    GEN_TAC THEN MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> s INTER z SUBSET t INTER (z:A->bool)`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY; SUBGROUP_GENERATED] THEN
    X_GEN_TAC `w:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `group_id G IN (w:A->bool)` THEN
      ASM_REWRITE_TAC[IN_INTER] THEN SIMP_TAC[];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[]]]);;

let GENERAL_LINEAR_ABSOLUTE_VALUE_CLOSED_SUBGROUP_HAAR_EXISTS = prove
 (`!(l:B ring) (f:B->real) (z:B^N^N->bool).
     field l /\ nonarchimedean_absolute_value l f /\
     second_countable (mtopology(absolute_value_metric l f)) /\
     compact_in (mtopology(absolute_value_metric l f))
                (mcball (absolute_value_metric l f) (ring_0 l,&1)) /\
     z subgroup_of general_linear_group l /\
     closed_in (general_linear_topology l
                 (mtopology(absolute_value_metric l f))) z
     ==> ?m:(B^N^N)measure_space.
           haar_measure (subgroup_generated (general_linear_group l) z)
             (subtopology (general_linear_topology l
               (mtopology(absolute_value_metric l f))) z) m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`l:B ring`; `f:B->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_CLOSED_SUBGROUP_COMPACT_OPEN_CHAIN THEN
  EXISTS_TAC
   `\n. {y:B^N^N | y IN group_carrier(general_linear_group (l:B ring)) /\
            !i j. 1 <= i /\ i <= dimindex(:N) /\
                  1 <= j /\ j <= dimindex(:N)
                  ==> (f:B->real)(ring_sub l (y$i$j)
                                   ((ring_matrix_1 l:B^N^N)$i$j)) <=
                      inv(&2) pow (n + 1)}` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_COMPACT_OPEN_SUBGROUP THEN
    EXISTS_TAC `inv(&2) pow (n + 1)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_1_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ARITH_TAC];
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B^N^N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow (SUC n + 1)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ARITH_TAC;
    X_GEN_TAC `v:B^N^N->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B->real`; `v:B^N^N->bool`]
      GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_NEIGHBOURHOOD_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`inv(&2)`; `e:real`] REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET (v:A->bool) ==> t SUBSET s ==> t SUBSET v`)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B^N^N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow (n + 1)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&2) pow n` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let GENERAL_LINEAR_ADIC_COMPLETION_CLOSED_SUBGROUP_HAAR_EXISTS = prove
 (`!(r:A ring) (P:A->bool)
    (z:((num->A->bool)#(num->A->bool)->bool)^N^N->bool).
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     COUNTABLE(ring_carrier r) /\ FINITE(ring_carrier(quotient_ring r P)) /\
     z subgroup_of
       general_linear_group(fraction_ring(adic_completion_ring r P)) /\
     closed_in
      (general_linear_topology (fraction_ring(adic_completion_ring r P))
         (adic_completion_field_topology r P)) z
     ==> ?m. haar_measure
              (subgroup_generated
                (general_linear_group
                  (fraction_ring(adic_completion_ring r P))) z)
              (subtopology
                (general_linear_topology
                  (fraction_ring(adic_completion_ring r P))
                  (adic_completion_field_topology r P)) z) m`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[adic_completion_field_topology]) THEN
  SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (r:A ring) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `adic_completion_ring (r:A ring) P`
      FIELD_OF_FRACTIONS_FRACTION_RING) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[adic_completion_field_topology] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `&2:real`;
    `\x. if x = ring_0(fraction_ring(adic_completion_ring (r:A ring) P))
         then &0
         else &2 zpow --(dedekind_valuation
                (adic_completion_ring r P,
                 fraction_ring(adic_completion_ring r P))
                (ring_fractionate (adic_completion_ring r P)
                  {a | ring_regular (adic_completion_ring r P) a})
                (ideal_generated (adic_completion_ring r P)
                  (IMAGE (adic_completion_ring_map r P) P)) x)`]
   DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_ABSOLUTE_VALUE_CLOSED_SUBGROUP_HAAR_EXISTS THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Complex integrals from real ones: helper lemmas.                          *)
(* ------------------------------------------------------------------------- *)

let ORBM_MEASURE_INTEGRABLE_CX = prove
 (`!(m:A measure_space) (r:A->real).
     measure_integrable m (\x. Cx(r x)) <=> measure_real_integrable m r`,
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CX; IM_CX; ETA_AX;
              MEASURE_REAL_INTEGRAL_ZERO]);;

let ORBM_MEASURE_INTEGRABLE_COMPLEX = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_integrable m f <=>
     measure_real_integrable m (\x. Re(f x)) /\
     measure_real_integrable m (\x. Im(f x))`,
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF]);;

(* A complex integrable function with nonnegative real values on the         *)
(* carrier: its integral is the real integral of its real part.              *)

let ORBM_INTEGRAL_NONNEG_CX = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_integrable m f /\
     (!x. x IN measure_carrier m ==> real(f x) /\ &0 <= Re(f x))
     ==> (!x. x IN measure_carrier m ==> &0 <= Re(f x)) /\
         (!x. x IN measure_carrier m ==> f x = Cx(Re(f x))) /\
         measure_real_integrable m (\x. Re(f x)) /\
         measure_integral m f = Cx(measure_real_integral m (\x. Re(f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier m ==> (f:A->complex) x = Cx(Re(f x))`
  ASSUME_TAC THENL [ASM_MESON_TAC[REAL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `measure_integrable m (f:A->complex)` THEN
    REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_COMPLEX] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`;
                   `\x:A. Cx(Re((f:A->complex) x))`]
      MEASURE_INTEGRAL_EQ_ON) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[MEASURE_INTEGRAL_CX]]]);;

(* A complex integrable function is a combination of four nonnegative real   *)
(* integrable functions.                                                     *)

let ORBM_COMPLEX_FOUR_NONNEG_PARTS = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_integrable m f
     ==> ?u1 u2 u3 u4:A->real.
           (!x. &0 <= u1 x) /\ (!x. &0 <= u2 x) /\
           (!x. &0 <= u3 x) /\ (!x. &0 <= u4 x) /\
           measure_real_integrable m u1 /\ measure_real_integrable m u2 /\
           measure_real_integrable m u3 /\ measure_real_integrable m u4 /\
           (!x. f x = (Cx(u1 x) - Cx(u2 x)) +
                      ii * (Cx(u3 x) - Cx(u4 x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_COMPLEX] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\x:A. max (Re((f:A->complex) x)) (&0)`;
    `\x:A. max (--(Re((f:A->complex) x))) (&0)`;
    `\x:A. max (Im((f:A->complex) x)) (&0)`;
    `\x:A. max (--(Im((f:A->complex) x))) (&0)`] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Re((f:A->complex) x)`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Im((f:A->complex) x)`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 <= max a (&0)`] THEN
  GEN_TAC THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX;
              RE_MUL_II; IM_MUL_II] THEN
  REAL_ARITH_TAC);;

let ORBM_MEASURE_INTEGRAL_FOUR_TERMS = prove
 (`!(m:A measure_space) (h1:A->complex) (h2:A->complex) (h3:A->complex)
    (h4:A->complex).
     measure_integrable m h1 /\ measure_integrable m h2 /\
     measure_integrable m h3 /\ measure_integrable m h4
     ==> measure_integrable m
           (\x. (h1 x - h2 x) + ii * (h3 x - h4 x)) /\
         measure_integral m
           (\x. (h1 x - h2 x) + ii * (h3 x - h4 x)) =
         (measure_integral m h1 - measure_integral m h2) +
         ii * (measure_integral m h3 - measure_integral m h4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h1:A->complex`; `h2:A->complex`]
    MEASURE_INTEGRAL_SUB) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h3:A->complex`; `h4:A->complex`]
    MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. (h3:A->complex) x - h4 x`; `ii`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. (h1:A->complex) x - h2 x`;
                 `\x:A. ii * ((h3:A->complex) x - h4 x)`]
    MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[]);;

let ORBM_CPRODUCT_UPDATE = prove
 (`!(s:K->bool) (c:K) (h:K->complex) (a:complex).
     FINITE s /\ c IN s
     ==> cproduct s (\j. if j = c then a else h j) =
         a * cproduct (s DELETE c) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\j:K. if j = c then (a:complex) else h j`; `s:K->bool`;
                 `c:K`] CPRODUCT_DELETE_GEN) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE]);;

let HOMEOMORPHIC_MAP_PRODUCT_PROJECTION_SING = prove
 (`!(tops:K->A topology) k.
        homeomorphic_map (product_topology {k} tops,tops k) (\x. x k)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC BIJECTIVE_OPEN_IMP_HOMEOMORPHIC_MAP THEN
  SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_SING;
           OPEN_MAP_PRODUCT_PROJECTION] THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; IMAGE_PROJECTION_CARTESIAN_PRODUCT;
              CARTESIAN_PRODUCT_EQ_EMPTY; IN_SING; UNWIND_THM2; o_THM] THEN
  CONJ_TAC THENL [MESON_TAC[]; REPEAT GEN_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP CARTESIAN_PRODUCT_EQ_MEMBERS_EQ) THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From nonnegative real factors to complex ones. If the integral of         *)
(* ha(qa b) * product over s of h j (p j b) * w b is the product of the      *)
(* integrals for all nonnegative real integrable ha and h j, then the same   *)
(* holds for complex integrable fa and f j (with Cx(w b)). Induction over    *)
(* the set t of the factors that are already complex: a complex function is  *)
(* a combination of four nonnegative ones, and both sides are linear in each *)
(* factor.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBM_INTEGRAL_COMPLEX_OF_NONNEG = prove
 (`!(nu:A measure_space) (ta:B measure_space) (qa:A->B) (s:K->bool)
    (ts:K->C measure_space) (p:K->A->C) (w:A->real).
     FINITE s /\
     (!b. b IN measure_carrier nu ==> qa b IN measure_carrier ta) /\
     (!j b. j IN s /\ b IN measure_carrier nu
            ==> p j b IN measure_carrier (ts j)) /\
     (!(ha:B->real) (h:K->C->real).
        (!x. x IN measure_carrier ta ==> &0 <= ha x) /\
        measure_real_integrable ta ha /\
        (!j. j IN s
             ==> (!x. x IN measure_carrier (ts j) ==> &0 <= h j x) /\
                 measure_real_integrable (ts j) (h j))
        ==> measure_real_integrable nu
              (\b. ha (qa b) * product s (\j. h j (p j b)) * w b) /\
            measure_real_integral nu
              (\b. ha (qa b) * product s (\j. h j (p j b)) * w b) =
            measure_real_integral ta ha *
            product s (\j. measure_real_integral (ts j) (h j)))
     ==> !(fa:B->complex) (f:K->C->complex).
            measure_integrable ta fa /\
            (!j. j IN s ==> measure_integrable (ts j) (f j))
            ==> measure_integrable nu
                  (\b. fa (qa b) * cproduct s (\j. f j (p j b)) * Cx(w b)) /\
                measure_integral nu
                  (\b. fa (qa b) * cproduct s (\j. f j (p j b)) * Cx(w b)) =
                measure_integral ta fa *
                cproduct s (\j. measure_integral (ts j) (f j))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fin ca cj R" THEN
  SUBGOAL_THEN
   `!t:K->bool.
      FINITE t
      ==> !(fa:B->complex) (f:K->C->complex).
            (!x. x IN measure_carrier ta ==> real(fa x) /\ &0 <= Re(fa x)) /\
            measure_integrable ta fa /\
            (!j. j IN s ==> measure_integrable (ts j) (f j)) /\
            (!j. j IN s /\ ~(j IN t)
                 ==> !x. x IN measure_carrier (ts j)
                         ==> real(f j x) /\ &0 <= Re(f j x))
            ==> measure_integrable nu
                  (\b:A. fa ((qa:A->B) b) *
                         cproduct s (\j. f j ((p:K->A->C) j b)) *
                         Cx((w:A->real) b)) /\
                measure_integral nu
                  (\b. fa (qa b) * cproduct s (\j. f j (p j b)) * Cx(w b)) =
                measure_integral ta fa *
                cproduct s (\j. measure_integral (ts j) (f j))`
  (LABEL_TAC "P1") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY] THEN
      MAP_EVERY X_GEN_TAC [`fa:B->complex`; `f:K->C->complex`] THEN
      INTRO_TAC "a1 a2 a3 a4" THEN
      MP_TAC(ISPECL [`ta:B measure_space`; `fa:B->complex`]
        ORBM_INTEGRAL_NONNEG_CX) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; INTRO_TAC "b1 b2 b3 b4"] THEN
      SUBGOAL_THEN
       `!j:K. j IN s
              ==> (!x. x IN measure_carrier (ts j)
                       ==> (f:K->C->complex) j x = Cx(Re(f j x))) /\
                  measure_real_integrable (ts j) (\x. Re(f j x)) /\
                  measure_integral (ts j) (f j) =
                  Cx(measure_real_integral (ts j) (\x. Re(f j x)))`
      (LABEL_TAC "J") THENL
       [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`(ts:K->C measure_space) j`; `(f:K->C->complex) j`]
          ORBM_INTEGRAL_NONNEG_CX) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "a3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            USE_THEN "a4" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
        ALL_TAC] THEN
      USE_THEN "R" (MP_TAC o SPECL
       [`\x:B. Re((fa:B->complex) x)`;
        `\(j:K) (x:C). Re((f:K->C->complex) j x)`]) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `j:K` THEN DISCH_TAC THEN CONJ_TAC THENL
           [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
            USE_THEN "a4" (MP_TAC o SPEC `j:K`) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
            USE_THEN "J" (MP_TAC o SPEC `j:K`) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)]];
        INTRO_TAC "r1 r2"] THEN
      MP_TAC(ISPECL
       [`nu:A measure_space`;
        `\b:A. (fa:B->complex) ((qa:A->B) b) *
               cproduct s (\j:K. (f:K->C->complex) j ((p:K->A->C) j b)) *
               Cx((w:A->real) b)`;
        `\b:A. Cx(Re((fa:B->complex) ((qa:A->B) b)) *
                  product s (\j:K. Re((f:K->C->complex) j
                                      ((p:K->A->C) j b))) *
                  (w:A->real) b)`] MEASURE_INTEGRAL_EQ_ON) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        REWRITE_TAC[CX_MUL] THEN BINOP_TAC THENL
         [USE_THEN "b2" MATCH_MP_TAC THEN
          USE_THEN "ca" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          AP_THM_TAC THEN AP_TERM_TAC THEN
          MP_TAC(ISPECL
           [`\j:K. Re((f:K->C->complex) j ((p:K->A->C) j (b:A)))`;
            `s:K->bool`] CX_PRODUCT) THEN
          REWRITE_TAC[] THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
          MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN
          USE_THEN "J" (MP_TAC o SPEC `j:K`) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
          USE_THEN "cj" MATCH_MP_TAC THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX; MEASURE_INTEGRAL_CX] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "r2" SUBST1_TAC THEN USE_THEN "b4" SUBST1_TAC THEN
      REWRITE_TAC[CX_MUL] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`\j:K. measure_real_integral ((ts:K->C measure_space) j)
                 (\x. Re((f:K->C->complex) j x))`;
        `s:K->bool`] CX_PRODUCT) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "J" (MP_TAC o SPEC `j:K`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:K`; `t:K->bool`] THEN
    INTRO_TAC "IH nc ft" THEN
    MAP_EVERY X_GEN_TAC [`fa:B->complex`; `f:K->C->complex`] THEN
    REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
    INTRO_TAC "a1 a2 a3 a4" THEN
    ASM_CASES_TAC `(c:K) IN s` THENL
     [ALL_TAC;
      USE_THEN "IH" (MP_TAC o SPECL [`fa:B->complex`; `f:K->C->complex`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `j:K` THEN STRIP_TAC THEN
          USE_THEN "a4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `~((c:K) IN s)` THEN UNDISCH_TAC `(j:K) IN s` THEN
          MESON_TAC[]];
        DISCH_THEN ACCEPT_TAC]] THEN
    MP_TAC(ISPECL [`(ts:K->C measure_space) c`; `(f:K->C->complex) c`]
      ORBM_COMPLEX_FOUR_NONNEG_PARTS) THEN
    ANTS_TAC THENL
     [USE_THEN "a3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:C->real` (X_CHOOSE_THEN `u2:C->real`
     (X_CHOOSE_THEN `u3:C->real` (X_CHOOSE_THEN `u4:C->real`
       (DESTRUCT_TAC "p1 p2 p3 p4 i1 i2 i3 i4 dec"))))) THEN
    SUBGOAL_THEN
     `!u:C->real.
        (!x. &0 <= u x) /\ measure_real_integrable (ts (c:K)) u
        ==> measure_integrable nu
              (\b:A. (fa:B->complex) ((qa:A->B) b) *
                     cproduct s
                      (\j. (if j = c then (\x. Cx(u x))
                            else (f:K->C->complex) j) ((p:K->A->C) j b)) *
                     Cx((w:A->real) b)) /\
            measure_integral nu
              (\b. fa (qa b) *
                   cproduct s
                    (\j. (if j = c then (\x. Cx(u x)) else f j) (p j b)) *
                   Cx(w b)) =
            measure_integral ta fa *
            cproduct s
             (\j. measure_integral (ts j)
                    (if j = c then (\x. Cx(u x)) else f j))`
    (LABEL_TAC "U") THENL
     [X_GEN_TAC `u:C->real` THEN INTRO_TAC "u1 u2" THEN
      USE_THEN "IH" (MP_TAC o SPECL
       [`fa:B->complex`;
        `\j:K. if j = c then (\x:C. Cx(u x)) else (f:K->C->complex) j`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `j:K` THEN DISCH_TAC THEN COND_CASES_TAC THENL
         [ASM_REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX];
          USE_THEN "a3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        X_GEN_TAC `j:K` THEN STRIP_TAC THEN X_GEN_TAC `x:C` THEN
        DISCH_TAC THEN COND_CASES_TAC THENL
         [ASM_REWRITE_TAC[REAL_CX; RE_CX];
          USE_THEN "a4" (MP_TAC o SPEC `j:K`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    USE_THEN "U" (MP_TAC o SPEC `u1:C->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "v1 w1"] THEN
    USE_THEN "U" (MP_TAC o SPEC `u2:C->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "v2 w2"] THEN
    USE_THEN "U" (MP_TAC o SPEC `u3:C->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "v3 w3"] THEN
    USE_THEN "U" (MP_TAC o SPEC `u4:C->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "v4 w4"] THEN
    SUBGOAL_THEN
     `(\b:A. (fa:B->complex) ((qa:A->B) b) *
             cproduct s (\j:K. (f:K->C->complex) j ((p:K->A->C) j b)) *
             Cx((w:A->real) b)) =
      (\b. (fa (qa b) *
            cproduct s
             (\j. (if j = c then (\x. Cx((u1:C->real) x)) else f j)
                  (p j b)) * Cx(w b) -
            fa (qa b) *
            cproduct s
             (\j. (if j = c then (\x. Cx((u2:C->real) x)) else f j)
                  (p j b)) * Cx(w b)) +
           ii *
           (fa (qa b) *
            cproduct s
             (\j. (if j = c then (\x. Cx((u3:C->real) x)) else f j)
                  (p j b)) * Cx(w b) -
            fa (qa b) *
            cproduct s
             (\j. (if j = c then (\x. Cx((u4:C->real) x)) else f j)
                  (p j b)) * Cx(w b)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `b:A` THEN
      SUBGOAL_THEN
       `!u:C->real.
          cproduct s
           (\j:K. (if j = c then (\x. Cx(u x)) else (f:K->C->complex) j)
                  ((p:K->A->C) j (b:A))) =
          Cx(u (p c b)) * cproduct (s DELETE c) (\j. f j (p j b))`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        MP_TAC(ISPECL
         [`s:K->bool`; `c:K`;
          `\j:K. (f:K->C->complex) j ((p:K->A->C) j (b:A))`;
          `Cx((u:C->real) ((p:K->A->C) c (b:A)))`]
         ORBM_CPRODUCT_UPDATE) THEN
        REWRITE_TAC[] THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `cproduct s (\j:K. (f:K->C->complex) j ((p:K->A->C) j (b:A))) =
        f c (p c b) * cproduct (s DELETE c) (\j. f j (p j b))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL
         [`\j:K. (f:K->C->complex) j ((p:K->A->C) j (b:A))`; `s:K->bool`;
          `c:K`] CPRODUCT_DELETE_GEN) THEN
        REWRITE_TAC[] THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN(ACCEPT_TAC o SYM)];
        ALL_TAC] THEN
      USE_THEN "dec" (fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    USE_THEN "v1" (fun v1 -> USE_THEN "v2" (fun v2 ->
     USE_THEN "v3" (fun v3 -> USE_THEN "v4" (fun v4 ->
       MP_TAC(MATCH_MP ORBM_MEASURE_INTEGRAL_FOUR_TERMS
               (CONJ v1 (CONJ v2 (CONJ v3 v4)))))))) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "w1" SUBST1_TAC THEN USE_THEN "w2" SUBST1_TAC THEN
    USE_THEN "w3" SUBST1_TAC THEN USE_THEN "w4" SUBST1_TAC THEN
    SUBGOAL_THEN
     `!u:C->real.
        cproduct s
         (\j:K. measure_integral ((ts:K->C measure_space) j)
                  (if j = c then (\x. Cx(u x)) else (f:K->C->complex) j)) =
        Cx(measure_real_integral (ts c) u) *
        cproduct (s DELETE c) (\j. measure_integral (ts j) (f j))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL
       [`s:K->bool`; `c:K`;
        `\j:K. measure_integral ((ts:K->C measure_space) j)
                 ((f:K->C->complex) j)`;
        `Cx(measure_real_integral ((ts:K->C measure_space) c)
              (u:C->real))`] ORBM_CPRODUCT_UPDATE) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[MEASURE_INTEGRAL_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cproduct s (\j:K. measure_integral ((ts:K->C measure_space) j)
                          ((f:K->C->complex) j)) =
      measure_integral (ts c) (f c) *
      cproduct (s DELETE c) (\j. measure_integral (ts j) (f j))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`\j:K. measure_integral ((ts:K->C measure_space) j)
                 ((f:K->C->complex) j)`; `s:K->bool`; `c:K`]
       CPRODUCT_DELETE_GEN) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integral ((ts:K->C measure_space) c) ((f:K->C->complex) c) =
      (Cx(measure_real_integral (ts c) (u1:C->real)) -
       Cx(measure_real_integral (ts c) (u2:C->real))) +
      ii * (Cx(measure_real_integral (ts c) (u3:C->real)) -
            Cx(measure_real_integral (ts c) (u4:C->real)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(f:K->C->complex) c =
        (\x. (Cx((u1:C->real) x) - Cx((u2:C->real) x)) +
             ii * (Cx((u3:C->real) x) - Cx((u4:C->real) x)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN USE_THEN "dec" ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`(ts:K->C measure_space) c`; `\x:C. Cx((u1:C->real) x)`;
        `\x:C. Cx((u2:C->real) x)`; `\x:C. Cx((u3:C->real) x)`;
        `\x:C. Cx((u4:C->real) x)`] ORBM_MEASURE_INTEGRAL_FOUR_TERMS) THEN
      REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX; MEASURE_INTEGRAL_CX] THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      ALL_TAC] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`fa:B->complex`; `f:K->C->complex`] THEN
  INTRO_TAC "g1 g2" THEN
  MP_TAC(ISPECL [`ta:B measure_space`; `fa:B->complex`]
    ORBM_COMPLEX_FOUR_NONNEG_PARTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:B->real` (X_CHOOSE_THEN `u2:B->real`
   (X_CHOOSE_THEN `u3:B->real` (X_CHOOSE_THEN `u4:B->real`
     (DESTRUCT_TAC "p1 p2 p3 p4 i1 i2 i3 i4 dec"))))) THEN
  SUBGOAL_THEN
   `!u:B->real.
      (!x. &0 <= u x) /\ measure_real_integrable ta u
      ==> measure_integrable nu
            (\b:A. Cx(u ((qa:A->B) b)) *
                   cproduct s (\j:K. (f:K->C->complex) j ((p:K->A->C) j b)) *
                   Cx((w:A->real) b)) /\
          measure_integral nu
            (\b. Cx(u (qa b)) * cproduct s (\j. f j (p j b)) * Cx(w b)) =
          Cx(measure_real_integral ta u) *
          cproduct s (\j. measure_integral (ts j) (f j))`
  (LABEL_TAC "U") THENL
   [X_GEN_TAC `u:B->real` THEN INTRO_TAC "u1 u2" THEN
    USE_THEN "P1" (MP_TAC o SPEC `s:K->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\x:B. Cx((u:B->real) x)`; `f:K->C->complex`]) THEN
    REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX; MEASURE_INTEGRAL_CX;
                REAL_CX; RE_CX] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MESON_TAC[]];
    ALL_TAC] THEN
  USE_THEN "U" (MP_TAC o SPEC `u1:B->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "v1 w1"] THEN
  USE_THEN "U" (MP_TAC o SPEC `u2:B->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "v2 w2"] THEN
  USE_THEN "U" (MP_TAC o SPEC `u3:B->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "v3 w3"] THEN
  USE_THEN "U" (MP_TAC o SPEC `u4:B->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "v4 w4"] THEN
  SUBGOAL_THEN
   `(\b:A. (fa:B->complex) ((qa:A->B) b) *
           cproduct s (\j:K. (f:K->C->complex) j ((p:K->A->C) j b)) *
           Cx((w:A->real) b)) =
    (\b. (Cx((u1:B->real) (qa b)) *
          cproduct s (\j. f j (p j b)) * Cx(w b) -
          Cx((u2:B->real) (qa b)) *
          cproduct s (\j. f j (p j b)) * Cx(w b)) +
         ii *
         (Cx((u3:B->real) (qa b)) *
          cproduct s (\j. f j (p j b)) * Cx(w b) -
          Cx((u4:B->real) (qa b)) *
          cproduct s (\j. f j (p j b)) * Cx(w b)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `b:A` THEN
    USE_THEN "dec" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "v1" (fun v1 -> USE_THEN "v2" (fun v2 ->
   USE_THEN "v3" (fun v3 -> USE_THEN "v4" (fun v4 ->
     MP_TAC(MATCH_MP ORBM_MEASURE_INTEGRAL_FOUR_TERMS
             (CONJ v1 (CONJ v2 (CONJ v3 v4)))))))) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "w1" SUBST1_TAC THEN USE_THEN "w2" SUBST1_TAC THEN
  USE_THEN "w3" SUBST1_TAC THEN USE_THEN "w4" SUBST1_TAC THEN
  SUBGOAL_THEN
   `measure_integral ta (fa:B->complex) =
    (Cx(measure_real_integral ta (u1:B->real)) -
     Cx(measure_real_integral ta (u2:B->real))) +
    ii * (Cx(measure_real_integral ta (u3:B->real)) -
          Cx(measure_real_integral ta (u4:B->real)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(fa:B->complex) =
      (\x. (Cx((u1:B->real) x) - Cx((u2:B->real) x)) +
           ii * (Cx((u3:B->real) x) - Cx((u4:B->real) x)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN USE_THEN "dec" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ta:B measure_space`; `\x:B. Cx((u1:B->real) x)`;
      `\x:B. Cx((u2:B->real) x)`; `\x:B. Cx((u3:B->real) x)`;
      `\x:B. Cx((u4:B->real) x)`] ORBM_MEASURE_INTEGRAL_FOUR_TERMS) THEN
    REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX; MEASURE_INTEGRAL_CX] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The engine HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL (haarconstruct.ml)*)
(* with ONE group ga in place of the finite family A i, for complex          *)
(* integrable functions. The compactness hypothesis is asked for boxes of    *)
(* compact sets c j with c j SUBSET U j for almost all j (this implies the   *)
(* engine's hypothesis, where c j = U j for almost all j).                   *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_COMPLEX = prove
 (`!(H:A group) (toph:A topology) (nu:A measure_space)
    (ga:B group) (topa:B topology) (qa:A->B)
    (ks:K->bool) (G:K->C group) (topg:K->C topology) (p:K->A->C)
    (U:K->C->bool).
      haar_measure H toph nu /\ second_countable toph /\
      (?m. haar_measure ga topa m) /\ second_countable topa /\
      group_homomorphism (H,ga) qa /\ continuous_map (toph,topa) qa /\
      (!j. j IN ks
           ==> (?m. haar_measure (G j) (topg j) m) /\
               second_countable (topg j) /\
               group_homomorphism (H,G j) (p j) /\
               continuous_map (toph,topg j) (p j) /\
               (U j) subgroup_of (G j) /\
               compact_in (topg j) (U j) /\ open_in (topg j) (U j)) /\
      (!s. FINITE s /\ s SUBSET ks
           ==> open_in toph
                {b | b IN group_carrier H /\
                     !j. j IN ks DIFF s ==> p j b IN U j}) /\
      (!s y x. FINITE s /\ s SUBSET ks /\
               y IN group_carrier ga /\
               (!j. j IN ks ==> x j IN group_carrier (G j)) /\
               (!j. j IN ks DIFF s ==> x j IN U j)
               ==> ?b. b IN group_carrier H /\ qa b = y /\
                       (!j. j IN ks ==> p j b = x j)) /\
      (!d c. compact_in topa d /\
             (!j. j IN ks ==> compact_in (topg j) (c j)) /\
             FINITE {j | j IN ks /\ ~(c j SUBSET U j)}
             ==> compact_in toph
                  {b | b IN group_carrier H /\ qa b IN d /\
                       (!j. j IN ks ==> p j b IN c j)})
      ==> ?(ta:B measure_space) (ts:K->C measure_space).
            haar_measure ga topa ta /\
            (!j. j IN ks
                 ==> haar_measure (G j) (topg j) (ts j) /\
                     U j IN measure_finite (ts j) /\
                     measure_value (ts j) (U j) = &1) /\
            !s (fa:B->complex) (f:K->C->complex).
              FINITE s /\ s SUBSET ks /\
              measure_integrable ta fa /\
              (!j. j IN s ==> measure_integrable (ts j) (f j))
              ==> measure_integrable nu
                   (\b. if !j. j IN ks DIFF s ==> p j b IN U j
                        then fa (qa b) * cproduct s (\j. f j (p j b))
                        else Cx(&0)) /\
                  measure_integral nu
                   (\b. if !j. j IN ks DIFF s ==> p j b IN U j
                        then fa (qa b) * cproduct s (\j. f j (p j b))
                        else Cx(&0)) =
                  measure_integral ta fa *
                  cproduct s (\j. measure_integral (ts j) (f j))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "hn sn ea sa qh qc hj ho hs hb" THEN
  MP_TAC(ISPECL
   [`H:A group`; `toph:A topology`; `nu:A measure_space`;
    `{one}`; `\i:1. (ga:B group)`; `\i:1. (topa:B topology)`;
    `\i:1. (qa:A->B)`;
    `ks:K->bool`; `G:K->C group`; `topg:K->C topology`; `p:K->A->C`;
    `U:K->C->bool`] HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`s:K->bool`; `y:1->B`; `x:K->C`] THEN
      STRIP_TAC THEN
      USE_THEN "hs" (MP_TAC o SPECL
       [`s:K->bool`; `(y:1->B) one`; `x:K->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`d:1->B->bool`; `c:K->C->bool`] THEN
      STRIP_TAC THEN
      USE_THEN "hb" (MP_TAC o SPECL
       [`(d:1->B->bool) one`; `c:K->C->bool`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
         (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[SUBSET_REFL];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nua:(1->B)measure_space`
   (X_CHOOSE_THEN `ts:K->C measure_space`
     (DESTRUCT_TAC "na nj R"))) THEN
  ABBREV_TAC
   `ta = pushforward_measure (\y:1->B. y one) (group_carrier (ga:B group))
           (nua:(1->B)measure_space)` THEN
  MAP_EVERY EXISTS_TAC [`ta:B measure_space`; `ts:K->C measure_space`] THEN
  SUBGOAL_THEN `haar_measure (ga:B group) topa (ta:B measure_space)`
  (LABEL_TAC "ht") THENL
   [EXPAND_TAC "ta" THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`product_group {one} (\i:1. (ga:B group))`;
      `product_topology {one} (\i:1. (topa:B topology))`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`\i:1. (ga:B group)`; `one`]
        GROUP_ISOMORPHISM_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[];
      MP_TAC(ISPECL [`\i:1. (topa:B topology)`; `one`]
        HOMEOMORPHIC_MAP_PRODUCT_PROJECTION_SING) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (nu:A measure_space) = group_carrier (H:A group) /\
    measure_carrier (ta:B measure_space) = group_carrier (ga:B group) /\
    measure_carrier (nua:(1->B)measure_space) =
    group_carrier (product_group {one} (\i:1. (ga:B group)))`
  (DESTRUCT_TAC "cn ct ca") THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC ORBM_HAAR_MEASURE_CARRIER THENL
     [EXISTS_TAC `toph:A topology`;
      EXISTS_TAC `topa:B topology`;
      EXISTS_TAC `product_topology {one} (\i:1. (topa:B topology))`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:K. j IN ks
          ==> measure_carrier ((ts:K->C measure_space) j) =
              group_carrier ((G:K->C group) j)`
  (LABEL_TAC "K1") THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBM_HAAR_MEASURE_CARRIER THEN
    EXISTS_TAC `(topg:K->C topology) j` THEN
    USE_THEN "nj" (MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!b:A. b IN group_carrier H ==> (qa:A->B) b IN group_carrier ga) /\
    (!j b. j IN ks /\ b IN group_carrier H
           ==> (p:K->A->C) j b IN group_carrier (G j))`
  (DESTRUCT_TAC "qin pin") THENL
   [CONJ_TAC THENL
     [USE_THEN "qh" MP_TAC THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`j:K`; `b:A`] THEN STRIP_TAC THEN
      USE_THEN "hj" (MP_TAC o SPEC `j:K`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ha:B->real.
      (measure_real_integrable ta ha <=>
       measure_real_integrable nua (\y:1->B. ha (y one))) /\
      measure_real_integral ta ha =
      measure_real_integral nua (\y:1->B. ha (y one))`
  (LABEL_TAC "K3") THENL
   [GEN_TAC THEN EXPAND_TAC "ta" THEN
    MP_TAC(ISPECL
     [`\y:1->B. y one`; `group_carrier (ga:B group)`;
      `nua:(1->B)measure_space`; `ha:B->real`]
     MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ca" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:K->bool`; `fa:B->complex`; `f:K->C->complex`] THEN
  INTRO_TAC "fs sk ia ij" THEN
  SUBGOAL_THEN
   `(\b:A. if !j. j IN ks DIFF s ==> (p:K->A->C) j b IN U j
           then (fa:B->complex) ((qa:A->B) b) *
                cproduct s (\j. (f:K->C->complex) j (p j b))
           else Cx(&0)) =
    (\b. fa (qa b) * cproduct s (\j. f j (p j b)) *
         Cx(if !j. j IN ks DIFF s ==> p j b IN U j then &1 else &0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `b:A` THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nu:A measure_space`; `ta:B measure_space`; `qa:A->B`; `s:K->bool`;
    `ts:K->C measure_space`; `p:K->A->C`;
    `\b:A. if !j. j IN ks DIFF s ==> (p:K->A->C) j b IN U j
           then &1 else (&0:real)`] ORBM_INTEGRAL_COMPLEX_OF_NONNEG) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ct" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "qin" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`j:K`; `b:A`] THEN
      USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      SUBGOAL_THEN `(j:K) IN ks` ASSUME_TAC THENL
       [UNDISCH_TAC `(j:K) IN s` THEN UNDISCH_TAC `(s:K->bool) SUBSET ks` THEN
        SET_TAC[];
        ALL_TAC] THEN
      USE_THEN "K1" (MP_TAC o SPEC `j:K`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "pin" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`ha:B->real`; `h:K->C->real`] THEN
      USE_THEN "ct" (fun th -> REWRITE_TAC[th]) THEN
      INTRO_TAC "n1 n2 n3" THEN
      USE_THEN "R" (MP_TAC o SPECL
       [`s:K->bool`; `\y:1->B. (ha:B->real) (y one)`; `h:K->C->real`]) THEN
      REWRITE_TAC[RESTRICTION; IN_SING] THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `y:1->B` THEN
          REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_SING] THEN
          DISCH_THEN(MP_TAC o SPEC `one` o CONJUNCT2) THEN
          REWRITE_TAC[] THEN USE_THEN "n1" MATCH_ACCEPT_TAC;
          USE_THEN "K3" (fun th ->
            REWRITE_TAC[GSYM(CONJUNCT1(SPEC `ha:B->real` th))]) THEN
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `j:K` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(j:K) IN ks` ASSUME_TAC THENL
           [UNDISCH_TAC `(j:K) IN s` THEN
            UNDISCH_TAC `(s:K->bool) SUBSET ks` THEN SET_TAC[];
            ALL_TAC] THEN
          USE_THEN "K1" (MP_TAC o SPEC `j:K`) THEN
          ANTS_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
          USE_THEN "n3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        USE_THEN "K3" (fun th ->
          REWRITE_TAC[CONJUNCT2(SPEC `ha:B->real` th)]) THEN
        DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN(MP_TAC o SPECL [`fa:B->complex`; `f:K->C->complex`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]]);;

(* ========================================================================= *)
(* PART 2. Groups, matrices, topology.                                       *)
(* ========================================================================= *)

(* The centralizer of an element of a Hausdorff topological group is closed. *)

let CLOSED_IN_GROUP_CENTRALIZER_SING = prove
 (`!(G:A group) (top:A topology) (c:A).
     topological_group G top /\ hausdorff_space top /\ c IN group_carrier G
     ==> closed_in top (group_centralizer G {c})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (top,top) (group_inv (G:A group))`
  ASSUME_TAC THENL [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_centralizer G {c:A} =
    {x | x IN topspace top /\ group_conjugation G x c IN {c}}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_CENTRALIZER; SING_SUBSET] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_SELF];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `top:A topology` THEN CONJ_TAC THENL
   [REWRITE_TAC[group_conjugation] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; ETA_AX];
    MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN ASM_REWRITE_TAC[]]);;

(* The integral units of GL_2 over a subring form a subgroup.                *)

let ORBM_INTEGRAL_UNITS_SET_SUBGROUP = prove
 (`!(r:A ring) (u:A->bool).
     u subring_of r
     ==> integral_units_set r u subgroup_of general_linear_group r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated r (u:A->bool)`; `r:A ring`; `\x:A. x`]
    INTEGRAL_UNITS_SET_IMAGE_EQ) THEN
  REWRITE_TAC[RING_MONOMORPHISM_INCLUSION; IMAGE_ID] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC
   `general_linear_group (subring_generated r (u:A->bool)):(A^2^2)group` THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION]);;

(* Entries of an invertible 2 x 2 matrix, of its inverse, and their images   *)
(* under a ring homomorphism.                                                *)

let ORBM_RING_MATRIX_MAP_ENTRIES = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (b:A^2^2) i l.
     ring_homomorphism (r,r') f /\
     b IN group_carrier(general_linear_group r) /\
     1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
     ==> b$i$l IN ring_carrier r /\
         (ring_matrix_inv r b)$i$l IN ring_carrier r /\
         f(b$i$l) = (ring_matrix_map f b)$i$l /\
         f((ring_matrix_inv r b)$i$l) =
         (ring_matrix_inv r' (ring_matrix_map f b))$i$l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `b:A^2^2`]
    RING_MATRIX_MAP_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  MP_TAC(ISPECL [`r:A ring`; `b:A^2^2`] RING_MATRIX_INV) THEN
  UNDISCH_TAC
   `(b:A^2^2) IN group_carrier(general_linear_group (r:A ring))` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix; DIMINDEX_2] THEN
  ASM_MESON_TAC[]);;

let ORBM_RING_MATRIX_MAP_IN_INTEGRAL_UNITS_SET = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (u:B->bool) (b:A^2^2).
     ring_homomorphism (r,r') f /\
     b IN group_carrier(general_linear_group r)
     ==> (ring_matrix_map f b IN integral_units_set r' u <=>
          !i l. 1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
                ==> f(b$i$l) IN u /\ f((ring_matrix_inv r b)$i$l) IN u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `b:A^2^2`]
    RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `b:A^2^2`]
    RING_MATRIX_MAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  REWRITE_TAC[integral_units_set; integral_matrix_set; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN MESON_TAC[]);;

(* A matrix with a right inverse is in GL_N (commutative rings).             *)

let ORBM_GENERAL_LINEAR_GROUP_RIGHT_INVERSE = prove
 (`!(r:A ring) (b:A^N^N) (b':A^N^N).
     ring_matrix r b /\ ring_matrix r b' /\
     ring_matrix_mul r b b' = ring_matrix_1 r
     ==> b IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_unit; RING_MATRIX_DET] THEN
  EXISTS_TAC `ring_matrix_det r (b':A^N^N)` THEN
  REWRITE_TAC[RING_MATRIX_DET] THEN
  MP_TAC(ISPECL [`r:A ring`; `b:A^N^N`; `b':A^N^N`] RING_MATRIX_DET_MUL) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* Matrix maps entry by entry.                                               *)

let ORBM_RING_MATRIX_MAP_EQ_COMPONENT = prove
 (`!(f:A->B) (m:A^2^2) (m':A^2^2) i l.
     ring_matrix_map f m = ring_matrix_map f m' /\
     1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
     ==> f(m$i$l) = f(m'$i$l)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\(x:B^2^2). x$i$l`) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2]);;

let ORBM_RING_MATRIX_MAP_EQ = prove
 (`!(f:A->B) (m:A^2^2) (y:B^2^2).
     (!i l. 1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2 ==> f(m$i$l) = y$i$l)
     ==> ring_matrix_map f m = y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2]);;

(* A family of ring maps that is jointly injective is jointly injective on   *)
(* matrices.                                                                 *)

let ORBM_RING_MATRIX_MAP_JOINTLY_INJECTIVE = prove
 (`!(r:A ring) (ea:A->B) (ks:K->bool) (ej:K->A->C).
     (!z w. z IN ring_carrier r /\ w IN ring_carrier r /\ ea z = ea w /\
            (!j. j IN ks ==> ej j z = ej j w)
            ==> z = w)
     ==> !(m:A^2^2) (m':A^2^2).
           ring_matrix r m /\ ring_matrix r m' /\
           ring_matrix_map ea m = ring_matrix_map ea m' /\
           (!j. j IN ks
                ==> ring_matrix_map (ej j) m = ring_matrix_map (ej j) m')
           ==> m = m'`,
  REPEAT GEN_TAC THEN INTRO_TAC "inj" THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ORBM_RING_MATRIX_MAP_EQ_COMPONENT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBM_RING_MATRIX_MAP_EQ_COMPONENT THEN ASM_SIMP_TAC[]]);;

let ORBM_GENERAL_LINEAR_ENTRIES_IN_CARRIER = prove
 (`!(r:A ring) (b:A^2^2) i l.
     b IN group_carrier(general_linear_group r) /\
     1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
     ==> b$i$l IN ring_carrier r /\
         (ring_matrix_inv r b)$i$l IN ring_carrier r`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `b:A^2^2`] RING_MATRIX_INV) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix; DIMINDEX_2] THEN
  MESON_TAC[]);;

(* Open boxes of GL_2 from open boxes of the ring.                           *)

let ORBM_GL2_OPEN_BOX = prove
 (`!(r:A ring) (top:A topology) (ks:K->bool) (rj:K->C ring)
    (ej:K->A->C) (oj:K->C->bool) (s:K->bool).
     topological_ring r top /\
     (!j. j IN ks ==> ring_homomorphism (r,rj j) (ej j)) /\
     open_in top {x | x IN ring_carrier r /\
                      !j. j IN ks DIFF s ==> ej j x IN oj j}
     ==> open_in (general_linear_topology r top)
           {b:A^2^2 | b IN group_carrier(general_linear_group r) /\
                      !j. j IN ks DIFF s
                          ==> ring_matrix_map (ej j) b IN
                              integral_units_set (rj j) (oj j)}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC OPEN_IN_GENERAL_LINEAR_ENTRIES_IN THEN
  EXISTS_TAC
   `\(i:num) (l:num).
       {x:A | x IN ring_carrier r /\
              !j:K. j IN ks DIFF s ==> (ej:K->A->C) j x IN oj j}` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:A^2^2` THEN REWRITE_TAC[IN_ELIM_THM; DIMINDEX_2] THEN
  ASM_CASES_TAC `(b:A^2^2) IN group_carrier(general_linear_group r)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j:K. j IN ks DIFF s
          ==> (ring_matrix_map ((ej:K->A->C) j) (b:A^2^2) IN
               integral_units_set (rj j) (oj j) <=>
               !i l. 1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
                     ==> ej j (b$i$l) IN oj j /\
                         ej j ((ring_matrix_inv r b)$i$l) IN oj j)`
   (fun th -> SIMP_TAC[th]) THENL
   [REWRITE_TAC[IN_DIFF] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ORBM_RING_MATRIX_MAP_IN_INTEGRAL_UNITS_SET THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `b:A^2^2`]
    ORBM_GENERAL_LINEAR_ENTRIES_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* Gluing 2 x 2 matrices, and invertible ones, from gluing in the ring.      *)

let ORBM_GENERAL_LINEAR_MUL_RINV = prove
 (`!(r:A ring) (b:A^N^N).
     b IN group_carrier(general_linear_group r)
     ==> ring_matrix_mul r b (ring_matrix_inv r b) = ring_matrix_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group r:(A^N^N)group`; `b:A^N^N`]
    GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

let ORBM_RING_MATRIX_MAP_MUL_EQ_1 = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (b:A^2^2) (d:A^2^2) (y:B^2^2).
     ring_homomorphism (r,r') f /\ ring_matrix r b /\ ring_matrix r d /\
     y IN group_carrier(general_linear_group r') /\
     ring_matrix_map f b = y /\ ring_matrix_map f d = ring_matrix_inv r' y
     ==> ring_matrix_map f (ring_matrix_mul r b d) =
         ring_matrix_map f (ring_matrix_1 r:A^2^2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1 th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `b:A^2^2`; `d:A^2^2`]
    RING_MATRIX_MAP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ORBM_GENERAL_LINEAR_MUL_RINV THEN ASM_REWRITE_TAC[]);;

let ORBM_MAT2_GLUE = prove
 (`!(r:A ring) (ra:B ring) (ea:A->B) (ks:K->bool) (rj:K->C ring)
    (ej:K->A->C) (oj:K->C->bool) (s:K->bool).
     (!y x. y IN ring_carrier ra /\
            (!j. j IN ks ==> x j IN ring_carrier (rj j)) /\
            (!j. j IN ks DIFF s ==> x j IN oj j)
            ==> ?z. z IN ring_carrier r /\ ea z = y /\
                    !j. j IN ks ==> ej j z = x j)
     ==> !(y:B^2^2) (x:K->C^2^2).
           ring_matrix ra y /\
           (!j. j IN ks ==> ring_matrix (rj j) (x j)) /\
           (!j. j IN ks DIFF s ==> x j IN integral_matrix_set (oj j))
           ==> ?b:A^2^2. ring_matrix r b /\ ring_matrix_map ea b = y /\
                         !j. j IN ks ==> ring_matrix_map (ej j) b = x j`,
  REPEAT GEN_TAC THEN INTRO_TAC "glue" THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; integral_matrix_set; IN_ELIM_THM; DIMINDEX_2] THEN
  INTRO_TAC "y x xo" THEN
  SUBGOAL_THEN
   `!i l. ?z:A. 1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
                ==> z IN ring_carrier r /\
                    (ea:A->B) z = (y:B^2^2)$i$l /\
                    !j:K. j IN ks
                          ==> (ej:K->A->C) j z = (x j:C^2^2)$i$l`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    USE_THEN "glue" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `z:num->num->A` THEN INTRO_TAC "z" THEN
  EXISTS_TAC `(lambda i l. (z:num->num->A) i l):A^2^2` THEN
  SUBGOAL_THEN
   `!i l. 1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
          ==> ((lambda i l. (z:num->num->A) i l):A^2^2)$i$l = z i l`
  (LABEL_TAC "lam") THENL
   [SIMP_TAC[LAMBDA_BETA; DIMINDEX_2]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MATCH_MP_TAC ORBM_RING_MATRIX_MAP_EQ THEN ASM_SIMP_TAC[];
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBM_RING_MATRIX_MAP_EQ THEN ASM_SIMP_TAC[]]);;

let ORBM_GL2_GLUE = prove
 (`!(r:A ring) (ra:B ring) (ea:A->B) (ks:K->bool) (rj:K->C ring)
    (ej:K->A->C) (oj:K->C->bool) (s:K->bool).
     ring_homomorphism (r,ra) ea /\
     (!j. j IN ks ==> ring_homomorphism (r,rj j) (ej j)) /\
     (!z w. z IN ring_carrier r /\ w IN ring_carrier r /\ ea z = ea w /\
            (!j. j IN ks ==> ej j z = ej j w)
            ==> z = w) /\
     (!y x. y IN ring_carrier ra /\
            (!j. j IN ks ==> x j IN ring_carrier (rj j)) /\
            (!j. j IN ks DIFF s ==> x j IN oj j)
            ==> ?z. z IN ring_carrier r /\ ea z = y /\
                    !j. j IN ks ==> ej j z = x j)
     ==> !(y:B^2^2) (x:K->C^2^2).
           y IN group_carrier(general_linear_group ra) /\
           (!j. j IN ks
                ==> x j IN group_carrier(general_linear_group (rj j))) /\
           (!j. j IN ks DIFF s
                ==> x j IN integral_units_set (rj j) (oj j))
           ==> ?b. b IN group_carrier(general_linear_group r) /\
                   ring_matrix_map ea b = y /\
                   !j. j IN ks ==> ring_matrix_map (ej j) b = x j`,
  REPEAT GEN_TAC THEN INTRO_TAC "ha hj inj glue" THEN REPEAT GEN_TAC THEN
  INTRO_TAC "y x xo" THEN
  SUBGOAL_THEN
   `?b:A^2^2. ring_matrix r b /\ ring_matrix_map ea b = (y:B^2^2) /\
              !j:K. j IN ks
                    ==> ring_matrix_map ((ej:K->A->C) j) b = x j`
  (X_CHOOSE_THEN `b:A^2^2` (DESTRUCT_TAC "b1 b2 b3")) THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ra:B ring`; `ea:A->B`; `ks:K->bool`; `rj:K->C ring`;
      `ej:K->A->C`; `oj:K->C->bool`; `s:K->bool`] ORBM_MAT2_GLUE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC] THEN
    USE_THEN "xo" MP_TAC THEN USE_THEN "x" MP_TAC THEN
    USE_THEN "y" MP_TAC THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; integral_units_set; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d:A^2^2. ring_matrix r d /\
              ring_matrix_map ea d = ring_matrix_inv ra (y:B^2^2) /\
              !j:K. j IN ks
                    ==> ring_matrix_map ((ej:K->A->C) j) d =
                        ring_matrix_inv (rj j) (x j)`
  (X_CHOOSE_THEN `d:A^2^2` (DESTRUCT_TAC "d1 d2 d3")) THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ra:B ring`; `ea:A->B`; `ks:K->bool`; `rj:K->C ring`;
      `ej:K->A->C`; `oj:K->C->bool`; `s:K->bool`] ORBM_MAT2_GLUE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC] THEN
    REWRITE_TAC[RING_MATRIX_INV] THEN USE_THEN "xo" MP_TAC THEN
    REWRITE_TAC[integral_units_set; IN_ELIM_THM;
                CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `b:A^2^2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ORBM_GENERAL_LINEAR_GROUP_RIGHT_INVERSE THEN
  EXISTS_TAC `d:A^2^2` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `ea:A->B`; `ks:K->bool`; `ej:K->A->C`]
    ORBM_RING_MATRIX_MAP_JOINTLY_INJECTIVE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN MATCH_MP_TAC] THEN
  REWRITE_TAC[RING_MATRIX_MUL; RING_MATRIX_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ORBM_RING_MATRIX_MAP_MUL_EQ_1 THEN
    MAP_EVERY EXISTS_TAC [`ra:B ring`; `y:B^2^2`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBM_RING_MATRIX_MAP_MUL_EQ_1 THEN
    MAP_EVERY EXISTS_TAC [`(rj:K->C ring) j`; `(x:K->C^2^2) j`] THEN
    ASM_SIMP_TAC[]]);;

(* The entries of the matrices of a compact subset of GL_2, and of their     *)
(* inverses, lie in a compact set, which is inside u when the subset is      *)
(* inside the integral units over u.                                         *)

let ORBM_GL2_ENTRY_SET = prove
 (`!(r:A ring) (top:A topology) (t:A^2^2->bool).
     topspace top = ring_carrier r /\
     compact_in (general_linear_topology r top) t
     ==> ?d. compact_in top d /\
             (!b i l. b IN t /\ 1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
                      ==> b$i$l IN d /\ (ring_matrix_inv r b)$i$l IN d) /\
             (!u. t SUBSET integral_units_set r u ==> d SUBSET u)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{x:A | ?(b:A^2^2) i l.
              b IN t /\ 1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2 /\
              (x = b$i$l \/ x = (ring_matrix_inv r b)$i$l)}` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `compact_in top
       (UNIONS (IMAGE (\i. UNIONS (IMAGE
          (\l. IMAGE (\b:A^2^2. b$i$l) t UNION
               IMAGE (\b:A^2^2. (ring_matrix_inv r b)$i$l) t)
          (1..2))) (1..2)))`
    MP_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_NUMSEG] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC COMPACT_IN_UNION THEN CONJ_TAC THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `general_linear_topology r top:(A^2^2)topology` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; DIMINDEX_2];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_NUMSEG;
                  IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET; integral_units_set; integral_matrix_set;
                IN_ELIM_THM;
                CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    MESON_TAC[]]);;

(* Compact boxes of GL_2 from compact boxes of the ring (it is enough that   *)
(* the boxes of the ring lie in compact sets).                               *)

let ORBM_GL2_COMPACT_BOX = prove
 (`!(r:A ring) (top:A topology) (ra:B ring) (topa:B topology) (ea:A->B)
    (ks:K->bool) (rj:K->C ring) (topj:K->C topology) (ej:K->A->C)
    (oj:K->C->bool).
     topological_ring r top /\ hausdorff_space top /\
     topological_ring ra topa /\ hausdorff_space topa /\
     ring_homomorphism (r,ra) ea /\ continuous_map (top,topa) ea /\
     (!j. j IN ks
          ==> topological_ring (rj j) (topj j) /\ hausdorff_space (topj j) /\
              ring_homomorphism (r,rj j) (ej j) /\
              continuous_map (top,topj j) (ej j)) /\
     (!d c. compact_in topa d /\
            (!j. j IN ks ==> compact_in (topj j) (c j)) /\
            FINITE {j | j IN ks /\ ~(c j SUBSET oj j)}
            ==> ?t. compact_in top t /\
                    {z | z IN ring_carrier r /\ ea z IN d /\
                         !j. j IN ks ==> ej j z IN c j} SUBSET t)
     ==> !(d:B^2^2->bool) (c:K->C^2^2->bool).
           compact_in (general_linear_topology ra topa) d /\
           (!j. j IN ks
                ==> compact_in (general_linear_topology (rj j) (topj j))
                               (c j)) /\
           FINITE {j | j IN ks /\
                       ~(c j SUBSET integral_units_set (rj j) (oj j))}
           ==> compact_in (general_linear_topology r top)
                {b | b IN group_carrier(general_linear_group r) /\
                     ring_matrix_map ea b IN d /\
                     !j. j IN ks ==> ring_matrix_map (ej j) b IN c j}`,
  REPEAT GEN_TAC THEN INTRO_TAC "tr hr tra hra ha ca hj rc" THEN
  REPEAT GEN_TAC THEN INTRO_TAC "d c fin" THEN
  USE_THEN "tr"
   (LABEL_TAC "t1" o CONJUNCT1 o REWRITE_RULE[topological_ring]) THEN
  USE_THEN "tra"
   (LABEL_TAC "t2" o CONJUNCT1 o REWRITE_RULE[topological_ring]) THEN
  SUBGOAL_THEN
   `!j:K. j IN ks
          ==> topspace ((topj:K->C topology) j) =
              ring_carrier ((rj:K->C ring) j)`
  (LABEL_TAC "tj") THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    USE_THEN "hj" (MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[topological_ring]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ra:B ring`; `topa:B topology`; `d:B^2^2->bool`]
    ORBM_GL2_ENTRY_SET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `da:B->bool` (DESTRUCT_TAC "da1 da2 da3")) THEN
  SUBGOAL_THEN
   `?cs:K->C->bool.
      !j. j IN ks
          ==> compact_in (topj j) (cs j) /\
              (!b i l. b IN (c:K->C^2^2->bool) j /\
                       1 <= i /\ i <= 2 /\ 1 <= l /\ l <= 2
                       ==> b$i$l IN cs j /\
                           (ring_matrix_inv (rj j) b)$i$l IN cs j) /\
              (!u. c j SUBSET integral_units_set (rj j) u
                   ==> cs j SUBSET u)`
  (X_CHOOSE_THEN `cs:K->C->bool` (LABEL_TAC "cs")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBM_GL2_ENTRY_SET THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "rc" (MP_TAC o SPECL [`da:B->bool`; `cs:K->C->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      HYP MESON_TAC "cs" [];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{j:K | j IN ks /\
               ~((c:K->C^2^2->bool) j SUBSET
                 integral_units_set (rj j) (oj j))}` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "cs" MP_TAC THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zs:A->bool` (CONJUNCTS_THEN2
   (LABEL_TAC "zc")
   (LABEL_TAC "zt" o REWRITE_RULE[SUBSET; IN_ELIM_THM]))) THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `{b:A^2^2 | b IN group_carrier(general_linear_group r) /\
               !i l. 1 <= i /\ i <= dimindex(:2) /\
                     1 <= l /\ l <= dimindex(:2)
                     ==> b$i$l IN zs /\
                         (ring_matrix_inv r b)$i$l IN (zs:A->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM; DIMINDEX_2] THEN
    X_GEN_TAC `b:A^2^2` THEN INTRO_TAC "bg bd bc" THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `l:num`] THEN STRIP_TAC THEN
    CONJ_TAC THEN USE_THEN "zt" MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ra:B ring`; `ea:A->B`; `b:A^2^2`; `i:num`; `l:num`]
     ORBM_RING_MATRIX_MAP_ENTRIES) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    (CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(rj:K->C ring) j`; `(ej:K->A->C) j`; `b:A^2^2`;
      `i:num`; `l:num`] ORBM_RING_MATRIX_MAP_ENTRIES) THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `{b:A^2^2 | b IN group_carrier(general_linear_group r) /\
                 ring_matrix_map (ea:A->B) b IN d /\
                 !j:K. j IN ks
                       ==> ring_matrix_map ((ej:K->A->C) j) b IN c j} =
      {b | b IN topspace(general_linear_topology r top) /\
           ring_matrix_map ea b IN d} INTER
      {b | b IN topspace(general_linear_topology r top) /\
           !j. j IN ks ==> ring_matrix_map (ej j) b IN c j}`
    SUBST1_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; EXTENSION; IN_INTER;
                  IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `general_linear_topology ra topa:(B^2^2)topology` THEN
      REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
        CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC CLOSED_IN_FORALL_IN THEN BETA_TAC THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC
       `general_linear_topology ((rj:K->C ring) j) (topj j):
        (C^2^2)topology` THEN
      REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
        ASM_SIMP_TAC[]]]]);;

(* ========================================================================= *)
(* PART 3. The engine restricted to componentwise closed subgroups.          *)
(* ========================================================================= *)

(* An open subgroup that maps properly onto a locally compact group gives    *)
(* a Haar measure there.                                                     *)

let ORBM_HAAR_EXISTS_PROPER_IMAGE_OPEN_SUBGROUP = prove
 (`!(H:A group) (toph:A topology) (nu:A measure_space) (ga:B group)
    (topa:B topology) (qa:A->B) (w:A->bool).
     haar_measure H toph nu /\ second_countable toph /\
     topological_group ga topa /\ hausdorff_space topa /\
     locally_compact_space topa /\
     group_homomorphism (H,ga) qa /\ continuous_map (toph,topa) qa /\
     w subgroup_of H /\ open_in toph w /\
     (!y. y IN group_carrier ga ==> ?b. b IN w /\ qa b = y) /\
     (!e. compact_in topa e ==> compact_in toph {b | b IN w /\ qa b IN e})
     ==> ?m. haar_measure ga topa m`,
  REPEAT GEN_TAC THEN INTRO_TAC "nu sc tg hd lc qh qc ws wo sur prop" THEN
  EXISTS_TAC
   `pushforward_measure (qa:A->B) (group_carrier ga)
      (restrict_measure nu (w:A->bool))` THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_PROPER_EPIMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`subgroup_generated H (w:A->bool)`; `subtopology toph (w:A->bool)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_RESTRICT_OPEN_SUBGROUP THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[group_epimorphism] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE;
                IN_IMAGE] THEN
    CONJ_TAC THENL
     [USE_THEN "qh" MP_TAC THEN USE_THEN "ws" MP_TAC THEN
      REWRITE_TAC[group_homomorphism; subgroup_of; SUBSET;
                  FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      HYP MESON_TAC "sur" []];
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ws" (fun th -> REWRITE_TAC
     [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th;
      COMPACT_IN_SUBTOPOLOGY]) THEN
    CONJ_TAC THENL
     [USE_THEN "prop" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]]);;

(* The elements of a subgroup with all images in given subgroups.            *)

let ORBM_SUBGROUP_OF_PREIMAGES = prove
 (`!(H:A group) (ks:K->bool) (G:K->C group) (p:K->A->C) (U:K->C->bool)
    (hs:A->bool).
     hs subgroup_of H /\
     (!j. j IN ks ==> group_homomorphism (H,G j) (p j) /\
                      (U j) subgroup_of (G j))
     ==> {b | b IN hs /\ !j. j IN ks ==> p j b IN U j} subgroup_of H`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:K. j IN ks
          ==> {b:A | b IN group_carrier H /\ (p:K->A->C) j b IN U j}
              subgroup_of H`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `(G:K->C group) j` THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  UNDISCH_TAC `(hs:A->bool) subgroup_of H` THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN SMT_TAC[]);;

(* The first factor of a restricted product situation has a Haar measure:    *)
(* the box of the compact open subgroups maps properly onto it.              *)

let ORBM_ARCH_FACTOR_HAAR_EXISTS = prove
 (`!(H:A group) (toph:A topology) (nu:A measure_space) (ga:B group)
    (topa:B topology) (qa:A->B) (ks:K->bool) (G:K->C group)
    (p:K->A->C) (U:K->C->bool).
     haar_measure H toph nu /\ second_countable toph /\
     topological_group ga topa /\ hausdorff_space topa /\
     locally_compact_space topa /\
     group_homomorphism (H,ga) qa /\ continuous_map (toph,topa) qa /\
     (!j. j IN ks
          ==> group_homomorphism (H,G j) (p j) /\
              (U j) subgroup_of (G j)) /\
     open_in toph
       {b | b IN group_carrier H /\ !j. j IN ks ==> p j b IN U j} /\
     (!y. y IN group_carrier ga
          ==> ?b. b IN group_carrier H /\ qa b = y /\
                  !j. j IN ks ==> p j b = group_id (G j)) /\
     (!d. compact_in topa d
          ==> compact_in toph {b | b IN group_carrier H /\ qa b IN d /\
                                   !j. j IN ks ==> p j b IN U j})
     ==> ?m. haar_measure ga topa m`,
  REPEAT GEN_TAC THEN INTRO_TAC "nu sc tg hd lc qh qc pj wo sur prop" THEN
  MATCH_MP_TAC ORBM_HAAR_EXISTS_PROPER_IMAGE_OPEN_SUBGROUP THEN
  MAP_EVERY EXISTS_TAC
   [`H:A group`; `toph:A topology`; `nu:A measure_space`; `qa:A->B`;
    `{b:A | b IN group_carrier H /\
            !j:K. j IN ks ==> (p:K->A->C) j b IN U j}`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`H:A group`; `ks:K->bool`; `G:K->C group`; `p:K->A->C`;
      `U:K->C->bool`; `group_carrier (H:A group)`]
     ORBM_SUBGROUP_OF_PREIMAGES) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "sur" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_SIMP_TAC[];
    X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
    USE_THEN "prop" (MP_TAC o SPEC `e:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* Componentwise subgroups of a restricted product situation: homomorphisms, *)
(* compact open subgroups, open boxes, gluing and compact boxes again.       *)

let ORBM_RESTRICTED_BOXES = prove
 (`!(H:A group) (toph:A topology) (ga:B group) (topa:B topology) (qa:A->B)
    (ks:K->bool) (G:K->C group) (topg:K->C topology) (p:K->A->C)
    (U:K->C->bool) (hs:A->bool) (ha:B->bool) (hg:K->C->bool).
     group_homomorphism (H,ga) qa /\ continuous_map (toph,topa) qa /\
     (!j. j IN ks
          ==> group_homomorphism (H,G j) (p j) /\
              continuous_map (toph,topg j) (p j) /\
              (U j) subgroup_of (G j) /\ compact_in (topg j) (U j) /\
              open_in (topg j) (U j)) /\
     (!s. FINITE s /\ s SUBSET ks
          ==> open_in toph {b | b IN group_carrier H /\
                                !j. j IN ks DIFF s ==> p j b IN U j}) /\
     (!s y x. FINITE s /\ s SUBSET ks /\ y IN group_carrier ga /\
              (!j. j IN ks ==> x j IN group_carrier (G j)) /\
              (!j. j IN ks DIFF s ==> x j IN U j)
              ==> ?b. b IN group_carrier H /\ qa b = y /\
                      (!j. j IN ks ==> p j b = x j)) /\
     (!d c. compact_in topa d /\
            (!j. j IN ks ==> compact_in (topg j) (c j)) /\
            FINITE {j | j IN ks /\ ~(c j SUBSET U j)}
            ==> compact_in toph {b | b IN group_carrier H /\ qa b IN d /\
                                     (!j. j IN ks ==> p j b IN c j)}) /\
     hs subgroup_of H /\ ha subgroup_of ga /\
     (!j. j IN ks
          ==> (hg j) subgroup_of (G j) /\ closed_in (topg j) (hg j)) /\
     (!b. b IN group_carrier H
          ==> (b IN hs <=> qa b IN ha /\ !j. j IN ks ==> p j b IN hg j))
     ==> group_homomorphism
           (subgroup_generated H hs,subgroup_generated ga ha) qa /\
         continuous_map (subtopology toph hs,subtopology topa ha) qa /\
         (!j. j IN ks
              ==> group_homomorphism
                    (subgroup_generated H hs,
                     subgroup_generated (G j) (hg j)) (p j) /\
                  continuous_map
                    (subtopology toph hs,subtopology (topg j) (hg j))
                    (p j) /\
                  (U j INTER hg j) subgroup_of
                  (subgroup_generated (G j) (hg j)) /\
                  compact_in (subtopology (topg j) (hg j))
                             (U j INTER hg j) /\
                  open_in (subtopology (topg j) (hg j)) (U j INTER hg j)) /\
         (!s. FINITE s /\ s SUBSET ks
              ==> open_in (subtopology toph hs)
                    {b | b IN hs /\
                         !j. j IN ks DIFF s ==> p j b IN U j INTER hg j}) /\
         (!s y x. FINITE s /\ s SUBSET ks /\ y IN ha /\
                  (!j. j IN ks ==> x j IN hg j) /\
                  (!j. j IN ks DIFF s ==> x j IN U j INTER hg j)
                  ==> ?b. b IN hs /\ qa b = y /\
                          (!j. j IN ks ==> p j b = x j)) /\
         (!d c. compact_in (subtopology topa ha) d /\
                (!j. j IN ks
                     ==> compact_in (subtopology (topg j) (hg j)) (c j)) /\
                FINITE {j | j IN ks /\ ~(c j SUBSET U j INTER hg j)}
                ==> compact_in (subtopology toph hs)
                      {b | b IN hs /\ qa b IN d /\
                           (!j. j IN ks ==> p j b IN c j)})`,
  REPEAT GEN_TAC THEN INTRO_TAC "qh qc pj ob gl cb sh sa gj cr" THEN
  SUBGOAL_THEN `!b:A. b IN hs ==> b IN group_carrier H`
  (LABEL_TAC "hsub") THENL
   [USE_THEN "sh" MP_TAC THEN SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN ha ==> y IN group_carrier ga`
  (LABEL_TAC "asub") THENL
   [USE_THEN "sa" MP_TAC THEN SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:K. j IN ks
          ==> !x:C. x IN hg j ==> x IN group_carrier ((G:K->C group) j)`
  (LABEL_TAC "gsub") THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    USE_THEN "gj" (MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SIMP_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN hs
          ==> (qa:A->B) b IN ha /\
              !j:K. j IN ks ==> (p:K->A->C) j b IN hg j`
  (LABEL_TAC "qin") THENL [HYP MESON_TAC "cr hsub" []; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN HYP MESON_TAC "qin" [];
    MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                  IN_INTER] THEN
      HYP MESON_TAC "qin" []];
    X_GEN_TAC `j:K` THEN INTRO_TAC "j" THEN
    USE_THEN "pj" (MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    INTRO_TAC "p1 p2 p3 p4 p5" THEN
    USE_THEN "gj" (MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    INTRO_TAC "g1 g2" THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN HYP MESON_TAC "qin j" [];
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                    IN_INTER] THEN
        HYP MESON_TAC "qin j" []];
      USE_THEN "g1" (fun th -> REWRITE_TAC
       [MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ th;
        INTER_SUBSET]) THEN
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
      ONCE_REWRITE_TAC[INTER_COMM] THEN
      MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      EXISTS_TAC `(U:K->C->bool) j` THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `s:K->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC
     `{b:A | b IN group_carrier H /\
             !j:K. j IN ks DIFF s ==> (p:K->A->C) j b IN U j}` THEN
    CONJ_TAC THENL
     [USE_THEN "ob" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF] THEN
    HYP MESON_TAC "hsub qin" [];
    MAP_EVERY X_GEN_TAC [`s:K->bool`; `y:B`; `x:K->C`] THEN
    REWRITE_TAC[IN_INTER] THEN INTRO_TAC "fs ss y x xu" THEN
    USE_THEN "gl" (MP_TAC o SPECL [`s:K->bool`; `y:B`; `x:K->C`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        HYP MESON_TAC "y asub" [];
        HYP MESON_TAC "x gsub" [];
        HYP MESON_TAC "xu" []];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN
    INTRO_TAC "b1 b2 b3" THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cr" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`d:B->bool`; `c:K->C->bool`] THEN
    REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN INTRO_TAC "d c fin" THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    USE_THEN "cb" (MP_TAC o SPECL [`d:B->bool`; `c:K->C->bool`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [HYP MESON_TAC "d" [];
        HYP MESON_TAC "c" [];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{j:K | j IN ks /\
                 ~((c:K->C->bool) j SUBSET U j INTER hg j)}` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN MESON_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    USE_THEN "d" MP_TAC THEN USE_THEN "c" MP_TAC THEN
    USE_THEN "cr" MP_TAC THEN USE_THEN "hsub" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN SMT_TAC[]]);;

(* The complex engine for componentwise closed subgroups: the Haar measure   *)
(* of the subgroup of the first factor exists, and the measure nu of the     *)
(* subgroup hs is the product on boxes.                                      *)

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_SUBGROUPS = prove
 (`!(H:A group) (toph:A topology) (ga:B group) (topa:B topology) (qa:A->B)
    (ks:K->bool) (G:K->C group) (topg:K->C topology) (p:K->A->C)
    (U:K->C->bool) (hs:A->bool) (ha:B->bool) (hg:K->C->bool)
    (nu:A measure_space).
     second_countable toph /\
     topological_group ga topa /\ hausdorff_space topa /\
     locally_compact_space topa /\ second_countable topa /\
     group_homomorphism (H,ga) qa /\ continuous_map (toph,topa) qa /\
     (!j. j IN ks
          ==> second_countable (topg j) /\
              group_homomorphism (H,G j) (p j) /\
              continuous_map (toph,topg j) (p j) /\
              (U j) subgroup_of (G j) /\ compact_in (topg j) (U j) /\
              open_in (topg j) (U j)) /\
     (!s. FINITE s /\ s SUBSET ks
          ==> open_in toph {b | b IN group_carrier H /\
                                !j. j IN ks DIFF s ==> p j b IN U j}) /\
     (!s y x. FINITE s /\ s SUBSET ks /\ y IN group_carrier ga /\
              (!j. j IN ks ==> x j IN group_carrier (G j)) /\
              (!j. j IN ks DIFF s ==> x j IN U j)
              ==> ?b. b IN group_carrier H /\ qa b = y /\
                      (!j. j IN ks ==> p j b = x j)) /\
     (!d c. compact_in topa d /\
            (!j. j IN ks ==> compact_in (topg j) (c j)) /\
            FINITE {j | j IN ks /\ ~(c j SUBSET U j)}
            ==> compact_in toph {b | b IN group_carrier H /\ qa b IN d /\
                                     (!j. j IN ks ==> p j b IN c j)}) /\
     hs subgroup_of H /\ ha subgroup_of ga /\ closed_in topa ha /\
     (!j. j IN ks
          ==> (hg j) subgroup_of (G j) /\ closed_in (topg j) (hg j) /\
              ?m. haar_measure (subgroup_generated (G j) (hg j))
                               (subtopology (topg j) (hg j)) m) /\
     (!b. b IN group_carrier H
          ==> (b IN hs <=> qa b IN ha /\ !j. j IN ks ==> p j b IN hg j)) /\
     haar_measure (subgroup_generated H hs) (subtopology toph hs) nu
     ==> ?(ta:B measure_space) (ts:K->C measure_space).
           haar_measure (subgroup_generated ga ha) (subtopology topa ha)
                        ta /\
           (!j. j IN ks
                ==> haar_measure (subgroup_generated (G j) (hg j))
                                 (subtopology (topg j) (hg j)) (ts j) /\
                    (U j INTER hg j) IN measure_finite (ts j) /\
                    measure_value (ts j) (U j INTER hg j) = &1) /\
           !s (fa:B->complex) (f:K->C->complex).
             FINITE s /\ s SUBSET ks /\ measure_integrable ta fa /\
             (!j. j IN s ==> measure_integrable (ts j) (f j))
             ==> measure_integrable nu
                   (\b. if !j. j IN ks DIFF s ==> p j b IN U j
                        then fa (qa b) * cproduct s (\j. f j (p j b))
                        else Cx(&0)) /\
                 measure_integral nu
                   (\b. if !j. j IN ks DIFF s ==> p j b IN U j
                        then fa (qa b) * cproduct s (\j. f j (p j b))
                        else Cx(&0)) =
                 measure_integral ta fa *
                 cproduct s (\j. measure_integral (ts j) (f j))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "sc tga hda lca sca qh qc pj ob gl cb sh sa cla gj cr nu" THEN
  MP_TAC(ISPECL
   [`H:A group`; `toph:A topology`; `ga:B group`; `topa:B topology`;
    `qa:A->B`; `ks:K->bool`; `G:K->C group`; `topg:K->C topology`;
    `p:K->A->C`; `U:K->C->bool`; `hs:A->bool`; `ha:B->bool`;
    `hg:K->C->bool`] ORBM_RESTRICTED_BOXES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      HYP MESON_TAC "pj" [];
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      HYP MESON_TAC "gj" [];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  INTRO_TAC "r1 r2 r3 r4 r5 r6" THEN
  USE_THEN "sh"
   (LABEL_TAC "ch" o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  USE_THEN "sa"
   (LABEL_TAC "cha" o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN
   `!j:K. j IN ks
          ==> group_carrier (subgroup_generated ((G:K->C group) j) (hg j)) =
              hg j`
  (LABEL_TAC "chg") THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    USE_THEN "gj" (MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN hs ==> !j:K. j IN ks ==> (p:K->A->C) j b IN hg j`
  (LABEL_TAC "qin") THENL
   [USE_THEN "sh" MP_TAC THEN USE_THEN "cr" MP_TAC THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m:B measure_space.
       haar_measure (subgroup_generated ga ha) (subtopology topa ha) m`
  (LABEL_TAC "exa") THENL
   [MATCH_MP_TAC ORBM_ARCH_FACTOR_HAAR_EXISTS THEN
    MAP_EVERY EXISTS_TAC
     [`subgroup_generated H (hs:A->bool)`; `subtopology toph (hs:A->bool)`;
      `nu:A measure_space`; `qa:A->B`; `ks:K->bool`;
      `\j:K. subgroup_generated ((G:K->C group) j) (hg j)`;
      `p:K->A->C`; `\j:K. (U:K->C->bool) j INTER hg j`] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "ch" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cha" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LOCALLY_COMPACT_SPACE_CLOSED_SUBSET THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      HYP MESON_TAC "r3" [];
      USE_THEN "r4" (MP_TAC o SPEC `{}:K->bool`) THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; DIFF_EMPTY];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "r5" (MP_TAC o SPECL
       [`{}:K->bool`; `y:B`; `\j:K. group_id ((G:K->C group) j)`]) THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; DIFF_EMPTY; IN_INTER] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      HYP MESON_TAC "pj gj" [IN_SUBGROUP_ID];
      X_GEN_TAC `d:B->bool` THEN DISCH_TAC THEN
      USE_THEN "r6" (MP_TAC o SPECL
       [`d:B->bool`; `\j:K. (U:K->C->bool) j INTER hg j`]) THEN
      REWRITE_TAC[SUBSET_REFL; EMPTY_GSPEC; FINITE_EMPTY] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      HYP MESON_TAC "r3" []];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated H (hs:A->bool)`; `subtopology toph (hs:A->bool)`;
    `nu:A measure_space`; `subgroup_generated ga (ha:B->bool)`;
    `subtopology topa (ha:B->bool)`; `qa:A->B`; `ks:K->bool`;
    `\j:K. subgroup_generated ((G:K->C group) j) (hg j)`;
    `\j:K. subtopology ((topg:K->C topology) j) (hg j)`;
    `p:K->A->C`; `\j:K. (U:K->C->bool) j INTER hg j`]
   HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_COMPLEX) THEN
  REWRITE_TAC[] THEN
  USE_THEN "ch" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "cha" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `j:K` THEN INTRO_TAC "j" THEN
      USE_THEN "r3" (MP_TAC o SPEC `j:K`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [HYP MESON_TAC "gj j" [];
        MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
        HYP MESON_TAC "pj j" []];
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`s:K->bool`; `y:B`; `x:K->C`] THEN
      INTRO_TAC "fs ss y x xu" THEN
      USE_THEN "r5" MATCH_MP_TAC THEN EXISTS_TAC `s:K->bool` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        HYP MESON_TAC "x chg" [];
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ta:B measure_space` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ts:K->C measure_space` THEN
  INTRO_TAC "h1 h2 h3" THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`s:K->bool`; `fa:B->complex`; `f:K->C->complex`] THEN
  INTRO_TAC "fs ss ia ij" THEN
  USE_THEN "h3" (MP_TAC o SPECL
   [`s:K->bool`; `fa:B->complex`; `f:K->C->complex`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(u <=> u') /\ (v:complex) = v' ==> u /\ v = w ==> u' /\ v' = w`) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
  USE_THEN "nu" (fun th -> REWRITE_TAC
   [MATCH_MP ORBM_HAAR_MEASURE_CARRIER th]) THEN
  USE_THEN "ch" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `b:A` THEN INTRO_TAC "bh" THEN
  SUBGOAL_THEN
   `(!j:K. j IN ks DIFF s ==> (p:K->A->C) j b IN U j INTER hg j) <=>
    (!j. j IN ks DIFF s ==> p j b IN U j)`
  (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_INTER; IN_DIFF] THEN HYP MESON_TAC "qin bh" []);;

(* ========================================================================= *)
(* PART 4. The adele ring of a number field as a restricted product.         *)
(* ========================================================================= *)

(* Facts about a nonzero prime of the ring of integers.                      *)

let ORBM_RING_OF_INTEGERS_PRIME_FACTS = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k})
     ==> dedekind_domain (ring_of_integers k) /\
         ~(p = {ring_0 (ring_of_integers k)}) /\
         COUNTABLE (ring_carrier (ring_of_integers k)) /\
         FINITE (ring_carrier (quotient_ring (ring_of_integers k) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS;
               RING_OF_INTEGERS] THEN
  MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;

(* The integers of a completion: the image of the completed ring is its own  *)
(* generated subring, and lies in the field.                                 *)

let ORBM_LOCAL_INTEGERS_CARRIER = prove
 (`!(r:A ring) (P:A->bool).
     ring_carrier
      (subring_generated (fraction_ring (adic_completion_ring r P))
        (IMAGE (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
               (ring_carrier (adic_completion_ring r P)))) =
     IMAGE (ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r P) a})
           (ring_carrier (adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
  MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `adic_completion_ring (r:A ring) P` THEN
  REWRITE_TAC[CARRIER_SUBRING_OF] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
  REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]);;

let ORBM_LOCAL_INTEGERS_SUBSET = prove
 (`!(r:A ring) (P:A->bool).
     IMAGE (ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r P) a})
           (ring_carrier (adic_completion_ring r P)) SUBSET
     ring_carrier (fraction_ring (adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `adic_completion_ring (r:A ring) P`
    RING_MONOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT1));;

let ORBM_LOCAL_INTEGRAL_SET_ALT = prove
 (`!(k:A ring) (p:A->bool).
     local_integral_set k p =
     integral_units_set
      (fraction_ring (adic_completion_ring (ring_of_integers k) p))
      (IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) p) a})
             (ring_carrier (adic_completion_ring (ring_of_integers k) p)))`,
  REWRITE_TAC[local_integral_set; ORBM_LOCAL_INTEGERS_CARRIER]);;

(* An adele is determined by its archimedean part and its components.        *)

let ORBM_ADELE_RING_JOINTLY_INJECTIVE = prove
 (`!(k:A ring) z w.
     z IN ring_carrier (adele_ring k) /\ w IN ring_carrier (adele_ring k) /\
     FST z = FST w /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> SND z p = SND w p)
     ==> z = w`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS; PAIR_EQ;
              FINITE_ADELE_RING; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. ring_carrier
          (fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) p))`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* Gluing an adele from an archimedean part and components that are          *)
(* integral outside a finite set.                                            *)

let ORBM_ADELE_RING_GLUE = prove
 (`!(k:A ring) s y x.
     FINITE s /\ y IN ring_carrier (infinite_adele_ring k) /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> x p IN
              ring_carrier
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) p))) /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})} DIFF s
          ==> x p IN
              IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) p)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) p)
                            a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers k) p)))
     ==> ?z. z IN ring_carrier (adele_ring k) /\ FST z = y /\
             !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})}
                 ==> SND z p = x p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN STRIP_TAC THEN
  EXISTS_TAC
   `(y:(A->complex)->complex),
    RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                     ~(p = {ring_0 k})}
                (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; FINITE_ADELE_RING;
              IN_ELIM_THM; RING_OF_INTEGERS;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION] THEN
    X_GEN_TAC `p:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k})` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* The adeles that are integral outside a finite set of primes are open.     *)

let ORBM_ADELE_RING_OPEN_BOX = prove
 (`!(k:A ring) s.
     number_field k /\ FINITE s
     ==> open_in (adele_topology k)
          {x | x IN ring_carrier (adele_ring k) /\
               !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                             ~(p = {ring_0 k})} DIFF s
                   ==> SND x p IN
                       IMAGE (ring_fractionate
                               (adic_completion_ring (ring_of_integers k) p)
                               {a | ring_regular
                                     (adic_completion_ring
                                       (ring_of_integers k) p) a})
                             (ring_carrier
                               (adic_completion_ring
                                 (ring_of_integers k) p))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier (adele_ring k) /\
         !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                       ~(p = {ring_0 k})} DIFF s
             ==> SND x p IN
                 IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) p)
                         {a | ring_regular
                               (adic_completion_ring
                                 (ring_of_integers k) p) a})
                       (ring_carrier
                         (adic_completion_ring (ring_of_integers k) p))} =
    ring_carrier (infinite_adele_ring (k:A ring)) CROSS
    cartesian_product
     {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
     (\p. if p IN s
          then ring_carrier
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) p))
          else IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) p)
                       {a | ring_regular
                             (adic_completion_ring
                               (ring_of_integers k) p) a})
                     (ring_carrier
                       (adic_completion_ring (ring_of_integers k) p)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                adele_ring; PROD_RING; FINITE_ADELE_RING; RING_OF_INTEGERS;
                IN_CARTESIAN_PRODUCT; IN_DIFF] THEN
    MAP_EVERY X_GEN_TAC
     [`y:(A->complex)->complex`;
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    ASM_CASES_TAC
     `(y:(A->complex)->complex) IN ring_carrier (infinite_adele_ring k)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `EXTENSIONAL
       {p | prime_ideal (ring_of_integers (k:A ring)) p /\
            ~(p = {ring_0 k})}
       (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "H") THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "H" (MP_TAC o SPEC `p:A->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
        ORBM_LOCAL_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      REMOVE_THEN "H" (MP_TAC o SPEC `p:A->bool`) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "H" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[adele_topology; OPEN_IN_CROSS] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    REWRITE_TAC[OPEN_IN_TOPSPACE];
    ALL_TAC] THEN
  REWRITE_TAC[finite_adele_topology; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[OPEN_IN_TOPSPACE];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* Boxes of compact sets, almost all inside the integers, are compact.       *)

let ORBM_ADELE_RING_COMPACT_BOX = prove
 (`!(k:A ring) d c.
     number_field k /\ compact_in (infinite_adele_topology k) d /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> compact_in
               (adic_completion_field_topology (ring_of_integers k) p)
               (c p)) /\
     FINITE {p | p IN {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})} /\
                 ~(c p SUBSET
                   IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers k) p)
                           {a | ring_regular
                                 (adic_completion_ring
                                   (ring_of_integers k) p) a})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers k) p)))}
     ==> compact_in (adele_topology k)
          {z | z IN ring_carrier (adele_ring k) /\ FST z IN d /\
               !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                             ~(p = {ring_0 k})}
                   ==> SND z p IN c p}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  INTRO_TAC "nf d c fin" THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier (adele_ring k) /\ FST z IN d /\
         !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> SND z p IN c p} =
    (d:((A->complex)->complex)->bool) CROSS
    cartesian_product
     {p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k})}
     (c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; adele_ring;
                PROD_RING; FINITE_ADELE_RING; RING_OF_INTEGERS;
                IN_CARTESIAN_PRODUCT] THEN
    MAP_EVERY X_GEN_TAC
     [`y:(A->complex)->complex`;
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    ASM_CASES_TAC `(y:(A->complex)->complex) IN d` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    INTRO_TAC "e H" THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
      REWRITE_TAC[topological_ring] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      USE_THEN "d" (MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "c" (MP_TAC o SPEC `p:A->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT1 o
                 REWRITE_RULE[topological_ring]) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      USE_THEN "fin" (MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC
       `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) p`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[finite_adele_topology; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Regrouping a restricted product situation of a ring along finite fibres:  *)
(* the fine index set kf is the disjoint union of the finite sets fb j, j in *)
(* ks; the coarse maps are z |-> RESTRICTION (fb j) (\i. ef i z) into the    *)
(* product rings over the fibres.                                            *)
(* ------------------------------------------------------------------------- *)

let ORBM_FIBRE_INDEX = prove
 (`!(ks:K->bool) (kf:L->bool) (fb:K->L->bool).
     (!i. i IN kf ==> ?j. j IN ks /\ i IN fb j) /\
     (!j j' i. j IN ks /\ j' IN ks /\ i IN fb j /\ i IN fb j' ==> j = j')
     ==> ?jf. (!i. i IN kf ==> jf i IN ks /\ i IN fb (jf i)) /\
              (!j i. j IN ks /\ i IN fb j ==> jf i = j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "p2 p3" THEN
  EXISTS_TAC `\i:L. @j:K. j IN ks /\ i IN fb j` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:L` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "p2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`j:K`; `i:L`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    X_GEN_TAC `j':K` THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "p3" MATCH_MP_TAC THEN
      EXISTS_TAC `i:L` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

let ORBM_REGROUP_OPEN_BOX = prove
 (`!(r:A ring) (top:A topology) (ks:K->bool) (kf:L->bool)
    (fb:K->L->bool) (ef:L->A->C) (uf:L->C->bool) (s:K->bool).
     (!j. j IN ks ==> fb j SUBSET kf /\ FINITE (fb j)) /\
     (!i. i IN kf ==> ?j. j IN ks /\ i IN fb j) /\
     (!j j' i. j IN ks /\ j' IN ks /\ i IN fb j /\ i IN fb j' ==> j = j') /\
     (!t. FINITE t
          ==> open_in top {x | x IN ring_carrier r /\
                               !i. i IN kf DIFF t ==> ef i x IN uf i}) /\
     FINITE s /\ s SUBSET ks
     ==> open_in top
          {x | x IN ring_carrier r /\
               !j. j IN ks DIFF s
                   ==> RESTRICTION (fb j) (\i. ef i x) IN
                       cartesian_product (fb j) uf}`,
  REPEAT GEN_TAC THEN INTRO_TAC "p1 p2 p3 ob fs ss" THEN
  USE_THEN "ob" (MP_TAC o SPEC `UNIONS (IMAGE (fb:K->L->bool) s)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      HYP MESON_TAC "p1 ss" [SUBSET]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_DIFF;
              IN_UNIONS; EXISTS_IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [USE_THEN "p1" MP_TAC THEN USE_THEN "p3" MP_TAC THEN
    USE_THEN "ss" MP_TAC THEN REWRITE_TAC[SUBSET] THEN SMT_TAC[];
    USE_THEN "p2" MP_TAC THEN MESON_TAC[]]);;

let ORBM_REGROUP_JOINTLY_INJECTIVE = prove
 (`!(r:A ring) (ea:A->B) (ks:K->bool) (kf:L->bool) (fb:K->L->bool)
    (ef:L->A->C).
     (!i. i IN kf ==> ?j. j IN ks /\ i IN fb j) /\
     (!z w. z IN ring_carrier r /\ w IN ring_carrier r /\ ea z = ea w /\
            (!i. i IN kf ==> ef i z = ef i w)
            ==> z = w)
     ==> !z w. z IN ring_carrier r /\ w IN ring_carrier r /\
               ea z = ea w /\
               (!j. j IN ks
                    ==> RESTRICTION (fb j) (\i. ef i z) =
                        RESTRICTION (fb j) (\i. ef i w))
               ==> z = w`,
  REPEAT GEN_TAC THEN INTRO_TAC "p2 inj" THEN REPEAT GEN_TAC THEN
  INTRO_TAC "z w e r" THEN USE_THEN "inj" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:L` THEN DISCH_TAC THEN
  USE_THEN "p2" (MP_TAC o SPEC `i:L`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC) THEN
  USE_THEN "r" (MP_TAC o SPEC `j:K`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `i:L`) THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let ORBM_REGROUP_GLUE = prove
 (`!(r:A ring) (ra:B ring) (ea:A->B) (ks:K->bool) (kf:L->bool)
    (fb:K->L->bool) (rf:L->C ring) (ef:L->A->C) (uf:L->C->bool)
    (s:K->bool).
     (!j. j IN ks ==> fb j SUBSET kf /\ FINITE (fb j)) /\
     (!i. i IN kf ==> ?j. j IN ks /\ i IN fb j) /\
     (!j j' i. j IN ks /\ j' IN ks /\ i IN fb j /\ i IN fb j' ==> j = j') /\
     (!t y x. FINITE t /\ y IN ring_carrier ra /\
              (!i. i IN kf ==> x i IN ring_carrier (rf i)) /\
              (!i. i IN kf DIFF t ==> x i IN uf i)
              ==> ?z. z IN ring_carrier r /\ ea z = y /\
                      !i. i IN kf ==> ef i z = x i) /\
     FINITE s /\ s SUBSET ks
     ==> !y x. y IN ring_carrier ra /\
               (!j. j IN ks
                    ==> x j IN ring_carrier (product_ring (fb j) rf)) /\
               (!j. j IN ks DIFF s
                    ==> x j IN cartesian_product (fb j) uf)
               ==> ?z. z IN ring_carrier r /\ ea z = y /\
                       !j. j IN ks
                           ==> RESTRICTION (fb j) (\i. ef i z) = x j`,
  REPEAT GEN_TAC THEN INTRO_TAC "p1 p2 p3 gl fs ss" THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN_DIFF] THEN
  INTRO_TAC "y x xu" THEN
  MP_TAC(ISPECL [`ks:K->bool`; `kf:L->bool`; `fb:K->L->bool`]
    ORBM_FIBRE_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `jf:L->K`
   (CONJUNCTS_THEN2 (LABEL_TAC "j1") (LABEL_TAC "j2"))) THEN
  USE_THEN "gl" (MP_TAC o SPECL
   [`UNIONS (IMAGE (fb:K->L->bool) s)`; `y:B`;
    `\i:L. (x:K->L->C) (jf i) i`]) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
        HYP MESON_TAC "p1 ss" [SUBSET]];
      FIRST_ASSUM ACCEPT_TAC;
      HYP MESON_TAC "x j1" [];
      HYP MESON_TAC "xu j1" []];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:A` THEN
  INTRO_TAC "z1 z2 z3" THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:K` THEN INTRO_TAC "j" THEN
  SUBGOAL_THEN
   `!i:L. i IN fb (j:K) ==> (ef:L->A->C) i z = (x:K->L->C) j i`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `i:L` THEN INTRO_TAC "i" THEN
    SUBGOAL_THEN `(i:L) IN kf /\ (jf:L->K) i = j` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [HYP MESON_TAC "p1 j i" [SUBSET]; HYP MESON_TAC "j2 j i" []];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`(fb:K->L->bool) j`; `\i:L. ring_carrier ((rf:L->C ring) i)`] THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
  REPEAT CONJ_TAC THENL
   [HYP MESON_TAC "eq x j" [];
    HYP MESON_TAC "x j" [];
    HYP MESON_TAC "x j" [];
    ASM_SIMP_TAC[RESTRICTION]]);;

let ORBM_REGROUP_COMPACT_BOX = prove
 (`!(r:A ring) (top:A topology) (topa:B topology) (ea:A->B) (ks:K->bool)
    (kf:L->bool) (fb:K->L->bool) (topf:L->C topology) (ef:L->A->C)
    (uf:L->C->bool).
     (!j. j IN ks ==> fb j SUBSET kf /\ FINITE (fb j)) /\
     (!i. i IN kf ==> ?j. j IN ks /\ i IN fb j) /\
     (!j j' i. j IN ks /\ j' IN ks /\ i IN fb j /\ i IN fb j' ==> j = j') /\
     (!d c. compact_in topa d /\
            (!i. i IN kf ==> compact_in (topf i) (c i)) /\
            FINITE {i | i IN kf /\ ~(c i SUBSET uf i)}
            ==> compact_in top {z | z IN ring_carrier r /\ ea z IN d /\
                                    !i. i IN kf ==> ef i z IN c i})
     ==> !d c. compact_in topa d /\
               (!j. j IN ks
                    ==> compact_in (product_topology (fb j) topf) (c j)) /\
               FINITE {j | j IN ks /\
                           ~(c j SUBSET cartesian_product (fb j) uf)}
               ==> ?t. compact_in top t /\
                       {z | z IN ring_carrier r /\ ea z IN d /\
                            !j. j IN ks
                                ==> RESTRICTION (fb j) (\i. ef i z) IN c j}
                       SUBSET t`,
  REPEAT GEN_TAC THEN INTRO_TAC "p1 p2 p3 cb" THEN REPEAT GEN_TAC THEN
  INTRO_TAC "d c fin" THEN
  MP_TAC(ISPECL [`ks:K->bool`; `kf:L->bool`; `fb:K->L->bool`]
    ORBM_FIBRE_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `jf:L->K`
   (CONJUNCTS_THEN2 (LABEL_TAC "j1") (LABEL_TAC "j2"))) THEN
  EXISTS_TAC
   `{z:A | z IN ring_carrier r /\ (ea:A->B) z IN d /\
           !i:L. i IN kf
                 ==> (ef:L->A->C) i z IN
                     IMAGE (\x:L->C. x i) (c ((jf:L->K) i))}` THEN
  CONJ_TAC THENL
   [USE_THEN "cb" (MP_TAC o SPECL
     [`d:B->bool`;
      `\i:L. IMAGE (\x:L->C. x i) ((c:K->(L->C)->bool) (jf i))`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:L` THEN INTRO_TAC "i" THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC
       `product_topology ((fb:K->L->bool) ((jf:L->K) i))
                         (topf:L->C topology)` THEN
      CONJ_TAC THENL
       [HYP MESON_TAC "c j1 i" [];
        MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
        HYP MESON_TAC "j1 i" []];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `UNIONS (IMAGE (fb:K->L->bool)
          {j | j IN ks /\
               ~((c:K->(L->C)->bool) j SUBSET
                 cartesian_product (fb j) uf)})` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
          HYP MESON_TAC "p1" []];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE;
                    FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT] THEN
        X_GEN_TAC `i:L` THEN INTRO_TAC "i ni" THEN
        EXISTS_TAC `(jf:L->K) i` THEN
        USE_THEN "j1" (MP_TAC o SPEC `i:L`) THEN
        USE_THEN "ni" MP_TAC THEN USE_THEN "i" MP_TAC THEN
        MESON_TAC[]]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
    INTRO_TAC "z1 z2 z3" THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:L` THEN INTRO_TAC "i" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `RESTRICTION ((fb:K->L->bool) ((jf:L->K) i))
                  (\i:L. (ef:L->A->C) i z)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION] THEN HYP SIMP_TAC "j1 i" [];
      HYP MESON_TAC "z3 j1 i" []]]);;

(* The coarse maps are ring homomorphisms and continuous.                    *)

let ORBM_REGROUP_RING_HOMOMORPHISM = prove
 (`!(r:A ring) (fs:L->bool) (rf:L->C ring) (ef:L->A->C).
     (!i. i IN fs ==> ring_homomorphism (r,rf i) (ef i))
     ==> ring_homomorphism (r,product_ring fs rf)
                           (\z. RESTRICTION fs (\i. ef i z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `i:L` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; ETA_AX]);;

let ORBM_REGROUP_CONTINUOUS_MAP = prove
 (`!(top:A topology) (fs:L->bool) (topf:L->C topology) (ef:L->A->C).
     (!i. i IN fs ==> continuous_map (top,topf i) (ef i))
     ==> continuous_map (top,product_topology fs topf)
                        (\z. RESTRICTION fs (\i. ef i z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `i:L` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* GL_2 of the adele ring over the completions at the primes of k.           *)
(* ------------------------------------------------------------------------- *)

let ORBM_ADELE_RING_LOCAL_MAP = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k})
     ==> ring_homomorphism
          (adele_ring k,
           fraction_ring (adic_completion_ring (ring_of_integers k) p))
          (\a. SND a p) /\
         continuous_map
          (adele_topology k,
           adic_completion_field_topology (ring_of_integers k) p)
          (\a. SND a p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND a p) =
    (\b. b p) o SND`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `finite_adele_ring (ring_of_integers (k:A ring))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND]; ALL_TAC] THEN
    MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
  REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND] THEN
  REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let ORBM_GL2_ADELE_LOCAL_FAMILY = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k})
     ==> second_countable
          (general_linear_topology
            (fraction_ring (adic_completion_ring (ring_of_integers k) p))
            (adic_completion_field_topology (ring_of_integers k) p):
           (((num->A->bool)#(num->A->bool)->bool)^2^2)topology) /\
         group_homomorphism
          (general_linear_group (adele_ring k),
           (general_linear_group
             (fraction_ring (adic_completion_ring (ring_of_integers k) p)):
            (((num->A->bool)#(num->A->bool)->bool)^2^2)group))
          (ring_matrix_map (\a. SND a p)) /\
         continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           (general_linear_topology
             (fraction_ring (adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p):
            (((num->A->bool)#(num->A->bool)->bool)^2^2)topology))
          (ring_matrix_map (\a. SND a p)) /\
         (local_integral_set k p) subgroup_of
         (general_linear_group
           (fraction_ring (adic_completion_ring (ring_of_integers k) p))) /\
         compact_in
          (general_linear_topology
            (fraction_ring (adic_completion_ring (ring_of_integers k) p))
            (adic_completion_field_topology (ring_of_integers k) p))
          (local_integral_set k p) /\
         open_in
          (general_linear_topology
            (fraction_ring (adic_completion_ring (ring_of_integers k) p))
            (adic_completion_field_topology (ring_of_integers k) p))
          (local_integral_set k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    ORBM_RING_OF_INTEGERS_PRIME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [topological_ring]);
      MATCH_MP_TAC SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GL2_ADELE_LOCAL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_GL2_ADELE_LOCAL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[local_integral_set] THEN
    MATCH_MP_TAC ORBM_INTEGRAL_UNITS_SET_SUBGROUP THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED];
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
      COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
      COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
    ASM_SIMP_TAC[]]);;

let ORBM_GL2_ADELE_JOINTLY_INJECTIVE = prove
 (`!(k:A ring)
    (m:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) m'.
     ring_matrix (adele_ring k) m /\ ring_matrix (adele_ring k) m' /\
     ring_matrix_map FST m = ring_matrix_map FST m' /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> ring_matrix_map (\a. SND a p) m =
              ring_matrix_map (\a. SND a p) m')
     ==> m = m'`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `FST:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
         ->((A->complex)->complex)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\(p:A->bool)
      (a:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)). SND a p`]
   ORBM_RING_MATRIX_MAP_JOINTLY_INJECTIVE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ORBM_ADELE_RING_JOINTLY_INJECTIVE THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

let ORBM_GL2_ADELE_OPEN_BOX = prove
 (`!(k:A ring) s.
     number_field k /\ FINITE s
     ==> open_in (general_linear_topology (adele_ring k) (adele_topology k))
          {b:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
           b IN group_carrier (general_linear_group (adele_ring k)) /\
           !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k})} DIFF s
               ==> ring_matrix_map (\a. SND a p) b IN
                   local_integral_set k p}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. fraction_ring
          (adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `\(p:A->bool)
      (a:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)). SND a p`;
    `\p. IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) p)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) p) a})
               (ring_carrier
                 (adic_completion_ring (ring_of_integers k) p))`;
    `s:(A->bool)->bool`] ORBM_GL2_OPEN_BOX) THEN
  REWRITE_TAC[GSYM ORBM_LOCAL_INTEGRAL_SET_ALT] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_RING_ADELE_RING THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBM_ADELE_RING_LOCAL_MAP) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ORBM_ADELE_RING_OPEN_BOX THEN ASM_REWRITE_TAC[]]);;

let ORBM_GL2_ADELE_GLUE = prove
 (`!(k:A ring) s
    (y:((A->complex)->complex)^2^2)
    (x:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2).
     number_field k /\ FINITE s /\
     y IN group_carrier (general_linear_group (infinite_adele_ring k)) /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> x p IN
              group_carrier
               (general_linear_group
                 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) p)))) /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})} DIFF s
          ==> x p IN local_integral_set k p)
     ==> ?b. b IN group_carrier (general_linear_group (adele_ring k)) /\
             ring_matrix_map FST b = y /\
             (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                            ~(p = {ring_0 k})}
                  ==> ring_matrix_map (\a. SND a p) b = x p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "nf fs y x xu" THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
    `FST:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
         ->((A->complex)->complex)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. fraction_ring
          (adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `\(p:A->bool)
      (a:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)). SND a p`;
    `\p. IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) p)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) p) a})
               (ring_carrier
                 (adic_completion_ring (ring_of_integers k) p))`;
    `s:(A->bool)->bool`] ORBM_GL2_GLUE) THEN
  REWRITE_TAC[GSYM ORBM_LOCAL_INTEGRAL_SET_ALT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
        ORBM_ADELE_RING_LOCAL_MAP) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ORBM_ADELE_RING_JOINTLY_INJECTIVE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_ADELE_RING_GLUE THEN
      EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ORBM_GL2_ADELE_COMPACT_BOX = prove
 (`!(k:A ring)
    (d:((A->complex)->complex)^2^2->bool)
    (c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool).
     number_field k /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) d /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> compact_in
               (general_linear_topology
                 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) p))
                 (adic_completion_field_topology (ring_of_integers k) p))
               (c p)) /\
     FINITE {p | p IN {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})} /\
                 ~(c p SUBSET local_integral_set k p)}
     ==> compact_in
          (general_linear_topology (adele_ring k) (adele_topology k))
          {b | b IN group_carrier (general_linear_group (adele_ring k)) /\
               ring_matrix_map FST b IN d /\
               (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                              ~(p = {ring_0 k})}
                    ==> ring_matrix_map (\a. SND a p) b IN c p)}`,
  REPEAT GEN_TAC THEN INTRO_TAC "nf d c fin" THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
    `infinite_adele_ring (k:A ring)`; `infinite_adele_topology (k:A ring)`;
    `FST:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
         ->((A->complex)->complex)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. fraction_ring
          (adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `\p. adic_completion_field_topology (ring_of_integers (k:A ring)) p`;
    `\(p:A->bool)
      (a:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)). SND a p`;
    `\p. IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) p)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) p) a})
               (ring_carrier
                 (adic_completion_ring (ring_of_integers k) p))`]
   ORBM_GL2_COMPACT_BOX) THEN
  REWRITE_TAC[GSYM ORBM_LOCAL_INTEGRAL_SET_ALT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_RING_ADELE_RING THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HAUSDORFF_SPACE_ADELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING];
      REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY];
      REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
        ORBM_ADELE_RING_LOCAL_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(MESON[SUBSET_REFL]
       `compact_in (top:Z topology) s
        ==> ?t. compact_in top t /\ s SUBSET t`) THEN
      MATCH_MP_TAC ORBM_ADELE_RING_COMPACT_BOX THEN ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The adele ring of l over the fibre rings above the primes of k.           *)
(* ------------------------------------------------------------------------- *)

(* The nonzero primes of l are the disjoint union of the finite fibres       *)
(* above the nonzero primes of k.                                            *)

let ORBM_PRIME_FIBRE_PARTITION = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h
     ==> (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k})}
              ==> prime_fibre (k,l) h p SUBSET
                  {P | prime_ideal (ring_of_integers l) P /\
                       ~(P = {ring_0 l})} /\
                  FINITE (prime_fibre (k,l) h p)) /\
         (!P. P IN {P | prime_ideal (ring_of_integers l) P /\
                        ~(P = {ring_0 l})}
              ==> ?p. p IN {p | prime_ideal (ring_of_integers k) p /\
                                ~(p = {ring_0 k})} /\
                      P IN prime_fibre (k,l) h p) /\
         (!p p' P.
              p IN {p | prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k})} /\
              p' IN {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k})} /\
              P IN prime_fibre (k,l) h p /\ P IN prime_fibre (k,l) h p'
              ==> p = p')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN
      DISCH_TAC THEN MATCH_MP_TAC PRIME_FIBRE_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:A->bool`] THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; prime_fibre; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:A->bool`; `p':A->bool`; `P:B->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P:B->bool`] PRIME_FIBRE_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; prime_fibre; IN_ELIM_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[]]);;

let ORBM_SND_ETA = prove
 (`!(z:A#(L->C)). (\i. SND z i) = SND z`,
  REWRITE_TAC[ETA_AX]);;

let ORBM_SEMILOCAL_INTEGERS_ALT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool).
     semilocal_integers (k,l) h p =
     cartesian_product (prime_fibre (k,l) h p)
      (\P. IMAGE (ring_fractionate
                   (adic_completion_ring (ring_of_integers l) P)
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers l) P) a})
                 (ring_carrier
                   (adic_completion_ring (ring_of_integers l) P)))`,
  REWRITE_TAC[semilocal_integers; ORBM_LOCAL_INTEGERS_CARRIER]);;

(* The map to a fibre ring is a continuous ring homomorphism.                *)

let ORBM_ADELE_FIBRE_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> ring_homomorphism
          (adele_ring l,completion_fibre (k,l) h p)
          (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a)) /\
         continuous_map
          (adele_topology l,
           product_topology (prime_fibre (k,l) h p)
            (\q. adic_completion_field_topology (ring_of_integers l) q))
          (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k,l) (h:A->B) p
        ==> prime_ideal (ring_of_integers (l:B ring)) P /\
            ~(P = {ring_0 l})`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC PRIME_FIBRE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring (l:B ring)`; `prime_fibre (k,l) (h:A->B) p`;
      `\P. fraction_ring
            (adic_completion_ring (ring_of_integers (l:B ring)) P)`;
      `\(P:B->bool)
        (a:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)). SND a P`]
     ORBM_REGROUP_RING_HOMOMORPHISM);
    MP_TAC(ISPECL
     [`adele_topology (l:B ring)`; `prime_fibre (k,l) (h:A->B) p`;
      `\q. adic_completion_field_topology (ring_of_integers (l:B ring)) q`;
      `\(P:B->bool)
        (a:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)). SND a P`]
     ORBM_REGROUP_CONTINUOUS_MAP)] THEN
  REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE; ORBM_SND_ETA] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`] ORBM_ADELE_RING_LOCAL_MAP) THEN
  ASM_SIMP_TAC[]);;

(* Ring-level facts for the fibre maps, by regrouping.                       *)

let ORBM_ADELE_FIBRE_JOINTLY_INJECTIVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h
     ==> !z w. z IN ring_carrier (adele_ring l) /\
               w IN ring_carrier (adele_ring l) /\
               FST z = FST w /\
               (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                              ~(p = {ring_0 k})}
                    ==> RESTRICTION (prime_fibre (k,l) h p) (SND z) =
                        RESTRICTION (prime_fibre (k,l) h p) (SND w))
               ==> z = w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ORBM_PRIME_FIBRE_PARTITION) THEN
  INTRO_TAC "p1 p2 p3" THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`;
    `FST:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
         ->((B->complex)->complex)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
          ~(P = {ring_0 l})}`;
    `prime_fibre (k:A ring,l:B ring) (h:A->B)`;
    `\(P:B->bool)
      (a:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)). SND a P`]
   ORBM_REGROUP_JOINTLY_INJECTIVE) THEN
  REWRITE_TAC[ORBM_SND_ETA] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ORBM_ADELE_RING_JOINTLY_INJECTIVE THEN
  EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[]);;

let ORBM_ADELE_FIBRE_OPEN_BOX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s /\
     s SUBSET {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
     ==> open_in (adele_topology l)
          {x | x IN ring_carrier (adele_ring l) /\
               !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                             ~(p = {ring_0 k})} DIFF s
                   ==> RESTRICTION (prime_fibre (k,l) h p) (SND x) IN
                       semilocal_integers (k,l) h p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    ORBM_PRIME_FIBRE_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "p1 p2 p3" THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `adele_topology (l:B ring)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
          ~(P = {ring_0 l})}`;
    `prime_fibre (k:A ring,l:B ring) (h:A->B)`;
    `\(P:B->bool)
      (a:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)). SND a P`;
    `\P. IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (l:B ring)) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) P) a})
               (ring_carrier
                 (adic_completion_ring (ring_of_integers l) P))`;
    `s:(A->bool)->bool`] ORBM_REGROUP_OPEN_BOX) THEN
  REWRITE_TAC[ORBM_SND_ETA; GSYM ORBM_SEMILOCAL_INTEGERS_ALT] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `t:(B->bool)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBM_ADELE_RING_OPEN_BOX THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]);;

let ORBM_ADELE_FIBRE_GLUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s y x.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s /\
     s SUBSET {p | prime_ideal (ring_of_integers k) p /\
                   ~(p = {ring_0 k})} /\
     y IN ring_carrier (infinite_adele_ring l) /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> x p IN ring_carrier (completion_fibre (k,l) h p)) /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})} DIFF s
          ==> x p IN semilocal_integers (k,l) h p)
     ==> ?z. z IN ring_carrier (adele_ring l) /\ FST z = y /\
             !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})}
                 ==> RESTRICTION (prime_fibre (k,l) h p) (SND z) = x p`,
  REPEAT GEN_TAC THEN INTRO_TAC "nk nl hh fs ss y x xu" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    ORBM_PRIME_FIBRE_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "p1 p2 p3" THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `infinite_adele_ring (l:B ring)`;
    `FST:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
         ->((B->complex)->complex)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
          ~(P = {ring_0 l})}`;
    `prime_fibre (k:A ring,l:B ring) (h:A->B)`;
    `\P. fraction_ring
          (adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `\(P:B->bool)
      (a:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)). SND a P`;
    `\P. IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (l:B ring)) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) P) a})
               (ring_carrier
                 (adic_completion_ring (ring_of_integers l) P))`;
    `s:(A->bool)->bool`] ORBM_REGROUP_GLUE) THEN
  REWRITE_TAC[ORBM_SND_ETA; GSYM ORBM_SEMILOCAL_INTEGERS_ALT;
              GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_ADELE_RING_GLUE THEN
      EXISTS_TAC `t:(B->bool)->bool` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ORBM_ADELE_FIBRE_COMPACT_BOX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) d c.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     compact_in (infinite_adele_topology l) d /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> compact_in
               (product_topology (prime_fibre (k,l) h p)
                 (\q. adic_completion_field_topology
                       (ring_of_integers l) q))
               (c p)) /\
     FINITE {p | p IN {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})} /\
                 ~(c p SUBSET semilocal_integers (k,l) h p)}
     ==> ?t. compact_in (adele_topology l) t /\
             {z | z IN ring_carrier (adele_ring l) /\ FST z IN d /\
                  !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                                ~(p = {ring_0 k})}
                      ==> RESTRICTION (prime_fibre (k,l) h p) (SND z) IN
                          c p} SUBSET t`,
  REPEAT GEN_TAC THEN INTRO_TAC "nk nl hh d c fin" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    ORBM_PRIME_FIBRE_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "p1 p2 p3" THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `adele_topology (l:B ring)`;
    `infinite_adele_topology (l:B ring)`;
    `FST:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
         ->((B->complex)->complex)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
          ~(P = {ring_0 l})}`;
    `prime_fibre (k:A ring,l:B ring) (h:A->B)`;
    `\q. adic_completion_field_topology (ring_of_integers (l:B ring)) q`;
    `\(P:B->bool)
      (a:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)). SND a P`;
    `\P. IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (l:B ring)) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) P) a})
               (ring_carrier
                 (adic_completion_ring (ring_of_integers l) P))`]
   ORBM_REGROUP_COMPACT_BOX) THEN
  REWRITE_TAC[ORBM_SND_ETA; GSYM ORBM_SEMILOCAL_INTEGERS_ALT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_ADELE_RING_COMPACT_BOX THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* GL_2 of the adele ring of l over the fibre rings above the primes of k.   *)
(* ------------------------------------------------------------------------- *)

let ORBM_GL2_ADELE_FIBRE_FAMILY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> second_countable
          (general_linear_topology (completion_fibre (k,l) h p)
            (product_topology (prime_fibre (k,l) h p)
              (\q. adic_completion_field_topology (ring_of_integers l) q)):
           (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
           topology) /\
         group_homomorphism
          (general_linear_group (adele_ring l),
           (general_linear_group (completion_fibre (k,l) h p):
            (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group))
          (ring_matrix_map
            (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a))) /\
         continuous_map
          (general_linear_topology (adele_ring l) (adele_topology l),
           (general_linear_topology (completion_fibre (k,l) h p)
             (product_topology (prime_fibre (k,l) h p)
               (\q. adic_completion_field_topology (ring_of_integers l) q)):
            (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
            topology))
          (ring_matrix_map
            (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a))) /\
         (semilocal_integral_set (k,l) h p) subgroup_of
         (general_linear_group (completion_fibre (k,l) h p)) /\
         compact_in
          (general_linear_topology (completion_fibre (k,l) h p)
            (product_topology (prime_fibre (k,l) h p)
              (\q. adic_completion_field_topology (ring_of_integers l) q)))
          (semilocal_integral_set (k,l) h p) /\
         open_in
          (general_linear_topology (completion_fibre (k,l) h p)
            (product_topology (prime_fibre (k,l) h p)
              (\q. adic_completion_field_topology (ring_of_integers l) q)))
          (semilocal_integral_set (k,l) h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    SEMILOCAL_TOPOLOGY) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBM_ADELE_FIBRE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [topological_ring]);
      MATCH_MP_TAC SECOND_COUNTABLE_SEMILOCAL_TOPOLOGY THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring]);
    REWRITE_TAC[semilocal_integral_set] THEN
    MATCH_MP_TAC ORBM_INTEGRAL_UNITS_SET_SUBGROUP THEN
    REWRITE_TAC[semilocal_integers; COMPLETION_FIBRE_PRIME_FIBRE;
                CARTESIAN_PRODUCT_SUBRING_OF_PRODUCT_RING;
                SUBRING_SUBRING_GENERATED];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let ORBM_GL2_ADELE_FIBRE_OPEN_BOX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s /\
     s SUBSET {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
     ==> open_in (general_linear_topology (adele_ring l) (adele_topology l))
          {b:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2 |
           b IN group_carrier (general_linear_group (adele_ring l)) /\
           !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k})} DIFF s
               ==> ring_matrix_map
                    (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a)) b IN
                   semilocal_integral_set (k,l) h p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `adele_topology (l:B ring)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. completion_fibre (k:A ring,l:B ring) (h:A->B) p`;
    `\(p:A->bool)
      (a:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)).
        RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B) p) (SND a)`;
    `\p. semilocal_integers (k:A ring,l:B ring) (h:A->B) p`;
    `s:(A->bool)->bool`] ORBM_GL2_OPEN_BOX) THEN
  REWRITE_TAC[GSYM semilocal_integral_set] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_RING_ADELE_RING THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBM_ADELE_FIBRE_MAP) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ORBM_ADELE_FIBRE_OPEN_BOX THEN ASM_REWRITE_TAC[]]);;

let ORBM_GL2_ADELE_FIBRE_GLUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s
    (y:((B->complex)->complex)^2^2)
    (x:(A->bool)->
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s /\
     s SUBSET {p | prime_ideal (ring_of_integers k) p /\
                   ~(p = {ring_0 k})} /\
     y IN group_carrier (general_linear_group (infinite_adele_ring l)) /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> x p IN group_carrier
                      (general_linear_group (completion_fibre (k,l) h p))) /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})} DIFF s
          ==> x p IN semilocal_integral_set (k,l) h p)
     ==> ?b. b IN group_carrier (general_linear_group (adele_ring l)) /\
             ring_matrix_map FST b = y /\
             (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                            ~(p = {ring_0 k})}
                  ==> ring_matrix_map
                       (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a)) b =
                      x p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "nk nl hh fs ss y x xu" THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `infinite_adele_ring (l:B ring)`;
    `FST:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
         ->((B->complex)->complex)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. completion_fibre (k:A ring,l:B ring) (h:A->B) p`;
    `\(p:A->bool)
      (a:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)).
        RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B) p) (SND a)`;
    `\p. semilocal_integers (k:A ring,l:B ring) (h:A->B) p`;
    `s:(A->bool)->bool`] ORBM_GL2_GLUE) THEN
  REWRITE_TAC[GSYM semilocal_integral_set] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        ORBM_ADELE_FIBRE_MAP) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC ORBM_ADELE_FIBRE_JOINTLY_INJECTIVE THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_ADELE_FIBRE_GLUE THEN
      EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ORBM_GL2_ADELE_FIBRE_COMPACT_BOX = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (d:((B->complex)->complex)^2^2->bool)
    (c:(A->bool)->
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     compact_in (general_linear_topology (infinite_adele_ring l)
                   (infinite_adele_topology l)) d /\
     (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})}
          ==> compact_in
               (general_linear_topology (completion_fibre (k,l) h p)
                 (product_topology (prime_fibre (k,l) h p)
                   (\q. adic_completion_field_topology
                         (ring_of_integers l) q)))
               (c p)) /\
     FINITE {p | p IN {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})} /\
                 ~(c p SUBSET semilocal_integral_set (k,l) h p)}
     ==> compact_in
          (general_linear_topology (adele_ring l) (adele_topology l))
          {b | b IN group_carrier (general_linear_group (adele_ring l)) /\
               ring_matrix_map FST b IN d /\
               (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                              ~(p = {ring_0 k})}
                    ==> ring_matrix_map
                         (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a))
                         b IN c p)}`,
  REPEAT GEN_TAC THEN INTRO_TAC "nk nl hh d c fin" THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `adele_topology (l:B ring)`;
    `infinite_adele_ring (l:B ring)`; `infinite_adele_topology (l:B ring)`;
    `FST:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
         ->((B->complex)->complex)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. completion_fibre (k:A ring,l:B ring) (h:A->B) p`;
    `\p. product_topology (prime_fibre (k:A ring,l:B ring) (h:A->B) p)
          (\q. adic_completion_field_topology (ring_of_integers l) q)`;
    `\(p:A->bool)
      (a:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)).
        RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B) p) (SND a)`;
    `\p. semilocal_integers (k:A ring,l:B ring) (h:A->B) p`]
   ORBM_GL2_COMPACT_BOX) THEN
  REWRITE_TAC[GSYM semilocal_integral_set] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_RING_ADELE_RING THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HAUSDORFF_SPACE_ADELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING];
      REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY];
      REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        ORBM_ADELE_FIBRE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        SEMILOCAL_TOPOLOGY) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ORBM_ADELE_FIBRE_COMPACT_BOX THEN ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* PART 5. The three statements.                                             *)
(* ========================================================================= *)

(* The complex engine for GL_2 of the adeles over the completions.           *)

let ORBM_GL2_ADELE_ENGINE = prove
 (`!(k:A ring)
    (nu:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        measure_space).
     number_field k /\
     haar_measure (general_linear_group (adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k)) nu
     ==> ?ta ts.
           haar_measure (general_linear_group (infinite_adele_ring k))
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)) ta /\
           (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                          ~(p = {ring_0 k})}
                ==> haar_measure
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) p)))
                     (general_linear_topology
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) p))
                       (adic_completion_field_topology
                         (ring_of_integers k) p))
                     (ts p) /\
                    local_integral_set k p IN measure_finite (ts p) /\
                    measure_value (ts p) (local_integral_set k p) = &1) /\
           !s (fa:((A->complex)->complex)^2^2->complex)
              (f:(A->bool)->
                 ((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
             FINITE s /\
             s SUBSET {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})} /\
             measure_integrable ta fa /\
             (!p. p IN s ==> measure_integrable (ts p) (f p))
             ==> measure_integrable nu
                  (\b. if !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                                        ~(p = {ring_0 k})} DIFF s
                              ==> ring_matrix_map (\a. SND a p) b IN
                                  local_integral_set k p
                       then fa (ring_matrix_map FST b) *
                            cproduct s
                             (\p. f p (ring_matrix_map (\a. SND a p) b))
                       else Cx(&0)) /\
                 measure_integral nu
                  (\b. if !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                                        ~(p = {ring_0 k})} DIFF s
                              ==> ring_matrix_map (\a. SND a p) b IN
                                  local_integral_set k p
                       then fa (ring_matrix_map FST b) *
                            cproduct s
                             (\p. f p (ring_matrix_map (\a. SND a p) b))
                       else Cx(&0)) =
                 measure_integral ta fa *
                 cproduct s (\p. measure_integral (ts p) (f p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "nf nu" THEN
  MP_TAC(ISPECL
   [`general_linear_group (adele_ring (k:A ring)):
     ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `nu:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        measure_space`;
    `general_linear_group (infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):
     (((A->complex)->complex)^2^2)topology`;
    `ring_matrix_map
      (FST:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
           ->((A->complex)->complex)):
     ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     ->(((A->complex)->complex)^2^2)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. general_linear_group
          (fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) p)):
         (((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `\p. general_linear_topology
          (fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) p))
          (adic_completion_field_topology (ring_of_integers k) p):
         (((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `\(p:A->bool).
        ring_matrix_map
         (\a:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND a p):
        ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        ->(((num->A->bool)#(num->A->bool)->bool)^2^2)`;
    `\p. local_integral_set (k:A ring) p`]
   HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_COMPLEX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 REWRITE_RULE[topological_ring]
                   TOPOLOGICAL_RING_INFINITE_ADELE_RING];
    REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH];
    MATCH_MP_TAC CONTINUOUS_MAP_GL2_ADELE_ARCH THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
      ORBM_GL2_ADELE_LOCAL_FAMILY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_OPEN_BOX THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_GLUE THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_COMPACT_BOX THEN
    ASM_REWRITE_TAC[]]);;

(* Statement 1: the Haar measure of GL_2 of the adeles is, up to a positive  *)
(* constant, the product of the archimedean and the local Haar measures on   *)
(* the boxes that are integral outside a finite set of primes.               *)

let ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT = prove
 (`!(k:A ring).
   number_field k
   ==> ?c. &0 < c /\
           !s (fa:((A->complex)->complex)^2^2->complex)
           (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
              FINITE s /\
              (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p =
                {ring_0 k})) /\
              borel_measurable_map ((general_linear_topology
                (infinite_adele_ring k) (infinite_adele_topology
                k):(((A->complex)->complex)^2^2)topology),euclidean) fa /\
              measure_integrable (arch_haar_gl2 k) fa /\
              (!p. p IN s
                   ==> borel_measurable_map ((general_linear_topology
                     (fraction_ring(adic_completion_ring (ring_of_integers
                     k) p))
        (adic_completion_field_topology (ring_of_integers k)
  p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology),euclidean) (fs p) /\
                       measure_integrable (local_haar k p) (fs p))
              ==> measure_integrable (@m. haar_measure
                (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
                    (\x. if !p. prime_ideal (ring_of_integers k) p /\ ~(p =
                      {ring_0 k}) /\ ~(p IN s)
                            ==> local_at k p x IN local_integral_set k p
                         then fa(lambda i j. FST(x$i$j)) *
                            cproduct s (\p. fs p (local_at k p x))
                         else Cx(&0)) /\
                  measure_integral (@m. haar_measure
                    (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
                    (\x. if !p. prime_ideal (ring_of_integers k) p /\ ~(p =
                      {ring_0 k}) /\ ~(p IN s)
                            ==> local_at k p x IN local_integral_set k p
                         then fa(lambda i j. FST(x$i$j)) *
                            cproduct s (\p. fs p (local_at k p x))
                         else Cx(&0)) =
                  Cx c * measure_integral (arch_haar_gl2 k) fa *
                  cproduct s (\p. measure_integral (local_haar k p) (fs
                    p))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `nu = @m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            measure_space.
           haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k))
             m` THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(adele_ring (k:A ring)))
      (general_linear_topology (adele_ring k) (adele_topology k))
      (nu:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          measure_space)`
  (LABEL_TAC "nu") THENL
   [EXPAND_TAC "nu" THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(infinite_adele_ring (k:A ring)))
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k))
      (arch_haar_gl2 k)`
  (LABEL_TAC "ar") THENL
   [REWRITE_TAC[arch_haar_gl2] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `nu:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        measure_space`] ORBM_GL2_ADELE_ENGINE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ta:(((A->complex)->complex)^2^2)measure_space`
   (X_CHOOSE_THEN
     `ts:(A->bool)->
         (((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`
     (DESTRUCT_TAC "ta ts eng"))) THEN
  USE_THEN "ar" (fun th1 -> USE_THEN "ta" (fun th2 ->
    MP_TAC(MATCH_MP (MATCH_MP
     (REWRITE_RULE[IMP_CONJ] ORBM_HAAR_MEASURE_EQ_SCALE) th1) th2))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 REWRITE_RULE[topological_ring]
                   TOPOLOGICAL_RING_INFINITE_ADELE_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "cp") (LABEL_TAC "tc"))) THEN
  EXISTS_TAC `c:real` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`s:(A->bool)->bool`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fs:(A->bool)->
        ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  INTRO_TAC "fs ss ba ia loc" THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> (ts:(A->bool)->
                (((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space)
            p = local_haar (k:A ring) p`
  (LABEL_TAC "tl") THENL
   [X_GEN_TAC `p:A->bool` THEN INTRO_TAC "p" THEN
    USE_THEN "ss" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
      ORBM_GL2_ADELE_LOCAL_FAMILY) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    SMT_TAC[ORBM_HAAR_MEASURE_EQ_NORMALIZED];
    ALL_TAC] THEN
  REMOVE_THEN "eng" (MP_TAC o SPECL
   [`s:(A->bool)->bool`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fs:(A->bool)->
        ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tc" SUBST1_TAC THEN
      ASM_SIMP_TAC[ORBM_MEASURE_INTEGRABLE_SCALE];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct s
     (\p. measure_integral
           ((ts:(A->bool)->
                (((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space)
            p)
           ((fs:(A->bool)->
                ((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p)) =
    cproduct s (\p. measure_integral (local_haar (k:A ring) p) (fs p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "tc" SUBST1_TAC THEN
  ASM_SIMP_TAC[ORBM_MEASURE_INTEGRAL_SCALE; COMPLEX_CMUL;
               GSYM COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[ring_matrix_map; local_at; IN_DIFF; IN_ELIM_THM;
              GSYM CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Centralizers of single elements, componentwise.                           *)
(* ------------------------------------------------------------------------- *)

let ORBM_IN_GROUP_CENTRALIZER_SING = prove
 (`!(G:A group) c x.
     c IN group_carrier G
     ==> (x IN group_centralizer G {c} <=>
          x IN group_carrier G /\ group_mul G x c = group_mul G c x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_CENTRALIZER; SING_SUBSET; IN_ELIM_THM; IN_SING;
               FORALL_UNWIND_THM2]);;

let ORBM_CENTRALIZER_COMPONENTWISE = prove
 (`!(H:A group) (ga:B group) (qa:A->B) (ks:K->bool) (G:K->C group)
    (p:K->A->C) (c:A).
     group_homomorphism (H,ga) qa /\
     (!j. j IN ks ==> group_homomorphism (H,G j) (p j)) /\
     (!x y. x IN group_carrier H /\ y IN group_carrier H /\ qa x = qa y /\
            (!j. j IN ks ==> p j x = p j y)
            ==> x = y) /\
     c IN group_carrier H
     ==> !b. b IN group_carrier H
             ==> (b IN group_centralizer H {c} <=>
                  qa b IN group_centralizer ga {qa c} /\
                  !j. j IN ks
                      ==> p j b IN group_centralizer (G j) {p j c})`,
  REPEAT GEN_TAC THEN INTRO_TAC "qh pj inj c" THEN
  X_GEN_TAC `b:A` THEN INTRO_TAC "b" THEN
  SUBGOAL_THEN
   `(!x:A. x IN group_carrier H ==> (qa:A->B) x IN group_carrier ga) /\
    (!x y. x IN group_carrier H /\ y IN group_carrier H
           ==> qa (group_mul H x y) = group_mul ga (qa x) (qa y))`
  (CONJUNCTS_THEN2 (LABEL_TAC "q1") (LABEL_TAC "q2")) THENL
   [USE_THEN "qh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j:K x:A. j IN ks /\ x IN group_carrier H
               ==> (p:K->A->C) j x IN group_carrier (G j)) /\
    (!j x y. j IN ks /\ x IN group_carrier H /\ y IN group_carrier H
             ==> p j (group_mul H x y) = group_mul (G j) (p j x) (p j y))`
  (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THENL
   [USE_THEN "pj" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "q2" (fun th2 -> REMOVE_THEN "p2" (fun th3 ->
    ASM_SIMP_TAC[ORBM_IN_GROUP_CENTRALIZER_SING; GSYM th2; GSYM th3])) THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL]]);;

(* GL_2 of the infinite adeles as a topological group.                       *)

let ORBM_GL2_ARCH_TOPOLOGICAL_GROUP = prove
 (`!(k:A ring).
     number_field k
     ==> topological_group
          (general_linear_group (infinite_adele_ring k))
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k):
           (((A->complex)->complex)^2^2)topology) /\
         hausdorff_space
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k):
           (((A->complex)->complex)^2^2)topology) /\
         locally_compact_space
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k):
           (((A->complex)->complex)^2^2)topology) /\
         second_countable
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k):
           (((A->complex)->complex)^2^2)topology)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    REWRITE_TAC[REWRITE_RULE[topological_ring]
      TOPOLOGICAL_RING_INFINITE_ADELE_RING];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
                REWRITE_RULE[topological_ring]
                  TOPOLOGICAL_RING_INFINITE_ADELE_RING];
    MATCH_MP_TAC LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING;
                 HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 REWRITE_RULE[topological_ring]
                   TOPOLOGICAL_RING_INFINITE_ADELE_RING]]);;

(* Centralizers in GL_2 of a completion: closed subgroups with Haar measure. *)

let ORBM_GL2_LOCAL_CENTRALIZER_FACTS = prove
 (`!(k:A ring) (p:A->bool)
    (z:((num->A->bool)#(num->A->bool)->bool)^2^2).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k}) /\
     z IN group_carrier
           (general_linear_group
             (fraction_ring (adic_completion_ring (ring_of_integers k) p)))
     ==> closed_in
          (general_linear_topology
            (fraction_ring (adic_completion_ring (ring_of_integers k) p))
            (adic_completion_field_topology (ring_of_integers k) p))
          (group_centralizer
            (general_linear_group
              (fraction_ring (adic_completion_ring (ring_of_integers k) p)))
            {z}) /\
         ?m. haar_measure
              (subgroup_generated
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))
                (group_centralizer
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
                  {z}))
              (subtopology
                (general_linear_topology
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p))
                  (adic_completion_field_topology (ring_of_integers k) p))
                (group_centralizer
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
                  {z}))
              m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    ORBM_RING_OF_INTEGERS_PRIME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_GROUP_CENTRALIZER_SING THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
      FIRST_X_ASSUM(ACCEPT_TAC o GEN_REWRITE_RULE I [topological_ring]);
      MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [topological_ring])];
    DISCH_TAC THEN
    MATCH_MP_TAC
     GENERAL_LINEAR_ADIC_COMPLETION_CLOSED_SUBGROUP_HAAR_EXISTS THEN
    ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER]]);;

(* The complex engine at the centralizer of an element c of GL_2 of the      *)
(* adeles.                                                                   *)

let ORBM_GL2_ADELE_CENTRALIZER_ENGINE = prove
 (`!(k:A ring)
    (c:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
    (nu:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        measure_space).
     number_field k /\
     c IN group_carrier (general_linear_group (adele_ring k)) /\
     haar_measure
      (subgroup_generated (general_linear_group (adele_ring k))
        (group_centralizer (general_linear_group (adele_ring k)) {c}))
      (subtopology
        (general_linear_topology (adele_ring k) (adele_topology k))
        (group_centralizer (general_linear_group (adele_ring k)) {c}))
      nu
     ==> ?ta ts.
           haar_measure
            (subgroup_generated
              (general_linear_group (infinite_adele_ring k))
              (group_centralizer
                (general_linear_group (infinite_adele_ring k))
                {ring_matrix_map FST c}))
            (subtopology
              (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology k))
              (group_centralizer
                (general_linear_group (infinite_adele_ring k))
                {ring_matrix_map FST c}))
            ta /\
           (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                          ~(p = {ring_0 k})}
                ==> haar_measure
                     (subgroup_generated
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p)))
                       (group_centralizer
                         (general_linear_group
                           (fraction_ring
                             (adic_completion_ring
                               (ring_of_integers k) p)))
                         {ring_matrix_map (\a. SND a p) c}))
                     (subtopology
                       (general_linear_topology
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p))
                         (adic_completion_field_topology
                           (ring_of_integers k) p))
                       (group_centralizer
                         (general_linear_group
                           (fraction_ring
                             (adic_completion_ring
                               (ring_of_integers k) p)))
                         {ring_matrix_map (\a. SND a p) c}))
                     (ts p)) /\
           !s (fa:((A->complex)->complex)^2^2->complex)
              (f:(A->bool)->
                 ((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
             FINITE s /\
             s SUBSET {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})} /\
             measure_integrable ta fa /\
             (!p. p IN s ==> measure_integrable (ts p) (f p))
             ==> measure_integrable nu
                  (\b. if !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                                        ~(p = {ring_0 k})} DIFF s
                              ==> ring_matrix_map (\a. SND a p) b IN
                                  local_integral_set k p
                       then fa (ring_matrix_map FST b) *
                            cproduct s
                             (\p. f p (ring_matrix_map (\a. SND a p) b))
                       else Cx(&0)) /\
                 measure_integral nu
                  (\b. if !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                                        ~(p = {ring_0 k})} DIFF s
                              ==> ring_matrix_map (\a. SND a p) b IN
                                  local_integral_set k p
                       then fa (ring_matrix_map FST b) *
                            cproduct s
                             (\p. f p (ring_matrix_map (\a. SND a p) b))
                       else Cx(&0)) =
                 measure_integral ta fa *
                 cproduct s (\p. measure_integral (ts p) (f p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "nf c nu" THEN
  MP_TAC(ISPECL
   [`general_linear_group (adele_ring (k:A ring)):
     ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `general_linear_group (infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):
     (((A->complex)->complex)^2^2)topology`;
    `ring_matrix_map
      (FST:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
           ->((A->complex)->complex)):
     ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     ->(((A->complex)->complex)^2^2)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. general_linear_group
          (fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) p)):
         (((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `\p. general_linear_topology
          (fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) p))
          (adic_completion_field_topology (ring_of_integers k) p):
         (((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `\(p:A->bool).
        ring_matrix_map
         (\a:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND a p):
        ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        ->(((num->A->bool)#(num->A->bool)->bool)^2^2)`;
    `\p. local_integral_set (k:A ring) p`;
    `group_centralizer (general_linear_group (adele_ring (k:A ring)))
      {c:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2}`;
    `group_centralizer
      (general_linear_group (infinite_adele_ring (k:A ring)))
      {ring_matrix_map FST
        (c:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)}`;
    `\p. group_centralizer
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers (k:A ring)) p)))
          {ring_matrix_map (\a. SND a p)
            (c:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)}`;
    `nu:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        measure_space`]
   HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_SUBGROUPS) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[ORBM_GL2_ARCH_TOPOLOGICAL_GROUP];
      ASM_SIMP_TAC[ORBM_GL2_ARCH_TOPOLOGICAL_GROUP];
      ASM_SIMP_TAC[ORBM_GL2_ARCH_TOPOLOGICAL_GROUP];
      ASM_SIMP_TAC[ORBM_GL2_ARCH_TOPOLOGICAL_GROUP];
      REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH];
      MATCH_MP_TAC CONTINUOUS_MAP_GL2_ADELE_ARCH THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_LOCAL_FAMILY THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_OPEN_BOX THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_GLUE THEN
      EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_COMPACT_BOX THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER];
      REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER];
      MATCH_MP_TAC CLOSED_IN_GROUP_CENTRALIZER_SING THEN
      ASM_SIMP_TAC[ORBM_GL2_ARCH_TOPOLOGICAL_GROUP] THEN
      MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
      MATCH_MP_TAC ORBM_GL2_LOCAL_CENTRALIZER_FACTS THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
        GROUP_HOMOMORPHISM_GL2_ADELE_LOCAL) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`general_linear_group (adele_ring (k:A ring)):
         ((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `general_linear_group (infinite_adele_ring (k:A ring)):
         (((A->complex)->complex)^2^2)group`;
        `ring_matrix_map
          (FST:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
               ->((A->complex)->complex)):
         ((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         ->(((A->complex)->complex)^2^2)`;
        `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
              ~(p = {ring_0 k})}`;
        `\p. general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers (k:A ring)) p)):
             (((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
        `\(p:A->bool).
            ring_matrix_map
             (\a:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND a p):
            ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            ->(((num->A->bool)#(num->A->bool)->bool)^2^2)`;
        `c:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       ORBM_CENTRALIZER_COMPONENTWISE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC GROUP_HOMOMORPHISM_GL2_ADELE_LOCAL THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC ORBM_GL2_ADELE_JOINTLY_INJECTIVE THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ta:(((A->complex)->complex)^2^2)measure_space`
   (X_CHOOSE_THEN
     `ts:(A->bool)->
         (((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`
     (DESTRUCT_TAC "h1 h2 h3"))) THEN
  MAP_EVERY EXISTS_TAC
   [`ta:(((A->complex)->complex)^2^2)measure_space`;
    `ts:(A->bool)->
        (((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; HYP MESON_TAC "h2" []; FIRST_ASSUM ACCEPT_TAC]);;

(* Statement 3: a Haar measure of the centralizer of c in GL_2 of the        *)
(* adeles is the product of Haar measures of the archimedean and the local   *)
(* centralizers on the boxes that are integral outside s.                    *)

let ADELE_GL2_CENTRALIZER_HAAR_LOCAL_PRODUCT = prove
 (`!(k:A ring)
  (c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
  bool))^2^2) s nu.
   number_field k /\
   c IN group_carrier (general_linear_group(adele_ring
     k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)group) /\
   FINITE s /\
   (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
     /\
   haar_measure (subgroup_generated (general_linear_group(adele_ring
     k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)group) (group_centralizer
     (general_linear_group(adele_ring
     k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)group) {c}))
     (subtopology (general_linear_topology (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) (group_centralizer
       (general_linear_group(adele_ring
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)group) {c})) nu
   ==> ?ta ts.
         haar_measure
           (subgroup_generated (general_linear_group(infinite_adele_ring
             k):(((A->complex)->complex)^2^2)group)
              (group_centralizer (general_linear_group(infinite_adele_ring
                k):(((A->complex)->complex)^2^2)group) {(lambda i j.
                FST(c$i$j))}))
           (subtopology (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology
             k):(((A->complex)->complex)^2^2)topology)
              (group_centralizer (general_linear_group(infinite_adele_ring
                k):(((A->complex)->complex)^2^2)group) {(lambda i j.
                FST(c$i$j))})) ta /\
         (!p. p IN s
              ==> haar_measure
                    (subgroup_generated
                      (general_linear_group(fraction_ring(adic_completion_ring
                      (ring_of_integers k)
                      p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
                       (group_centralizer
                       (general_linear_group(fraction_ring(adic_completion_ring
                         (ring_of_integers k)
      p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group) {local_at k p c}))
                    (subtopology (general_linear_topology
                      (fraction_ring(adic_completion_ring (ring_of_integers
                      k) p))
        (adic_completion_field_topology (ring_of_integers k)
          p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)
                       (group_centralizer
                       (general_linear_group(fraction_ring(adic_completion_ring
                         (ring_of_integers k)
                         p)):(((num->A->bool)#(num->A->bool)->
                         bool)^2^2)group) {local_at k p c})) (ts p)) /\
         !(fa:((A->complex)->complex)^2^2->complex)
           (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
            borel_measurable_map ((general_linear_topology
              (infinite_adele_ring k) (infinite_adele_topology
              k):(((A->complex)->complex)^2^2)topology),euclidean) fa /\
            measure_integrable ta fa /\
            (!p. p IN s
                 ==> borel_measurable_map ((general_linear_topology
                   (fraction_ring(adic_completion_ring (ring_of_integers k)
                   p))
        (adic_completion_field_topology (ring_of_integers k)
  p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology),euclidean) (fs p) /\
                     measure_integrable (ts p) (fs p))
            ==> measure_integrable nu
                  (\x. if !p. prime_ideal (ring_of_integers k) p /\ ~(p =
                    {ring_0 k}) /\ ~(p IN s)
                            ==> local_at k p x IN local_integral_set k p
                       then fa(lambda i j. FST(x$i$j)) *
                            cproduct s (\p. fs p (local_at k p x))
                       else Cx(&0)) /\
                measure_integral nu
                  (\x. if !p. prime_ideal (ring_of_integers k) p /\ ~(p =
                    {ring_0 k}) /\ ~(p IN s)
                            ==> local_at k p x IN local_integral_set k p
                       then fa(lambda i j. FST(x$i$j)) *
                            cproduct s (\p. fs p (local_at k p x))
                       else Cx(&0)) =
                measure_integral ta fa *
                cproduct s (\p. measure_integral (ts p) (fs p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "nf c fs ss nu" THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `c:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `nu:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        measure_space`] ORBM_GL2_ADELE_CENTRALIZER_ENGINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `ta:(((A->complex)->complex)^2^2)measure_space` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC
   `ts:(A->bool)->
       (((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space` THEN
  INTRO_TAC "h1 h2 h3" THEN REPEAT CONJ_TAC THENL
   [USE_THEN "h1" MP_TAC THEN REWRITE_TAC[ring_matrix_map];
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "h2" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ring_matrix_map; local_at]];
    MAP_EVERY X_GEN_TAC
     [`fa:((A->complex)->complex)^2^2->complex`;
      `fs:(A->bool)->
          ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    INTRO_TAC "ba ia loc" THEN
    USE_THEN "h3" (MP_TAC o SPECL
     [`s:(A->bool)->bool`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `fs:(A->bool)->
          ((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[ring_matrix_map; local_at; IN_DIFF; IN_ELIM_THM;
                  GSYM CONJ_ASSOC]]]);;

(* The complex engine for GL_2 of the adeles of l over the fibre rings       *)
(* above the primes of k.                                                    *)

let ORBM_GL2_ADELE_FIBRE_ENGINE = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (nu:((((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
        measure_space).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     haar_measure (general_linear_group (adele_ring l))
       (general_linear_topology (adele_ring l) (adele_topology l)) nu
     ==> ?ta ts.
           haar_measure (general_linear_group (infinite_adele_ring l))
             (general_linear_topology (infinite_adele_ring l)
                (infinite_adele_topology l)) ta /\
           (!p. p IN {p | prime_ideal (ring_of_integers k) p /\
                          ~(p = {ring_0 k})}
                ==> haar_measure
                     (general_linear_group (completion_fibre (k,l) h p))
                     (general_linear_topology (completion_fibre (k,l) h p)
                       (product_topology (prime_fibre (k,l) h p)
                         (\q. adic_completion_field_topology
                               (ring_of_integers l) q)))
                     (ts p) /\
                    semilocal_integral_set (k,l) h p IN
                    measure_finite (ts p) /\
                    measure_value (ts p)
                      (semilocal_integral_set (k,l) h p) = &1) /\
           !s (fa:((B->complex)->complex)^2^2->complex)
              (f:(A->bool)->
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
                 ->complex).
             FINITE s /\
             s SUBSET {p | prime_ideal (ring_of_integers k) p /\
                           ~(p = {ring_0 k})} /\
             measure_integrable ta fa /\
             (!p. p IN s ==> measure_integrable (ts p) (f p))
             ==> measure_integrable nu
                  (\b. if !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                                        ~(p = {ring_0 k})} DIFF s
                              ==> ring_matrix_map
                                   (\a. RESTRICTION (prime_fibre (k,l) h p)
                                                    (SND a)) b IN
                                  semilocal_integral_set (k,l) h p
                       then fa (ring_matrix_map FST b) *
                            cproduct s
                             (\p. f p (ring_matrix_map
                                   (\a. RESTRICTION (prime_fibre (k,l) h p)
                                                    (SND a)) b))
                       else Cx(&0)) /\
                 measure_integral nu
                  (\b. if !p. p IN {p | prime_ideal (ring_of_integers k) p /\
                                        ~(p = {ring_0 k})} DIFF s
                              ==> ring_matrix_map
                                   (\a. RESTRICTION (prime_fibre (k,l) h p)
                                                    (SND a)) b IN
                                  semilocal_integral_set (k,l) h p
                       then fa (ring_matrix_map FST b) *
                            cproduct s
                             (\p. f p (ring_matrix_map
                                   (\a. RESTRICTION (prime_fibre (k,l) h p)
                                                    (SND a)) b))
                       else Cx(&0)) =
                 measure_integral ta fa *
                 cproduct s (\p. measure_integral (ts p) (f p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "nk nl hh nu" THEN
  MP_TAC(ISPECL
   [`general_linear_group (adele_ring (l:B ring)):
     ((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group`;
    `general_linear_topology (adele_ring (l:B ring)) (adele_topology l):
     ((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology`;
    `nu:((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
        measure_space`;
    `general_linear_group (infinite_adele_ring (l:B ring)):
     (((B->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (l:B ring))
       (infinite_adele_topology l):
     (((B->complex)->complex)^2^2)topology`;
    `ring_matrix_map
      (FST:(((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
           ->((B->complex)->complex)):
     ((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
     ->(((B->complex)->complex)^2^2)`;
    `{p | prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0 k})}`;
    `\p. general_linear_group
          (completion_fibre (k:A ring,l:B ring) (h:A->B) p):
         (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
    `\p. general_linear_topology
          (completion_fibre (k:A ring,l:B ring) (h:A->B) p)
          (product_topology (prime_fibre (k,l) h p)
            (\q. adic_completion_field_topology (ring_of_integers l) q)):
         (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology`;
    `\(p:A->bool).
        ring_matrix_map
         (\a:((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool).
            RESTRICTION (prime_fibre (k:A ring,l:B ring) (h:A->B) p)
                        (SND a)):
        ((((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
        ->(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`;
    `\p. semilocal_integral_set (k:A ring,l:B ring) (h:A->B) p`]
   HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_COMPLEX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[ORBM_GL2_ARCH_TOPOLOGICAL_GROUP];
    REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH];
    MATCH_MP_TAC CONTINUOUS_MAP_GL2_ADELE_ARCH THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBM_GL2_ADELE_FIBRE_FAMILY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      SEMILOCAL_HAAR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_FIBRE_OPEN_BOX THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBM_GL2_ADELE_FIBRE_GLUE THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ORBM_GL2_ADELE_FIBRE_COMPACT_BOX THEN
    ASM_REWRITE_TAC[]]);;

(* The semilocal component of the finite part, as a matrix map.              *)

let ORBM_SEMILOCAL_COMPONENT_SND = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (p:A->bool)
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     semilocal_component (k,l) h p (lambda i j. SND (x$i$j)) =
     ring_matrix_map (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a)) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[semilocal_component; ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; semilocal_eval]);;

(* Statement 2: the same for the Haar measure of GL_2 of the adeles of l     *)
(* and the semilocal Haar measures of the fibre rings above the primes of k. *)

let ADELE_GL2_HAAR_INTEGRAL_SEMILOCAL_PRODUCT = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
   number_field k /\ number_field l /\ ring_homomorphism(k,l) h
   ==> ?c. &0 < c /\
           !s (pa:((B->complex)->complex)^2^2->complex)
(ps:(A->bool)->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex).
              FINITE s /\
              (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p =
                {ring_0 k})) /\
              borel_measurable_map
                (general_linear_topology (infinite_adele_ring l)
                   (infinite_adele_topology l),euclidean) pa /\
              measure_integrable (arch_haar_gl2 l) pa /\
              (!p. p IN s
                   ==> borel_measurable_map ((general_linear_topology
                     (completion_fibre (k,l) h p)
        (product_topology (prime_fibre (k,l) h p)
           (\q. adic_completion_field_topology (ring_of_integers l)
             q)):(((B->bool)->(num->B->bool)#(num->B->bool)->
             bool)^2^2)topology),euclidean) (ps p) /\
                       measure_integrable (semilocal_haar (k,l) h p) (ps p))
              ==> measure_integrable (@m. haar_measure
                (general_linear_group(adele_ring l))
          (general_linear_topology (adele_ring l) (adele_topology l)) m)
                    (\x:(((B->complex)->complex)#((B->bool)->(num->B->
                      bool)#(num->B->bool)->bool))^2^2. if !p. prime_ideal
                      (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN
                      s)
                            ==> semilocal_component (k,l) h p
                            ((lambda i j.
          SND(x$i$j)):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
                            semilocal_integral_set (k,l) h p
                         then pa(lambda i j. FST(x$i$j)) *
                            cproduct s
                            (\p. ps p (semilocal_component (k,l) h p
                            ((lambda i j.
           SND(x$i$j)):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)))
                         else Cx(&0)) /\
                  measure_integral (@m. haar_measure
                    (general_linear_group(adele_ring l))
          (general_linear_topology (adele_ring l) (adele_topology l)) m)
                    (\x:(((B->complex)->complex)#((B->bool)->(num->B->
                      bool)#(num->B->bool)->bool))^2^2. if !p. prime_ideal
                      (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN
                      s)
                            ==> semilocal_component (k,l) h p
                            ((lambda i j.
          SND(x$i$j)):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
                            semilocal_integral_set (k,l) h p
                         then pa(lambda i j. FST(x$i$j)) *
                            cproduct s
                            (\p. ps p (semilocal_component (k,l) h p
                            ((lambda i j.
           SND(x$i$j)):((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)))
                         else Cx(&0)) =
                  Cx c * measure_integral (arch_haar_gl2 l) pa *
                  cproduct s (\p. measure_integral (semilocal_haar (k,l) h
                    p) (ps p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `nu = @m:((((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
            measure_space.
           haar_measure (general_linear_group(adele_ring (l:B ring)))
             (general_linear_topology (adele_ring l) (adele_topology l))
             m` THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(adele_ring (l:B ring)))
      (general_linear_topology (adele_ring l) (adele_topology l))
      (nu:((((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
          measure_space)`
  (LABEL_TAC "nu") THENL
   [EXPAND_TAC "nu" THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(infinite_adele_ring (l:B ring)))
      (general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l))
      (arch_haar_gl2 l)`
  (LABEL_TAC "ar") THENL
   [REWRITE_TAC[arch_haar_gl2] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `nu:((((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
        measure_space`] ORBM_GL2_ADELE_FIBRE_ENGINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ta:(((B->complex)->complex)^2^2)measure_space`
   (X_CHOOSE_THEN
     `ts:(A->bool)->
         (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
         measure_space`
     (DESTRUCT_TAC "ta ts eng"))) THEN
  USE_THEN "ar" (fun th1 -> USE_THEN "ta" (fun th2 ->
    MP_TAC(MATCH_MP (MATCH_MP
     (REWRITE_RULE[IMP_CONJ] ORBM_HAAR_MEASURE_EQ_SCALE) th1) th2))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ORBM_GL2_ARCH_TOPOLOGICAL_GROUP]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "cp") (LABEL_TAC "tc"))) THEN
  EXISTS_TAC `c:real` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`s:(A->bool)->bool`;
    `pa:((B->complex)->complex)^2^2->complex`;
    `ps:(A->bool)->
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->complex`] THEN
  INTRO_TAC "fs ss ba ia loc" THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> (ts:(A->bool)->
                (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                measure_space) p =
            semilocal_haar (k:A ring,l:B ring) (h:A->B) p`
  (LABEL_TAC "tl") THENL
   [X_GEN_TAC `p:A->bool` THEN INTRO_TAC "p" THEN
    USE_THEN "ss" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBM_GL2_ADELE_FIBRE_FAMILY) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      SEMILOCAL_HAAR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    SMT_TAC[ORBM_HAAR_MEASURE_EQ_NORMALIZED];
    ALL_TAC] THEN
  REMOVE_THEN "eng" (MP_TAC o SPECL
   [`s:(A->bool)->bool`;
    `pa:((B->complex)->complex)^2^2->complex`;
    `ps:(A->bool)->
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->complex`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "tc" SUBST1_TAC THEN
      ASM_SIMP_TAC[ORBM_MEASURE_INTEGRABLE_SCALE];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct s
     (\p. measure_integral
           ((ts:(A->bool)->
                (((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                measure_space) p)
           ((ps:(A->bool)->
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
                ->complex) p)) =
    cproduct s
     (\p. measure_integral
           (semilocal_haar (k:A ring,l:B ring) (h:A->B) p) (ps p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "tc" SUBST1_TAC THEN
  ASM_SIMP_TAC[ORBM_MEASURE_INTEGRAL_SCALE; COMPLEX_CMUL;
               GSYM COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[ORBM_SEMILOCAL_COMPONENT_SND] THEN
  REWRITE_TAC[ring_matrix_map; IN_DIFF; IN_ELIM_THM; GSYM CONJ_ASSOC]);;

the_interface := cbd_orb_measure_saved_interface;;
type_invention_error := cbd_orb_measure_saved_tie;;
