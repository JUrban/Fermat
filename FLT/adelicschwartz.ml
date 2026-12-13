(* ========================================================================= *)
(* Adelic Schwartz functions: pure tensors and the adelic Schwartz-Bruhat    *)
(* space (adelic Fourier analysis). For a ring k, mixed_schwartz k g says    *)
(* that g is a Schwartz function on the mixed space of k (the product of R   *)
(* over the real places and C over the complex places,                       *)
(* FLT/infinite_adele_mixed.ml): an explicit family of iterated directional  *)
(* derivatives along mixed-space vectors, each with polynomial decay bounds  *)
(* in every coordinate, modelled on the schwartz of                          *)
(* Autoformalization/fourier_transform.ml. adelic_pure_tensor k f says that  *)
(* f(x) = g(x_inf) * h(x_fin) on the adeles of k, with g mixed_schwartz and  *)
(* h a schwartz_bruhat function (FLT/tatelocal_fourier.ml) for the finite    *)
(* adele topology. adelic_schwartz_bruhat k (the complex span of the pure    *)
(* tensors) is the least set of functions containing the pure tensors and 0  *)
(* and closed under sums and complex multiples (new_inductive_set).          *)
(* SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC: schwartz_bruhat is preserved by     *)
(* composition with a self-homeomorphism. ADELIC_PURE_TENSOR_TRANSLATE: for  *)
(* a number field k and an adele y, the translate x -> f(x + y) of a pure    *)
(* tensor f is a pure tensor. ADELIC_PURE_TENSOR_MUL_UNIT: for an idele y (a *)
(* unit of the adele ring), x -> f(y * x) of a pure tensor is a pure tensor  *)
(* (scale both factors; multiplication by a unit is a homeomorphism).        *)
(* ADELIC_PURE_TENSOR_MUL_DIAGONAL: the same for the diagonal image of a     *)
(* nonzero a in k. ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT: the adelic               *)
(* Schwartz-Bruhat space is stable under x -> f(y * x) for an idele y.       *)
(* MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE: for a number field k, a        *)
(* mixed-space Schwartz function g, a point x of the mixed space and an      *)
(* injective enumeration E of the ring of integers of k, the norms of the    *)
(* translates g(x + a), a = E n, are summable over n (the weight prod_v      *)
(* (1+v(a))^(-N), exponent -2N at the complex places, is summable over the   *)
(* integers by MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND; Peetre's      *)
(* inequality at each place and the product decay of g give the comparison). *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

needs "FLT/adele_ring.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/tatelocal_fourier.ml";;

(* ------------------------------------------------------------------------- *)
(* Mixed-space Schwartz functions, pure tensors, adelic Schwartz-Bruhat.     *)
(* ------------------------------------------------------------------------- *)

let mixed_schwartz = new_definition
 `mixed_schwartz (k:A ring)
    (g:((A->real)->real)#((A->real)->complex)->complex) <=>
    ?d:(((A->real)->real)#((A->real)->complex))list->
       ((A->real)->real)#((A->real)->complex)->complex.
      d [] = g /\
      (!l e x.
         e IN ring_carrier(mixed_space_ring k) /\
         x IN ring_carrier(mixed_space_ring k)
         ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                          (\v. FST x v + drop t * FST e v),
                        RESTRICTION (complex_infinite_places k)
                          (\v. SND x v + Cx(drop t) * SND e v)))
              has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
      (!l n v. ?b. !x.
         x IN ring_carrier(mixed_space_ring k)
         ==> (v IN real_infinite_places k
              ==> abs(FST x v) pow n * norm(d l x) <= b) /\
             (v IN complex_infinite_places k
              ==> norm(SND x v) pow n * norm(d l x) <= b))`;;

let mixed_shape_schwartz = new_definition
 `mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
    (g:(I->real)#(I->complex)->complex) <=>
    ?d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex.
      d [] = g /\
      (!l e x.
         e IN ring_carrier(mixed_shape_ring rpl cpl) /\
         x IN ring_carrier(mixed_shape_ring rpl cpl)
         ==> ((\t. d l (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
                        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
              has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
      (!l n v. ?b. !x.
         x IN ring_carrier(mixed_shape_ring rpl cpl)
         ==> (v IN rpl ==> abs(FST x v) pow n * norm(d l x) <= b) /\
             (v IN cpl ==> norm(SND x v) pow n * norm(d l x) <= b))`;;

let adelic_pure_tensor = new_definition
 `adelic_pure_tensor (k:A ring) f <=>
    ?g h. mixed_schwartz k g /\
          schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h /\
          !x. x IN ring_carrier(adele_ring k)
              ==> f x = g(mixed_space_map k (FST x)) * h(SND x)`;;

let ADELIC_SCHWARTZ_BRUHAT_RULES,ADELIC_SCHWARTZ_BRUHAT_INDUCT,
    ADELIC_SCHWARTZ_BRUHAT_CASES = new_inductive_set
 `(!f. adelic_pure_tensor (k:A ring) f ==> f IN adelic_schwartz_bruhat k) /\
  (\x. Cx(&0)) IN adelic_schwartz_bruhat k /\
  (!f g. f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k
         ==> (\x. f x + g x) IN adelic_schwartz_bruhat k) /\
  (!c f. f IN adelic_schwartz_bruhat k
         ==> (\x. c * f x) IN adelic_schwartz_bruhat k)`;;

(* ------------------------------------------------------------------------- *)
(* Summability of Schwartz translates over the integers.                     *)
(* ------------------------------------------------------------------------- *)

let MIXED_SCHWARTZ_SHAPE = prove
 (`!k:A ring.
     mixed_schwartz k =
     mixed_shape_schwartz (real_infinite_places k) (complex_infinite_places k)`,
  REWRITE_TAC[FUN_EQ_THM; mixed_schwartz; mixed_shape_schwartz;
              MIXED_SPACE_RING_SHAPE]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE =
  let MSIT_AMGM_STEP = prove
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
  let MSIT_PRODUCT_DECAY = prove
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
    ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN MATCH_MP_TAC MSIT_AMGM_STEP THEN
    ASM_SIMP_TAC[REAL_POW_LE; PRODUCT_POS_LE; IN_INSERT] THEN
    REWRITE_TAC[REAL_POW_POW; ARITH_RULE `M * 2 = 2 * M`] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_POW_2; GSYM PRODUCT_MUL; GSYM REAL_POW_ADD] THEN
    REWRITE_TAC[ARITH_RULE `M + M = 2 * M`] THEN ASM_SMT_TAC[]) in
  let MSIT_ONE_PLUS_POW = prove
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
  let MSIT_SCHWARTZ_PLACE_DECAY = prove
   (`!(k:A ring) g.
       mixed_schwartz k g
       ==> (!v M. v IN real_infinite_places k
                  ==> ?B. !y. y IN ring_carrier(mixed_space_ring k)
                              ==> (&1 + abs(FST y v)) pow M * norm(g y) <= B) /\
           (!v M. v IN complex_infinite_places k
                  ==> ?B. !y. y IN ring_carrier(mixed_space_ring k)
                              ==> (&1 + norm(SND y v)) pow M * norm(g y) <= B)`,
    REWRITE_TAC[mixed_schwartz] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN
     `d:(((A->real)->real)#((A->real)->complex))list->
        ((A->real)->real)#((A->real)->complex)->complex`
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "dec")))) THEN
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`v:A->real`; `M:num`] THEN DISCH_TAC THEN
    USE_THEN "dec" (MP_TAC o SPECL
     [`[]:(((A->real)->real)#((A->real)->complex))list`; `0:num`;
      `v:A->real`]) THEN
    REMOVE_THEN "dec" (MP_TAC o SPECL
     [`[]:(((A->real)->real)#((A->real)->complex))list`; `M:num`;
      `v:A->real`]) THEN
    ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
    EXISTS_TAC `&2 pow M * ((b0:real) + b1)` THEN
    X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 pow M * (&1 + abs(FST
          (y:((A->real)->real)#((A->real)->complex)) (v:A->real)) pow M)) *
                  norm((d:(((A->real)->real)#((A->real)->complex))list->
                        ((A->real)->real)#((A->real)->complex)->complex) [] y)`;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 pow M * (&1 + norm(SND
          (y:((A->real)->real)#((A->real)->complex)) (v:A->real)) pow M)) *
                  norm((d:(((A->real)->real)#((A->real)->complex))list->
                        ((A->real)->real)#((A->real)->complex)->complex) [] y)`]
                            THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_RMUL THEN
       SIMP_TAC[NORM_POS_LE; MSIT_ONE_PLUS_POW; REAL_ABS_POS];
       REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
       SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
       REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
       MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_MESON_TAC[]])) in
  let MSIT_SCHWARTZ_BOUNDED = prove
   (`!(k:A ring) g.
       number_field k /\ mixed_schwartz k g
       ==> ?b. !y. y IN ring_carrier(mixed_space_ring k) ==> norm(g y) <= b`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:A->complex`) THEN
    SUBGOAL_THEN `(\x. norm((e:A->complex) x)) IN infinite_places k`
    ASSUME_TAC THENL
     [REWRITE_TAC[infinite_places] THEN ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MSIT_SCHWARTZ_PLACE_DECAY) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o SPECL [`\x. norm((e:A->complex) x)`; `0:num`])
     (MP_TAC o SPECL [`\x. norm((e:A->complex) x)`; `0:num`])) THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    ASM_CASES_TAC `(\x. norm((e:A->complex) x)) IN real_infinite_places k` THEN
    ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF] THEN MESON_TAC[]) in
  let MSIT_FINITE_PLACES = prove
   (`!k:A ring. number_field k
                ==> FINITE(real_infinite_places k) /\
                    FINITE(complex_infinite_places k)`,
    MESON_TAC[FINITE_INFINITE_PLACES; FINITE_SUBSET;
              REAL_COMPLEX_INFINITE_PLACES_SUBSET]) in
  let MSIT_SCHWARTZ_PRODUCT_DECAY = prove
   (`!(k:A ring) g.
       number_field k /\ mixed_schwartz k g
       ==> !N. ?D. !y.
             y IN ring_carrier(mixed_space_ring k)
             ==> (product (real_infinite_places k)
                    (\v. (&1 + abs(FST y v)) pow N) *
                  product (complex_infinite_places k)
                    (\v. (&1 + norm(SND y v)) pow (2 * N))) * norm(g y) <= D`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `N:num` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MSIT_FINITE_PLACES o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MSIT_SCHWARTZ_BOUNDED) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MSIT_SCHWARTZ_PLACE_DECAY o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r") (LABEL_TAC "c")) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\v (y:((A->real)->real)#((A->real)->complex)). &1 + abs(FST y v)`;
      `\y:((A->real)->real)#((A->real)->complex). norm((g:((A->real)->real)#
         ((A->real)->complex)->complex) y)`;
      `\y. y IN ring_carrier(mixed_space_ring(k:A ring))`] MSIT_PRODUCT_DECAY)
          THEN
    MP_TAC(ISPECL
     [`\v (y:((A->real)->real)#((A->real)->complex)). &1 + norm(SND y v)`;
      `\y:((A->real)->real)#((A->real)->complex). norm((g:((A->real)->real)#
         ((A->real)->complex)->complex) y)`;
      `\y. y IN ring_carrier(mixed_space_ring(k:A ring))`] MSIT_PRODUCT_DECAY)
          THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN
    DISCH_THEN(MP_TAC o SPEC `complex_infinite_places(k:A ring)`) THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`] THEN
    DISCH_THEN(X_CHOOSE_TAC `D2:real` o SPEC `4 * (N:num)`) THEN
    DISCH_THEN(MP_TAC o SPEC `real_infinite_places(k:A ring)`) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`]
      THEN
    DISCH_THEN(X_CHOOSE_TAC `D1:real` o SPEC `2 * (N:num)`) THEN
    EXISTS_TAC `D1 + D2:real` THEN
    X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
    MATCH_MP_TAC MSIT_AMGM_STEP THEN
    ASM_SIMP_TAC[NORM_POS_LE; PRODUCT_POS_LE; REAL_POW_LE; REAL_ABS_POS;
                 REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`] THEN
    ASM_SIMP_TAC[REAL_POW_2; GSYM PRODUCT_MUL; GSYM REAL_POW_ADD] THEN
    REWRITE_TAC[ARITH_RULE `N + N = 2 * N /\ 2 * N + 2 * N = 4 * N`] THEN
    ASM_SMT_TAC[]) in
  let MSIT_MIXED_ADD_COORDS = prove
   (`!(k:A ring) x z v.
       (v IN real_infinite_places k
        ==> FST(ring_add (mixed_space_ring k) x z) v = FST x v + FST z v) /\
       (v IN complex_infinite_places k
        ==> SND(ring_add (mixed_space_ring k) x z) v = SND x v + SND z v)`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[RESTRICTION]) in
  let MSIT_PEETRE_REAL = prove
   (`!x r:real. &1 + abs r <= (&1 + abs x) * (&1 + abs(x + r))`,
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`abs(x:real)`; `abs(x + r:real)`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB;
                REAL_MUL_LID; REAL_MUL_RID] THEN
    REAL_ARITH_TAC) in
  let MSIT_PEETRE_COMPLEX = prove
   (`!w z:complex. &1 + norm z <= (&1 + norm w) * (&1 + norm(w + z))`,
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`norm(w:complex)`; `norm(w + z:complex)`] REAL_LE_MUL) THEN
    REWRITE_TAC[NORM_POS_LE; REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB;
                REAL_MUL_LID; REAL_MUL_RID] THEN
    MP_TAC(NORM_ARITH `norm(z:complex) <= norm(w:complex) + norm(w + z)`) THEN
    REAL_ARITH_TAC) in
  let MSIT_PLACE_PEETRE =
    let tac0 =
     DISCH_TAC THEN
     SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
      [ASM_MESON_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET]; ALL_TAC] THEN
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
     FIRST_X_ASSUM(MP_TAC o BETA_RULE o C AP_THM `a:A`) THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     ASM_SIMP_TAC[MSIT_MIXED_ADD_COORDS; mixed_space_map; RESTRICTION;
                  infinite_adele_map] in
    prove
   (`!(k:A ring) x a v.
       a IN ring_carrier k
       ==> (v IN real_infinite_places k
            ==> &1 + v a <=
                (&1 + abs(FST x v)) *
                (&1 + abs(FST(ring_add (mixed_space_ring k) x
                               (mixed_space_map k (infinite_adele_map k a)))
                                   v))) /\
           (v IN complex_infinite_places k
            ==> &1 + v a <=
                (&1 + norm(SND x v)) *
                (&1 + norm(SND(ring_add (mixed_space_ring k) x
                               (mixed_space_map k (infinite_adele_map k a)))
                                   v)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [tac0 THEN
      SUBGOAL_THEN `real(infinite_place_embedding k v (a:A))` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
        REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN ASM_MESON_TAC[];
        ASM_SIMP_TAC[REAL_NORM; MSIT_PEETRE_REAL]];
      tac0 THEN REWRITE_TAC[MSIT_PEETRE_COMPLEX]]) in
  let MSIT_PLACE_POS = prove
   (`!(k:A ring) v x. v IN infinite_places k ==> &0 <= v x`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[NORM_POS_LE]) in
  let MSIT_WEIGHT_RANGE = prove
   (`!(k:A ring) N x.
       number_field k
       ==> &0 <= product (real_infinite_places k) (\v. inv((&1 + v x) pow N)) *
               product (complex_infinite_places k) (\v. inv((&1 + v x) pow (2 *
                   N))) /\
           product (real_infinite_places k) (\v. inv((&1 + v x) pow N)) *
           product (complex_infinite_places k) (\v. inv((&1 + v x) pow (2 * N)))
               <= &1`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MSIT_FINITE_PLACES) THEN
    SUBGOAL_THEN
     `!v M. v IN infinite_places (k:A ring)
            ==> &0 <= inv((&1 + v x) pow M) /\ inv((&1 + v (x:A)) pow M) <= &1`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(ASSUME_TAC o SPEC `x:A` o MATCH_MP MSIT_PLACE_POS) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE;
        MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= product (real_infinite_places k) (\v. inv((&1 + v x) pow N)) /\
      product (real_infinite_places k) (\v. inv((&1 + v (x:A)) pow N)) <= &1 /\
      &0 <= product (complex_infinite_places k)
              (\v. inv((&1 + v x) pow (2 * N))) /\
      product (complex_infinite_places k)
        (\v. inv((&1 + v x) pow (2 * N))) <= &1`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      (MATCH_MP_TAC PRODUCT_POS_LE ORELSE MATCH_MP_TAC PRODUCT_LE_1) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]) in
  let MSIT_INTEGER_WEIGHT_SUMMABLE = prove
   (`!(k:A ring) (E:num->A).
       number_field k /\
       IMAGE E (:num) = ring_carrier(ring_of_integers k) /\
       (!i j. E i = E j ==> i = j)
       ==> ?N0. !N. N0 <= N
                    ==> real_summable (from 0)
                         (\n. product (real_infinite_places k) (\v. inv((&1 + v
                             (E n)) pow N)) *
                           product (complex_infinite_places k) (\v. inv((&1 + v
                               (E n)) pow (2 * N))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`;
                   `0:num`; `0:num`; `&1:real`]
           MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_01] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
                    FRACTIONAL_IDEAL_CARRIER) THEN
      REWRITE_TAC[IMAGE_I] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[RING_OF_INTEGERS_FRACTION_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N0:num` THEN DISCH_TAC THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o SPEC `&1:real`)) THEN
    REWRITE_TAC[REAL_LE_REFL; real_pow; REAL_MUL_LID; REAL_INV_1;
                REAL_MUL_RID] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!m. sum(0..m) (\n. product (real_infinite_places k) (\v. inv((&1 + v
         ((E:num->A) n)) pow N)) *
          product (complex_infinite_places k) (\v. inv((&1 + v ((E:num->A) n))
              pow (2 * N)))) <= C + &1`
    ASSUME_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`\n. product (real_infinite_places k) (\v. inv((&1 + v
          ((E:num->A) n)) pow N)) *
          product (complex_infinite_places k) (\v. inv((&1 + v ((E:num->A) n))
              pow (2 * N)))`; `0:num`; `(C:real) + &1`]
                    REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
      ASM_SIMP_TAC[MSIT_WEIGHT_RANGE] THEN MESON_TAC[]] THEN
    X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`E:num->A`;
                   `\x:A. product (real_infinite_places k) (\v. inv((&1 + v x)
                       pow N)) *
                         product (complex_infinite_places k) (\v. inv((&1 + v x)
                             pow (2 * N)))`;
                   `0..m`] SUM_IMAGE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE[o_DEF]) THEN
    MP_TAC(ISPECL [`\x:A. product (real_infinite_places k) (\v. inv((&1 + v x)
        pow N)) *
                         product (complex_infinite_places k) (\v. inv((&1 + v x)
                             pow (2 * N)))`;
                   `IMAGE (E:num->A) (0..m)`; `ring_0 k:A`] SUM_DELETE_CASES)
                     THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (E:num->A) (0..m) DELETE ring_0 k`) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_DELETE; FINITE_IMAGE; FINITE_NUMSEG] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `N:num`; `ring_0 k:A`] MSIT_WEIGHT_RANGE) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REAL_ARITH_TAC) in
  let MSIT_PRODUCT_PEETRE = prove
   (`!(k:A ring) x a N.
       number_field k /\ a IN ring_carrier k
       ==> product (real_infinite_places k) (\v. (&1 + v a) pow N) *
           product (complex_infinite_places k) (\v. (&1 + v a) pow (2 * N)) <=
           (product (real_infinite_places k) (\v. (&1 + abs(FST x v)) pow N) *
            product (complex_infinite_places k)
              (\v. (&1 + norm(SND x v)) pow (2 * N))) *
           (product (real_infinite_places k) (\v. (&1 + abs(FST (ring_add
               (mixed_space_ring k) x (mixed_space_map k (infinite_adele_map k
                   a))) v)) pow N) *
            product (complex_infinite_places k)
              (\v. (&1 + norm(SND (ring_add (mixed_space_ring k) x
                  (mixed_space_map k (infinite_adele_map k a))) v)) pow (2 *
                      N)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MSIT_FINITE_PLACES) THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * (c * d) = (a * c) * (b * d):real`]
      THEN
    ASM_SIMP_TAC[GSYM PRODUCT_MUL; GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN
    ((MATCH_MP_TAC PRODUCT_POS_LE ORELSE MATCH_MP_TAC PRODUCT_LE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (v:A->real) a` ASSUME_TAC THENL
     [ASM_SMT_TAC[MSIT_PLACE_POS; REAL_COMPLEX_INFINITE_PLACES_SUBSET;
       SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`;
        MSIT_PLACE_PEETRE])) in
  let MSIT_FINAL_ARITH = prove
   (`!h V X Y D:real.
       &0 <= h /\ &0 < V /\ &0 <= X
       ==> Y * h <= D ==> V <= X * Y ==> h <= (X * D) * inv V`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `h * (X * Y):real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[REAL_ARITH `h * (X * Y) = X * (Y * h):real`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) g x (E:num->A).
       number_field k /\ mixed_schwartz k g /\
       x IN ring_carrier(mixed_space_ring k) /\
       IMAGE E (:num) = ring_carrier(ring_of_integers k) /\
       (!i j. E i = E j ==> i = j)
       ==> real_summable (from 0)
            (\n. norm(g(ring_add (mixed_space_ring k) x
                       (mixed_space_map k (infinite_adele_map k (E n))))))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MSIT_FINITE_PLACES) THEN
    MP_TAC(ISPECL [`k:A ring`; `E:num->A`] MSIT_INTEGER_WEIGHT_SUMMABLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `g:((A->real)->real)#((A->real)->complex)->complex`]
                  MSIT_SCHWARTZ_PRODUCT_DECAY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real` (LABEL_TAC "dec") o SPEC `N:num`) THEN
    MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. ((product (real_infinite_places (k:A ring))
                      (\v. (&1 + abs(FST
                          (x:((A->real)->real)#((A->real)->complex)) v)) pow N)
                            *
                   product (complex_infinite_places k)
                    (\v. (&1 + norm(SND x v)) pow (2 * N))) * D) *
                  (product (real_infinite_places k) (\v. inv((&1 + v((E:num->A)
                      n)) pow N)) *
                  product (complex_infinite_places k)
                   (\v. inv((&1 + v(E n)) pow (2 * N))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `0:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_NORM] THEN
    SUBGOAL_THEN `(E:num->A) n IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (mixed_space_ring k) x
                   (mixed_space_map k (infinite_adele_map k ((E:num->A) n))) IN
                       ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((A->real)->real)#((A->real)->complex)`;
        `(E:num->A) n`; `N:num`]
                  MSIT_PRODUCT_PEETRE) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "dec" (MP_TAC o SPEC `ring_add (mixed_space_ring k) x
                   (mixed_space_map k (infinite_adele_map k ((E:num->A) n)))`)
                       THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[PRODUCT_INV; GSYM REAL_INV_MUL] THEN
    MATCH_MP_TAC MSIT_FINAL_ARITH THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_SMT_TAC[MSIT_PLACE_POS; REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET;
                    REAL_ARITH `&0 <= (x:real) ==> &0 < &1 + x`];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
      REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE;
                  REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`] THEN
      MESON_TAC[REAL_ABS_POS; NORM_POS_LE;
                REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`]]);;

(* ------------------------------------------------------------------------- *)
(* Composition with a homeomorphism.                                         *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC = prove
 (`!(top:A topology) (h:A->complex) t g.
     homeomorphic_maps (top,top) (t,g) /\ schwartz_bruhat top h
     ==> schwartz_bruhat top (\x. h(t x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP])
      THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN topspace top ==> t x IN topspace top /\
                                            g x IN topspace top`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE; SUBSET; IN_IMAGE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[schwartz_bruhat]) THEN
  REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    MP_TAC(ISPECL [`t:A->A`; `top:A topology`; `top:A topology`;
                   `{x | x IN topspace top /\ (h:A->complex) x IN s}`]
           OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM SET_TAC[];
    SUBGOAL_THEN
     `{x | x IN topspace top /\ ~((h:A->complex)(t x) = Cx(&0))} =
      IMAGE (g:A->A) {y | y IN topspace top /\ ~(h y = Cx(&0))}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`g:A->A`; `top:A topology`; `top:A topology`;
                   `{y | y IN topspace top /\ ~((h:A->complex) y = Cx(&0))}`]
           HOMEOMORPHIC_MAP_CLOSURE_OF) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Translates of pure tensors are pure tensors.                              *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PURE_TENSOR_TRANSLATE =
  let APT_POW_LE_SUM = prove
   (`!x p q (n:num). &0 <= (x:real) /\ &0 <= (p:real) /\ &0 <= (q:real) /\
               x <= p + q ==> x pow n <= &2 pow n * (p pow n + q pow n)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(&2 * max (p:real) q) pow n` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_max] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_ADDL; REAL_LE_ADDR; REAL_POW_LE]]) in

  let APT_MIXED_SPACE_ADD = prove
   (`!(k:A ring) x y.
       ring_add (mixed_space_ring k) x y =
       (RESTRICTION (real_infinite_places k) (\v. FST x v + FST y v),
        RESTRICTION (complex_infinite_places k) (\v. SND x v + SND y v))`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in

  let APT_DECAY_STEP = prove
   (`!(X:real) (P:real) (Q:real) (R:real) (D:real) (b0:real) (b1:real) (n:num).
       &0 <= X /\ &0 <= P /\ &0 <= Q /\ &0 <= R /\ &0 <= D /\ X <= P + Q /\
       P pow n * D <= b1 /\ D <= b0
       ==> X pow n * D <= &2 pow n * (b1 + (Q pow n + R pow n) * b0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`X:real`; `P:real`; `Q:real`; `n:num`] APT_POW_LE_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (P:real) pow n /\ &0 <= (Q:real) pow n /\
                  &0 <= (R:real) pow n /\ &0 <= (&2:real) pow (n:num)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `(X:real) pow n * D <= (&2 pow n * (P pow n + Q pow n)) * D`
    ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
    SUBGOAL_THEN `&2 pow n * ((P:real) pow n * D) <= &2 pow n * b1 /\
                  &2 pow n * (Q pow n * D) <= &2 pow n * (Q pow n * b0) /\
                  &0 <= &2 pow n * (R pow n * b0)`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY(MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_ARITH]) in

  let APT_MIXED_SCHWARTZ_TRANSLATE = prove
   (`!(k:A ring) g y.
       mixed_schwartz k g /\ y IN ring_carrier(mixed_space_ring k)
       ==> mixed_schwartz k (\x. g(ring_add (mixed_space_ring k) x y))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(((A->real)->real)#((A->real)->complex))list->
                       ((A->real)->real)#((A->real)->complex)->complex`
       STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `\l x. (d:(((A->real)->real)#((A->real)->complex))list->
                        ((A->real)->real)#((A->real)->complex)->complex) l
                       (ring_add (mixed_space_ring k) x y)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`l:(((A->real)->real)#((A->real)->complex))list`;
        `e:((A->real)->real)#((A->real)->complex)`;
        `x:((A->real)->real)#((A->real)->complex)`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`l:(((A->real)->real)#((A->real)->complex))list`;
        `e:((A->real)->real)#((A->real)->complex)`;
        `ring_add (mixed_space_ring k) x
                  (y:((A->real)->real)#((A->real)->complex))`]) THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ABS_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[APT_MIXED_SPACE_ADD; FST; SND; PAIR_EQ;
                  RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
      (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING);
      MAP_EVERY X_GEN_TAC
       [`l:(((A->real)->real)#((A->real)->complex))list`; `n:num`;
        `v:A->real`] THEN
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPECL [`l:(((A->real)->real)#((A->real)->complex))list`;
                      `n:num`; `v:A->real`] th) THEN
        MP_TAC(SPECL [`l:(((A->real)->real)#((A->real)->complex))list`;
                      `0`; `v:A->real`] th)) THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
      DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
      DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
      EXISTS_TAC `&2 pow n *
                  (b1 + (abs(FST (y:((A->real)->real)#((A->real)->complex)) v)
                         pow n + norm(SND y v) pow n) * b0)` THEN
      X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_add (mixed_space_ring (k:A ring)) x
                    (y:((A->real)->real)#((A->real)->complex)) IN
                    ring_carrier(mixed_space_ring k)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC
        `ring_add (mixed_space_ring k) x
                  (y:((A->real)->real)#((A->real)->complex))`)) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `D = norm((d:(((A->real)->real)#((A->real)->complex))list->
                       ((A->real)->real)#((A->real)->complex)->complex) l
                      (ring_add (mixed_space_ring k) x y))` THEN
      REWRITE_TAC[APT_MIXED_SPACE_ADD; FST; SND] THEN
      SIMP_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `&0 <= (D:real)` ASSUME_TAC THENL
       [EXPAND_TAC "D" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
      REPEAT STRIP_TAC THENL
       [MP_TAC(SPECL [`abs(FST (x:((A->real)->real)#((A->real)->complex)) v)`;
                      `abs(FST (x:((A->real)->real)#((A->real)->complex)) v +
                      FST (y:((A->real)->real)#((A->real)->complex)) v)`;
                      `abs(FST (y:((A->real)->real)#((A->real)->complex)) v)`;
                      `norm(SND (y:((A->real)->real)#((A->real)->complex)) v)`;
                      `D:real`; `b0:real`; `b1:real`; `n:num`] APT_DECAY_STEP);
        MP_TAC(SPECL [`norm(SND (x:((A->real)->real)#((A->real)->complex)) v)`;
                      `norm(SND (x:((A->real)->real)#((A->real)->complex)) v +
                      SND (y:((A->real)->real)#((A->real)->complex)) v)`;
                      `norm(SND (y:((A->real)->real)#((A->real)->complex)) v)`;
                      `abs(FST (y:((A->real)->real)#((A->real)->complex)) v)`;
                      `D:real`; `b0:real`; `b1:real`; `n:num`]
                      APT_DECAY_STEP)] THEN
      ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE] THEN REWRITE_TAC[REAL_ADD_AC] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      (REAL_ARITH_TAC ORELSE CONV_TAC NORM_ARITH)]) in

  let APT_TOPOLOGICAL_RING_TRANSLATE = prove
   (`!(r:A ring) top b.
       topological_ring r top /\ b IN ring_carrier r
       ==> homeomorphic_maps (top,top)
            ((\a. ring_add r a b),(\a. ring_add r a (ring_neg r b)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!c. c IN ring_carrier r
                      ==> continuous_map (top,top) (\a:A. ring_add r a c)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\a:A. ring_add r a c) =
                    (\z. ring_add r (FST z) (SND z)) o (\a. a,c)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST] THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[homeomorphic_maps; RING_NEG] THEN
    ASM_SIMP_TAC[GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_RNEG; RING_ADD_LNEG;
                 RING_ADD_RZERO]) in

  let APT_ADELE_PARTS = prove
   (`!(k:A ring) x y.
       (x IN ring_carrier(adele_ring k) <=>
        FST x IN ring_carrier(infinite_adele_ring k) /\
        SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))) /\
       FST(ring_add (adele_ring k) x y) =
       ring_add (infinite_adele_ring k) (FST x) (FST y) /\
       SND(ring_add (adele_ring k) x y) =
       ring_add (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in

  prove
   (`!(k:A ring) y f.
       number_field k /\ y IN ring_carrier(adele_ring k) /\
       adelic_pure_tensor k f
       ==> adelic_pure_tensor k (\x. f(ring_add (adele_ring k) x y))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[adelic_pure_tensor] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:((A->real)->real)#((A->real)->complex)->complex`
       (X_CHOOSE_THEN
         `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
         STRIP_ASSUME_TAC)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [APT_ADELE_PARTS] o
      check (can (term_match [] `y IN ring_carrier(adele_ring (k:A ring))`) o
             concl)) THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    EXISTS_TAC `\z. (g:((A->real)->real)#((A->real)->complex)->complex)
                     (ring_add (mixed_space_ring k) z
                       (mixed_space_map k
                        (FST (y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))))` THEN
    EXISTS_TAC `\a. (h (ring_add (finite_adele_ring(ring_of_integers k)) a
                      (SND
                      (y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))):complex)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC APT_MIXED_SCHWARTZ_TRANSLATE THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC THEN
      EXISTS_TAC
       `\a. ring_add (finite_adele_ring(ring_of_integers (k:A ring))) a
                   (ring_neg (finite_adele_ring(ring_of_integers k)) (SND
                      (y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC APT_TOPOLOGICAL_RING_TRANSLATE THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   DEDEKIND_RING_OF_INTEGERS];
      X_GEN_TAC `x:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      REWRITE_TAC[APT_ADELE_PARTS] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_add (adele_ring (k:A ring)) x y`) THEN
      ASM_SIMP_TAC[APT_ADELE_PARTS; RING_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by ideles and by principal ideles.                         *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PURE_TENSOR_MUL_UNIT =
  let APT_MIXED_SPACE_MUL = prove
   (`!(k:A ring) x y.
       ring_mul (mixed_space_ring k) x y =
       (RESTRICTION (real_infinite_places k) (\v. FST x v * FST y v),
        RESTRICTION (complex_infinite_places k) (\v. SND x v * SND y v))`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in

  let APT_MIXED_SCHWARTZ_SCALE = prove
   (`!(k:A ring) g m.
       mixed_schwartz k g /\ m IN ring_carrier(mixed_space_ring k) /\
       (!v. v IN real_infinite_places k ==> ~(FST m v = &0)) /\
       (!v. v IN complex_infinite_places k ==> ~(SND m v = Cx(&0)))
       ==> mixed_schwartz k (\x. g(ring_mul (mixed_space_ring k) m x))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(((A->real)->real)#((A->real)->complex))list->
                       ((A->real)->real)#((A->real)->complex)->complex`
       STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\l x. (d:(((A->real)->real)#((A->real)->complex))list->
                        ((A->real)->real)#((A->real)->complex)->complex)
                       (MAP (\e. ring_mul (mixed_space_ring k) m e) l)
                       (ring_mul (mixed_space_ring k) m x)` THEN
    ASM_REWRITE_TAC[MAP] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`l:(((A->real)->real)#((A->real)->complex))list`;
        `e:((A->real)->real)#((A->real)->complex)`;
        `x:((A->real)->real)#((A->real)->complex)`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`MAP (\e. ring_mul (mixed_space_ring k) m e)
             (l:(((A->real)->real)#((A->real)->complex))list)`;
        `ring_mul (mixed_space_ring k) m
                  (e:((A->real)->real)#((A->real)->complex))`;
        `ring_mul (mixed_space_ring k) m
                  (x:((A->real)->real)#((A->real)->complex))`]) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ABS_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[APT_MIXED_SPACE_MUL; FST; SND; PAIR_EQ;
                  RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
      (CONV_TAC REAL_RING ORELSE CONV_TAC COMPLEX_RING);
      MAP_EVERY X_GEN_TAC
       [`l:(((A->real)->real)#((A->real)->complex))list`; `n:num`;
        `v:A->real`] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `b:real` o SPECL
       [`MAP (\e. ring_mul (mixed_space_ring k) m e)
             (l:(((A->real)->real)#((A->real)->complex))list)`;
        `n:num`; `v:A->real`]) THEN
      EXISTS_TAC `if v IN real_infinite_places (k:A ring)
                  then b / abs(FST (m:((A->real)->real)#((A->real)->complex)) v)
                           pow n
                  else b / norm(SND m v) pow n` THEN
      X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (mixed_space_ring k)
         (m:((A->real)->real)#((A->real)->complex)) x`) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      SIMP_TAC[APT_MIXED_SPACE_MUL; RESTRICTION] THEN
      REWRITE_TAC[complex_infinite_places; IN_DIFF] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      TRY STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT; GSYM REAL_ABS_NZ;
                   COMPLEX_NORM_NZ; complex_infinite_places; IN_DIFF] THEN
      FIRST_X_ASSUM(MP_TAC o check (free_in `b:real` o concl)) THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL; COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
      REAL_ARITH_TAC]) in

  let APT_MIXED_SPACE_UNIT = prove
   (`!(k:A ring) m.
       ring_unit (mixed_space_ring k) m
       ==> (!v. v IN real_infinite_places k ==> ~(FST m v = &0)) /\
           (!v. v IN complex_infinite_places k ==> ~(SND m v = Cx(&0)))`,
    REWRITE_TAC[ring_unit] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m':((A->real)->real)#((A->real)->complex)`
      STRIP_ASSUME_TAC o CONJUNCT2) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[APT_MIXED_SPACE_MUL] THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN
    REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[REAL_MUL_LZERO; COMPLEX_MUL_LZERO; CX_INJ;
                  REAL_ARITH `~(&0:real = &1)`]) in

  let APT_TOPOLOGICAL_RING_MUL_UNIT = prove
   (`!(r:A ring) top u.
       topological_ring r top /\ ring_unit r u
       ==> homeomorphic_maps (top,top)
            ((\a. ring_mul r u a),(\a. ring_mul r (ring_inv r u) a))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!c. c IN ring_carrier r
                      ==> continuous_map (top,top) (\a:A. ring_mul r c a)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\a:A. ring_mul r c a) =
                    (\z. ring_mul r (FST z) (SND z)) o (\a. c,a)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST] THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_unit]) THEN
    ASM_SIMP_TAC[homeomorphic_maps; RING_INV] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                 RING_MUL_LID]) in

  let APT_ADELE_MUL_PARTS = prove
   (`!(k:A ring) x y.
       FST(ring_mul (adele_ring k) x y) =
       ring_mul (infinite_adele_ring k) (FST x) (FST y) /\
       SND(ring_mul (adele_ring k) x y) =
       ring_mul (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in

  let APT_ADELE_PARTS = prove
   (`!(k:A ring) x y.
       (x IN ring_carrier(adele_ring k) <=>
        FST x IN ring_carrier(infinite_adele_ring k) /\
        SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))) /\
       FST(ring_add (adele_ring k) x y) =
       ring_add (infinite_adele_ring k) (FST x) (FST y) /\
       SND(ring_add (adele_ring k) x y) =
       ring_add (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in

  prove
   (`!(k:A ring) y f.
       number_field k /\ ring_unit (adele_ring k) y /\ adelic_pure_tensor k f
       ==> adelic_pure_tensor k (\x. f(ring_mul (adele_ring k) y x))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[adelic_pure_tensor] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:((A->real)->real)#((A->real)->complex)->complex`
       (X_CHOOSE_THEN `h:((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)->complex` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `ring_unit (infinite_adele_ring k) (FST (y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) /\
      ring_unit (finite_adele_ring(ring_of_integers k)) (SND
          (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (adele_ring (k:A ring)) (y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
      SPEC_TAC(`y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)`,`y:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (mixed_space_ring k) (mixed_space_map k (FST
        (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `infinite_adele_ring (k:A ring)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    EXISTS_TAC `\z. (g:((A->real)->real)#((A->real)->complex)->complex)
      (ring_mul (mixed_space_ring k) (mixed_space_map k (FST
          (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)))) z)` THEN
    EXISTS_TAC `\a. (h:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->complex)
      (ring_mul (finite_adele_ring(ring_of_integers k)) (SND
          (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))) a)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC APT_MIXED_SCHWARTZ_SCALE THEN
      ASM_SMT_TAC[APT_MIXED_SPACE_UNIT; ring_unit];
      MATCH_MP_TAC SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC THEN
      EXISTS_TAC `\a. ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
        (ring_inv (finite_adele_ring(ring_of_integers k)) (SND
            (y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)))) a` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC APT_TOPOLOGICAL_RING_MUL_UNIT THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   DEDEKIND_RING_OF_INTEGERS];
      X_GEN_TAC `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (adele_ring (k:A ring)) y x`) THEN
      SUBGOAL_THEN `(y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) IN ring_carrier(adele_ring k)` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; APT_ADELE_MUL_PARTS] THEN DISCH_THEN SUBST1_TAC
          THEN
      RULE_ASSUM_TAC(REWRITE_RULE[APT_ADELE_PARTS]) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic Schwartz-Bruhat space is stable under ideles.                  *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT = prove
 (`!(k:A ring) y f.
     number_field k /\ ring_unit (adele_ring k) y /\
     adelic_schwartz_bruhat k f
     ==> adelic_schwartz_bruhat k (\x. f(ring_mul (adele_ring k) y x))`,
  let rules = SPEC_ALL(REWRITE_RULE[IN] ADELIC_SCHWARTZ_BRUHAT_RULES) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
  SPEC_TAC(`f:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`,
           `f:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
  MATCH_MP_TAC(REWRITE_RULE[IN] ADELIC_SCHWARTZ_BRUHAT_INDUCT) THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  FIRST [MATCH_MP_TAC(CONJUNCT1 rules) THEN
         MATCH_MP_TAC ADELIC_PURE_TENSOR_MUL_UNIT THEN ASM_REWRITE_TAC[];
         ACCEPT_TAC(CONJUNCT1(CONJUNCT2 rules));
         MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 rules))) THEN
         ASM_REWRITE_TAC[];
         MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 rules))) THEN
         ASM_REWRITE_TAC[]]);;
