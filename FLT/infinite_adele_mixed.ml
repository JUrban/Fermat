(* ========================================================================= *)
(* The infinite adeles as a mixed space, and the Iwasawa decomposition of    *)
(* GL_2 over the infinite adeles. For a ring k, the infinite adele ring of k *)
(* (FLT/adele_ring.ml) is the ring of conjugation-equivariant maps from the  *)
(* complex embeddings of k to C. The map mixed_space_map k is an isomorphism *)
(* of rings and a homeomorphism onto the product of R over the real places   *)
(* and C over the complex places (INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM;  *)
(* here for ANY ring k). Every g in GL_2 of the infinite adeles is b c with  *)
(* b upper triangular and c a row isometry at every complex embedding, and   *)
(* the set of such c is compact in the GL_2 topology of FLT/gltopology.ml    *)
(* (INFINITE_ADELE_GL2_IWASAWA, stated for a number field k; the proofs do   *)
(* not use number_field).                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 77 of the 88 theorems of this file are kept.  *)

needs "FLT/gltopology.ml";;
needs "FLT/adele_ring.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;

(* ------------------------------------------------------------------------- *)
(* Infinite places as embeddings; the mixed space; row isometries.           *)
(* ------------------------------------------------------------------------- *)

let infinite_place_embedding = new_definition
 `!(k:A ring) (v:A->real).
     infinite_place_embedding k v =
       @f. f IN complex_embeddings k /\ (\x. norm(f x)) = v`;;

let real_infinite_places = new_definition
 `!k:A ring.
     real_infinite_places k =
       IMAGE (\f:A->complex. \x. norm(f x)) (real_embeddings k)`;;

let complex_infinite_places = new_definition
 `!k:A ring.
     complex_infinite_places k =
       infinite_places k DIFF real_infinite_places k`;;

let mixed_space_ring = new_definition
 `!k:A ring.
     mixed_space_ring k =
       prod_ring (product_ring (real_infinite_places k) (\v. real_ring))
                 (product_ring (complex_infinite_places k)
                               (\v. complex_ring))`;;

let mixed_space_topology = new_definition
 `!k:A ring.
     mixed_space_topology k =
       prod_topology
        (product_topology (real_infinite_places k) (\v. euclideanreal))
        (product_topology (complex_infinite_places k)
                          (\v. (euclidean:(complex)topology)))`;;

(* ------------------------------------------------------------------------- *)
(* Mixed spaces of shape (R,C): the real coordinates indexed by a finite set *)
(* R and the complex ones by a finite set C, disjoint, not both empty. The   *)
(* mixed space of a number field is the shape of its real and complex places. *)
(* ------------------------------------------------------------------------- *)

let mixed_shape_ring = new_definition
 `!(rpl:I->bool) (cpl:I->bool).
     mixed_shape_ring rpl cpl =
       prod_ring (product_ring rpl (\v. real_ring))
                 (product_ring cpl (\v. complex_ring))`;;

let mixed_shape_topology = new_definition
 `!(rpl:I->bool) (cpl:I->bool).
     mixed_shape_topology rpl cpl =
       prod_topology (product_topology rpl (\v. euclideanreal))
                     (product_topology cpl (\v.
                         (euclidean:(complex)topology)))`;;

let mixed_shape_admissible = new_definition
 `mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) <=>
    FINITE rpl /\ FINITE cpl /\ DISJOINT rpl cpl /\ ~(rpl UNION cpl = {})`;;

let mixed_space_map = new_definition
 `!(k:A ring) (z:(A->complex)->complex).
     mixed_space_map k z =
       (RESTRICTION (real_infinite_places k)
         (\v. Re(z(infinite_place_embedding k v))),
        RESTRICTION (complex_infinite_places k)
         (\v. z(infinite_place_embedding k v)))`;;

let complex_row_isometry = new_definition
 `!m:complex^2^2.
     complex_row_isometry m <=>
       norm(ring_matrix_det complex_ring m) = &1 /\
       !x y. norm(x * m$1$1 + y * m$2$1) pow 2 +
             norm(x * m$1$2 + y * m$2$2) pow 2 =
             norm x pow 2 + norm y pow 2`;;

(* ------------------------------------------------------------------------- *)
(* Places and embeddings.                                                    *)
(* ------------------------------------------------------------------------- *)

let INFINITE_PLACE_EMBEDDING = prove
 (`!(k:A ring) (v:A->real).
     v IN infinite_places k
     ==> infinite_place_embedding k v IN complex_embeddings k /\
         (\x. norm(infinite_place_embedding k v x)) = v`,
  GEN_TAC THEN REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[infinite_place_embedding] THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:A->complex` THEN
  ASM_REWRITE_TAC[]);;

let REAL_COMPLEX_INFINITE_PLACES_SUBSET = prove
 (`!k:A ring.
     real_infinite_places k SUBSET infinite_places k /\
     complex_infinite_places k SUBSET infinite_places k`,
  REWRITE_TAC[real_infinite_places; complex_infinite_places;
              infinite_places; real_embeddings] THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The mixed space of a number field as a mixed space of shape (R,C).        *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_RING_SHAPE = prove
 (`!k:A ring.
     mixed_space_ring k =
     mixed_shape_ring (real_infinite_places k) (complex_infinite_places k)`,
  REWRITE_TAC[mixed_space_ring; mixed_shape_ring]);;

let MIXED_SPACE_TOPOLOGY_SHAPE = prove
 (`!k:A ring.
     mixed_space_topology k =
     mixed_shape_topology (real_infinite_places k) (complex_infinite_places k)`,
  REWRITE_TAC[mixed_space_topology; mixed_shape_topology]);;

let TOPSPACE_MIXED_SHAPE = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     topspace(mixed_shape_topology rpl cpl) = ring_carrier(mixed_shape_ring rpl
         cpl)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mixed_shape_topology; mixed_shape_ring; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_PRODUCT_TOPOLOGY; PROD_RING; PRODUCT_RING;
              REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; o_DEF;
              TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN] THEN
  SET_TAC[]);;

let NUMBER_FIELD_MIXED_SHAPE = prove
 (`!k:A ring.
     number_field k
     ==> mixed_shape_admissible (real_infinite_places k)
                                (complex_infinite_places k)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[mixed_shape_admissible] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    REWRITE_TAC[complex_infinite_places] THEN SET_TAC[];
    REWRITE_TAC[complex_infinite_places] THEN
    SIMP_TAC[SET_RULE `(s:B->bool) SUBSET t ==> s UNION (t DIFF s) = t`;
             REAL_COMPLEX_INFINITE_PLACES_SUBSET] THEN
    REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY]]);;

let INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS = prove
 (`!k:A ring.
     (!v. v IN real_infinite_places k
          ==> infinite_place_embedding k v IN complex_embeddings k) /\
     (!v. v IN complex_infinite_places k
          ==> infinite_place_embedding k v IN complex_embeddings k)`,
  MESON_TAC[INFINITE_PLACE_EMBEDDING; REAL_COMPLEX_INFINITE_PLACES_SUBSET;
      SUBSET]);;

let INFINITE_PLACE_EMBEDDING_CASES = prove
 (`!(k:A ring) (g:A->complex).
     g IN complex_embeddings k
     ==> infinite_place_embedding k (\x. norm(g x)) = g \/
         infinite_place_embedding k (\x. norm(g x)) =
         RESTRICTION (ring_carrier k) (cnj o g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\x. norm((g:A->complex) x)`]
         INFINITE_PLACE_EMBEDDING) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`;
                 `infinite_place_embedding k (\x. norm((g:A->complex) x))`]
         COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_REWRITE_TAC[]);;

let IN_REAL_INFINITE_PLACES_NORM = prove
 (`!(k:A ring) (g:A->complex).
     g IN complex_embeddings k
     ==> ((\x. norm(g x)) IN real_infinite_places k <=>
          g IN real_embeddings k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_infinite_places; IN_IMAGE] THEN
  EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REAL_EMBEDDINGS_CNJ]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->complex`; `g:A->complex`]
         COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let REAL_INFINITE_PLACE_EMBEDDING = prove
 (`!(k:A ring) (v:A->real).
     v IN real_infinite_places k
     ==> infinite_place_embedding k v IN real_embeddings k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
      STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding k (v:A->real)`]
         IN_REAL_INFINITE_PLACES_NORM) THEN
  ASM_REWRITE_TAC[]);;

let COMPLEX_INFINITE_PLACE_EMBEDDING = prove
 (`!(k:A ring) (v:A->real).
     v IN complex_infinite_places k
     ==> ~(infinite_place_embedding k v IN real_embeddings k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
      STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding k (v:A->real)`]
         IN_REAL_INFINITE_PLACES_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(v:A->real) IN complex_infinite_places k` THEN
  REWRITE_TAC[complex_infinite_places; IN_DIFF] THEN MESON_TAC[]);;

let NORM_CONJUGATE_EMBEDDING = prove
 (`!(k:A ring) (g:A->complex).
     g IN complex_embeddings k
     ==> (\x. norm(RESTRICTION (ring_carrier k) (cnj o g) x)) =
         (\x. norm(g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`;
                 `RESTRICTION (ring_carrier k) (cnj o (g:A->complex))`]
         COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]);;

let REAL_RE_MUL = prove
 (`!a b. real a /\ real b ==> Re(a * b) = Re a * Re b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[complex_mul; RE; REAL_MUL_LZERO; REAL_SUB_RZERO]);;

let CX_RE_OF_REAL = prove
 (`!z. real z ==> Cx(Re z) = z`,
  GEN_TAC THEN REWRITE_TAC[real; COMPLEX_EQ; RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

let REAL_INFINITE_PLACE_ADELE_REAL = prove
 (`!(k:A ring) (v:A->real) z.
     v IN real_infinite_places k /\
     z IN ring_carrier(infinite_adele_ring k)
     ==> real(z(infinite_place_embedding k v))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `infinite_place_embedding k (v:A->real)` o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[REAL_CNJ] THEN MESON_TAC[]);;

(* The trace of the mixed space over the reals (embedded diagonally) is      *)
(* the sum of the real coordinates plus twice the sum of the real parts of   *)
(* the complex coordinates; the absolute value of its norm is the product    *)
(* of the absolute values of the real coordinates and the squared norms of   *)
(* the complex coordinates. The helpers are local: C over R has the basis    *)
(* 1, ii with trace 2 Re and norm the squared norm; the places are finite;   *)
(* a local copy (IAM_L33_) of ALGEBRA_TRACE_NORM_PRODUCT_RING of             *)
(* FLT/adele_basechange.ml and its three helpers gives the trace and the     *)
(* norm on each product factor.                                              *)
let MIXED_SPACE_ALGEBRA_TRACE, MIXED_SPACE_ABS_ALGEBRA_NORM =
  let IAM_L33_FREE_BASIS_PRODUCT_RING = prove
   (`!k (l:K->B ring) (h:K->A->B) s n g.
          FINITE s /\
          (!i. i IN s ==> ring_homomorphism(k,l i) (h i) /\
                          free_basis (k,l i) (h i) (n i) (g i))
          ==> ?b. free_basis (k,product_ring s l)
                   (\a. RESTRICTION s (\i. h i a)) (nsum s n) b`,
    let has_var s th =
      can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th) in
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `N = nsum s (n:K->num)` THEN
    SUBGOAL_THEN `{(i:K,j:num) | i IN s /\ j < n i} HAS_SIZE N` MP_TAC THENL
     [EXPAND_TAC "N" THEN
      SUBGOAL_THEN
       `{(i:K,j:num) | i IN s /\ j < n i} =
        UNIONS(IMAGE (\i. IMAGE (\j. (i,j)) {j | j < n i}) s)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNIONS;
                    EXISTS_IN_IMAGE; IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
                     FINITE_NUMSEG_LT];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNIONS_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY; PAIR_EQ;
                    FORALL_PAIR_THM] THEN
        MESON_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN TRANS_TAC EQ_TRANS `CARD {j:num | j < n(i:K)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; PAIR_EQ] THEN MESON_TAC[];
        REWRITE_TAC[CARD_NUMSEG_LT]];
      DISCH_THEN(X_CHOOSE_THEN `f:num->K#num` STRIP_ASSUME_TAC o
        MATCH_MP HAS_SIZE_INDEX)] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]) THEN
    SUBGOAL_THEN
     `!m. m < N ==> FST((f:num->K#num) m) IN s /\ SND(f m) < n(FST(f m))`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(ISPEC `(f:num->K#num) m` (GSYM PAIR)) THEN
      REWRITE_TAC[IN_ELIM_PAIR_THM; FST; SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?fi:K#num->num. !i j. i IN s /\ j < n i
                            ==> fi(i,j) < N /\ (f:num->K#num)(fi(i,j)) = (i,j)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `!x:K#num. ?m. FST x IN s /\ SND x < n(FST x)
                      ==> m < N /\ (f:num->K#num) m = x`
      MP_TAC THENL
       [REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
        ASM_MESON_TAC[EXISTS_UNIQUE_THM];
        REWRITE_TAC[SKOLEM_THM; FORALL_PAIR_THM; FST; SND]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. m < N ==> (fi:K#num->num)((f:num->K#num) m) = m`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `FST((f:num->K#num) m) IN s /\ SND(f m) < n(FST(f m))`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`FST((f:num->K#num) m)`; `SND((f:num->K#num) m)`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t && fst(dest_const t) = "?!"))
              (concl th))) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`FST((f:num->K#num) m)`; `SND((f:num->K#num) m)`] o
        check (fun th -> is_forall(concl th) &&
          has_var "fi" th)) THEN
      ASM_REWRITE_TAC[PAIR; EXISTS_UNIQUE_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `b = \m. RESTRICTION s
               (\i. if i = FST((f:num->K#num) m)
                    then (g:K->num->B) i (SND(f m))
                    else ring_0((l:K->B ring) i))` THEN
    EXISTS_TAC `b:num->K->B` THEN
    SUBGOAL_THEN
     `!m. m < N ==> (b:num->K->B) m IN ring_carrier(product_ring s l)`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0] THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SMT_TAC[free_basis];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!D. (!m. m < N ==> D m IN ring_carrier k)
          ==> ring_sum (product_ring s l) {m | m < N}
               (\m. ring_mul (product_ring s l)
                     (RESTRICTION s (\i. (h:K->A->B) i (D m))) (b m)) =
              RESTRICTION s
               (\i. ring_sum (l i) {j | j < n i}
                     (\j. ring_mul (l i) (h i (D((fi:K#num->num)(i,j))))
                                    ((g:K->num->B) i j)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `D:num->A` THEN DISCH_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o
        lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[] THEN
        REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum ((l:K->B ring) i) {m | m < N}
         (\m. if i = FST((f:num->K#num) m)
              then ring_mul (l i) ((h:K->A->B) i (D m))
                            ((g:K->num->B) i (SND(f m)))
              else ring_0 (l i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        EXPAND_TAC "b" THEN ASM_REWRITE_TAC[PRODUCT_RING; RESTRICTION] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_MUL_RZERO THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
      SUBGOAL_THEN
       `{j | j < n i} =
        IMAGE (\m. SND((f:num->K#num) m))
              {m | m IN {m | m < N} /\ (i:K) = FST(f m)}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `j:num` THEN EQ_TAC THENL
         [DISCH_TAC THEN EXISTS_TAC `(fi:K#num->num)(i,j)` THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`i:K`; `j:num`] o check (fun th ->
            is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
            has_var "fi" th)) THEN
          ASM_SIMP_TAC[FST; SND];
          STRIP_TAC THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`m1:num`; `m2:num`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(f:num->K#num) m1 = f m2` (fun th -> ASM_SMT_TAC[th])
          THEN
        ONCE_REWRITE_TAC[GSYM PAIR] THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
        ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)))) THEN
      ASM_SIMP_TAC[PAIR];
      ALL_TAC] THEN
    REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `x:K->B` THEN
      DISCH_THEN(STRIP_ASSUME_TAC o
        REWRITE_RULE[PRODUCT_RING; IN_CARTESIAN_PRODUCT]) THEN
      SUBGOAL_THEN
       `!i. i IN s
            ==> ?c. (!j. j < n i ==> c j IN ring_carrier k) /\
                    (x:K->B) i =
                    ring_sum (l i) {j | j < n i}
                     (\j. ring_mul (l i) ((h:K->A->B) i (c j))
                                         ((g:K->num->B) i j))`
      MP_TAC THENL
       [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN `free_basis (k,(l:K->B ring) i) ((h:K->A->B) i) (n i)
                       ((g:K->num->B) i)` MP_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[free_basis] THEN
        DISCH_THEN(MP_TAC o SPEC `(x:K->B) i` o CONJUNCT1 o CONJUNCT2) THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(X_CHOOSE_TAC `c:K->num->A` o
          REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
      SUBGOAL_THEN
       `!m. m < N
            ==> (c:K->num->A) (FST((f:num->K#num) m)) (SND(f m)) IN
                ring_carrier k`
      ASSUME_TAC THENL
       [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `FST((f:num->K#num) m)` o check (fun th ->
          is_forall(concl th) &&
          has_var "c" th)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `\m. (c:K->num->A) (FST((f:num->K#num) m)) (SND(f m))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\m. (c:K->num->A) (FST((f:num->K#num) m)) (SND(f m))` o
       check (fun th -> is_forall(concl th) &&
         has_var "D" th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th]) THEN
      ASM_REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
        is_forall(concl th) &&
        has_var "c" th &&
        has_var "x" th)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[FST; SND];
      X_GEN_TAC `D:num->A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `D:num->A` o
       check (fun th -> is_forall(concl th) &&
         has_var "D" th)) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!i j. i IN s /\ j < n i ==> (D:num->A)((fi:K#num->num)(i,j)) = ring_0
         (k:A ring)`
      ASSUME_TAC THENL
       [MAP_EVERY X_GEN_TAC [`i:K`; `j:num`] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
          is_forall(concl th) &&
          has_var "D" th &&
          has_var "fi" th)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`(h:K->A->B) i`; `k:A ring`; `(l:K->B ring) i`;
                       `(n:K->num) i`; `(g:K->num->B) i`;
                       `\j. (D:num->A)((fi:K#num->num)(i,j))`]
          FREE_BASIS_INDEPENDENT) THEN
        ASM_SIMP_TAC[] THEN ANTS_TAC THENL
         [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) &&
            has_var "D" th)) THEN
          REWRITE_TAC[];
          DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]];
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`FST((f:num->K#num) m)`;
                                      `SND((f:num->K#num) m)`] o
          check (fun th -> is_forall(concl th) &&
            has_var "D" th)) THEN
        ASM_SIMP_TAC[PAIR]]]) in
  let IAM_L33_RING_ISOMORPHISM_PRODUCT_RING_INSERT = prove
   (`!(l:K->A ring) i s.
          ~(i IN s)
          ==> ring_isomorphism
               (product_ring (i INSERT s) l,prod_ring (l i) (product_ring s l))
               (\x. x i,RESTRICTION s x)`,
    (* Library/ringtheory.ml *)
    ACCEPT_TAC RING_ISOMORPHISM_PRODUCT_RING_INSERT) in
  let IAM_L33_ALGEBRA_TRACE_NORM_PRODUCT_RING = prove
   (`!k (l:K->B ring) (h:K->A->B) s x.
          FINITE s /\
          (!i. i IN s ==> ring_homomorphism(k,l i) (h i) /\
                          ?n g. free_basis (k,l i) (h i) n g) /\
          x IN ring_carrier(product_ring s l)
          ==> algebra_trace (k,product_ring s l)
               (\a. RESTRICTION s (\i. h i a)) x =
              ring_sum k s (\i. algebra_trace (k,l i) (h i) (x i)) /\
              algebra_norm (k,product_ring s l)
               (\a. RESTRICTION s (\i. h i a)) x =
              ring_product k s (\i. algebra_norm (k,l i) (h i) (x i))`,
    let has_const s th =
      can (find_term (fun t -> is_const t && fst(dest_const t) = s))
          (concl th) in
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES] THEN
    X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:K->B ring`; `h:K->A->B`; `{}:K->bool`;
                   `\i:K. 0`; `\i:K. (ARB:num->B)`]
                     IAM_L33_FREE_BASIS_PRODUCT_RING) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; NSUM_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:num->K->B`) THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,product_ring {} (l:K->B ring))
       (\a. RESTRICTION {} (\i. (h:K->A->B) i a))`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; NOT_IN_EMPTY; SUBSET;
                  FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP FREE_BASIS_PROJECTIVE o
      CONJ th)) THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_PROJECTIVE_BASIS; ALGEBRA_NORM_PROJECTIVE_BASIS]
      THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_DET_EMPTY] THEN
      MP_TAC(ISPECL
     [`\a. RESTRICTION {} (\i. (h:K->A->B) i a)`; `k:A ring`;
      `product_ring {} (l:K->B ring)`; `0`; `b:num->K->B`;
      `\i x. basis_coordinates (k,product_ring {} (l:K->B ring))
               (\a. RESTRICTION {} (\i. (h:K->A->B) i a)) 0 b x i`;
      `x:K->B`] ALGEBRA_TRACE_PROJECTIVE_BASIS) THEN
    MP_TAC(ISPECL
     [`\a. RESTRICTION {} (\i. (h:K->A->B) i a)`; `k:A ring`;
      `product_ring {} (l:K->B ring)`; `0`; `b:num->K->B`;
      `\i x. basis_coordinates (k,product_ring {} (l:K->B ring))
               (\a. RESTRICTION {} (\i. (h:K->A->B) i a)) 0 b x i`;
      `x:K->B`] ALGEBRA_NORM_PROJECTIVE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_DET_EMPTY] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_TAC THEN X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
    REMOVE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `RESTRICTION s (x:K->B)`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[IN_INSERT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j IN s ==> RESTRICTION s (x:K->B) j = x j` ASSUME_TAC THENL
     [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum k s (\j. algebra_trace (k,(l:K->B ring) j) ((h:K->A->B) j)
                         (RESTRICTION s (x:K->B) j)) =
      ring_sum k s (\j. algebra_trace (k,l j) (h j) (x j)) /\
      ring_product k s (\j. algebra_norm (k,(l:K->B ring) j) ((h:K->A->B) j)
                         (RESTRICTION s (x:K->B) j)) =
      ring_product k s (\j. algebra_norm (k,l j) (h j) (x j))`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ; MATCH_MP_TAC RING_PRODUCT_EQ]
       THEN
      ASM_SIMP_TAC[];
      STRIP_TAC] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM;
        SKOLEM_THM;
      TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM] o
      check (fun th -> is_forall(concl th) &&
        has_const "free_basis" th)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:K->B ring`; `h:K->A->B`; `(i:K) INSERT s`;
                   `n:K->num`; `g:K->num->B`] IAM_L33_FREE_BASIS_PRODUCT_RING)
                     THEN
    ASM_SIMP_TAC[FINITE_INSERT] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:num->K->B`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:K->B ring`; `h:K->A->B`; `s:K->bool`;
                   `n:K->num`; `g:K->num->B`] IAM_L33_FREE_BASIS_PRODUCT_RING)
                     THEN
    ASM_SIMP_TAC[IN_INSERT] THEN
    DISCH_THEN(X_CHOOSE_TAC `b':num->K->B`) THEN
      SUBGOAL_THEN
     `ring_isomorphism
       (product_ring (i INSERT s) l,prod_ring ((l:K->B ring) i)
         (product_ring s l))
       (\x:K->B. x i,RESTRICTION s x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IAM_L33_RING_ISOMORPHISM_PRODUCT_RING_INSERT THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,product_ring s (l:K->B ring))
       (\a. RESTRICTION s (\i. (h:K->A->B) i a)) /\
      ring_homomorphism(k,product_ring (i INSERT s) l)
       (\a. RESTRICTION (i INSERT s) (\i. h i a))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[RESTRICTION; ETA_AX] THEN ASM_SIMP_TAC[IN_INSERT; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:K->B. x i,RESTRICTION s x) o
      (\a. RESTRICTION (i INSERT s) (\i. (h:K->A->B) i a)) =
      (\a. h i a,RESTRICTION s (\i. h i a))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; PAIR_EQ] THEN GEN_TAC THEN
      REWRITE_TAC[RESTRICTION; IN_INSERT; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; IN_INSERT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\a. RESTRICTION (i INSERT s) (\i. (h:K->A->B) i a)`;
      `\a. (h:K->A->B) i a,RESTRICTION s (\i. h i a)`;
      `I:A->A`; `\x:K->B. x i,RESTRICTION s x`;
      `k:A ring`; `product_ring (i INSERT s) (l:K->B ring)`;
      `k:A ring`; `prod_ring ((l:K->B ring) i) (product_ring s l)`;
      `nsum ((i:K) INSERT s) n`; `b:num->K->B`; `x:K->B`]
     ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_HOMOMORPHISM_PAIRWISE; o_DEF; ETA_AX] THEN
        ASM_SIMP_TAC[IN_INSERT; ETA_AX];
        ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o C AP_THM `a:A` o check (fun th ->
          is_eq(concl th) && is_abs(rhs(concl th)))) THEN
        REWRITE_TAC[o_THM];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && is_abs(rhs(concl th)))) THEN
        MATCH_MP_TAC FREE_BASIS_ISOMORPHIC_IMAGE THEN
        EXISTS_TAC `product_ring ((i:K) INSERT s) (l:K->B ring)` THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[I_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
      MP_TAC(ISPECL
     [`(h:K->A->B) i`; `\a. RESTRICTION s (\i. (h:K->A->B) i a)`;
      `k:A ring`; `(l:K->B ring) i`; `product_ring s (l:K->B ring)`;
      `(x:K->B) i`; `RESTRICTION s (x:K->B)`] ALGEBRA_TRACE_NORM_PROD_RING) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_INSERT] THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`(n:K->num) i`; `(g:K->num->B) i`;
          `\j y. basis_coordinates (k,(l:K->B ring) i) ((h:K->A->B) i)
                   ((n:K->num) i) ((g:K->num->B) i) y j`] THEN
        MATCH_MP_TAC FREE_BASIS_PROJECTIVE THEN ASM_SIMP_TAC[IN_INSERT];
        MAP_EVERY EXISTS_TAC
         [`nsum s (n:K->num)`; `b':num->K->B`;
          `\j y. basis_coordinates (k,product_ring s (l:K->B ring))
                   (\a. RESTRICTION s (\i. (h:K->A->B) i a))
                   (nsum s (n:K->num)) (b':num->K->B) y j`] THEN
        MATCH_MP_TAC FREE_BASIS_PROJECTIVE THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
        REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
          SIMP_TAC[IN_INSERT];
        UNDISCH_TAC `(x:K->B) IN ring_carrier(product_ring (i INSERT s) l)` THEN
        REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                    RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        SIMP_TAC[IN_INSERT]];
      DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o BETA_RULE))] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES;
                 ALGEBRA_TRACE_NORM_IN_CARRIER]]) in
  let IAM_L33_CX_TRACE = prove
   (`ring_homomorphism(real_ring,complex_ring) Cx /\
     free_basis (real_ring,complex_ring) Cx 2
       (\i. if i = 0 then Cx(&1) else ii) /\
     !w. algebra_trace(real_ring,complex_ring) Cx w = &2 * Re w`,
    SUBGOAL_THEN `ring_homomorphism(real_ring,complex_ring) Cx` ASSUME_TAC THENL
     [REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES;
                  SUBSET_UNIV; IN_UNIV; CX_ADD; CX_MUL; CX_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `projective_basis (real_ring,complex_ring) Cx 2
        (\i. if i = 0 then Cx(&1) else ii)
        (\i x. if i = 0 then Re x else Im x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[projective_basis; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES;
                  IN_UNIV] THEN
      SIMP_TAC[RING_SUM_LT_2; COMPLEX_RING_CLAUSES; IN_UNIV; ARITH_EQ;
               COND_CLAUSES] THEN
      REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
                  IM_CX; RE_II; IM_II; RE_MUL_II; IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[free_basis] THEN
      SIMP_TAC[RING_SUM_LT_2; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES; IN_UNIV;
               ARITH_EQ; COND_CLAUSES] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:complex` THEN
        EXISTS_TAC `\i. if i = 0 then Re x else Im x` THEN
        REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
        REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
                    IM_CX; RE_II; IM_II] THEN
        REAL_ARITH_TAC;
        X_GEN_TAC `c:num->real` THEN
        REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
                    IM_CX; RE_II; IM_II] THEN
        STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `w:complex` THEN
      MP_TAC(ISPECL [`Cx`; `real_ring`; `complex_ring`; `2`;
                     `\i. if i = 0 then Cx(&1) else ii`;
                     `\i (x:complex). if i = 0 then Re x else Im x`;
                     `w:complex`] ALGEBRA_TRACE_PROJECTIVE_BASIS) THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES; IN_UNIV;
                   RING_SUM_LT_2; ARITH_EQ; COND_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RID; IM_MUL_II] THEN REAL_ARITH_TAC]) in
  let IAM_L33_REAL_TRACE = prove
   (`ring_homomorphism(real_ring,real_ring) (\a:real. a) /\
     free_basis (real_ring,real_ring) (\a:real. a) 1 (\i. &1) /\
     !x. algebra_trace(real_ring,real_ring) (\a:real. a) x = x`,
    SUBGOAL_THEN `{i:num | i < 1} = {0}` ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(real_ring,real_ring) (\a:real. a)`
    ASSUME_TAC THENL
     [SIMP_TAC[ring_homomorphism; REAL_RING_CLAUSES; SUBSET_UNIV; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `projective_basis (real_ring,real_ring) (\a:real. a) 1 (\i. &1)
        (\i x. x)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[projective_basis; REAL_RING_CLAUSES; IN_UNIV;
                   RING_SUM_SING; REAL_MUL_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[free_basis; REAL_RING_CLAUSES; IN_UNIV; RING_SUM_SING;
                   REAL_MUL_RID; IN_SING; FORALL_UNWIND_THM2] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:real` THEN EXISTS_TAC `\i:num. (x:real)` THEN
         REWRITE_TAC[];
        REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN MESON_TAC[]];
      X_GEN_TAC `x:real` THEN
      MP_TAC(ISPECL [`\a:real. a`; `real_ring`; `real_ring`; `1`;
                     `\i:num. (&1:real)`; `\i:num x:real. x`; `x:real`]
             ALGEBRA_TRACE_PROJECTIVE_BASIS) THEN
      ASM_SIMP_TAC[REAL_RING_CLAUSES; IN_UNIV; RING_SUM_SING; REAL_MUL_RID]]) in
  let IAM_L33_FINITE_PLACES = prove
   (`!k:A ring.
          number_field k
          ==> FINITE(real_infinite_places k) /\
              FINITE(complex_infinite_places k)`,
    MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
              REAL_COMPLEX_INFINITE_PLACES_SUBSET]) in
  let IAM_L33_TRACE_GEN = prove
   (`!(R:K->bool) (C:K->bool) (x:K->real) (y:K->complex).
          FINITE R /\ FINITE C /\
          x IN ring_carrier(product_ring R (\v. real_ring)) /\
          y IN ring_carrier(product_ring C (\v. complex_ring))
          ==> algebra_trace(real_ring,
                            prod_ring (product_ring R (\v. real_ring))
                                      (product_ring C (\v. complex_ring)))
               (\a. RESTRICTION R (\v. a),RESTRICTION C (\v. Cx a)) (x,y) =
              sum R x + sum C (\v. &2 * Re(y v))`,
    REPEAT STRIP_TAC THEN
    STRIP_ASSUME_TAC IAM_L33_CX_TRACE THEN
    STRIP_ASSUME_TAC IAM_L33_REAL_TRACE THEN
    SUBGOAL_THEN
     `(?n g. free_basis (real_ring,real_ring) (\a:real. a) n g) /\
      (?n g. free_basis (real_ring,complex_ring) Cx n g)`
    (CONJUNCTS_THEN ASSUME_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(real_ring,product_ring R (\v:K. real_ring))
        (\a. RESTRICTION R (\v:K. a)) /\
      ring_homomorphism(real_ring,product_ring C (\v:K. complex_ring))
        (\a. RESTRICTION C (\v:K. Cx a))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                   RESTRICTION_IN_EXTENSIONAL; RESTRICTION; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?n e f. projective_basis (real_ring,product_ring R (\v:K. real_ring))
                (\a. RESTRICTION R (\v:K. a)) n e f`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`real_ring`; `\v:K. real_ring`; `\v:K a:real. a`;
                     `R:K->bool`; `\v:K. 1`; `\v:K i:num. (&1:real)`]
             IAM_L33_FREE_BASIS_PRODUCT_RING) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?n e f. projective_basis (real_ring,product_ring C (\v:K. complex_ring))
                (\a. RESTRICTION C (\v:K. Cx a)) n e f`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`real_ring`; `\v:K. complex_ring`; `\v:K. Cx`;
                     `C:K->bool`; `\v:K. 2`;
                     `\v:K i:num. if i = 0 then Cx(&1) else ii`]
             IAM_L33_FREE_BASIS_PRODUCT_RING) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\a:real. RESTRICTION R (\v:K. a)`;
                   `\a:real. RESTRICTION C (\v:K. Cx a)`; `real_ring`;
                   `product_ring R (\v:K. real_ring)`;
                   `product_ring C (\v:K. complex_ring)`;
                   `x:K->real`; `y:K->complex`] ALGEBRA_TRACE_NORM_PROD_RING)
                     THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`real_ring`; `\v:K. real_ring`; `\v:K a:real. a`;
                   `R:K->bool`; `x:K->real`]
                     IAM_L33_ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`real_ring`; `\v:K. complex_ring`; `\v:K. Cx`;
                   `C:K->bool`; `y:K->complex`]
                     IAM_L33_ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES; ETA_AX]) in
  let IAM_V_RING_DET_LT_2 = prove
   (`!r (f:num->num->A).
          f 0 0 IN ring_carrier r /\ f 0 1 IN ring_carrier r /\
          f 1 0 IN ring_carrier r /\ f 1 1 IN ring_carrier r
          ==> ring_det r {i | i < 2} f =
              ring_sub r (ring_mul r (f 0 0) (f 1 1))
                         (ring_mul r (f 0 1) (f 1 0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `{i:num | i < 2} = 0 INSERT {1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; IN_SING] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `{1}`; `f:num->num->A`; `0`]
                  RING_DET_LAPLACE_INSERT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_SING; IN_SING; ARITH_EQ; IN_INSERT] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[RING_SUM_CLAUSES; FINITE_SING; IN_SING; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_SUM_SING; RING_MUL; RING_SIGN; RING_DET] THEN
    REWRITE_TAC[SWAP_REFL; I_THM; RING_SIGN_SWAP; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_DET_SING; swap; ARITH_EQ] THEN RING_TAC) in
  let IAM_V_CX_NORM = prove
   (`ring_homomorphism(real_ring,complex_ring) Cx /\
     free_basis (real_ring,complex_ring) Cx 2
       (\i. if i = 0 then Cx(&1) else ii) /\
     !w. algebra_norm(real_ring,complex_ring) Cx w = norm w pow 2`,
    SUBGOAL_THEN `ring_homomorphism(real_ring,complex_ring) Cx` ASSUME_TAC THENL
     [REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES;
                  SUBSET_UNIV; IN_UNIV; CX_ADD; CX_MUL; CX_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `projective_basis (real_ring,complex_ring) Cx 2
        (\i. if i = 0 then Cx(&1) else ii)
        (\i x. if i = 0 then Re x else Im x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[projective_basis; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES;
                  IN_UNIV] THEN
      SIMP_TAC[RING_SUM_LT_2; COMPLEX_RING_CLAUSES; IN_UNIV; ARITH_EQ;
               COND_CLAUSES] THEN
      REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
                  IM_CX; RE_II; IM_II; RE_MUL_II; IM_MUL_II] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[free_basis] THEN
      SIMP_TAC[RING_SUM_LT_2; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES; IN_UNIV;
               ARITH_EQ; COND_CLAUSES] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:complex` THEN
        EXISTS_TAC `\i. if i = 0 then Re x else Im x` THEN
        REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
        REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
                    IM_CX; RE_II; IM_II] THEN
        REAL_ARITH_TAC;
        X_GEN_TAC `c:num->real` THEN
        REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
                    IM_CX; RE_II; IM_II] THEN
        STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `w:complex` THEN
      MP_TAC(ISPECL [`Cx`; `real_ring`; `complex_ring`; `2`;
                     `\i. if i = 0 then Cx(&1) else ii`;
                     `\i (x:complex). if i = 0 then Re x else Im x`;
                     `w:complex`] ALGEBRA_NORM_PROJECTIVE_BASIS) THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) IAM_V_RING_DET_LT_2 o
        lhand o snd) THEN
      REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
      BETA_TAC THEN
      REWRITE_TAC[ARITH_EQ; COND_CLAUSES; COMPLEX_MUL_RID; RE_MUL_II; IM_MUL_II;
                  RE_CX; IM_CX; RE_II; IM_II; COMPLEX_SQNORM] THEN
      REWRITE_TAC[REAL_RING_CLAUSES; REAL_RING_SUB] THEN CONV_TAC REAL_RING]) in
  let IAM_V_REAL_NORM = prove
   (`ring_homomorphism(real_ring,real_ring) (\a:real. a) /\
     free_basis (real_ring,real_ring) (\a:real. a) 1 (\i. &1) /\
     !x. algebra_norm(real_ring,real_ring) (\a:real. a) x = x`,
    SUBGOAL_THEN `{i:num | i < 1} = {0}` ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(real_ring,real_ring) (\a:real. a)`
    ASSUME_TAC THENL
     [SIMP_TAC[ring_homomorphism; REAL_RING_CLAUSES; SUBSET_UNIV; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `projective_basis (real_ring,real_ring) (\a:real. a) 1 (\i. &1)
        (\i x. x)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[projective_basis; REAL_RING_CLAUSES; IN_UNIV;
                   RING_SUM_SING; REAL_MUL_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[free_basis; REAL_RING_CLAUSES; IN_UNIV; RING_SUM_SING;
                   REAL_MUL_RID; IN_SING; FORALL_UNWIND_THM2] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:real` THEN EXISTS_TAC `\i:num. (x:real)` THEN
         REWRITE_TAC[];
        REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN MESON_TAC[]];
      X_GEN_TAC `x:real` THEN
      MP_TAC(ISPECL [`\a:real. a`; `real_ring`; `real_ring`; `1`;
                     `\i:num. (&1:real)`; `\i:num x:real. x`; `x:real`]
             ALGEBRA_NORM_PROJECTIVE_BASIS) THEN
      ASM_SIMP_TAC[REAL_RING_CLAUSES; IN_UNIV; RING_DET_SING;
                   REAL_RING_SUB] THEN
      REAL_ARITH_TAC]) in
  let IAM_V_NORM_GEN = prove
   (`!(R:K->bool) (C:K->bool) (x:K->real) (y:K->complex).
          FINITE R /\ FINITE C /\
          x IN ring_carrier(product_ring R (\v. real_ring)) /\
          y IN ring_carrier(product_ring C (\v. complex_ring))
          ==> algebra_norm(real_ring,
                            prod_ring (product_ring R (\v. real_ring))
                                      (product_ring C (\v. complex_ring)))
               (\a. RESTRICTION R (\v. a),RESTRICTION C (\v. Cx a)) (x,y) =
              product R x * product C (\v. norm(y v) pow 2)`,
    REPEAT STRIP_TAC THEN
    STRIP_ASSUME_TAC IAM_V_CX_NORM THEN
    STRIP_ASSUME_TAC IAM_V_REAL_NORM THEN
    SUBGOAL_THEN
     `(?n g. free_basis (real_ring,real_ring) (\a:real. a) n g) /\
      (?n g. free_basis (real_ring,complex_ring) Cx n g)`
    (CONJUNCTS_THEN ASSUME_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(real_ring,product_ring R (\v:K. real_ring))
        (\a. RESTRICTION R (\v:K. a)) /\
      ring_homomorphism(real_ring,product_ring C (\v:K. complex_ring))
        (\a. RESTRICTION C (\v:K. Cx a))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                   RESTRICTION_IN_EXTENSIONAL; RESTRICTION; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?n e f. projective_basis (real_ring,product_ring R (\v:K. real_ring))
                (\a. RESTRICTION R (\v:K. a)) n e f`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`real_ring`; `\v:K. real_ring`; `\v:K a:real. a`;
                     `R:K->bool`; `\v:K. 1`; `\v:K i:num. (&1:real)`]
             IAM_L33_FREE_BASIS_PRODUCT_RING) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?n e f. projective_basis (real_ring,product_ring C (\v:K. complex_ring))
                (\a. RESTRICTION C (\v:K. Cx a)) n e f`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`real_ring`; `\v:K. complex_ring`; `\v:K. Cx`;
                     `C:K->bool`; `\v:K. 2`;
                     `\v:K i:num. if i = 0 then Cx(&1) else ii`]
             IAM_L33_FREE_BASIS_PRODUCT_RING) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\a:real. RESTRICTION R (\v:K. a)`;
                   `\a:real. RESTRICTION C (\v:K. Cx a)`; `real_ring`;
                   `product_ring R (\v:K. real_ring)`;
                   `product_ring C (\v:K. complex_ring)`;
                   `x:K->real`; `y:K->complex`] ALGEBRA_TRACE_NORM_PROD_RING)
                     THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`real_ring`; `\v:K. real_ring`; `\v:K a:real. a`;
                   `R:K->bool`; `x:K->real`]
                     IAM_L33_ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`real_ring`; `\v:K. complex_ring`; `\v:K. Cx`;
                   `C:K->bool`; `y:K->complex`]
                     IAM_L33_ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[REAL_RING_PRODUCT; REAL_RING_CLAUSES; ETA_AX]) in
  prove
   (`!(k:A ring) (z:((A->real)->real)#((A->real)->complex)).
        number_field k /\ z IN ring_carrier(mixed_space_ring k)
        ==> algebra_trace(real_ring,mixed_space_ring k)
             (\a. RESTRICTION (real_infinite_places k) (\v. a),
                  RESTRICTION (complex_infinite_places k) (\v. Cx a)) z =
            sum (real_infinite_places k) (\v. FST z v) +
            sum (complex_infinite_places k) (\v. &2 * Re(SND z v))`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; IN_CROSS;
                FST; SND] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IAM_L33_FINITE_PLACES) THEN
    ASM_SIMP_TAC[IAM_L33_TRACE_GEN; ETA_AX]),
  prove
   (`!(k:A ring) (z:((A->real)->real)#((A->real)->complex)).
        number_field k /\ z IN ring_carrier(mixed_space_ring k)
        ==> abs(algebra_norm(real_ring,mixed_space_ring k)
                 (\a. RESTRICTION (real_infinite_places k) (\v. a),
                      RESTRICTION (complex_infinite_places k) (\v. Cx a)) z) =
            product (real_infinite_places k) (\v. abs(FST z v)) *
            product (complex_infinite_places k) (\v. norm(SND z v) pow 2)`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; IN_CROSS;
                FST; SND] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `FINITE(real_infinite_places(k:A ring)) /\
      FINITE(complex_infinite_places k)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IAM_V_NORM_GEN; ETA_AX] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; PRODUCT_ABS; REAL_ABS_POW; REAL_ABS_NORM] THEN
    AP_TERM_TAC THEN REWRITE_TAC[REAL_ABS_REFL] THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at an embedding; the mixed space map.                          *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_INFINITE_ADELE_EVAL = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k
     ==> ring_homomorphism(infinite_adele_ring k,complex_ring) (\z. z s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
  REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let RING_HOMOMORPHISM_INFINITE_ADELE_REAL_EVAL = prove
 (`!(k:A ring) (v:A->real).
     v IN real_infinite_places k
     ==> ring_homomorphism(infinite_adele_ring k,real_ring)
                          (\z. Re(z(infinite_place_embedding k v)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; SUBSET_UNIV] THEN
  REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING] THEN
  ASM_SIMP_TAC[RESTRICTION; RE_CX; RE_NEG; RE_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_RE_MUL THEN
  ASM_MESON_TAC[REAL_INFINITE_PLACE_ADELE_REAL]);;

let RING_HOMOMORPHISM_MIXED_SPACE_MAP = prove
 (`!k:A ring.
     ring_homomorphism (infinite_adele_ring k,mixed_space_ring k)
                       (mixed_space_map k)`,
  GEN_TAC THEN
  REWRITE_TAC[mixed_space_ring; RING_HOMOMORPHISM_PAIRWISE] THEN
  REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE; o_DEF; mixed_space_map] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; RING_HOMOMORPHISM_INFINITE_ADELE_REAL_EVAL;
      RING_HOMOMORPHISM_INFINITE_ADELE_EVAL;
          INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS]);;

(* The trace over the reals of the mixed embedding of x is the trace of x    *)
(* over the rationals (the prime subfield), read in C by any complex         *)
(* embedding g. The local helper (IAM_L17_) sums the complex embeddings      *)
(* over the fibres of the infinite places (INFINITE_PLACE_EMBEDDINGS).       *)
let MIXED_EMBEDDING_ALGEBRA_TRACE =
  let IAM_L17_VSUM_PLACES = prove
   (`!(k:A ring) x.
          number_field k /\ x IN ring_carrier k
          ==> vsum (complex_embeddings k) (\h. h x) =
              Cx(sum (real_infinite_places k)
                     (\v. Re(infinite_place_embedding k v x)) +
                 sum (complex_infinite_places k)
                     (\v. &2 * Re(infinite_place_embedding k v x)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    SUBGOAL_THEN `FINITE(infinite_places(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[infinite_places; FINITE_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\h:A->complex. \y:A. norm(h y)`; `\h:A->complex. h(x:A)`;
                   `complex_embeddings(k:A ring)`; `infinite_places(k:A ring)`]
           VSUM_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[infinite_places; SUBSET_REFL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `infinite_places(k:A ring) =
      real_infinite_places k UNION complex_infinite_places k /\
      DISJOINT (real_infinite_places k) (complex_infinite_places k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[complex_infinite_places] THEN
      MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places(k:A ring))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_UNION; CX_ADD; GSYM VSUM_CX] THEN
    BINOP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
      [ASM SET_TAC[]; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
     ABBREV_TAC `s = infinite_place_embedding (k:A ring) v` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
     ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDINGS])
    THENL
     [SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
       [ASM_MESON_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
      REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[SET_RULE `{a:A->complex,a} = {a}`; VSUM_SING] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CX_RE_OF_REAL THEN
      RULE_ASSUM_TAC(REWRITE_RULE[real_embeddings; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `~((s:A->complex) IN real_embeddings k)` MP_TAC THENL
       [ASM_MESON_TAC[COMPLEX_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY; VECTOR_ADD_RID] THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM; COMPLEX_ADD_CNJ]]) in
  prove
   (`!(k:A ring) (g:A->complex) x.
        number_field k /\ g IN complex_embeddings k /\ x IN ring_carrier k
        ==> Cx(algebra_trace(real_ring,mixed_space_ring k)
                (\a. RESTRICTION (real_infinite_places k) (\v. a),
                     RESTRICTION (complex_infinite_places k) (\v. Cx a))
                (mixed_space_map k (infinite_adele_map k x))) =
            g(algebra_trace (subfield_generated k {},k) I x)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS;
                 IAM_L17_VSUM_PLACES] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `mixed_space_map k (infinite_adele_map k x) IN
      ring_carrier(mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. v IN real_infinite_places k \/ v IN complex_infinite_places k
          ==> infinite_place_embedding (k:A ring) v IN complex_embeddings k`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
      ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING; SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[mixed_space_map; infinite_adele_map; RESTRICTION]);;

(* The trace form (x,y) |-> trace(x * y) of the mixed space over the reals   *)
(* is nondegenerate: for y the componentwise conjugate of x, trace(x * y) is *)
(* the sum of the squares of the real coordinates plus twice the sum of the  *)
(* squared norms of the complex coordinates.                                 *)
let MIXED_SPACE_TRACE_FORM_NONDEGENERATE = prove
 (`!(k:A ring) x.
      number_field k /\ x IN ring_carrier(mixed_space_ring k) /\
      (!y. y IN ring_carrier(mixed_space_ring k)
           ==> algebra_trace(real_ring,mixed_space_ring k)
                 (\a. RESTRICTION (real_infinite_places k) (\v. a),
                      RESTRICTION (complex_infinite_places k) (\v. Cx a))
                 (ring_mul (mixed_space_ring k) x y) = &0)
      ==> x = ring_0(mixed_space_ring k)`,
  X_GEN_TAC `k:A ring` THEN ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:(A->real)->real`; `g:(A->real)->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `EXTENSIONAL (real_infinite_places k) (f:(A->real)->real) /\
    EXTENSIONAL (complex_infinite_places k) (g:(A->real)->complex)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(f,g) IN ring_carrier(mixed_space_ring(k:A ring))` THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y:((A->real)->real)#((A->real)->complex) =
     (f,RESTRICTION (complex_infinite_places k) (\v. cnj(g v)))` THEN
  SUBGOAL_THEN `(y:((A->real)->real)#((A->real)->complex)) IN
                ring_carrier(mixed_space_ring k)` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    UNDISCH_TAC `(f,g) IN ring_carrier(mixed_space_ring(k:A ring))` THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
      REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV;
      RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:((A->real)->real)#((A->real)->complex)`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_mul (mixed_space_ring k) (f,g)
              (y:((A->real)->real)#((A->real)->complex))`]
    MIXED_SPACE_ALGEBRA_TRACE) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `sum (real_infinite_places k)
        (\v. FST(ring_mul (mixed_space_ring k) (f,g) y) v) =
    sum (real_infinite_places k) (\v. (f:(A->real)->real) v pow 2) /\
    sum (complex_infinite_places k)
        (\v. &2 * Re(SND(ring_mul (mixed_space_ring k) (f,g) y) v)) =
    sum (complex_infinite_places k)
        (\v. &2 * norm((g:(A->real)->complex) v) pow 2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUM_EQ THEN EXPAND_TAC "y" THEN
    SIMP_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
             COMPLEX_RING_CLAUSES; RESTRICTION; REAL_POW_2; COMPLEX_MUL_CNJ;
             GSYM CX_POW; RE_CX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
    `a + b = &0 ==> &0 <= a /\ &0 <= b ==> a:real = &0 /\ b = &0`)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LE_MUL; REAL_POS]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP (MESON[SUM_POS_EQ_0]
    `!(s:(A->real)->bool) (f:(A->real)->real). sum s f = &0
           ==> FINITE s /\ (!x. x IN s ==> &0 <= f x)
               ==> !x. x IN s ==> f x = &0`))) THEN
  ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LE_MUL; REAL_POS] THEN
  REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; COMPLEX_NORM_ZERO; ARITH_EQ;
              REAL_OF_NUM_EQ] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
              COMPLEX_RING_CLAUSES; PAIR_EQ] THEN
  CONJ_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `v:A->real` THEN COND_CASES_TAC THEN
  ASM_SMT_TAC[IN_EXTENSIONAL; IN]);;

let CONTINUOUS_MAP_INFINITE_ADELE_EVAL = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k
     ==> continuous_map (infinite_adele_topology k,euclidean) (\z. z s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
  MP_TAC(ISPECL [`\g:A->complex. (euclidean:complex topology)`;
                 `complex_embeddings(k:A ring)`; `s:A->complex`]
         CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
  ASM_SIMP_TAC[]);;

let CONTINUOUS_MAP_MIXED_SPACE_MAP = prove
 (`!k:A ring.
     continuous_map (infinite_adele_topology k,mixed_space_topology k)
                    (mixed_space_map k)`,
  GEN_TAC THEN
  REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_PAIRWISE] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; o_DEF; mixed_space_map] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION] THEN CONJ_TAC THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THENL
   [REWRITE_TAC[RE_DEF] THEN MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_EVAL THEN
      ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS]);;

let TOPSPACE_INFINITE_ADELE_MIXED_SPACE = prove
 (`!k:A ring.
     topspace(infinite_adele_topology k) =
     ring_carrier(infinite_adele_ring k) /\
     topspace(mixed_space_topology k) = ring_carrier(mixed_space_ring k)`,
  GEN_TAC THEN
  REWRITE_TAC[infinite_adele_topology; mixed_space_topology;
              mixed_space_ring; TOPSPACE_SUBTOPOLOGY; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_PRODUCT_TOPOLOGY; PROD_RING; PRODUCT_RING;
              REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; o_DEF;
              TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN] THEN
  REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]);;

let CONTINUOUS_MAP_CX_EUCLIDEANREAL = prove
 (`!(tp:B topology) f.
     continuous_map (tp,euclideanreal) f
     ==> continuous_map (tp,euclidean) (\x. Cx(f x))`,
  (* Multivariate/canal.ml *)
  MATCH_ACCEPT_TAC CONTINUOUS_MAP_CX);;

let CONTINUOUS_MAP_CNJ_EUCLIDEAN = prove
 (`!(tp:B topology) f.
     continuous_map (tp,euclidean) f
     ==> continuous_map (tp,euclidean) (\x. cnj(f x))`,
  (* Multivariate/canal.ml *)
  MATCH_ACCEPT_TAC CONTINUOUS_MAP_CNJ);;

(* ------------------------------------------------------------------------- *)
(* The inverse of the mixed space map; the homeomorphism.                    *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_INVERSE_CNJ = prove
 (`!(k:A ring) (a:(A->real)->real) (b:(A->real)->complex) (g:A->complex).
     g IN complex_embeddings k
     ==> (\h:A->complex.
            if (\x. norm(h x)) IN real_infinite_places k
            then Cx(a(\x. norm(h x)))
            else if infinite_place_embedding k (\x. norm(h x)) = h
            then b(\x. norm(h x))
            else cnj(b(\x. norm(h x))))
         (RESTRICTION (ring_carrier k) (cnj o g)) =
         cnj((\h:A->complex.
            if (\x. norm(h x)) IN real_infinite_places k
            then Cx(a(\x. norm(h x)))
            else if infinite_place_embedding k (\x. norm(h x)) = h
            then b(\x. norm(h x))
            else cnj(b(\x. norm(h x)))) g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NORM_CONJUGATE_EMBEDDING] THEN
  ASM_CASES_TAC `(\x. norm((g:A->complex) x)) IN real_infinite_places k` THEN
  ASM_REWRITE_TAC[CNJ_CX] THEN
  SUBGOAL_THEN `~(RESTRICTION (ring_carrier k) (cnj o (g:A->complex)) = g)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:A->complex`] IN_REAL_INFINITE_PLACES_NORM)
       THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ];
    ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[CNJ_CNJ]);;

let MIXED_SPACE_INVERSE_LEFT = prove
 (`!(k:A ring) z.
     z IN ring_carrier(infinite_adele_ring k)
     ==> RESTRICTION (complex_embeddings k)
          (\g:A->complex.
             if (\x. norm(g x)) IN real_infinite_places k
             then Cx(FST(mixed_space_map k z) (\x. norm(g x)))
             else if infinite_place_embedding k (\x. norm(g x)) = g
             then SND(mixed_space_map k z) (\x. norm(g x))
             else cnj(SND(mixed_space_map k z) (\x. norm(g x)))) = z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                 IN_UNIV]) THEN
  ASM_REWRITE_TAC[RESTRICTION_UNIQUE; mixed_space_map] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(\x. norm((g:A->complex) x)) IN real_infinite_places k` THEN
  ASM_REWRITE_TAC[RESTRICTION] THENL
   [SUBGOAL_THEN `RESTRICTION (ring_carrier k) (cnj o (g:A->complex)) = g`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `g:A->complex`] IN_REAL_INFINITE_PLACES_NORM)
         THEN
      ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `infinite_place_embedding k (\x. norm((g:A->complex) x)) = g`
    SUBST1_TAC THENL
     [FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING_CASES) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CX_RE_OF_REAL THEN REWRITE_TAC[REAL_CNJ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    SUBGOAL_THEN
     `(\x. norm((g:A->complex) x)) IN complex_infinite_places k`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF; infinite_places;
                      IN_IMAGE] THEN
      EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(RESTRICTION (ring_carrier k) (cnj o (g:A->complex)) = g)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `g:A->complex`] IN_REAL_INFINITE_PLACES_NORM)
         THEN
      ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING_CASES) THEN
    ASM_SIMP_TAC[CNJ_CNJ]]);;

let CONTINUOUS_MAP_MIXED_SPACE_PROJ = prove
 (`!(k:A ring) (v:A->real).
     (v IN real_infinite_places k
      ==> continuous_map (mixed_space_topology k,euclideanreal)
                         (\p. FST p v)) /\
     (v IN complex_infinite_places k
      ==> continuous_map (mixed_space_topology k,euclidean)
                         (\p. SND p v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_space_topology] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(\p:((A->real)->real)#((A->real)->complex). FST p v) =
                  (\y. y (v:A->real)) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `product_topology (real_infinite_places k)
                       (\v:A->real. euclideanreal)` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL [`\v:A->real. euclideanreal`;
                   `real_infinite_places(k:A ring)`; `v:A->real`]
           CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\p:((A->real)->real)#((A->real)->complex). SND p v) =
                  (\y. y (v:A->real)) o SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology (complex_infinite_places k)
                 (\v:A->real. (euclidean:complex topology))` THEN
    REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
    MP_TAC(ISPECL [`\v:A->real. (euclidean:complex topology)`;
                   `complex_infinite_places(k:A ring)`; `v:A->real`]
           CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]]);;

let MIXED_SPACE_INVERSE_RIGHT = prove
 (`!(k:A ring) p.
     p IN ring_carrier(mixed_space_ring k)
     ==> RESTRICTION (complex_embeddings k)
          (\g:A->complex.
             if (\x. norm(g x)) IN real_infinite_places k
             then Cx(FST p (\x. norm(g x)))
             else if infinite_place_embedding k (\x. norm(g x)) = g
             then SND p (\x. norm(g x))
             else cnj(SND p (\x. norm(g x))))
         IN ring_carrier(infinite_adele_ring k) /\
         mixed_space_map k
          (RESTRICTION (complex_embeddings k)
            (\g:A->complex.
               if (\x. norm(g x)) IN real_infinite_places k
               then Cx(FST p (\x. norm(g x)))
               else if infinite_place_embedding k (\x. norm(g x)) = g
               then SND p (\x. norm(g x))
               else cnj(SND p (\x. norm(g x))))) = p`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:(A->real)->real`; `b:(A->real)->complex`] THEN
  REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
              REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CARTESIAN_PRODUCT;
              IN_UNIV] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; COMPLEX_EMBEDDINGS_CNJ] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:(A->real)->real`; `b:(A->real)->complex`;
                   `g:A->complex`] MIXED_SPACE_INVERSE_CNJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[mixed_space_map; PAIR_EQ] THEN
  ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  (ANTS_TAC THENL [ASM_MESON_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
      STRIP_TAC]) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; RE_CX] THEN
  UNDISCH_TAC `(v:A->real) IN complex_infinite_places k` THEN
  SIMP_TAC[complex_infinite_places; IN_DIFF]);;

let CONTINUOUS_MAP_MIXED_SPACE_INVERSE = prove
 (`!k:A ring.
     continuous_map (mixed_space_topology k,infinite_adele_topology k)
      (\p:((A->real)->real)#((A->real)->complex).
         RESTRICTION (complex_embeddings k)
          (\g:A->complex.
             if (\x. norm(g x)) IN real_infinite_places k
             then Cx(FST p (\x. norm(g x)))
             else if infinite_place_embedding k (\x. norm(g x)) = g
             then SND p (\x. norm(g x))
             else cnj(SND p (\x. norm(g x)))))`,
  GEN_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE; SUBSET; FORALL_IN_IMAGE]
        THEN
    SIMP_TAC[MIXED_SPACE_INVERSE_RIGHT]] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_CASES_TAC `(\x. norm((g:A->complex) x)) IN real_infinite_places k` THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
       ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SPACE_PROJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. norm((g:A->complex) x)) IN complex_infinite_places k`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF; infinite_places;
                    IN_IMAGE] THEN
    EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `infinite_place_embedding k (\x. norm((g:A->complex) x)) = g` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SPACE_PROJ] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SPACE_PROJ]);;

let MIXED_SPACE_MAP_INVERSE = prove
 (`!k:A ring.
     ?G. continuous_map (mixed_space_topology k,infinite_adele_topology k) G /\
         (!z. z IN ring_carrier(infinite_adele_ring k)
              ==> G(mixed_space_map k z) = z) /\
         (!p. p IN ring_carrier(mixed_space_ring k)
              ==> G p IN ring_carrier(infinite_adele_ring k) /\
                  mixed_space_map k (G p) = p)`,
  GEN_TAC THEN
  EXISTS_TAC
   `\p:((A->real)->real)#((A->real)->complex).
      RESTRICTION (complex_embeddings k)
       (\g:A->complex.
          if (\x. norm(g x)) IN real_infinite_places k
          then Cx(FST p (\x. norm(g x)))
          else if infinite_place_embedding k (\x. norm(g x)) = g
          then SND p (\x. norm(g x))
          else cnj(SND p (\x. norm(g x))))` THEN
  REWRITE_TAC[CONTINUOUS_MAP_MIXED_SPACE_INVERSE] THEN
      SIMP_TAC[MIXED_SPACE_INVERSE_LEFT; MIXED_SPACE_INVERSE_RIGHT]);;

(* For a nonzero fractional ideal J of the number field k, the dual of the   *)
(* lattice of J in the mixed space for the trace form is the image of the    *)
(* trace dual of J (the x with trace(x * y) in Z for all y in J).            *)
let MIXED_SPACE_TRACE_DUAL_IDEAL_LATTICE =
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
  let IAM_L50_TRACE_DUAL_LINCOMB = prove
   (`!(k:A ring) n (w:num->A) w' (c:num->int) j.
       number_field k /\
       (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
       (!i j. i < n /\ j < n
              ==> algebra_trace (subfield_generated k {},k) I
                    (ring_mul k (w i) (w' j)) =
                  if i = j then ring_1 k else ring_0 k) /\
       j < n
       ==> algebra_trace (subfield_generated k {},k) I
             (ring_mul k (w j)
                (ring_sum k {i | i < n}
                   (\i. ring_mul k (ring_of_int k (c i)) (w' i)))) =
           ring_of_int k (c j)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `{i:num | i < n}`;
                   `\i. ring_of_int (k:A ring) ((c:num->int) i)`; `w':num->A`;
                   `(w:num->A) j`] ALGEBRA_TRACE_MUL_LINCOMB) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; FINITE_NUMSEG_LT;
                 IN_ELIM_THM; RING_OF_INT_IN_SUBFIELD_GENERATED; I_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (subfield_generated k {}) {i | i < n}
        (\p. if p = j then ring_of_int (k:A ring) ((c:num->int) j)
             else ring_0 (subfield_generated k {}))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED);
                  CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
                    SUBFIELD_GENERATED))))] THEN
      ASM_CASES_TAC `p:num = j` THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RID THEN
        MATCH_ACCEPT_TAC RING_OF_INT;
        SUBGOAL_THEN `~(j:num = p)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
        MATCH_ACCEPT_TAC RING_OF_INT];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_OF_INT_IN_SUBFIELD_GENERATED]]) in
  let IAM_L50_DUAL_BASIS = prove
   (`!k:A ring n w.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
          ==> ?w'. (!j. j < n ==> w' j IN ring_carrier k) /\
                   (!i j. i < n /\ j < n
                          ==> algebra_trace (subfield_generated k {},k) I
                                (ring_mul k (w i) (w' j)) =
                              if i = j then ring_1 k else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `!i. i < n ==> (w:num->A) i IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`]
      NUMBER_FIELD_CODIFFERENT_ADJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num->num->int` (ASSUME_TAC o CONJUNCT2)) THEN
    ABBREV_TAC `d = ring_of_int k (number_field_discriminant k):A` THEN
    ABBREV_TAC `g = \j. ring_sum k {m | m < n}
       (\m. ring_mul k (ring_of_int k ((M:num->num->int) j m))
                       ((w:num->A) m))` THEN
    SUBGOAL_THEN
     `(d:A) IN ring_carrier(subfield_generated k {}) /\
      ~(d = ring_0 k) /\ (!j. (g:num->A) j IN ring_carrier k)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["d"; "g"] THEN
      REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED; RING_SUM] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
      ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0; NUMBER_FIELD_DISCRIMINANT_NONZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv k d IN ring_carrier(subfield_generated k {}) /\
      ring_inv k d IN ring_carrier k /\
      ring_mul k (ring_inv k d) d = ring_1 (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV_IN_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED]
       THEN
      SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
        ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]];
      ALL_TAC] THEN
    EXISTS_TAC `\j. ring_mul k (ring_inv k d) ((g:num->A) j)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (w i) (ring_mul k (ring_inv k d) ((g:num->A) j)) =
      ring_mul k (ring_inv k d) (ring_mul k ((w:num->A) i) (g j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) a (ring_mul r b c) =
        ring_mul r b (ring_mul r a c)`) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[NUMBER_FIELD_TRACE_SCALAR_MUL; RING_MUL] THEN
      EXPAND_TAC "g" THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  let IAM_L50_TRACE_SUB = prove
   (`!(k:A ring) p q.
       number_field k /\
       p IN ring_carrier(mixed_space_ring k) /\
       q IN ring_carrier(mixed_space_ring k)
       ==> algebra_trace(real_ring,mixed_space_ring k)
            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                 RESTRICTION (complex_infinite_places k) (\v. Cx a))
            (ring_sub (mixed_space_ring k) p q) =
           algebra_trace(real_ring,mixed_space_ring k)
            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                 RESTRICTION (complex_infinite_places k) (\v. Cx a)) p -
           algebra_trace(real_ring,mixed_space_ring k)
            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                 RESTRICTION (complex_infinite_places k) (\v. Cx a)) q`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE; RING_SUB] THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a:real = a1 - a2 /\ b = b1 - b2 ==> a + b = (a1 + b1) - (a2 + b2)`) THEN
    ASM_SIMP_TAC[GSYM SUM_SUB] THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,t))
     [`q:((A->real)->real)#((A->real)->complex)`;
      `p:((A->real)->real)#((A->real)->complex)`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
                ring_sub] THEN
    REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    SIMP_TAC[RESTRICTION; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
             RE_ADD; RE_NEG] THEN
    REAL_ARITH_TAC) in
  prove
   (`!(k:A ring) J.
        number_field k /\ fractional_ideal (ring_of_integers k,k) I J
        ==> {z | z IN ring_carrier(mixed_space_ring k) /\
                 !y. y IN J
                     ==> integer
                          (algebra_trace(real_ring,mixed_space_ring k)
                            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                                 RESTRICTION (complex_infinite_places k)
                                             (\v. Cx a))
                            (ring_mul (mixed_space_ring k) z
                              (mixed_space_map k (infinite_adele_map k y))))} =
            IMAGE (\x. mixed_space_map k (infinite_adele_map k x))
                  {x | x IN ring_carrier k /\
                       !y. y IN J
                           ==> ?n. algebra_trace
                                     (subfield_generated k {},k) I
                                     (ring_mul k x y) =
                                   ring_of_int k n}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM] o
      GEN_REWRITE_RULE I [fractional_ideal]) THEN
    SUBGOAL_THEN `?a:A. a IN J /\ ~(a = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv k (a:A) IN ring_carrier k /\
      ring_mul k (ring_inv k a) a = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]; ALL_TAC] THEN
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
    FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
    ABBREV_TAC `n = extension_degree (subfield_generated k {},k)
                      (I:A->A)` THEN
    SUBGOAL_THEN
     `!j. j < n ==> (w:num->A) j IN ring_carrier(ring_of_integers k) /\
                    w j IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`] IAM_L50_DUAL_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w':num->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:A->complex`) THEN
    SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g:A->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism(k,complex_ring) (g:A->complex)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `ring_1 k:A` THEN
      REWRITE_TAC[RING_1] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_homomorphism] o
        check (free_in `g:A->complex` o concl)) THEN
      SIMP_TAC[COMPLEX_RING_CLAUSES; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. (g:A->complex)(ring_of_int k m) = Cx(real_of_int m)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT o
        check (free_in `g:A->complex` o concl)) THEN
      REWRITE_TAC[COMPLEX_RING_OF_INT] THEN MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `tr = algebra_trace(real_ring,mixed_space_ring k)
            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                 RESTRICTION (complex_infinite_places (k:A ring))
                             (\v. Cx a))` THEN
    ABBREV_TAC `tq = algebra_trace (subfield_generated k {},k)
                       (I:A->A)` THEN
    SUBGOAL_THEN
     `!p q. p IN ring_carrier(mixed_space_ring (k:A ring)) /\
            q IN ring_carrier(mixed_space_ring k)
            ==> (tr:((A->real)->real)#((A->real)->complex)->real)
                  (ring_sub (mixed_space_ring k) p q) = tr p - tr q`
    (LABEL_TAC "TS") THENL
     [EXPAND_TAC "tr" THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IAM_L50_TRACE_SUB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier (k:A ring) /\ y IN ring_carrier k
            ==> Cx(tr(ring_mul (mixed_space_ring k)
                       (mixed_space_map k (infinite_adele_map k x))
                       (mixed_space_map k (infinite_adele_map k y)))) =
                (g:A->complex)((tq:A->A)(ring_mul k x y))`
    (LABEL_TAC "T2") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `ring_mul k x y:A`]
        MIXED_EMBEDDING_ALGEBRA_TRACE) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier (k:A ring) /\ y IN ring_carrier k
            ==> (integer(tr(ring_mul (mixed_space_ring k)
                       (mixed_space_map k (infinite_adele_map k x))
                       (mixed_space_map k (infinite_adele_map k y)))) <=>
                 ?m. (tq:A->A)(ring_mul k x y) = ring_of_int k m)`
    (LABEL_TAC "T4") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(tq:A->A)(ring_mul k x y) IN ring_carrier k` ASSUME_TAC
        THENL
       [EXPAND_TAC "tq" THEN
        MESON_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; SUBSET;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
        ALL_TAC] THEN
      EQ_TAC THENL
       [REWRITE_TAC[CONJUNCT2 int_tybij] THEN
        DISCH_THEN(fun th -> EXISTS_TAC (rand(lhand(concl th))) THEN
                             ASSUME_TAC th) THEN
        UNDISCH_TAC `ring_monomorphism(k,complex_ring) (g:A->complex)` THEN
        REWRITE_TAC[ring_monomorphism] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        ASM_REWRITE_TAC[RING_OF_INT] THEN
        CONV_TAC SYM_CONV THEN USE_THEN "T2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
        MATCH_MP_TAC(MESON[INTEGER_REAL_OF_INT; CX_INJ]
         `!t m. Cx t = Cx(real_of_int m) ==> integer t`) THEN
        EXISTS_TAC `m:int` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `z:((A->real)->real)#((A->real)->complex)` THEN EQ_TAC THENL
     [ALL_TAC;
      DISCH_THEN(X_CHOOSE_THEN `x:A`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      USE_THEN "T4" (fun th -> ASM_SIMP_TAC[th])] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ZH")) THEN
    ABBREV_TAC
     `c = \j. int_of_real(tr(ring_mul (mixed_space_ring k) z
             (mixed_space_map k
               (infinite_adele_map k (ring_mul k ((w:num->A) j) a)))))` THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> tr(ring_mul (mixed_space_ring k) z
                  (ring_mul (mixed_space_ring k)
                    (mixed_space_map k (infinite_adele_map k ((w:num->A) j)))
                    (mixed_space_map k (infinite_adele_map k a)))) =
              real_of_int((c:num->int) j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "c" THEN ASM_SIMP_TAC[] THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM(CONJUNCT2 int_tybij)] THEN
      SUBGOAL_THEN
       `ring_mul (mixed_space_ring k)
          (mixed_space_map k (infinite_adele_map k ((w:num->A) j)))
          (mixed_space_map k (infinite_adele_map k a)) =
        mixed_space_map k (infinite_adele_map k (ring_mul k (w j) a))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "ZH" MATCH_MP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `x0 = ring_sum k {i | i < n}
            (\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w':num->A) i))`
              THEN
    SUBGOAL_THEN `(x0:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "x0" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> (tq:A->A)(ring_mul k ((w:num->A) j) x0) =
              ring_of_int k ((c:num->int) j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "x0" THEN EXPAND_TAC "tq" THEN
      MATCH_MP_TAC IAM_L50_TRACE_DUAL_LINCOMB THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `x = ring_mul k x0 (ring_inv k (a:A))` THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ ring_mul k x a = x0`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      ASM_SIMP_TAC[RING_MUL; GSYM RING_MUL_ASSOC; RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (mixed_space_ring k)
        (mixed_space_map k (infinite_adele_map k (x:A)))
        (mixed_space_map k (infinite_adele_map k a)) =
      mixed_space_map k (infinite_adele_map k x0)`
    (LABEL_TAC "P0") THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> concl th = `ring_mul k (x:A) a = x0`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `x:A` THEN
    SUBGOAL_THEN `mixed_space_map k (infinite_adele_map k (x:A)) = z`
    ASSUME_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "T4" (fun th -> ASM_SIMP_TAC[GSYM th])] THEN
    SUBGOAL_THEN
     `ring_mul (mixed_space_ring k)
        (mixed_space_map k (infinite_adele_map k a))
        (ring_sub (mixed_space_ring k) z
           (mixed_space_map k (infinite_adele_map k (x:A)))) =
      ring_0(mixed_space_ring k)`
    MP_TAC THENL
     [MATCH_MP_TAC IAM_L50_TRACE_ORTHOGONAL THEN EXISTS_TAC `w:num->A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `tr(ring_mul (mixed_space_ring k)
            (mixed_space_map k (infinite_adele_map k ((w:num->A) j)))
            (mixed_space_map k (infinite_adele_map k x0))) =
        real_of_int((c:num->int) j)`
      ASSUME_TAC THENL
       [REWRITE_TAC[GSYM CX_INJ] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (mixed_space_ring k)
         (ring_mul (mixed_space_ring k)
           (mixed_space_map k (infinite_adele_map k a))
           (ring_sub (mixed_space_ring k) z
              (mixed_space_map k (infinite_adele_map k (x:A)))))
         (mixed_space_map k (infinite_adele_map k ((w:num->A) j))) =
        ring_sub (mixed_space_ring k)
         (ring_mul (mixed_space_ring k) z
           (ring_mul (mixed_space_ring k)
             (mixed_space_map k (infinite_adele_map k (w j)))
             (mixed_space_map k (infinite_adele_map k a))))
         (ring_mul (mixed_space_ring k)
           (mixed_space_map k (infinite_adele_map k (w j)))
           (mixed_space_map k (infinite_adele_map k x0)))`
      SUBST1_TAC THENL
       [USE_THEN "P0" (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC(RING_RULE
         `ring_mul (R:B ring) (ring_mul R q (ring_sub R z p)) s =
          ring_sub R (ring_mul R z (ring_mul R s q))
                     (ring_mul R s (ring_mul R p q))`) THEN
        ASM_SIMP_TAC[];
        SUBGOAL_THEN
         `mixed_space_map k (infinite_adele_map k ((w:num->A) j)) IN
          ring_carrier(mixed_space_ring k) /\
          mixed_space_map k (infinite_adele_map k a) IN
          ring_carrier(mixed_space_ring k)`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        USE_THEN "TS" (fun th -> ASM_SIMP_TAC[th; RING_MUL; REAL_SUB_REFL])];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\y. ring_mul (mixed_space_ring k)
            (mixed_space_map k (infinite_adele_map k (ring_inv k (a:A)))) y`)
              THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (mixed_space_ring k)
        (mixed_space_map k (infinite_adele_map k (ring_inv k (a:A))))
        (mixed_space_map k (infinite_adele_map k a)) =
      ring_1(mixed_space_ring k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `mixed_space_map k (infinite_adele_map k
                    (ring_mul k (ring_inv k a) (a:A)))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_SUB; RING_MUL_LID; RING_MUL_RZERO;
                 RING_SUB_EQ_0] THEN
    MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND.                           *)
(* For a fractional ideal J of a number field, kk, N' and t0 > 0 there is N0 *)
(* such that for N >= N0 some C bounds, for all t >= t0, the sum over x in J *)
(* minus 0 of max(1,|N x|)^kk * prod_(v real)(1 + t v x)^-N * prod_(v        *)
(* complex)(1 + t v x)^-2N by C * t^-N'. The form: the terms are >= 0, so    *)
(* summable + tsum bound = the bound for every finite partial sum; the real  *)
(* powers -N, -2N, -N' as inv of natural powers.                             *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND =
  let IAM_WT_TRACE_DUAL_LINCOMB = prove
   (`!(k:A ring) n (w:num->A) w' (c:num->int) j.
       number_field k /\
       (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
       (!i j. i < n /\ j < n
              ==> algebra_trace (subfield_generated k {},k) I
                    (ring_mul k (w i) (w' j)) =
                  if i = j then ring_1 k else ring_0 k) /\
       j < n
       ==> algebra_trace (subfield_generated k {},k) I
             (ring_mul k (w j)
                (ring_sum k {i | i < n}
                   (\i. ring_mul k (ring_of_int k (c i)) (w' i)))) =
           ring_of_int k (c j)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `{i:num | i < n}`;
                   `\i. ring_of_int (k:A ring) ((c:num->int) i)`; `w':num->A`;
                   `(w:num->A) j`] ALGEBRA_TRACE_MUL_LINCOMB) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; FINITE_NUMSEG_LT;
                 IN_ELIM_THM; RING_OF_INT_IN_SUBFIELD_GENERATED; I_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (subfield_generated k {}) {i | i < n}
        (\p. if p = j then ring_of_int (k:A ring) ((c:num->int) j)
             else ring_0 (subfield_generated k {}))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED);
                  CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
                    SUBFIELD_GENERATED))))] THEN
      ASM_CASES_TAC `p:num = j` THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RID THEN
        MATCH_ACCEPT_TAC RING_OF_INT;
        SUBGOAL_THEN `~(j:num = p)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
        MATCH_ACCEPT_TAC RING_OF_INT];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_OF_INT_IN_SUBFIELD_GENERATED]]) in
  let IAM_WT_DUAL_BASIS = prove
   (`!k:A ring n w.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
          ==> ?w'. (!j. j < n ==> w' j IN ring_carrier k) /\
                   (!i j. i < n /\ j < n
                          ==> algebra_trace (subfield_generated k {},k) I
                                (ring_mul k (w i) (w' j)) =
                              if i = j then ring_1 k else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `!i. i < n ==> (w:num->A) i IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`]
      NUMBER_FIELD_CODIFFERENT_ADJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num->num->int` (ASSUME_TAC o CONJUNCT2)) THEN
    ABBREV_TAC `d = ring_of_int k (number_field_discriminant k):A` THEN
    ABBREV_TAC `g = \j. ring_sum k {m | m < n}
       (\m. ring_mul k (ring_of_int k ((M:num->num->int) j m))
                       ((w:num->A) m))` THEN
    SUBGOAL_THEN
     `(d:A) IN ring_carrier(subfield_generated k {}) /\
      ~(d = ring_0 k) /\ (!j. (g:num->A) j IN ring_carrier k)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["d"; "g"] THEN
      REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED; RING_SUM] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
      ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0; NUMBER_FIELD_DISCRIMINANT_NONZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv k d IN ring_carrier(subfield_generated k {}) /\
      ring_inv k d IN ring_carrier k /\
      ring_mul k (ring_inv k d) d = ring_1 (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV_IN_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED]
       THEN
      SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
        ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]];
      ALL_TAC] THEN
    EXISTS_TAC `\j. ring_mul k (ring_inv k d) ((g:num->A) j)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (w i) (ring_mul k (ring_inv k d) ((g:num->A) j)) =
      ring_mul k (ring_inv k d) (ring_mul k ((w:num->A) i) (g j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) a (ring_mul r b c) =
        ring_mul r b (ring_mul r a c)`) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[NUMBER_FIELD_TRACE_SCALAR_MUL; RING_MUL] THEN
      EXPAND_TAC "g" THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  let IAM_WT_EMB_HOM = prove
   (`!(k:A ring) h. h IN complex_embeddings k
                    ==> ring_homomorphism(k,complex_ring) h`,
    SIMP_TAC[complex_embeddings; IN_ELIM_THM]) in
  let IAM_WT_TRACE_BOUND = prove
   (`!(k:A ring) a x z M.
        number_field k /\ a IN ring_carrier k /\ x IN ring_carrier k /\
        ring_of_int k z =
        algebra_trace (subfield_generated k {},k) I (ring_mul k a x) /\
        (!v. v IN infinite_places k ==> v x <= M)
        ==> abs(real_of_int z) <=
            sum (complex_embeddings k) (\h. norm(h a)) * M`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP IAM_WT_EMB_HOM) THEN
    UNDISCH_TAC
     `ring_of_int k z =
      algebra_trace (subfield_generated k {},k) I
        (ring_mul k a (x:A))` THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:A->complex`) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    ASM_SIMP_TAC[COMPLEX_RING_OF_INT;
                 NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS; RING_MUL] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] ORELSE REWRITE_TAC[SYM th]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `(b:real) <= (c:real) ==> (a:real) <= b
                 ==> a <= c`) THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP IAM_WT_EMB_HOM) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL]) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\y:A. norm((h:A->complex) y)`) THEN
    REWRITE_TAC[infinite_places; IN_IMAGE] THEN ANTS_TAC THENL
     [EXISTS_TAC `h:A->complex` THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]]) in
  let IAM_WT_MEMBER_LE_SUM = prove
   (`!s (f:B->real) a.
        FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x) ==> f a <= sum s f`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `sum {a:B} f` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUM_SING; REAL_LE_REFL];
      MATCH_MP_TAC SUM_SUBSET_SIMPLE
          THEN ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_DIFF]]) in
  let IAM_WT_TRACE_SWAP = prove
   (`!(k:A ring) n (w:num->A) w'.
        (!j. j < n ==> w j IN ring_carrier k /\ w' j IN ring_carrier k) /\
        (!i j. i < n /\ j < n
               ==> algebra_trace (subfield_generated k {},k) I
                     (ring_mul k (w i) (w' j)) =
                   if i = j then ring_1 k else ring_0 k)
        ==> (!i j. i < n /\ j < n
                   ==> algebra_trace (subfield_generated k {},k) I
                         (ring_mul k (w' i) (w j)) =
                       if i = j then ring_1 k else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(w':num->A) i`; `(w:num->A) j`]
           RING_MUL_SYM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[]) in
  let IAM_WT_COORDS = prove
   (`!(k:A ring) J.
        number_field k /\ fractional_ideal (ring_of_integers k,k) I J
        ==> ?n D (c:A->num->int).
              &0 < D /\
              (!x y. x IN J /\ y IN J /\ (!i. i < n ==> c x i = c y i)
                     ==> x = y) /\
              (!x. x IN J /\ ~(x = ring_0 k) ==> ?i. i < n /\ ~(c x i = &0)) /\
              (!x M i. x IN J /\ (!v. v IN infinite_places k ==> v x <= M) /\
                       i < n
                       ==> abs(real_of_int(c x i)) <= D * M)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM; IMAGE_I] o
      GEN_REWRITE_RULE I [fractional_ideal]) THEN
    FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
    ABBREV_TAC `n = extension_degree (subfield_generated k {},k)
                      (I:A->A)` THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`] IAM_WT_DUAL_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w':num->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!j. j < n ==> (w:num->A) j IN ring_carrier(ring_of_integers k) /\
                    w j IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k /\ ~(d = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET; RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN J
          ==> ?c. ring_mul k d x =
                  ring_sum k {i | i < n}
                    (\i. ring_mul k (ring_of_int k (c i)) ((w:num->A) i))`
    MP_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n
                   (w:num->A)` THEN
      REWRITE_TAC[free_basis] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_mul k d (x:A)` o CONJUNCT1
                 o CONJUNCT2) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:num->int` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
      MATCH_MP_TAC RING_SUM_RING_OF_INTEGERS THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                     `ring_of_int (ring_of_integers k) ((c:num->int) i):A`;
                     `(w:num->A) i`] RING_MUL) THEN
      REWRITE_TAC[RING_OF_INT] THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:A->num->int`) THEN
    EXISTS_TAC `n:num` THEN
    EXISTS_TAC `&1 + sum {i | i < n}
                   (\i. sum (complex_embeddings k)
                          (\h. norm(h(ring_mul k ((w':num->A) i) d))))` THEN
    EXISTS_TAC `c:A->num->int` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (s:real) ==> &0 < &1 + s`) THEN
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
      ASM_REWRITE_TAC[NORM_POS_LE];
    REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul k d (x:A) = ring_mul k d y` MP_TAC THENL
       [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[IN_ELIM_THM];
        ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; FIELD_IMP_INTEGRAL_DOMAIN;
                      SUBSET]];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      REWRITE_TAC[MESON[] `(?i:num. P i /\ ~Q i) <=> ~(!i. P i ==> Q i)`] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_mul k d (x:A) = ring_0 k` MP_TAC THENL
       [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
        ASM_SIMP_TAC[IN_ELIM_THM; RING_OF_INT_0; RING_MUL_LZERO];
        ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                      SUBSET]];
    MAP_EVERY X_GEN_TAC [`x:A`; `M:real`; `i:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= (M:real)` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; LEFT_IMP_EXISTS_THM] THEN
        X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
        TRANS_TAC REAL_LE_TRANS `norm((g:A->complex) x)` THEN
        REWRITE_TAC[NORM_POS_LE] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `\y:A. norm((g:A->complex) y)`) THEN
        REWRITE_TAC[infinite_places; IN_IMAGE] THEN ANTS_TAC THENL
         [EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `sum (complex_embeddings k)
            (\h. norm(h(ring_mul k ((w':num->A) i) d))) * M` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `ring_mul k ((w':num->A) i) d`; `x:A`;
                       `(c:A->num->int) x i`; `M:real`] IAM_WT_TRACE_BOUND) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL; GSYM RING_MUL_ASSOC] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC IAM_WT_TRACE_DUAL_LINCOMB THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC IAM_WT_TRACE_SWAP THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH `(a:real) <= (s:real) ==> a <= &1 + s`) THEN
        MP_TAC(ISPECL [`{i:num | i < n}`;
                       `\i:num. sum (complex_embeddings k)
                           (\h:A->complex.
                            norm(h(ring_mul k ((w':num->A) i) d)))`;
                       `i:num`] IAM_WT_MEMBER_LE_SUM) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
        ASM_REWRITE_TAC[NORM_POS_LE]]]) in
  let IAM_WT_PRODUCT_POW = prove
   (`!(f:B->real) s n.
        FINITE s ==> product s (\x. f x pow n) = product s f pow n`,
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[PRODUCT_CLAUSES; REAL_POW_ONE; REAL_POW_MUL]) in
  let IAM_WT_PROD_SUM_LE = prove
   (`!(a:B->real) t s.
        FINITE s /\ &0 <= t /\ (!v. v IN s ==> &0 <= a v)
        ==> &1 + t * sum s a <= product s (\v. &1 + t * a v)`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:B`; `s:B->bool`] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 + t * sum s (a:B->real) <= product s (\v. &1 + t * a v)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= sum s (a:B->real)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUM_POS_LE]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&1 + t * (a:B->real) y) * (&1 + t * sum s a)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= ((t:real) * (u:real)) * (t * (w:real))
        ==> &1 + t * (u + w) <= (&1 + t * u) * (&1 + t * w)`) THEN
      ASM_SIMP_TAC[REAL_LE_MUL];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_MUL; REAL_POS]]) in
  let IAM_WT_NUM_TELESCOPE = prove
   (`!a m. &0 < a
           ==> sum (0..m) (\n. inv((&1 + a * &n) pow 2)) <= &1 + inv a`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x. &1 <= x
                      ==> inv(x pow 2) <= (&1 + inv a) * (inv x - inv(x + a))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&0 < (x:real) /\ &0 < x + (a:real)` STRIP_ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(&1 + inv a) * (inv x - inv(x + a)) =
                    (&1 + a) / (x * (x + a))` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < (a:real)` THEN UNDISCH_TAC `&0 < (x:real)` THEN
        CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN
      SUBGOAL_THEN `inv(x pow 2) * (x * (x + a)) = &1 + a / x` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < (x:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      REWRITE_TAC[REAL_LE_LADD] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum(0..m) (\n. (&1 + inv a) *
                     (inv(&1 + a * &n) - inv(&1 + a * &(n + 1))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD;
                  REAL_ARITH `&1 + (a:real) *
                      ((n:real) + &1) = (&1 + a * n) + a`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REAL_LE_ADDR; REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POS];
      REWRITE_TAC[SUM_LMUL; SUM_DIFFS; LE_0] THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_INV_1] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (c:real) * (y:real)
                   ==> c * (&1 - y) <= c`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LE_ADD; REAL_LE_MUL; REAL_POS;
                   REAL_LT_IMP_LE]]) in
  let IAM_WT_INT_SUM_BOUND = prove
   (`!a tt. &0 < a /\ FINITE tt
           ==> sum tt (\j:int. inv((&1 + a * abs(real_of_int j)) pow 2))
               <= &2 * (&1 + inv a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?m. !j:int. j IN tt ==> num_of_int(abs j) <= m`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\j:int. num_of_int(abs j)`; `tt:int->bool`]
             FINITE_IMAGE) THEN
      ASM_REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(tt:int->bool) SUBSET IMAGE (\n. &n) (0..m)
         UNION IMAGE (\n. --(&n)) (0..m)`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN DISJ_CASES_TAC(INT_ARITH `&0 <= j:int \/ &0 <= --j`) THENL
       [SUBGOAL_THEN `abs(j:int) = j`
        (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
        THENL [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
        DISJ1_TAC THEN EXISTS_TAC `num_of_int j` THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
        SUBGOAL_THEN `abs(j:int) = --j`
            (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
        THENL [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
        DISJ2_TAC THEN EXISTS_TAC `num_of_int(--j)` THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_NEG_NEG]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (IMAGE (\n. &n) (0..m) UNION IMAGE (\n. --(&n)) (0..m))
          (\j:int. inv((&1 + a * abs(real_of_int j)) pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG; REAL_LE_INV_EQ;
                   REAL_LE_POW_2];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`IMAGE (\n. &n) (0..m):int->bool`;
                   `IMAGE (\n. --(&n)) (0..m):int->bool`;
                   `\j:int. inv((&1 + a * abs(real_of_int j)) pow 2)`]
           SUM_INCL_EXCL) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (i:real) /\ (x:real) <= (c:real) /\ (y:real) <= c
         ==> x + y = (u:real) + i ==> u <= &2 * c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN
      SIMP_TAC[FINITE_INTER; FINITE_IMAGE; FINITE_NUMSEG; REAL_LE_INV_EQ;
               REAL_LE_POW_2];
      ASM_SIMP_TAC[SUM_IMAGE; INT_OF_NUM_EQ; o_DEF; int_of_num_th;
                   REAL_ABS_NUM; IAM_WT_NUM_TELESCOPE];
      ASM_SIMP_TAC[SUM_IMAGE; INT_OF_NUM_EQ; INT_EQ_NEG2; o_DEF; int_of_num_th;
                   int_neg_th; REAL_ABS_NEG; REAL_ABS_NUM;
                   IAM_WT_NUM_TELESCOPE]]) in
  let IAM_WT_PRODUCT_SUM_BOUND = prove
   (`!n a (s:B->bool) (f:B->num->int).
        &0 < a /\ FINITE s /\
        (!x y. x IN s /\ y IN s /\ (!i. i < n ==> f x i = f y i) ==> x = y)
        ==> sum s (\x. product {i | i < n}
                         (\i. inv((&1 + a * abs(real_of_int(f x i))) pow 2)))
            <= (&2 * (&1 + inv a)) pow n`,
    INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[NUMSEG_CLAUSES_LT; PRODUCT_CLAUSES; real_pow] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LT]) THEN
      ASM_CASES_TAC `s:B->bool = {}` THENL
       [ASM_REWRITE_TAC[SUM_CLAUSES; REAL_POS]; ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `z:B` o
        GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      SUBGOAL_THEN `s = {z:B}` SUBST1_TAC THENL
       [ASM SET_TAC[]; REWRITE_TAC[SUM_SING; REAL_LE_REFL]];
      ALL_TAC] THEN
    X_GEN_TAC `a:real` THEN X_GEN_TAC `s:B->bool` THEN
    X_GEN_TAC `f:B->num->int` THEN STRIP_TAC THEN
    REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
    SIMP_TAC[PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    REWRITE_TAC[real_pow] THEN
    MP_TAC(ISPECL
     [`\x:B. (f:B->num->int) x n`;
      `\x:B. inv((&1 + a * abs(real_of_int((f:B->num->int) x n))) pow 2) *
             product {i | i < n}
               (\i. inv((&1 + a * abs(real_of_int(f x i))) pow 2))`;
      `s:B->bool`; `IMAGE (\x:B. (f:B->num->int) x n) s`] SUM_GROUP) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (IMAGE (\x:B. (f:B->num->int) x n) s)
          (\j. inv((&1 + a * abs(real_of_int j)) pow 2) *
               (&2 * (&1 + inv a)) pow n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
      X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `sum {x | x IN s /\ (f:B->num->int) x n = j}
            (\x. inv((&1 + a * abs(real_of_int j)) pow 2) *
                 product {i | i < n}
                   (\i. inv((&1 + a * abs(real_of_int(f x i))) pow 2)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
        SIMP_TAC[IN_ELIM_THM];
        REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[LT] THEN ASM_MESON_TAC[]];
      REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IAM_WT_INT_SUM_BOUND THEN ASM_SIMP_TAC[FINITE_IMAGE];
        MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_POS; REAL_LE_ADD; REAL_LE_INV_EQ;
                     REAL_LT_IMP_LE]]]) in
  let IAM_WT_P_LOWER = prove
   (`!(R:(A->real)->bool) Cs (x:A) t.
        FINITE R /\ FINITE Cs /\ (!v. v IN R ==> &0 <= v x) /\
        (!v. v IN Cs ==> &0 <= v x) /\ &0 <= t
        ==> &1 + t * (sum R (\v. v x) + sum Cs (\v. v x)) <=
            product R (\v. &1 + t * v x) * product Cs (\v. &1 + t * v x) pow 2`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\v:A->real. v x`; `t:real`; `R:(A->real)->bool`]
           IAM_WT_PROD_SUM_LE) THEN
    MP_TAC(ISPECL [`\v:A->real. v x`; `t:real`; `Cs:(A->real)->bool`]
           IAM_WT_PROD_SUM_LE) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 <= sum R (\v:A->real. v x) /\
                  &0 <= sum Cs (\v:A->real. v x)`
    MP_TAC THENL [ASM_SIMP_TAC[SUM_POS_LE]; ALL_TAC] THEN
    ABBREV_TAC `sR = sum R (\v:A->real. v x)` THEN
    ABBREV_TAC `sC = sum Cs (\v:A->real. v x)` THEN
    ABBREV_TAC `p = product R (\v:A->real. &1 + t * v x)` THEN
    ABBREV_TAC `q = product Cs (\v:A->real. &1 + t * v x)` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (t:real) * (sR:real) /\ &0
        <= t * (sC:real)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:real) <= q pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&1 + (t:real) * (sR:real)) * (&1 + t * (sC:real))`
        THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= ((t:real) * (a:real)) * (t * (b:real))
        ==> &1 + t * (a + b) <= (&1 + t * a) * (&1 + t * b)`) THEN
      ASM_SIMP_TAC[REAL_LE_MUL];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]) in
  let IAM_WT_TPOW_NORM = prove
   (`!(R:(A->real)->bool) Cs (x:A) t.
        FINITE R /\ FINITE Cs /\ (!v. v IN R ==> &0 <= v x) /\
        (!v. v IN Cs ==> &0 <= v x) /\ &0 <= t
        ==> t pow (CARD R + 2 * CARD Cs) *
            (product R (\v. v x) * product Cs (\v. v x pow 2)) <=
            product R (\v. &1 + t * v x) * product Cs (\v. &1 + t * v x) pow 2`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IAM_WT_PRODUCT_POW] THEN
    SUBGOAL_THEN
     `t pow (CARD(R:(A->real)->bool) + 2 * CARD(Cs:(A->real)->bool)) *
      (product R (\v. v x) * product Cs (\v. v x) pow 2) =
      product R (\v. t * v x) * product Cs (\v. t * v x) pow 2`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_MUL; PRODUCT_CONST] THEN
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_MUL; REAL_POW_POW] THEN
      REWRITE_TAC[MULT_SYM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[REAL_LE_MUL];
      MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_ARITH `(x:real) <= &1 + x`];
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_SIMP_TAC[REAL_LE_MUL];
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[REAL_LE_MUL];
        MATCH_MP_TAC PRODUCT_LE THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_ARITH `(x:real) <= &1 + x`]]]) in
  let IAM_WT_NORM_LE = prove
   (`!(R:(A->real)->bool) Cs (x:A) t0 t.
        FINITE R /\ FINITE Cs /\ (!v. v IN R ==> &0 <= v x) /\
        (!v. v IN Cs ==> &0 <= v x) /\ &0 < t0 /\ t0 <= t
        ==> max (&1) (product R (\v. v x) * product Cs (\v. v x pow 2)) <=
            max (&1) (inv(t0 pow (CARD R + 2 * CARD Cs))) *
            (product R (\v. &1 + t * v x) *
             product Cs (\v. &1 + t * v x) pow 2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (t:real)` ASSUME_TAC
        THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:(A->real)->bool`; `Cs:(A->real)->bool`; `x:A`; `t:real`]
           IAM_WT_TPOW_NORM) THEN
    MP_TAC(ISPECL [`R:(A->real)->bool`; `Cs:(A->real)->bool`; `x:A`; `t:real`]
           IAM_WT_P_LOWER) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= sum R (\v:A->real. v x) + sum Cs (\v. v x)` MP_TAC THENL
     [ASM_SIMP_TAC[SUM_POS_LE; REAL_LE_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= product R (\v:A->real. v x) * product Cs (\v. v x pow 2)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[REAL_POW_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(t0:real) pow (CARD(R:(A->real)->bool) + 2 * CARD(Cs:(A->real)->bool)) <=
      (t:real) pow (CARD R + 2 * CARD Cs) /\
      &0 < t0 pow (CARD R + 2 * CARD Cs)`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LE2; REAL_LT_IMP_LE; REAL_POW_LT]; ALL_TAC] THEN
    ABBREV_TAC `d = CARD(R:(A->real)->bool) + 2 * CARD(Cs:(A->real)->bool)` THEN
    ABBREV_TAC `nx = product R (\v:A->real. v x) *
        product Cs (\v. v x pow 2)` THEN
    ABBREV_TAC `p = product R (\v:A->real. &1 + t * v x) *
                    product Cs (\v. &1 + t * v x) pow 2` THEN
    ABBREV_TAC `sx = sum R (\v:A->real. v x) + sum Cs (\v. v x)` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= (p:real)` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&1 + (t:real) * (sx:real)` THEN
      ASM_SIMP_TAC[REAL_LE_ADDR; REAL_LE_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `nx <= inv(t0 pow d) * p` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      TRANS_TAC REAL_LE_TRANS `(t:real) pow d * (nx:real)`
          THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `(nx:real) * (a:real) <= nx * (b:real) ==> nx * a
                   <= b * nx`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MAX_LE] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `(&1:real) = &1 * &1`] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL; REAL_POS];
      TRANS_TAC REAL_LE_TRANS `inv((t0:real) pow d) * (p:real)`
          THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN
      ASM_REAL_ARITH_TAC]) in
  let IAM_WT_PLACES_BASIC = prove
   (`!k:A ring.
        number_field k
        ==> FINITE(real_infinite_places k) /\
            FINITE(complex_infinite_places k) /\
            (!v x. v IN real_infinite_places k ==> &0 <= v x) /\
            (!v x. v IN complex_infinite_places k ==> &0 <= v x) /\
            (!v x. v IN infinite_places k
                   ==> v x <= sum (real_infinite_places k) (\v. v x) +
                              sum (complex_infinite_places k) (\v. v x))`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `infinite_places(k:A ring)` THEN
      ASM_SIMP_TAC[FINITE_INFINITE_PLACES];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v (x:A). v IN infinite_places k ==> &0 <= v x` ASSUME_TAC
    THENL [REWRITE_TAC[RIGHT_FORALL_IMP_THM; infinite_places; FORALL_IN_IMAGE;
                        NORM_POS_LE];
           ALL_TAC] THEN
    SUBGOAL_THEN `(!v (x:A). v IN real_infinite_places k ==> &0 <= v x) /\
                  (!v (x:A). v IN complex_infinite_places k ==> &0 <= v x)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`v:A->real`; `y:A`] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`v:A->real`; `y:A`]) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= sum (real_infinite_places k) (\v:A->real. v x) /\
                  &0 <= sum (complex_infinite_places k) (\v:A->real. v x)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUM_POS_LE]; ALL_TAC] THEN
    ASM_CASES_TAC `(v:A->real) IN real_infinite_places k` THENL
     [MATCH_MP_TAC(REAL_ARITH `(a:real) <= (s:real) /\ &0 <= (t:real) ==> a
                   <= s + t`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL [`real_infinite_places(k:A ring)`;
        `\v:A->real. v x`; `v:A->real`] IAM_WT_MEMBER_LE_SUM)) THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `(v:A->real) IN complex_infinite_places k` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= (t:real) /\ &0 <= (s:real) ==> a
                   <= s + t`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL [`complex_infinite_places(k:A ring)`;
        `\v:A->real. v x`; `v:A->real`] IAM_WT_MEMBER_LE_SUM)) THEN
      ASM_SIMP_TAC[]]) in
  let IAM_WT_P_MONO = prove
   (`!(R:(A->real)->bool) Cs (x:A) t0 t.
        FINITE R /\ FINITE Cs /\ (!v. v IN R ==> &0 <= v x) /\
        (!v. v IN Cs ==> &0 <= v x) /\ &0 <= t0 /\ t0 <= t
        ==> product R (\v. &1 + t0 * v x) * product Cs (\v. &1 + t0 * v x) pow 2
            <= product R (\v. &1 + t * v x) *
               product Cs (\v. &1 + t * v x) pow 2`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS; REAL_LE_MUL];
      MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS; REAL_LE_MUL; REAL_LE_LADD;
                   REAL_LE_RMUL];
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS; REAL_LE_MUL];
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_POS_LE THEN
        ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS; REAL_LE_MUL];
        MATCH_MP_TAC PRODUCT_LE THEN
        ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS; REAL_LE_MUL; REAL_LE_LADD;
                     REAL_LE_RMUL]]]) in
  let IAM_WT_POINT_ALG = prove
   (`!D t0 t p0 p S n (u:num->real).
        &0 < D /\ &0 < t0 /\ t0 <= t /\ &1 <= D * S /\ &0 <= S /\
        &1 + t * S <= p /\ &1 + t0 * S <= p0 /\ p0 <= p /\
        (!i. i < n ==> &0 <= u i /\ u i <= D * S)
        ==> inv p <= D * inv t /\
            inv(p pow (2 * n)) <=
            product {i | i < n} (\i. inv((&1 + t0 / D * u i) pow 2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (t:real) /\ &0 <= (t0:real) * (S:real) /\ &0
        <= t * S` STRIP_ASSUME_TAC
    THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `inv D <= S` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `D:real` THEN
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i:num. i < n ==> &0 <= t0 / D * u i` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `inv((t:real) * inv (D:real))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV];
          TRANS_TAC REAL_LE_TRANS `(t:real) * (S:real)` THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
            ASM_REAL_ARITH_TAC]];
        REWRITE_TAC[REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `product {i:num | i < n} (\i. inv((&1 + t0 / D * u i) pow 2)) =
      inv(product {i:num | i < n} (\i. &1 + t0 / D * u i) pow 2)`
    SUBST1_TAC THENL
     [SIMP_TAC[PRODUCT_INV; IAM_WT_PRODUCT_POW; FINITE_NUMSEG_LT]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 < &1 + x`)
          THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM REAL_POW_POW] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`)
          THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `product {i:num | i < n} (\i. p0)`
        THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&1 + (t0:real) * (S:real)`
          THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_LE_LADD] THEN
      REWRITE_TAC[REAL_ARITH `(t0:real) / (D:real) * (u:real) = t0 *
                  (u / D)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `(u:num->real) i <= D * S` MP_TAC THENL
       [ASM_MESON_TAC[]; REAL_ARITH_TAC];
      SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]) in
  let IAM_WT_POINT = prove
   (`!(k:A ring) J n D (c:A->num->int) x t0 t.
        number_field k /\ &0 < D /\
        (!x M i. x IN J /\ (!v. v IN infinite_places k ==> v x <= M) /\ i < n
                 ==> abs(real_of_int(c x i)) <= D * M) /\
        (!x. x IN J /\ ~(x = ring_0 k) ==> ?i. i < n /\ ~(c x i = &0)) /\
        x IN J /\ ~(x = ring_0 k) /\ &0 < t0 /\ t0 <= t
        ==> inv(product (real_infinite_places k) (\v. &1 + t * v x) *
                product (complex_infinite_places k) (\v. &1 + t * v x) pow 2)
            <= D * inv t /\
            inv((product (real_infinite_places k) (\v. &1 + t * v x) *
                 product (complex_infinite_places k) (\v. &1 + t * v x) pow 2)
                pow (2 * n))
            <= product {i | i < n}
                 (\i. inv((&1 + t0 / D * abs(real_of_int(c x i))) pow 2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IAM_WT_PLACES_BASIC) THEN
    ABBREV_TAC `S = sum (real_infinite_places k) (\v:A->real. v x) +
                    sum (complex_infinite_places k) (\v. v x)` THEN
    SUBGOAL_THEN `!v. v IN infinite_places k ==> (v:A->real) x <= S`
    ASSUME_TAC THENL [EXPAND_TAC "S" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n ==> abs(real_of_int((c:A->num->int) x i)) <= D * S`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= (D:real) * (S:real)` ASSUME_TAC THENL
     [SUBGOAL_THEN `?i. i < n /\ ~((c:A->num->int) x i = &0)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `abs(real_of_int((c:A->num->int) x i))` THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(INT_ARITH `~((c:A->num->int) x i = &0) ==> &1 <= abs(c x i)`) THEN
      ASM_REWRITE_TAC[int_le; int_abs_th; int_of_num_th];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (S:real)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                   `complex_infinite_places(k:A ring)`; `x:A`; `t0:real`;
                   `t:real`] IAM_WT_P_MONO) THEN
    MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                   `complex_infinite_places(k:A ring)`; `x:A`; `t:real`]
           IAM_WT_P_LOWER) THEN
    MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                   `complex_infinite_places(k:A ring)`; `x:A`; `t0:real`]
           IAM_WT_P_LOWER) THEN
    SUBGOAL_THEN `&0 <= (t0:real) /\ &0 <= (t:real)` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC IAM_WT_POINT_ALG THEN
    MAP_EVERY EXISTS_TAC
     [`product (real_infinite_places k) (\v. &1 + t0 * (v:A->real) x) *
       product (complex_infinite_places k) (\v. &1 + t0 * v x) pow 2`;
      `S:real`] THEN
    ASM_SIMP_TAC[REAL_ABS_POS]) in
  let IAM_WT_FINAL_ALG = prove
   (`!m c0 P D t G kk N' n N.
        &1 <= m /\ m <= c0 * P /\ &1 <= c0 /\ &1 <= P /\ &0 < t /\
        inv P <= D * inv t /\ inv(P pow (2 * n)) <= G /\ kk + N' + 2 * n <= N
        ==> m pow kk * inv(P pow N)
            <= c0 pow kk * D pow N' * inv(t pow N') * G`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    SUBGOAL_THEN `&0 < (P:real)` ASSUME_TAC
        THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv P /\ inv P <= &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_INV; REAL_INV_LE_1]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `((c0:real) * (P:real)) pow kk * inv(P pow ((kk + N' + 2 * n) + e))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((c0:real) * (P:real)) pow kk * inv(P pow ((kk + N' + 2 * n) + e)) =
      c0 pow kk * (inv P pow N' * inv(P pow (2 * n)) * inv P pow e)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ADD_ASSOC; REAL_POW_ADD; REAL_POW_MUL; REAL_INV_MUL;
                  REAL_POW_INV] THEN
      MP_TAC(SPEC `(P:real) pow kk` REAL_MUL_RINV) THEN
      ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ] THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `c0 pow kk * D pow N' * inv(t pow N') * G =
      c0 pow kk * ((D * inv t) pow N' * G * &1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL; REAL_POW_INV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE;
                   REAL_POW_1_LE]]) in
  prove
   (`!(k:A ring) J kk N' t0.
        number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
        &0 < t0
        ==> ?N0. !N. N0 <= N
                 ==> ?C. !t s.
                       t0 <= t /\ FINITE s /\
                       s SUBSET {x | x IN J /\ ~(x = ring_0 k)}
                       ==> sum s
                            (\x. max (&1)
                                  (product (real_infinite_places k) (\v. v x) *
                                   product (complex_infinite_places k)
                                           (\v. v x pow 2)) pow kk *
                                 product (real_infinite_places k)
                                         (\v. inv((&1 + t * v x) pow N)) *
                                 product (complex_infinite_places k)
                                         (\v. inv((&1 + t * v x) pow (2 * N))))
                           <= C * inv(t pow N')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IAM_WT_PLACES_BASIC) THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`] IAM_WT_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `D:real`
      (X_CHOOSE_THEN `c:A->num->int` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `kk + N' + 2 * n` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    EXISTS_TAC
     `max (&1) (inv(t0 pow (CARD(real_infinite_places(k:A ring)) +
                            2 * CARD(complex_infinite_places k)))) pow kk *
      D pow N' * (&2 * (&1 + inv(t0 / D))) pow n` THEN
    MAP_EVERY X_GEN_TAC [`t:real`; `s:A->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (t:real)` ASSUME_TAC
        THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum s (\x:A. max (&1) (inv(t0 pow (CARD(real_infinite_places(k:A ring)) +
                                2 * CARD(complex_infinite_places k)))) pow kk *
                   D pow N' * inv(t pow N') *
                   product {i:num | i < n}
                    (\i. inv((&1 + t0 / D *
                              abs(real_of_int((c:A->num->int) x i)))
                                  pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN J /\ ~(x = ring_0 k)` STRIP_ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `n:num`; `D:real`;
                     `c:A->num->int`; `x:A`; `t0:real`; `t:real`]
             IAM_WT_POINT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                     `complex_infinite_places(k:A ring)`; `x:A`; `t0:real`;
                     `t:real`] IAM_WT_NORM_LE) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `&1 <= product (real_infinite_places k) (\v. &1 + t * (v:A->real) x) *
              product (complex_infinite_places k) (\v. &1 + t * v x) pow 2`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                       `complex_infinite_places(k:A ring)`; `x:A`; `t:real`]
               IAM_WT_P_LOWER) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (y:real) ==> &1 + y <= (p:real)
                     ==> &1 <= p`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_ADD; SUM_POS_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `product (real_infinite_places k)
                (\v. inv((&1 + t * (v:A->real) x) pow N)) *
        product (complex_infinite_places k)
                (\v. inv((&1 + t * v x) pow (2 * N))) =
        inv((product (real_infinite_places k) (\v. &1 + t * v x) *
             product (complex_infinite_places k) (\v. &1 + t * v x) pow 2)
            pow N)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[PRODUCT_INV; IAM_WT_PRODUCT_POW; REAL_POW_MUL;
                     REAL_POW_POW; REAL_INV_MUL];
        ALL_TAC] THEN
      MATCH_MP_TAC IAM_WT_FINAL_ALG THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`n:num`; `(t0:real) / (D:real)`; `s:A->bool`; `c:A->num->int`]
           IAM_WT_PRODUCT_SUM_BOUND) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN ASM_SMT_TAC[];
      DISCH_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) * (b:real) * (c:real) * (x:real)
                 <= a * b * c * (y:real)
                             ==> a * b * c * x <= (a * b * y) * c`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC);;

let INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM = prove
 (`!k:A ring.
        ring_isomorphism (infinite_adele_ring k,mixed_space_ring k)
                         (mixed_space_map k) /\
        homeomorphic_map (infinite_adele_topology k,mixed_space_topology k)
                         (mixed_space_map k)`,
  GEN_TAC THEN
  X_CHOOSE_THEN
   `G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`
    STRIP_ASSUME_TAC (SPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_ISOMORPHISM; RING_HOMOMORPHISM_MIXED_SPACE_MAP] THEN
       CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [MP_TAC(SPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
        SIMP_TAC[ring_homomorphism];
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_MESON_TAC[]];
      ASM_MESON_TAC[]];
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    EXISTS_TAC
     `G:((A->real)->real)#((A->real)->complex)->(A->complex)->complex` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SPACE_MAP;
        TOPSPACE_INFINITE_ADELE_MIXED_SPACE]]);;

(* ------------------------------------------------------------------------- *)
(* Infinite adeles and matrices over them, pointwise.                        *)
(* ------------------------------------------------------------------------- *)

let RESTRICTION_IN_INFINITE_ADELES = prove
 (`!(k:A ring) (f:(A->complex)->complex).
     RESTRICTION (complex_embeddings k) f IN
       ring_carrier(infinite_adele_ring k) <=>
     !s. s IN complex_embeddings k
         ==> f(RESTRICTION (ring_carrier k) (cnj o s)) = cnj(f s)`,
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  SIMP_TAC[RESTRICTION_DEFINED; COMPLEX_EMBEDDINGS_CNJ]);;

let INFINITE_ADELE_CNJ = prove
 (`!(k:A ring) z (s:A->complex).
     z IN ring_carrier(infinite_adele_ring k) /\ s IN complex_embeddings k
     ==> z(RESTRICTION (ring_carrier k) (cnj o s)) = cnj(z s)`,
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN MESON_TAC[]);;

let INFINITE_ADELE_EQ = prove
 (`!(k:A ring) z w.
     z IN ring_carrier(infinite_adele_ring k) /\
     w IN ring_carrier(infinite_adele_ring k) /\
     (!s. s IN complex_embeddings k ==> z s = w s)
     ==> z = w`,
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS]);;

let INFINITE_ADELE_RING_0_EVAL = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k ==> ring_0(infinite_adele_ring k) s = Cx(&0)`,
  SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION_DEFINED]);;

let RING_UNIT_INFINITE_ADELE = prove
 (`!(k:A ring) z.
     ring_unit (infinite_adele_ring k) z <=>
     z IN ring_carrier(infinite_adele_ring k) /\
     !s. s IN complex_embeddings k ==> ~(z s = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
  ASM_CASES_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `s:A->complex`) THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN CONV_TAC COMPLEX_RING;
    DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION (complex_embeddings k)
                 (\s:A->complex. inv((z:(A->complex)->complex) s))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
      ASM_SIMP_TAC[INFINITE_ADELE_CNJ; CNJ_INV];
      REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; COMPLEX_MUL_RINV]]]);;

let IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE = prove
 (`!(k:A ring) (m:((A->complex)->complex)^N^N).
     m IN group_carrier(general_linear_group(infinite_adele_ring k)) <=>
     ring_matrix (infinite_adele_ring k) m /\
     !s. s IN complex_embeddings k
         ==> ~(ring_matrix_det complex_ring (ring_matrix_map (\z. z s) m) =
               Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `ring_matrix (infinite_adele_ring k) (m:((A->complex)->complex)^N^N)` THEN
  ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE; RING_MATRIX_DET] THEN
  ASM_SIMP_TAC[ISPECL [`infinite_adele_ring (k:A ring)`; `complex_ring`]
                RING_MATRIX_DET_MAP; RING_HOMOMORPHISM_INFINITE_ADELE_EVAL]);;

let INFINITE_ADELE_MATRIX_EQ = prove
 (`!(k:A ring) (m1:((A->complex)->complex)^N^M) m2.
     ring_matrix (infinite_adele_ring k) m1 /\
     ring_matrix (infinite_adele_ring k) m2 /\
     (!s. s IN complex_embeddings k
          ==> ring_matrix_map (\z. z s) m1 = ring_matrix_map (\z. z s) m2)
     ==> m1 = m2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC INFINITE_ADELE_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:complex^N^M. m$i$j`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

let INFINITE_ADELE_MATRIX_LAMBDA_EVAL = prove
 (`!(m:((A->complex)->complex)^N^M) (s:A->complex).
     (lambda i j. (m$i$j) s):complex^N^M = ring_matrix_map (\z. z s) m`,
  REWRITE_TAC[ring_matrix_map]);;

let COMPLEX_RING_MATRIX_DET_MAT2 = prove
 (`!a b c d. ring_matrix_det complex_ring (ring_mat2 a b c d) =
             a * d - b * c`,
  SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; GSYM complex_sub]);;

let COMPLEX_ROW_ISOMETRY_MAT2 = prove
 (`!a b c d.
     complex_row_isometry (ring_mat2 a b c d) <=>
     norm(a * d - b * c) = &1 /\
     !x y. norm(x * a + y * c) pow 2 + norm(x * b + y * d) pow 2 =
           norm x pow 2 + norm y pow 2`,
  REWRITE_TAC[complex_row_isometry; RING_MAT2_COMPONENT;
      COMPLEX_RING_MATRIX_DET_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* The Iwasawa factorization at a point and over the infinite adeles.        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ROW_ISOMETRY_POLY = prove
 (`!x y p q.
     norm(x * --cnj q + y * p) pow 2 + norm(x * cnj p + y * q) pow 2 =
     (norm x pow 2 + norm y pow 2) * (norm p pow 2 + norm q pow 2)`,
  REWRITE_TAC[COMPLEX_SQNORM; complex_mul; complex_add; complex_neg; cnj;
              RE; IM] THEN
  CONV_TAC REAL_RING);;

let COMPLEX_ROW_ISOMETRY_ALG = prove
 (`!p q r x y.
     &0 < r /\ r pow 2 = norm p pow 2 + norm q pow 2
     ==> norm(x * (--cnj q / Cx r) + y * (p / Cx r)) pow 2 +
         norm(x * (cnj p / Cx r) + y * (q / Cx r)) pow 2 =
         norm x pow 2 + norm y pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `x * (--cnj q / Cx r) + y * (p / Cx r) = (x * --cnj q + y * p) / Cx r /\
    x * (cnj p / Cx r) + y * (q / Cx r) = (x * cnj p + y * q) / Cx r`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_POW_DIV] THEN
  MP_TAC(ISPECL [`x:complex`; `y:complex`; `p:complex`; `q:complex`]
         COMPLEX_ROW_ISOMETRY_POLY) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < (r:real) ==> abs r = r`] THEN
  UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD);;

let COMPLEX_IWASAWA_FIELD = prove
 (`!a b p q cp cq n.
     ~(n = Cx(&0)) /\ n * n = p * cp + q * cq /\ ~(a * q - b * p = Cx(&0))
     ==> (--(a * q - b * p) / n) * (--cq / n) +
         ((a * cp + b * cq) / n) * (p / n) = a /\
         (--(a * q - b * p) / n) * (cp / n) +
         ((a * cp + b * cq) / n) * (q / n) = b /\
         Cx(&0) * (--cq / n) + n * (p / n) = p /\
         Cx(&0) * (cp / n) + n * (q / n) = q /\
         (--cq / n) * (q / n) - (cp / n) * (p / n) = --Cx(&1) /\
         ~((--cq / n) * (q / n) - (cp / n) * (p / n) = Cx(&0)) /\
         ~((--(a * q - b * p) / n) * n -
           ((a * cp + b * cq) / n) * Cx(&0) = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let COMPLEX_NORM_SUMSQ_POS = prove
 (`!p q. ~(p = Cx(&0) /\ q = Cx(&0))
         ==> &0 < norm p pow 2 + norm q pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (x:real) /\ &0 <= y /\ ~(x + y = &0) ==> &0 < x + y`) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_SOS_EQ_0; COMPLEX_NORM_ZERO]);;

let COMPLEX_SQRT_NORM_SUMSQ = prove
 (`!p q. ~(p = Cx(&0) /\ q = Cx(&0))
         ==> &0 < sqrt(norm p pow 2 + norm q pow 2) /\
             sqrt(norm p pow 2 + norm q pow 2) pow 2 =
             norm p pow 2 + norm q pow 2 /\
             ~(Cx(sqrt(norm p pow 2 + norm q pow 2)) = Cx(&0)) /\
             Cx(sqrt(norm p pow 2 + norm q pow 2)) *
             Cx(sqrt(norm p pow 2 + norm q pow 2)) =
             p * cnj p + q * cnj q`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_NORM_SUMSQ_POS) THEN
  REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_ADD; GSYM CX_MUL;
              CX_INJ] THEN
  SPEC_TAC(`norm(p:complex) pow 2 + norm(q:complex) pow 2`,`r:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt r pow 2 = r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_POW_2] THEN ASM_REAL_ARITH_TAC);;

let INFINITE_ADELE_IWASAWA_ENTRIES = prove
 (`!(k:A ring) (a:(A->complex)->complex) b p q.
     a IN ring_carrier(infinite_adele_ring k) /\
     b IN ring_carrier(infinite_adele_ring k) /\
     p IN ring_carrier(infinite_adele_ring k) /\
     q IN ring_carrier(infinite_adele_ring k)
     ==> RESTRICTION (complex_embeddings k)
          (\s. --(a s * q s - b s * p s) /
               Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2)))
         IN ring_carrier(infinite_adele_ring k) /\
         RESTRICTION (complex_embeddings k)
          (\s. (a s * cnj(p s) + b s * cnj(q s)) /
               Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2)))
         IN ring_carrier(infinite_adele_ring k) /\
         RESTRICTION (complex_embeddings k)
          (\s. Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2)))
         IN ring_carrier(infinite_adele_ring k) /\
         RESTRICTION (complex_embeddings k)
          (\s. --cnj(q s) / Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2)))
         IN ring_carrier(infinite_adele_ring k) /\
         RESTRICTION (complex_embeddings k)
          (\s. cnj(p s) / Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2)))
         IN ring_carrier(infinite_adele_ring k) /\
         RESTRICTION (complex_embeddings k)
          (\s. p s / Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2)))
         IN ring_carrier(infinite_adele_ring k) /\
         RESTRICTION (complex_embeddings k)
          (\s. q s / Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2)))
         IN ring_carrier(infinite_adele_ring k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INFINITE_ADELE_CNJ; COMPLEX_NORM_CNJ; CNJ_CNJ; CNJ_DIV; CNJ_NEG;
               CNJ_CX; CNJ_MUL; CNJ_ADD; CNJ_SUB]);;

let infinite_adele_iwasawa_bm =
 `ring_mat2
   (RESTRICTION (complex_embeddings (k:A ring))
     (\s. --((a:(A->complex)->complex) s * (q:(A->complex)->complex) s -
             (b:(A->complex)->complex) s * (p:(A->complex)->complex) s) /
          Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2))))
   (RESTRICTION (complex_embeddings k)
     (\s. (a s * cnj(p s) + b s * cnj(q s)) /
          Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2))))
   (ring_0(infinite_adele_ring k))
   (RESTRICTION (complex_embeddings k)
     (\s. Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2))))`;;

let infinite_adele_iwasawa_cm =
 `ring_mat2
   (RESTRICTION (complex_embeddings (k:A ring))
     (\s. --cnj((q:(A->complex)->complex) s) /
          Cx(sqrt(norm((p:(A->complex)->complex) s) pow 2 +
                  norm(q s) pow 2))))
   (RESTRICTION (complex_embeddings k)
     (\s. cnj(p s) / Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2))))
   (RESTRICTION (complex_embeddings k)
     (\s. p s / Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2))))
   (RESTRICTION (complex_embeddings k)
     (\s. q s / Cx(sqrt(norm(p s) pow 2 + norm(q s) pow 2))))`;;

let COMPLEX_NEG_ONE_NZ = prove
 (`~(--Cx(&1) = Cx(&0))`,
  REWRITE_TAC[COMPLEX_NEG_EQ_0; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

let COMPLEX_IWASAWA_MAT2 = prove
 (`!a b p q n.
     ~(a * q - b * p = Cx(&0)) /\
     n = Cx(sqrt(norm p pow 2 + norm q pow 2))
     ==> ring_mat2 a b p q =
         ring_matrix_mul complex_ring
          (ring_mat2 (--(a * q - b * p) / n) ((a * cnj p + b * cnj q) / n)
                     (Cx(&0)) n)
          (ring_mat2 (--cnj q / n) (cnj p / n) (p / n) (q / n)) /\
         ~(ring_matrix_det complex_ring
            (ring_mat2 (--(a * q - b * p) / n) ((a * cnj p + b * cnj q) / n)
                       (Cx(&0)) n) = Cx(&0)) /\
         ~(ring_matrix_det complex_ring
            (ring_mat2 (--cnj q / n) (cnj p / n) (p / n) (q / n)) =
           Cx(&0)) /\
         complex_row_isometry
          (ring_mat2 (--cnj q / n) (cnj p / n) (p / n) (q / n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:complex) = Cx(&0) /\ (q:complex) = Cx(&0))`
  ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `~((a:complex) * q - b * p = Cx(&0))` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SQRT_NORM_SUMSQ) THEN
  MP_TAC(ISPECL [`a:complex`; `b:complex`; `p:complex`; `q:complex`;
                 `cnj p`; `cnj q`; `n:complex`] COMPLEX_IWASAWA_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
               RING_MAT2_EQ; COMPLEX_RING_MATRIX_DET_MAT2;
                   COMPLEX_ROW_ISOMETRY_MAT2;
               COMPLEX_ROW_ISOMETRY_ALG; NORM_NEG; COMPLEX_NORM_CX;
                   REAL_ABS_NUM;
               COMPLEX_NEG_ONE_NZ]);;

let infinite_adele_point_tac =
  MP_TAC(ISPECL
   [`(a:(A->complex)->complex) s`; `(b:(A->complex)->complex) s`;
    `(p:(A->complex)->complex) s`; `(q:(A->complex)->complex) s`;
    `Cx(sqrt(norm((p:(A->complex)->complex) s) pow 2 +
             norm((q:(A->complex)->complex) s) pow 2))`]
   COMPLEX_IWASAWA_MAT2) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];;

let infinite_adele_eval_tac =
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; INFINITE_ADELE_RING_0_EVAL] THEN
      infinite_adele_point_tac;;

let INFINITE_ADELE_GL2_IWASAWA_MAT2 = prove
 (`!(k:A ring) (a:(A->complex)->complex) b p q.
     ring_mat2 a b p q IN
       group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ?bm cm:((A->complex)->complex)^2^2.
           bm IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
           bm$2$1 = ring_0(infinite_adele_ring k) /\
           cm IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
           (!s. s IN complex_embeddings k
                ==> complex_row_isometry (ring_matrix_map (\z. z s) cm)) /\
           ring_mat2 a b p q = ring_matrix_mul (infinite_adele_ring k) bm cm`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE; RING_MATRIX_MAT2;
      RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  BETA_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(A->complex)->complex`;
                 `b:(A->complex)->complex`; `p:(A->complex)->complex`;
                 `q:(A->complex)->complex`] INFINITE_ADELE_IWASAWA_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [infinite_adele_iwasawa_bm; infinite_adele_iwasawa_cm]
      THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT; RING_0;
                  RING_MATRIX_MAP_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [infinite_adele_eval_tac; infinite_adele_eval_tac; infinite_adele_eval_tac;
    MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_MATRIX_MUL] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ISPECL [`infinite_adele_ring (k:A ring)`; `complex_ring`]
                  RING_MATRIX_MAP_MUL; RING_HOMOMORPHISM_INFINITE_ADELE_EVAL;
                      RING_MATRIX_MAT2;
                 RING_0] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; INFINITE_ADELE_RING_0_EVAL] THEN
        infinite_adele_point_tac]);;

let INFINITE_ADELE_GL2_IWASAWA_FACTOR = prove
 (`!(k:A ring) (g:((A->complex)->complex)^2^2).
     g IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ?(b:((A->complex)->complex)^2^2) (c:((A->complex)->complex)^2^2).
           b IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
           b$2$1 = ring_0(infinite_adele_ring k) /\
           c IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
           (!s. s IN complex_embeddings k
                ==> complex_row_isometry (lambda i j. (c$i$j) s)) /\
           g = ring_matrix_mul (infinite_adele_ring k) b c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(g:((A->complex)->complex)^2^2)$1$1`;
                 `(g:((A->complex)->complex)^2^2)$1$2`;
                 `(g:((A->complex)->complex)^2^2)$2$1`;
                 `(g:((A->complex)->complex)^2^2)$2$2`]
         INFINITE_ADELE_GL2_IWASAWA_MAT2) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND; INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bm:((A->complex)->complex)^2^2`
   (X_CHOOSE_THEN `cm:((A->complex)->complex)^2^2` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`bm:((A->complex)->complex)^2^2`;
                        `cm:((A->complex)->complex)^2^2`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Row isometries: bounds, continuity and closedness.                        *)
(* ------------------------------------------------------------------------- *)

let REAL_POW2_SUM_EQ_1_LE = prove
 (`!x y:real. &0 <= x /\ &0 <= y /\ x pow 2 + y pow 2 = &1
         ==> x <= &1 /\ y <= &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` ABS_SQUARE_LE_1) THEN
  MP_TAC(SPEC `y:real` ABS_SQUARE_LE_1) THEN
  MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
  ASM_REAL_ARITH_TAC);;

let COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS = prove
 (`!a b c d. complex_row_isometry (ring_mat2 a b c d)
             ==> norm a <= &1 /\ norm b <= &1 /\ norm c <= &1 /\
                 norm d <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`Cx(&1)`; `Cx(&0)`] (CONJUNCT2 th)) THEN
    MP_TAC(SPECL [`Cx(&0)`; `Cx(&1)`] (CONJUNCT2 th))) THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID; COMPLEX_ADD_LID;
              COMPLEX_ADD_RID; COMPLEX_NORM_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[REAL_POW2_SUM_EQ_1_LE; NORM_POS_LE]);;

let COMPLEX_ROW_ISOMETRY_DET_INV = prove
 (`!a b c d. complex_row_isometry (ring_mat2 a b c d)
             ==> inv(a * d - b * c) = cnj(a * d - b * c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`a * d - b * c:complex`,`z:complex`) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_INV_CNJ] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_DIV_1]);;

let INFINITE_ADELE_EXTENSIONAL = prove
 (`!(k:A ring) z.
     z IN ring_carrier(infinite_adele_ring k)
     ==> z IN EXTENSIONAL(complex_embeddings k)`,
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product] THEN
  MESON_TAC[IN]);;

let CONTINUOUS_MAP_INTO_INFINITE_ADELES = prove
 (`!(tp:B topology) (k:A ring) f.
     continuous_map (tp,infinite_adele_topology k) f <=>
     (!x. x IN topspace tp
          ==> f x IN ring_carrier(infinite_adele_ring k)) /\
     (!s. s IN complex_embeddings k
          ==> continuous_map (tp,euclidean) (\x. f x s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[infinite_adele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
              CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
  BETA_TAC THEN SMT_TAC[INFINITE_ADELE_EXTENSIONAL]);;

let INFINITE_ADELE_RING_INV_EVAL = prove
 (`!(k:A ring) u (s:A->complex).
     ring_unit (infinite_adele_ring k) u /\ s IN complex_embeddings k
     ==> ring_inv (infinite_adele_ring k) u s = inv(u s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`; `complex_ring`;
                 `\z:(A->complex)->complex. z s`] RING_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
  DISCH_THEN(MP_TAC o SPEC `u:(A->complex)->complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_INV]);;

let CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN = prove
 (`!(tp:B topology) f g.
     continuous_map (tp,euclidean) f /\ continuous_map (tp,euclidean) g
     ==> continuous_map (tp,euclidean) (\x. f x * g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC TOPOLOGICAL_RING_COMPLEX_RING THEN
  REWRITE_TAC[topological_ring; COMPLEX_RING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `euclidean:complex topology`;
                 `tp:B topology`; `f:B->complex`; `g:B->complex`]
         CONTINUOUS_MAP_RING_MUL_PAIRED) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]);;

let CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN = prove
 (`!(tp:B topology) (f:B->complex).
     continuous_map (tp,euclidean) f
     ==> continuous_map (tp,euclidean) (\x. --(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tp:B topology`; `\x:B. Cx(&0)`; `f:B->complex`]
         CONTINUOUS_MAP_VECTOR_SUB) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_VECTOR_CONST; COMPLEX_SUB_LZERO]);;

let CONTINUOUS_MAP_INFINITE_ADELE_COMPONENT = prove
 (`!(tp:B topology) (k:A ring) (a:B->(A->complex)->complex) s.
     continuous_map (tp,infinite_adele_topology k) a /\
     s IN complex_embeddings k
     ==> continuous_map (tp,euclidean) (\x. a x s)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      REWRITE_RULE[CONTINUOUS_MAP_INTO_INFINITE_ADELES]) THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[]);;

let CONTINUOUS_MAP_PROD_PROD_PROJECTIONS = prove
 (`!(t1:B topology) (t2:C topology) (t3:D topology) (t4:E topology).
     continuous_map
      (prod_topology (prod_topology t1 t2) (prod_topology t3 t4),t1)
      (\p. FST(FST p)) /\
     continuous_map
      (prod_topology (prod_topology t1 t2) (prod_topology t3 t4),t2)
      (\p. SND(FST p)) /\
     continuous_map
      (prod_topology (prod_topology t1 t2) (prod_topology t3 t4),t3)
      (\p. FST(SND p)) /\
     continuous_map
      (prod_topology (prod_topology t1 t2) (prod_topology t3 t4),t4)
      (\p. SND(SND p))`,
  REWRITE_TAC[CONTINUOUS_MAP_OF_FST; CONTINUOUS_MAP_OF_SND;
              CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]);;

let infinite_adele_cont_tac =
  REPEAT(FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_REAL_CONST;
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_VECTOR_CONST;
    CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD;
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
    MATCH_MP_TAC CONTINUOUS_MAP_NORM;
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD;
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB;
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN;
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN;
    MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN]);;

let CLOSED_IN_REAL_EQUATION_FAMILY = prove
 (`!(tp:B topology) (t:C->bool) (f1:C->B->real) g1
    (f2:C->complex->complex->B->real) g2.
     (!i. i IN t
          ==> continuous_map (tp,euclideanreal) (f1 i) /\
              continuous_map (tp,euclideanreal) (g1 i)) /\
     (!i u v. i IN t
              ==> continuous_map (tp,euclideanreal) (f2 i u v) /\
                  continuous_map (tp,euclideanreal) (g2 i u v))
     ==> closed_in tp
          {x | x IN topspace tp /\
               !i. i IN t ==> f1 i x = g1 i x /\
                              !u v. f2 i u v x = g2 i u v x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN topspace tp /\
         !i. i IN t ==> (f1:C->B->real) i x = g1 i x /\
                        !u v. (f2:C->complex->complex->B->real) i u v x =
                              g2 i u v x} =
    INTERS(topspace tp INSERT
           ({{x | x IN topspace tp /\ f1 i x = g1 i x} | i IN t} UNION
            {{x | x IN topspace tp /\ f2 i u v x = g2 i u v x} |
             i IN t /\ u IN (:complex) /\ v IN (:complex)}))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_INSERT; INTERS_UNION; INTERS_GSPEC;
                IN_INTER; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
    MATCH_MP_TAC CLOSED_IN_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_UNION;
                FORALL_IN_GSPEC; CLOSED_IN_TOPSPACE; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAPS_EQ THEN
    EXISTS_TAC `euclideanreal` THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL; ETA_AX]]);;

let INFINITE_ADELE_EVAL_CLAUSES = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k
     ==> (!x y. x IN ring_carrier(infinite_adele_ring k) /\
                y IN ring_carrier(infinite_adele_ring k)
                ==> ring_mul (infinite_adele_ring k) x y s = x s * y s /\
                    ring_sub (infinite_adele_ring k) x y s = x s - y s) /\
         (!x. x IN ring_carrier(infinite_adele_ring k)
              ==> ring_neg (infinite_adele_ring k) x s = --(x s))`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP
      RING_HOMOMORPHISM_INFINITE_ADELE_EVAL) THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUB; COMPLEX_RING_CLAUSES]);;

let COMPLEX_ROW_ISOMETRY_DET_NZ = prove
 (`!a b c d. complex_row_isometry (ring_mat2 a b c d)
             ==> ~(a * d - b * c = Cx(&0))`,
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  MESON_TAC[COMPLEX_NORM_0; REAL_ARITH `~((&1:real) = &0)`]);;

let INFINITE_ADELE_RING_MATRIX_INV_MAT2_EVAL = prove
 (`!(k:A ring) a b c d.
     a IN ring_carrier(infinite_adele_ring k) /\
     b IN ring_carrier(infinite_adele_ring k) /\
     c IN ring_carrier(infinite_adele_ring k) /\
     d IN ring_carrier(infinite_adele_ring k) /\
     (!s. s IN complex_embeddings k
          ==> complex_row_isometry (ring_mat2 (a s) (b s) (c s) (d s)))
     ==> ring_mat2 a b c d IN
           group_carrier(general_linear_group(infinite_adele_ring k)) /\
         (ring_matrix_inv (infinite_adele_ring k) (ring_mat2 a b c d))$1$1
           IN ring_carrier(infinite_adele_ring k) /\
         (ring_matrix_inv (infinite_adele_ring k) (ring_mat2 a b c d))$1$2
           IN ring_carrier(infinite_adele_ring k) /\
         (ring_matrix_inv (infinite_adele_ring k) (ring_mat2 a b c d))$2$1
           IN ring_carrier(infinite_adele_ring k) /\
         (ring_matrix_inv (infinite_adele_ring k) (ring_mat2 a b c d))$2$2
           IN ring_carrier(infinite_adele_ring k) /\
         (!s. s IN complex_embeddings k
              ==> ((ring_matrix_inv (infinite_adele_ring k)
                    (ring_mat2 a b c d))$1$1) s =
                  cnj(a s * d s - b s * c s) * d s /\
                  ((ring_matrix_inv (infinite_adele_ring k)
                    (ring_mat2 a b c d))$1$2) s =
                  cnj(a s * d s - b s * c s) * --(b s) /\
                  ((ring_matrix_inv (infinite_adele_ring k)
                    (ring_mat2 a b c d))$2$1) s =
                  cnj(a s * d s - b s * c s) * --(c s) /\
                  ((ring_matrix_inv (infinite_adele_ring k)
                    (ring_mat2 a b c d))$2$2) s =
                  cnj(a s * d s - b s * c s) * a s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `dz = ring_sub (infinite_adele_ring (k:A ring))
          (ring_mul (infinite_adele_ring k) a d)
          (ring_mul (infinite_adele_ring k) b c)` THEN
  SUBGOAL_THEN
   `(dz:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "dz" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings (k:A ring)
        ==> (dz:(A->complex)->complex) s = a s * d s - b s * c s`
  ASSUME_TAC THENL
   [EXPAND_TAC "dz" THEN ASM_SIMP_TAC[INFINITE_ADELE_EVAL_CLAUSES; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (infinite_adele_ring (k:A ring)) dz` ASSUME_TAC
  THENL
   [ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE] THEN
       ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_DET_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings (k:A ring)
        ==> ring_inv (infinite_adele_ring k) dz s =
            cnj(a s * d s - b s * c s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_RING_INV_EVAL; COMPLEX_ROW_ISOMETRY_DET_INV];
       ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (infinite_adele_ring (k:A ring)) dz IN
    ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MATRIX_INV_MAT2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_MUL; RING_NEG; INFINITE_ADELE_EVAL_CLAUSES]);;

let CONTINUOUS_MAP_INTO_INFINITE_ADELES_EQ = prove
 (`!(tp:B topology) (k:A ring) (f:B->(A->complex)->complex)
    (h:(A->complex)->B->complex).
     (!x. x IN topspace tp ==> f x IN ring_carrier(infinite_adele_ring k)) /\
     (!s. s IN complex_embeddings k ==> continuous_map (tp,euclidean) (h s)) /\
     (!x s. x IN topspace tp /\ s IN complex_embeddings k ==> f x s = h s x)
     ==> continuous_map (tp,infinite_adele_topology k) f`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES]
      THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `(h:(A->complex)->B->complex) s` THEN
  ASM_SIMP_TAC[]);;

let infinite_adele_inv_entry_tac h =
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_INFINITE_ADELES_EQ THEN EXISTS_TAC h THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`tp:B topology`; `k:A ring`; t; `s:A->complex`]
             CONTINUOUS_MAP_INFINITE_ADELE_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC)
     [`a:B->(A->complex)->complex`; `b:B->(A->complex)->complex`;
      `c:B->(A->complex)->complex`; `d:B->(A->complex)->complex`] THEN
    infinite_adele_cont_tac;
    ASM_SIMP_TAC[]];;

let CONTINUOUS_MAP_MAT2_INFINITE_ADELE_GL = prove
 (`!(tp:B topology) (k:A ring) (a:B->(A->complex)->complex) b c d.
     continuous_map (tp,infinite_adele_topology k) a /\
     continuous_map (tp,infinite_adele_topology k) b /\
     continuous_map (tp,infinite_adele_topology k) c /\
     continuous_map (tp,infinite_adele_topology k) d /\
     (!x s. x IN topspace tp /\ s IN complex_embeddings k
            ==> complex_row_isometry
                 (ring_mat2 (a x s) (b x s) (c x s) (d x s)))
     ==> continuous_map
          (tp,general_linear_topology (infinite_adele_ring k)
                                      (infinite_adele_topology k))
          (\x. ring_mat2 (a x) (b x) (c x) (d x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN topspace tp
        ==> (a:B->(A->complex)->complex) x IN
              ring_carrier(infinite_adele_ring k) /\
            (b:B->(A->complex)->complex) x IN
              ring_carrier(infinite_adele_ring k) /\
            (c:B->(A->complex)->complex) x IN
              ring_carrier(infinite_adele_ring k) /\
            (d:B->(A->complex)->complex) x IN
              ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CONTINUOUS_MAP_INTO_INFINITE_ADELES]) THEN
       ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(GEN `x:B` (DISCH `(x:B) IN topspace tp` (ISPECL
   [`k:A ring`; `(a:B->(A->complex)->complex) x`;
    `(b:B->(A->complex)->complex) x`; `(c:B->(A->complex)->complex) x`;
    `(d:B->(A->complex)->complex) x`]
        INFINITE_ADELE_RING_MATRIX_INV_MAT2_EVAL))) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `continuous_map (tp,infinite_adele_topology k)
     (\x:B. (ring_matrix_inv (infinite_adele_ring (k:A ring))
             (ring_mat2 ((a:B->(A->complex)->complex) x) (b x) (c x)
                        (d x)))$1$1)`
  ASSUME_TAC THENL
   [infinite_adele_inv_entry_tac
     `\(s:A->complex) (x:B). cnj(a x s * d x s - b x s * c x s) * d x s`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (tp,infinite_adele_topology k)
     (\x:B. (ring_matrix_inv (infinite_adele_ring (k:A ring))
             (ring_mat2 ((a:B->(A->complex)->complex) x) (b x) (c x)
                        (d x)))$1$2)`
  ASSUME_TAC THENL
   [infinite_adele_inv_entry_tac
     `\(s:A->complex) (x:B).
        cnj(a x s * d x s - b x s * c x s) * --(b x s)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (tp,infinite_adele_topology k)
     (\x:B. (ring_matrix_inv (infinite_adele_ring (k:A ring))
             (ring_mat2 ((a:B->(A->complex)->complex) x) (b x) (c x)
                        (d x)))$2$1)`
  ASSUME_TAC THENL
   [infinite_adele_inv_entry_tac
     `\(s:A->complex) (x:B).
        cnj(a x s * d x s - b x s * c x s) * --(c x s)`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (tp,infinite_adele_topology k)
     (\x:B. (ring_matrix_inv (infinite_adele_ring (k:A ring))
             (ring_mat2 ((a:B->(A->complex)->complex) x) (b x) (c x)
                        (d x)))$2$2)`
  ASSUME_TAC THENL
   [infinite_adele_inv_entry_tac
     `\(s:A->complex) (x:B). cnj(a x s * d x s - b x s * c x s) * a x s`;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tp:B topology`; `infinite_adele_ring (k:A ring)`;
    `infinite_adele_topology (k:A ring)`;
    `\x:B. ring_mat2 ((a:B->(A->complex)->complex) x) (b x) (c x) (d x)`]
   CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
  REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN DISCH_THEN SUBST1_TAC
      THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT; ETA_AX] THEN
  ASM_SIMP_TAC[]);;

let CLOSED_IN_INFINITE_ADELE_ROW_ISOMETRY = prove
 (`!(tp:B topology) (k:A ring) (a:B->(A->complex)->complex) b c d.
     continuous_map (tp,infinite_adele_topology k) a /\
     continuous_map (tp,infinite_adele_topology k) b /\
     continuous_map (tp,infinite_adele_topology k) c /\
     continuous_map (tp,infinite_adele_topology k) d
     ==> closed_in tp
          {x | x IN topspace tp /\
               !s. s IN complex_embeddings k
                   ==> complex_row_isometry
                        (ring_mat2 (a x s) (b x s) (c x s) (d x s))}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  MATCH_MP_TAC CLOSED_IN_REAL_EQUATION_FAMILY THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`tp:B topology`; `k:A ring`; t; `s:A->complex`]
           CONTINUOUS_MAP_INFINITE_ADELE_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`a:B->(A->complex)->complex`; `b:B->(A->complex)->complex`;
    `c:B->(A->complex)->complex`; `d:B->(A->complex)->complex`] THEN
  infinite_adele_cont_tac);;

let INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2 = prove
 (`!(m:((A->complex)->complex)^2^2) (s:A->complex).
     ring_matrix_map (\z. z s) m =
     ring_mat2 ((m$1$1) s) ((m$1$2) s) ((m$2$1) s) ((m$2$2) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2]);;

let infinite_adele_iso_tq =
  `prod_topology
    (prod_topology (infinite_adele_topology (k:A ring))
                   (infinite_adele_topology k))
    (prod_topology (infinite_adele_topology k)
                   (infinite_adele_topology k))`;;

let infinite_adele_iso_bx =
  `{z:(A->complex)->complex |
      z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
      !g. g IN complex_embeddings k ==> norm(z g) <= &1}`;;

let infinite_adele_iso_bx4 =
  let crs s t = mk_icomb(mk_icomb(mk_const("CROSS",[]),s),t) in
  crs (crs infinite_adele_iso_bx infinite_adele_iso_bx) (crs
      infinite_adele_iso_bx infinite_adele_iso_bx);;

let COMPACT_IN_INFINITE_ADELE_ISOMETRY_ENTRIES = prove
 (`!k:A ring.
     compact_in
      (prod_topology
        (prod_topology (infinite_adele_topology k)
                       (infinite_adele_topology k))
        (prod_topology (infinite_adele_topology k)
                       (infinite_adele_topology k)))
      {p | p IN topspace
              (prod_topology
                (prod_topology (infinite_adele_topology k)
                               (infinite_adele_topology k))
                (prod_topology (infinite_adele_topology k)
                               (infinite_adele_topology k))) /\
           !s. s IN complex_embeddings k
               ==> complex_row_isometry
                    (ring_mat2 (FST(FST p) s) (SND(FST p) s)
                               (FST(SND p) s) (SND(SND p) s))}`,
  GEN_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC infinite_adele_iso_bx4 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_INFINITE_ADELE_BOX];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; FST; SND;
                TOPSPACE_PROD_TOPOLOGY; TOPSPACE_INFINITE_ADELE_MIXED_SPACE]
                    THEN
    MESON_TAC[COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS];
    MATCH_MP_TAC CLOSED_IN_INFINITE_ADELE_ROW_ISOMETRY THEN REWRITE_TAC[ETA_AX;
        CONTINUOUS_MAP_PROD_PROD_PROJECTIONS]]);;

let INFINITE_ADELE_ISOMETRY_SET_IMAGE = prove
 (`!k:A ring.
     {m:((A->complex)->complex)^2^2 |
        m IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        !s. s IN complex_embeddings k
            ==> complex_row_isometry (ring_matrix_map (\z. z s) m)} =
     IMAGE (\p. ring_mat2 (FST(FST p)) (SND(FST p)) (FST(SND p))
                          (SND(SND p)))
      {p | p IN topspace
              (prod_topology
                (prod_topology (infinite_adele_topology k)
                               (infinite_adele_topology k))
                (prod_topology (infinite_adele_topology k)
                               (infinite_adele_topology k))) /\
           !s. s IN complex_embeddings k
               ==> complex_row_isometry
                    (ring_mat2 (FST(FST p) s) (SND(FST p) s)
                               (FST(SND p) s) (SND(SND p) s))}`,
  GEN_TAC THEN REWRITE_TAC[INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; FST; SND;
              TOPSPACE_PROD_TOPOLOGY; IN_CROSS;
                  TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
  X_GEN_TAC `m:((A->complex)->complex)^2^2` THEN EQ_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`(m:((A->complex)->complex)^2^2)$1$1`;
      `(m:((A->complex)->complex)^2^2)$1$2`;
      `(m:((A->complex)->complex)^2^2)$2$1`;
      `(m:((A->complex)->complex)^2^2)$2$2`] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [RING_MAT2_EXPAND]) THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND];
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING_MATRIX_INV_MAT2_EVAL]]);;

let COMPACT_IN_INFINITE_ADELE_GL2_ISOMETRY = prove
 (`!k:A ring.
     compact_in
      (general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k))
      {c:((A->complex)->complex)^2^2 |
         c IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
         !s. s IN complex_embeddings k
             ==> complex_row_isometry (lambda i j. (c$i$j) s)}`,
  GEN_TAC THEN REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL;
      INFINITE_ADELE_ISOMETRY_SET_IMAGE] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  (fun (asl,w) ->
     let kq = rand(lhand(snd(dest_exists w))) in
     EXISTS_TAC (mk_icomb(mk_icomb(mk_const("subtopology",[]),
         infinite_adele_iso_tq), kq))
      (asl,w)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL;
       COMPACT_IN_INFINITE_ADELE_ISOMETRY_ENTRIES];
    MATCH_MP_TAC CONTINUOUS_MAP_MAT2_INFINITE_ADELE_GL THEN BETA_TAC THEN
    SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
        CONTINUOUS_MAP_PROD_PROD_PROJECTIONS] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

let INFINITE_ADELE_GL2_IWASAWA = prove
 (`!k:A ring.
     number_field k
     ==> (!g:((A->complex)->complex)^2^2.
            g IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> ?(b:((A->complex)->complex)^2^2)
                 (c:((A->complex)->complex)^2^2).
                   b IN group_carrier
                         (general_linear_group(infinite_adele_ring k)) /\
                   b$2$1 = ring_0(infinite_adele_ring k) /\
                   c IN group_carrier
                         (general_linear_group(infinite_adele_ring k)) /\
                   (!s. s IN complex_embeddings k
                        ==> complex_row_isometry (lambda i j. (c$i$j) s)) /\
                   g = ring_matrix_mul (infinite_adele_ring k) b c) /\
         compact_in
          (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k))
          {c:((A->complex)->complex)^2^2 |
             c IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
             !s. s IN complex_embeddings k
                 ==> complex_row_isometry (lambda i j. (c$i$j) s)}`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC INFINITE_ADELE_GL2_IWASAWA_FACTOR;
    MATCH_ACCEPT_TAC COMPACT_IN_INFINITE_ADELE_GL2_ISOMETRY]);;
