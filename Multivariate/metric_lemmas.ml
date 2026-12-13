(* ========================================================================= *)
(* Lemmas on topological spaces: paths, images of compact sets, final        *)
(* topologies, chains of irreducible closed sets and closures of points that *)
(* the proofs of this repository use beside Multivariate/metric.ml.          *)
(* ========================================================================= *)

needs "Multivariate/metric.ml";;

let PATH_IN_LOCALLY_IN_OPEN = prove
 (`!(tp:A topology) (gam:real->A).
     path_in tp gam
     ==> (!t. t IN real_interval[&0,&1] ==> gam t IN topspace tp) /\
         (!u t0. open_in tp u /\ t0 IN real_interval[&0,&1] /\ gam t0 IN u
                 ==> ?d. &0 < d /\
                         !t. t IN real_interval[&0,&1] /\ abs(t - t0) < d
                             ==> gam t IN u)`,
  REWRITE_TAC[path_in; GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC;
              GSYM MTOPOLOGY_SUBMETRIC; CONTINUOUS_MAP_FROM_METRIC] THEN
  REWRITE_TAC[SUBMETRIC; REAL_EUCLIDEAN_METRIC; INTER_UNIV; SUBSET;
              FORALL_IN_IMAGE] THEN
  MESON_TAC[REAL_ABS_SUB]);;

let BOREL_IN_UNIONS_IMAGE_COMPACT_IN = prove
 (`!(top1:A topology) (top2:B topology) (f:A->B) (c:num->A->bool).
        hausdorff_space top2 /\ continuous_map (top1,top2) f /\
        (!m. compact_in top1 (c m))
        ==> borel_in top2 (UNIONS {IMAGE f (c m) | m IN (:num)})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_UNIONS THEN
  REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV] THEN
  SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN
  X_GEN_TAC `m:num` THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
  MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top1:A topology` THEN
  ASM_REWRITE_TAC[]);;

let OPEN_IN_TOPSPACE_FINAL_TOPOLOGY = prove
 (`!(Q:K->bool) (top:K->(C)topology) (f:K->C->A) (u:A->bool).
      (!k x. Q k /\ x IN topspace (top k) ==> f k x IN u)
      ==> (!s. open_in
                (topology {s | s SUBSET u /\
                               !k. Q k
                                   ==> open_in (top k)
                                        {x | x IN topspace (top k) /\
                                             f k x IN s}}) s <=>
               s SUBSET u /\
               !k. Q k
                   ==> open_in (top k)
                        {x | x IN topspace (top k) /\ f k x IN s}) /\
          topspace
           (topology {s | s SUBSET u /\
                          !k. Q k
                              ==> open_in (top k)
                                   {x | x IN topspace (top k) /\
                                        f k x IN s}}) = u`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hm") THEN
  ABBREV_TAC
   `L = {s | s SUBSET (u:A->bool) /\
             !k:K. Q k
                   ==> open_in ((top:K->(C)topology) k)
                        {x | x IN topspace (top k) /\ (f:K->C->A) k x IN s}}`
  THEN
  SUBGOAL_THEN
   `!s. open_in (topology L) s <=>
        s SUBSET (u:A->bool) /\
        !k:K. Q k
              ==> open_in ((top:K->(C)topology) k)
                   {x | x IN topspace (top k) /\ (f:K->C->A) k x IN s}`
  (LABEL_TAC "op") THENL
   [SUBGOAL_THEN `istopology (L:(A->bool)->bool)` MP_TAC THENL
     [EXPAND_TAC "L" THEN
      REWRITE_TAC[istopology; IN_ELIM_THM; EMPTY_SUBSET; NOT_IN_EMPTY;
                  EMPTY_GSPEC; OPEN_IN_EMPTY] THEN
      CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`s:A->bool`; `t:A->bool`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `(s:A->bool) SUBSET u` THEN SET_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `k:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `{x | x IN topspace ((top:K->(C)topology) k) /\
               (f:K->C->A) k x IN s INTER t} =
          {x | x IN topspace (top k) /\ f k x IN s} INTER
          {x | x IN topspace (top k) /\ f k x IN t}` SUBST1_TAC THENL
         [SET_TAC[]; MATCH_MP_TAC OPEN_IN_INTER THEN ASM_SIMP_TAC[]];
        X_GEN_TAC `c:(A->bool)->bool` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_TAC THEN CONJ_TAC THENL
         [REWRITE_TAC[IN_UNIONS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `k:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `{x | x IN topspace ((top:K->(C)topology) k) /\
               (f:K->C->A) k x IN UNIONS c} =
          UNIONS {{x | x IN topspace (top k) /\ f k x IN s} | s IN c}`
        SUBST1_TAC THENL
         [REWRITE_TAC[UNIONS_GSPEC] THEN SET_TAC[];
          MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
          X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool`) THEN ASM_SIMP_TAC[]]];
      REWRITE_TAC[CONJUNCT2 topology_tybij] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `s:A->bool` THEN EXPAND_TAC "L" THEN
      REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[topspace; UNIONS_SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC OPEN_IN_SUBSET THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    REMOVE_THEN "hm" (MP_TAC o SPEC `k:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN topspace ((top:K->(C)topology) k) /\ (f:K->C->A) k x IN u} =
      topspace (top k)` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[OPEN_IN_TOPSPACE]]]);;

let HOMEOMORPHIC_MAP_IRREDUCIBLE_CHAIN = prove
 (`!top top' (g:P->Q) (d:num->P->bool) m.
        homeomorphic_map (top,top') g /\
        (!i. i <= m ==> closed_in top (d i) /\ irreducible_in top (d i)) /\
        (!i. i < m ==> d i PSUBSET d(SUC i))
        ==> (!i. i <= m ==> closed_in top' (IMAGE g (d i)) /\
                            irreducible_in top' (IMAGE g (d i))) /\
            (!i. i < m ==> IMAGE g (d i) PSUBSET IMAGE g (d(SUC i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`g:P->Q`; `top:P topology`; `top':Q topology`;
                   `(d:num->P->bool) i`] HOMEOMORPHIC_MAP_CLOSEDNESS) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[CLOSED_IN_SUBSET]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IRREDUCIBLE_IN_CONTINUOUS_MAP_IMAGE THEN
    EXISTS_TAC `top:P topology` THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
    SUBGOAL_THEN `(d:num->P->bool) i PSUBSET d(SUC i)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(d:num->P->bool)(SUC i) SUBSET topspace top` MP_TAC THENL
     [ASM_MESON_TAC[CLOSED_IN_SUBSET;
                    ARITH_RULE `i < (m:num) ==> SUC i <= m`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_INJECTIVE_MAP) THEN
    SET_TAC[]]);;

let CLOSURE_OF_SING_OPEN_IN = prove
 (`!top x y w:A->bool.
        y IN top closure_of {x} /\ open_in top w /\ y IN w ==> x IN w`,
  REWRITE_TAC[IN_CLOSURE_OF] THEN SET_TAC[]);;

let CLOSURE_OF_SING_TOPSPACE = prove
 (`!top x y:A.
        y IN top closure_of {x} ==> x IN topspace top /\ y IN topspace top`,
  REWRITE_TAC[IN_CLOSURE_OF] THEN MESON_TAC[OPEN_IN_TOPSPACE; IN_SING]);;
