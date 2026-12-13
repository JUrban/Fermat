(* ========================================================================= *)
(* Topology of twisted centralizers in GL_N and an open mapping theorem for  *)
(* group actions (helpers for the twisted orbital integrals): for a          *)
(* continuous ring endomorphism sg of a Hausdorff topological ring l and d   *)
(* in GL_N(l), the twisted centralizer of d, the set of x in GL_N(l) with    *)
(* x^-1 d sg(x) = d, is closed in GL_N(l), and so locally compact when l is; *)
(* and for a transitive continuous action of a locally compact Hausdorff     *)
(* group that is a countable union of compact sets on a locally compact      *)
(* Hausdorff space, every orbit map g |-> g x0 is open.                      *)
(* Finally, for [l:k] = 2 with l locally compact, the x in GL_2(l) with x^-1 *)
(* d sg(x) in a compact set lie in the twisted centralizer of d times a      *)
(* compact set when N(d) has nonzero discriminant.                           *)
(* FLT/adele_gltopology.ml is loaded for the Hausdorff property and the      *)
(* local compactness of the topology of GL_N(l)                              *)
(* (HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY,                                 *)
(* LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY).                           *)
(* FLT/twistednorm.ml is loaded for the twisted norm fibres of GL_2          *)
(* (GENERAL_LINEAR_GROUP_2_NORM_FIBRE_TWISTED_CONJ).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

needs "FLT/gltopology.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/twistednorm.ml";;

(* ------------------------------------------------------------------------- *)
(* Twisted centralizers in GL_N over a Hausdorff topological ring.           *)
(* ------------------------------------------------------------------------- *)

(* For sg a continuous ring endomorphism of a Hausdorff topological ring l   *)
(* and d in GL_N(l), the twisted centralizer {x | x^-1 d sg(x) = d} is       *)
(* closed in GL_N(l).                                                        *)
let CLOSED_IN_GENERAL_LINEAR_TWISTED_CENTRALIZER = prove
 (`!(l:B ring) (top:B topology) (sg:B->B) (d:B^N^N). topological_ring l top /\
    hausdorff_space top /\ ring_homomorphism(l,l) sg /\ continuous_map
    (top,top) sg /\ d IN group_carrier(general_linear_group l) ==> closed_in
    (general_linear_topology l top) {x | x IN
    group_carrier(general_linear_group l) /\ ring_matrix_mul l (ring_matrix_mul
    l (ring_matrix_inv l x) d) (ring_matrix_map sg x) = d}`,
  let minv = prove
   (`!(R:B ring) (K:C ring) (h:B->C) (m:B^N^N).
        ring_homomorphism(R,K) h /\ m IN group_carrier(general_linear_group R)
        ==> ring_matrix_map h (ring_matrix_inv R m) =
            ring_matrix_inv K (ring_matrix_map h m)`,
    (* Library/matrix_groups.ml *)
    ACCEPT_TAC RING_MATRIX_MAP_INV) in
  let cmo = prove
   (`!t1 t2 t3 (f:X->Y) (g:Y->Z) (h:X->Z).
        continuous_map (t1,t2) f /\ continuous_map (t2,t3) g /\
        (!x. h x = g(f x))
        ==> continuous_map (t1,t3) h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:X->Z) = (g:Y->Z) o (f:X->Y)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `t2:Y topology` THEN
      ASM_REWRITE_TAC[]]) in
  let cmm = prove
   (`!(r:A ring) (s:B ring) (top1:A topology) (top2:B topology) (h:A->B).
        topspace top1 = ring_carrier r /\ topspace top2 = ring_carrier s /\
        ring_homomorphism(r,s) h /\ continuous_map (top1,top2) h
        ==> continuous_map (general_linear_topology r top1:(A^N^N)topology,
                            general_linear_topology s top2)
                           (ring_matrix_map h)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP
        GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
     [EXISTS_TAC `\g:A^N^N. (h:A->B)(g$i$j)` THEN
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                   RING_MATRIX_MAP_COMPONENT] THEN
      MATCH_MP_TAC(INST_TYPE [`:A`,`:Y`] cmo) THEN
      MAP_EVERY EXISTS_TAC [`top1:A topology`; `\g:A^N^N. g$i$j`; `h:A->B`];
      EXISTS_TAC `\g:A^N^N. (h:A->B)((ring_matrix_inv r g)$i$j)` THEN
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; RING_MATRIX_MAP_COMPONENT;
                   GSYM(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] minv)] THEN
      MATCH_MP_TAC(INST_TYPE [`:A`,`:Y`] cmo) THEN
      MAP_EVERY EXISTS_TAC
       [`top1:A topology`; `\g:A^N^N. (ring_matrix_inv r g)$i$j`; `h:A->B`]]
    THEN ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group (l:B ring):(B^N^N)group)
                      (general_linear_topology l (top:B topology))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hausdorff_space(general_linear_topology (l:B ring) (top:B topology):
                    (B^N^N)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology (l:B ring) (top:B topology),
                    general_linear_topology l top)
                   (ring_matrix_map (sg:B->B):B^N^N->B^N^N)`
  ASSUME_TAC THENL [MATCH_MP_TAC cmm THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology (l:B ring) (top:B topology),
                    general_linear_topology l top)
     (\x:B^N^N. ring_matrix_mul l
        (ring_matrix_mul l (ring_matrix_inv l x) (d:B^N^N))
        (ring_matrix_map (sg:B->B) x))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x:B^N^N. ring_matrix_mul (l:B ring)
         (ring_matrix_mul l (ring_matrix_inv l x) (d:B^N^N))
         (ring_matrix_map (sg:B->B) x)) =
      (\x. group_mul (general_linear_group l)
         (group_mul (general_linear_group l)
           (group_inv (general_linear_group l) x) d)
         (ring_matrix_map sg x))`
    SUBST1_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:B^N^N. ring_matrix_mul (l:B ring)
       (ring_matrix_mul l (ring_matrix_inv l x) (d:B^N^N))
       (ring_matrix_map (sg:B->B) x)`;
    `general_linear_topology (l:B ring) (top:B topology):(B^N^N)topology`;
    `general_linear_topology (l:B ring) (top:B topology):(B^N^N)topology`;
    `{d:B^N^N}`] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[CLOSED_IN_HAUSDORFF_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
               IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* An open mapping theorem for transitive group actions.                     *)
(* ------------------------------------------------------------------------- *)

(* A transitive continuous action a of a locally compact Hausdorff           *)
(* topological group G, a countable union of compact sets, on a locally      *)
(* compact Hausdorff space X has open orbit maps g |-> a g x0 (Baire         *)
(* category theorem on X).                                                   *)

let OPEN_MAP_TRANSITIVE_GROUP_ACTION = prove
 (`!(G:A group) (tg:A topology) (tx:X topology) (a:A->X->X) (x0:X).
    topological_group G tg /\ hausdorff_space tg /\ locally_compact_space tg /\
    (?c. COUNTABLE c /\ (!k. k IN c ==> compact_in tg k) /\ UNIONS c = topspace
    tg) /\ hausdorff_space tx /\ locally_compact_space tx /\ continuous_map
    (prod_topology tg tx,tx) (\z. a (FST z) (SND z)) /\ (!x. x IN topspace tx
    ==> a (group_id G) x = x) /\ (!g h x. g IN group_carrier G /\ h IN
    group_carrier G /\ x IN topspace tx ==> a (group_mul G g h) x = a g (a h
    x)) /\ x0 IN topspace tx /\ (!y. y IN topspace tx ==> ?g. g IN
    group_carrier G /\ a g x0 = y) ==> open_map (tg,tx) (\g. a g x0)`,
  let baire = prove
   (`!(tx:X topology) (f:(X->bool)->bool).
        locally_compact_space tx /\ hausdorff_space tx /\ COUNTABLE f /\
        (!t. t IN f ==> closed_in tx t) /\ UNIONS f = topspace tx /\
        ~(topspace tx = {})
        ==> ?t u. t IN f /\ open_in tx u /\ ~(u = {}) /\ u SUBSET t`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tx:X topology`; `f:(X->bool)->bool`]
      BAIRE_CATEGORY_ALT) THEN
    ASM_REWRITE_TAC[INTERIOR_OF_TOPSPACE] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:X->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `closed_in tx (t:X->bool)`
     (fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th])) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[interior_of; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM;
                NOT_FORALL_THM; GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC[]) in
  let transl = prove
   (`!(G:A group) (tg:A topology) (tx:X topology) (a:A->X->X) (h:A).
        topological_group G tg /\
        continuous_map (prod_topology tg tx,tx) (\z. a (FST z) (SND z)) /\
        h IN group_carrier G
        ==> continuous_map (tx,tx) (a h)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:A->X->X) h = (\z:A#X. a (FST z) (SND z)) o (\x:X. (h:A),x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FST; SND]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (tg:A topology) (tx:X topology)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                    CONTINUOUS_MAP_ID] THEN
    DISJ2_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[topological_group]) THEN
    ASM_REWRITE_TAC[]) in
  let transl_open = prove
   (`!(G:A group) (tg:A topology) (tx:X topology) (a:A->X->X) (h:A)
    (u:X->bool).
        topological_group G tg /\
        continuous_map (prod_topology tg tx,tx) (\z. a (FST z) (SND z)) /\
        (!x. x IN topspace tx ==> a (group_id G) x = x) /\
        (!g h x. g IN group_carrier G /\ h IN group_carrier G /\
                 x IN topspace tx ==> a (group_mul G g h) x = a g (a h x)) /\
        h IN group_carrier G /\ open_in tx u
        ==> open_in tx (IMAGE (a h) u)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!k:A. k IN group_carrier (G:A group)
            ==> !x:X. x IN topspace (tx:X topology)
                      ==> (a:A->X->X) k x IN topspace tx`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `tx:X topology`;
                     `a:A->X->X`; `k:A`] transl) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:X. x IN topspace (tx:X topology)
            ==> (a:A->X->X) (group_inv (G:A group) (h:A)) (a h x) = x /\
                a h (a (group_inv G h) x) = x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      SUBGOAL_THEN `group_inv (G:A group) (h:A) IN group_carrier G`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        MP_TAC(ISPECL [`group_inv (G:A group) (h:A)`; `h:A`; `x:X`] th) THEN
        MP_TAC(ISPECL [`h:A`; `group_inv (G:A group) (h:A)`; `x:X`] th)) THEN
      REWRITE_TAC[ASSUME `(h:A) IN group_carrier (G:A group)`;
                  ASSUME `group_inv (G:A group) (h:A) IN group_carrier G`;
                  ASSUME `(x:X) IN topspace (tx:X topology)`] THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      MP_TAC(ISPECL [`G:A group`; `h:A`] GROUP_MUL_LINV) THEN
      MP_TAC(ISPECL [`G:A group`; `h:A`] GROUP_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP OPEN_IN_SUBSET) THEN
    SUBGOAL_THEN
     `IMAGE ((a:A->X->X) (h:A)) (u:X->bool) =
      {x | x IN topspace (tx:X topology) /\
           a (group_inv (G:A group) h) x IN u}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `y:X` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:X`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        ASM_SIMP_TAC[];
        STRIP_TAC THEN
        EXISTS_TAC `(a:A->X->X) (group_inv (G:A group) (h:A)) (y:X)` THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `tx:X topology` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC transl THEN
      MAP_EVERY EXISTS_TAC [`G:A group`; `tg:A topology`] THEN
      ASM_SIMP_TAC[GROUP_INV]]) in
  let nbhd = prove
   (`!(G:A group) (tg:A topology) (g:A) (U:A->bool).
        topological_group G tg /\ hausdorff_space tg /\
        locally_compact_space tg /\ open_in tg U /\ g IN U
        ==> ?V W. open_in tg V /\ compact_in tg W /\ group_id G IN V /\
                  V SUBSET W /\
                  (!w w'. w IN W /\ w' IN W
                          ==> group_mul G g (group_mul G (group_inv G w) w')
                              IN U)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
    SUBGOAL_THEN `(g:A) IN group_carrier (G:A group)` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `open_in (prod_topology (tg:A topology) tg)
       {z | z IN topspace (prod_topology tg tg) /\
            group_mul (G:A group) (g:A)
              (group_mul G (group_inv G (FST z)) (SND z)) IN (U:A->bool)}`
    MP_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `tg:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_SND; ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_id (G:A group)`; `group_id (G:A group)`]) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; GROUP_INV_ID;
                 GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID] THEN
    DISCH_THEN(X_CHOOSE_THEN `V1:A->bool`
     (X_CHOOSE_THEN `V2:A->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `regular_space (tg:A topology)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `tg:A topology` LOCALLY_COMPACT_HAUSDORFF_OR_REGULAR) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `tg:A topology`
      LOCALLY_COMPACT_REGULAR_SPACE_NEIGHBOURHOOD_BASE) THEN
    ASM_REWRITE_TAC[NEIGHBOURHOOD_BASE_OF] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(V1:A->bool) INTER (V2:A->bool)`; `group_id (G:A group)`]) THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `V:A->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `W:A->bool` THEN
    REWRITE_TAC[SUBSET_INTER] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`w:A`; `w':A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(w:A,w':A)` o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND] THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]]) in
  let cover = prove
   (`!(G:A group) (tg:A topology) (c:(A->bool)->bool) (V:A->bool).
        topological_group G tg /\ COUNTABLE c /\
        (!k. k IN c ==> compact_in tg k) /\ UNIONS c = topspace tg /\
        open_in tg V /\ group_id G IN V
        ==> ?H. COUNTABLE H /\ H SUBSET group_carrier G /\
                group_carrier G SUBSET
                UNIONS (IMAGE (\h. left_coset G h V) H)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `lindelof_space (tg:A topology)` MP_TAC THENL
     [MP_TAC(ISPECL [`tg:A topology`; `c:(A->bool)->bool`]
        LINDELOF_SPACE_UNIONS) THEN
      ASM_SIMP_TAC[SUBTOPOLOGY_TOPSPACE; COMPACT_IMP_LINDELOF_SPACE;
                   COMPACT_SPACE_SUBTOPOLOGY];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
    REWRITE_TAC[LINDELOF_SPACE_ALT] THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\h:A. left_coset (G:A group) h (V:A->bool))
            (group_carrier G)`) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `h:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `h:A`; `V:A->bool`]
          OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
        ASM_REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
        MAP_EVERY EXISTS_TAC [`x:A`; `group_id (G:A group)`] THEN
        ASM_SIMP_TAC[GROUP_MUL_RID]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\h:A. left_coset (G:A group) h (V:A->bool)`;
                   `group_carrier (G:A group)`; `v:(A->bool)->bool`]
      COUNTABLE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `H:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `topspace (tg:A topology) SUBSET UNIONS (v:(A->bool)->bool)` THEN
    ASM_REWRITE_TAC[]) in
  let baire_step = prove
   (`!(G:A group) (tg:A topology) (tx:X topology) (a:A->X->X) (x0:X)
    (V:A->bool) (W:A->bool) (H:A->bool).
        topological_group G tg /\ hausdorff_space tx /\
        locally_compact_space tx /\
        continuous_map (prod_topology tg tx,tx) (\z. a (FST z) (SND z)) /\
        (!x. x IN topspace tx ==> a (group_id G) x = x) /\
        (!g h x. g IN group_carrier G /\ h IN group_carrier G /\
                 x IN topspace tx ==> a (group_mul G g h) x = a g (a h x)) /\
        x0 IN topspace tx /\
        (!y. y IN topspace tx ==> ?g. g IN group_carrier G /\ a g x0 = y) /\
        compact_in tg W /\ V SUBSET W /\ COUNTABLE H /\
        H SUBSET group_carrier G /\
        group_carrier G SUBSET UNIONS (IMAGE (\h. left_coset G h V) H)
        ==> ?u. open_in tx u /\ ~(u = {}) /\
                u SUBSET IMAGE (\w. a w x0) W`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace (tg:A topology) = group_carrier (G:A group)`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[topological_group]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!h:A. h IN (H:A->bool) ==> h IN group_carrier (G:A group)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!v:A. v IN (V:A->bool) ==> v IN (W:A->bool)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!w:A. w IN (W:A->bool) ==> w IN group_carrier (G:A group)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN
      UNDISCH_TAC `topspace (tg:A topology) = group_carrier (G:A group)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC COMPACT_IN_SUBSET_TOPSPACE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map ((tg:A topology),(tx:X topology))
                     (\w:A. (a:A->X->X) w (x0:X))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\w:A. (a:A->X->X) w (x0:X)) =
        (\z:A#X. a (FST z) (SND z)) o (\w:A. w,(x0:X))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; FST; SND]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (tg:A topology) (tx:X topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                      CONTINUOUS_MAP_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w:A. w IN group_carrier (G:A group)
            ==> (a:A->X->X) w (x0:X) IN topspace (tx:X topology)`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `continuous_map ((tg:A topology),(tx:X topology))
                       (\w:A. (a:A->X->X) w (x0:X))` THEN
      REWRITE_TAC[continuous_map] THEN
      DISCH_THEN(MP_TAC o SPEC `w:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:A. h IN group_carrier (G:A group)
            ==> continuous_map ((tx:X topology),(tx:X topology))
                               ((a:A->X->X) h)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `tx:X topology`;
                     `a:A->X->X`; `h:A`] transl) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(h:A) (x:X). h IN group_carrier (G:A group) /\
                    x IN topspace (tx:X topology)
                    ==> (a:A->X->X) h x IN topspace tx`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `continuous_map ((tx:X topology),(tx:X topology)) ((a:A->X->X) h)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[continuous_map] THEN
      DISCH_THEN(MP_TAC o SPEC `x:X` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`tx:X topology`;
      `IMAGE (\h:A. IMAGE ((a:A->X->X) h) (IMAGE (\w:A. a w (x0:X))
                                                  (W:A->bool)))
             (H:A->bool)`] baire) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_IMAGE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `tx:X topology` THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `tg:A topology` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          X_GEN_TAC `h:A` THEN DISCH_TAC THEN
          X_GEN_TAC `w:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
          REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
          X_GEN_TAC `y:X` THEN DISCH_TAC THEN
          UNDISCH_TAC
           `!y:X. y IN topspace (tx:X topology)
                  ==> ?g:A. g IN group_carrier (G:A group) /\
                            (a:A->X->X) g (x0:X) = y` THEN
          DISCH_THEN(MP_TAC o SPEC `y:X`) THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `k:A`
           (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
          SUBGOAL_THEN
           `?(h:A) (v:A). h IN (H:A->bool) /\ v IN (V:A->bool) /\
                          (k:A) = group_mul (G:A group) h v`
          STRIP_ASSUME_TAC THENL
           [UNDISCH_TAC
             `group_carrier (G:A group) SUBSET
              UNIONS (IMAGE (\h:A. left_coset G h (V:A->bool))
                            (H:A->bool))` THEN
            REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; left_coset;
                        group_setmul; IN_SING] THEN
            DISCH_THEN(MP_TAC o SPEC `k:A`) THEN ASM_REWRITE_TAC[] THEN
            MESON_TAC[];
            ALL_TAC] THEN
          FIRST_X_ASSUM SUBST_ALL_TAC THEN
          EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[] THEN
          EXISTS_TAC `(a:A->X->X) v (x0:X)` THEN CONJ_TAC THENL
           [ASM_SIMP_TAC[]; EXISTS_TAC `v:A` THEN ASM_SIMP_TAC[]]];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `x0:X` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; EXISTS_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:X->bool` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(h:A) IN group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `IMAGE ((a:A->X->X) (group_inv (G:A group) h)) (u:X->bool)` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `tx:X topology`;
                     `a:A->X->X`; `group_inv (G:A group) (h:A)`; `u:X->bool`]
        transl_open) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_REWRITE_TAC[IMAGE_EQ_EMPTY];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:X` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `(u:X->bool) SUBSET
        IMAGE ((a:A->X->X) h) (IMAGE (\w:A. a w (x0:X)) (W:A->bool))` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `z:X`) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:X` (CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
      EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `!g h x. g IN group_carrier (G:A group) /\ h IN group_carrier G /\
                x IN topspace (tx:X topology)
                ==> (a:A->X->X) (group_mul G g h) x = a g (a h x)` THEN
      DISCH_THEN(MP_TAC o SPECL
       [`group_inv (G:A group) (h:A)`; `h:A`; `(a:A->X->X) w (x0:X)`]) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV]]) in
  let witness = prove
   (`!(G:A group) (tg:A topology) (tx:X topology) (a:A->X->X) (x0:X)
    (U:A->bool) (W:A->bool) (g:A) (u:X->bool).
        topological_group G tg /\
        continuous_map (prod_topology tg tx,tx) (\z. a (FST z) (SND z)) /\
        (!x. x IN topspace tx ==> a (group_id G) x = x) /\
        (!g h x. g IN group_carrier G /\ h IN group_carrier G /\
                 x IN topspace tx ==> a (group_mul G g h) x = a g (a h x)) /\
        x0 IN topspace tx /\ g IN group_carrier G /\
        W SUBSET group_carrier G /\
        (!w w'. w IN W /\ w' IN W
                ==> group_mul G g (group_mul G (group_inv G w) w') IN U) /\
        open_in tx u /\ ~(u = {}) /\ u SUBSET IMAGE (\w. a w x0) W
        ==> ?t. open_in tx t /\ a g x0 IN t /\
                t SUBSET IMAGE (\g. a g x0) U`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!w:A. w IN (W:A->bool) ==> w IN group_carrier (G:A group)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~((u:X->bool) = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `y:X`) THEN
    SUBGOAL_THEN `?w:A. w IN (W:A->bool) /\ (y:X) = (a:A->X->X) w (x0:X)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(u:X->bool) SUBSET IMAGE (\w:A. (a:A->X->X) w (x0:X)) (W:A->bool)` THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `y:X`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(w:A) IN group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (G:A group) (g:A) (group_inv G (w:A)) IN group_carrier G`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    EXISTS_TAC
     `IMAGE ((a:A->X->X) (group_mul (G:A group) (g:A) (group_inv G (w:A))))
            (u:X->bool)` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `tx:X topology`;
                     `a:A->X->X`;
                     `group_mul (G:A group) (g:A) (group_inv G (w:A))`;
                     `u:X->bool`] transl_open) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(a:A->X->X) w (x0:X)` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `!g h x. g IN group_carrier (G:A group) /\ h IN group_carrier G /\
                x IN topspace (tx:X topology)
                ==> (a:A->X->X) (group_mul G g h) x = a g (a h x)` THEN
      DISCH_THEN(MP_TAC o SPECL
       [`group_mul (G:A group) (g:A) (group_inv G (w:A))`; `w:A`;
        `x0:X`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `z:X` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `?v:A. v IN (W:A->bool) /\ (z:X) = (a:A->X->X) v (x0:X)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `(u:X->bool) SUBSET
          IMAGE (\w:A. (a:A->X->X) w (x0:X)) (W:A->bool)` THEN
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `z:X`) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `group_mul (G:A group) (g:A)
                    (group_mul G (group_inv G (w:A)) (v:A))` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `(v:A) IN group_carrier (G:A group)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC
         `!g h x. g IN group_carrier (G:A group) /\ h IN group_carrier G /\
                  x IN topspace (tx:X topology)
                  ==> (a:A->X->X) (group_mul G g h) x = a g (a h x)` THEN
        DISCH_THEN(MP_TAC o SPECL
         [`group_mul (G:A group) (g:A) (group_inv G (w:A))`; `v:A`;
          `x0:X`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
        ASM_SIMP_TAC[]]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `topspace (tg:A topology) = group_carrier (G:A group)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[topological_group]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[open_map] THEN X_GEN_TAC `U:A->bool` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:A) IN group_carrier (G:A group)` ASSUME_TAC THENL
   [UNDISCH_TAC `topspace (tg:A topology) = group_carrier (G:A group)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`tg:A topology`; `U:A->bool`] OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `g:A`; `U:A->bool`]
    nbhd) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:A->bool`
   (X_CHOOSE_THEN `W:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(W:A->bool) SUBSET group_carrier (G:A group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `topspace (tg:A topology) = group_carrier (G:A group)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC COMPACT_IN_SUBSET_TOPSPACE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `c:(A->bool)->bool`;
                 `V:A->bool`] cover) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `tx:X topology`;
                 `a:A->X->X`; `x0:X`; `V:A->bool`; `W:A->bool`;
                 `H:A->bool`] baire_step) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:X->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `tg:A topology`; `tx:X topology`;
                 `a:A->X->X`; `x0:X`; `U:A->bool`; `W:A->bool`; `g:A`;
                 `u:X->bool`] witness) THEN
  ASM_REWRITE_TAC[]);;
