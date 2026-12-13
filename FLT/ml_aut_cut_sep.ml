(* ========================================================================= *)
(* Modularity lifting, the automorphic side: CORNERS ALONG INTERTWINING MAPS *)
(* AND THE OPERATOR OF THE CENTRAL ELEMENTS IN ANY ORDER.                    *)
(*                                                                           *)
(* The first section is general:                                             *)
(*   MLSEP_ITLIST_COMMUTING  the composite of pairwise commuting maps along  *)
(*                           a list without repetitions depends on the set   *)
(*                           of the list only;                               *)
(*   MLSEP_ADJOINT_INTERTWINE the adjoint of an intertwining relation: for   *)
(*                           maps f, j adjoint for two forms and operators   *)
(*                           a, a' that are self-adjoint, a' o f = f o a     *)
(*                           gives j o a' = a o j;                           *)
(*   MLSEP_CORNER_SEPARATION the companion of MLRCOMB_CORNER_INTERTWINING    *)
(*                           (FLT/ml_aut_raisecomb.ml): if every             *)
(*                           generator of the operator algebra T has a       *)
(*                           partner in T' along w with the same residue,    *)
(*                           then es' i0' o w kills the complement of the    *)
(*                           corner of es i0: es' i0' (w x) =                *)
(*                           es' i0' (w (es i0 x)).                          *)
(* The second section is about the operator ml_xi_level k p N sq of the      *)
(* central elements of a finite set sq of primes (FLT/ml_aut_xi.ml),         *)
(* which is defined as a composite along list_of_set sq:                     *)
(*   ML_XI_LEVEL_LIST    it is the composite of the operators of one prime   *)
(*                       along ANY list without repetitions of the set sq    *)
(*                       (the central elements of two coordinates commute);  *)
(*   ML_XI_LEVEL_EMPTY   at the empty set it is the identity;                *)
(*   ML_XI_LEVEL_INSERT  for a prime q outside sq it is the operator of q    *)
(*                       after the operator of sq at the level N q^2.        *)
(*                                                                           *)
(* How the proofs go. The list lemma: induction on the first list, the head  *)
(* is moved to the front of the second list. The adjoint: both sides have    *)
(* the same pairing with every x, and the form is left nondegenerate. The    *)
(* separation: the relation "t has a partner t' with w o t = t' o w and the  *)
(* same residue" passes from the generators and the scalars to the whole     *)
(* algebra; the partner s' of s = 1 - es i0 has residue 0, so 1 - s' is      *)
(* outside the maximal ideal of the corner of es' i0' and acts invertibly    *)
(* on it, while s' fixes w (s x). The order: a central sum is natural for    *)
(* maps that commute with the action, and the actions of two coordinates     *)
(* commute.                                                                  *)
(*                                                                           *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* line and restores the interface at its end.                               *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_sep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut.ml";;

let ml_aut_cut_sep_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Composites of maps along lists. f a (a in s) are maps that preserve a set *)
(* c and commute pairwise on it.                                             *)
(* ------------------------------------------------------------------------- *)

let MLSEP_ITLIST_CLOSED = prove
 (`!(f:A->B->B) (s:A->bool) (c:B->bool).
        (!a x. a IN s /\ x IN c ==> f a x IN c)
        ==> !l x. (!a. MEM a l ==> a IN s) /\ x IN c
                  ==> ITLIST f l x IN c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN ASM_MESON_TAC[]);;

let MLSEP_ITLIST_SWAP = prove
 (`!(f:A->B->B) (s:A->bool) (c:B->bool).
        (!a x. a IN s /\ x IN c ==> f a x IN c) /\
        (!a b x. a IN s /\ b IN s /\ x IN c ==> f a (f b x) = f b (f a x))
        ==> !l a x. (!b. MEM b l ==> b IN s) /\ a IN s /\ x IN c
                    ==> ITLIST f l (f a x) = f a (ITLIST f l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ITLIST (f:A->B->B) t x IN c` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A->B->B`; `s:A->bool`; `c:B->bool`]
      MLSEP_ITLIST_CLOSED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let MLSEP_ITLIST_COMMUTING = prove
 (`!(f:A->B->B) (s:A->bool) (c:B->bool).
        (!a x. a IN s /\ x IN c ==> f a x IN c) /\
        (!a b x. a IN s /\ b IN s /\ x IN c ==> f a (f b x) = f b (f a x))
        ==> !l1 l2. PAIRWISE (\a b. ~(a = b)) l1 /\
                    PAIRWISE (\a b. ~(a = b)) l2 /\
                    set_of_list l1 = set_of_list l2 /\
                    set_of_list l1 SUBSET s
                    ==> !x. x IN c ==> ITLIST f l1 x = ITLIST f l2 x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clo") (LABEL_TAC "com")) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[set_of_list] THEN GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[SET_OF_LIST_EQ_EMPTY] o SYM o
               el 2 o CONJUNCTS) THEN
    REWRITE_TAC[ITLIST];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `l2:A list` THEN
  REWRITE_TAC[PAIRWISE; set_of_list; ITLIST; GSYM ALL_MEM; INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "ht") (LABEL_TAC "pt"))
    (CONJUNCTS_THEN2 (LABEL_TAC "p2")
      (CONJUNCTS_THEN2 (LABEL_TAC "seq")
        (CONJUNCTS_THEN2 (LABEL_TAC "hs") (LABEL_TAC "ts"))))) THEN
  SUBGOAL_THEN `MEM (h:A) l2` MP_TAC THENL
   [REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN
    USE_THEN "seq" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [MEM_APPEND_DECOMPOSE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:A list`
    (X_CHOOSE_THEN `m2:A list` SUBST_ALL_TAC)) THEN
  USE_THEN "p2" (STRIP_ASSUME_TAC o REWRITE_RULE
   [PAIRWISE_APPEND; PAIRWISE; MEM; GSYM ALL_MEM]) THEN
  SUBGOAL_THEN `~MEM (h:A) m1 /\ ~MEM h m2 /\ ~MEM h t`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `set_of_list (t:A list) = set_of_list m1 UNION set_of_list m2`
  (LABEL_TAC "st") THENL
   [MATCH_MP_TAC(SET_RULE
     `!a:A. a INSERT u = v UNION (a INSERT w) /\
            ~(a IN u) /\ ~(a IN v) /\ ~(a IN w)
            ==> u = v UNION w`) THEN
    EXISTS_TAC `h:A` THEN
    USE_THEN "seq" (MP_TAC o
      REWRITE_RULE[SET_OF_LIST_APPEND; set_of_list]) THEN
    ASM_REWRITE_TAC[IN_SET_OF_LIST] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!b:A. MEM b m1 ==> b IN s) /\ (!b. MEM b m2 ==> b IN s)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ts" MP_TAC THEN USE_THEN "st" SUBST1_TAC THEN
    REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "ih" (MP_TAC o SPEC `APPEND (m1:A list) m2`) THEN
  REWRITE_TAC[PAIRWISE_APPEND; SET_OF_LIST_APPEND] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET; IN_UNION; IN_SET_OF_LIST];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`f:A->B->B`; `s:A->bool`; `c:B->bool`]
    MLSEP_ITLIST_SWAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A->B->B`; `s:A->bool`; `c:B->bool`]
    MLSEP_ITLIST_CLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The list of a finite set has no repetitions. This is PAIRWISE_DISTINCT_   *)
(* LIST_OF_SET of FLT/cbd_split_arch_wave.ml with its proof, repeated        *)
(* here because that file is not among the files that this one loads.        *)
(* ------------------------------------------------------------------------- *)

let MLSEP_PAIRWISE_LIST_OF_SET = prove
 (`!s:A->bool. FINITE s ==> PAIRWISE (\a b. ~(a = b)) (list_of_set s)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM HAS_SIZE_SET_OF_LIST] THEN
  ASM_SIMP_TAC[SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET; HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* Two families of maps that agree at the members of a list have the same    *)
(* composite along it. This is ITLIST_EQ_MEM of FLT/cbd_lp_pullback.ml       *)
(* with its proof, repeated here for the same reason.                        *)
(* ------------------------------------------------------------------------- *)

let MLSEP_ITLIST_EQ = prove
 (`!(f:A->B->B) f' l x.
        (!a y. MEM a l ==> f a y = f' a y)
        ==> ITLIST f l x = ITLIST f' l x`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of an intertwining relation. b, b' are forms on the sets u,   *)
(* u'; b is left nondegenerate on u; f : u -> u' and j : u' -> u are adjoint *)
(* (b (j y) x = b' y (f x)); a and a' are self-adjoint operators of u and    *)
(* u'. If a' o f = f o a on u, then j o a' = a o j on u'. No linearity is    *)
(* used.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MLSEP_ADJOINT_INTERTWINE = prove
 (`!(b:B->B->A) (b':C->C->A) (u:B->bool) (u':C->bool)
    (f:B->C) (j:C->B) (a:B->B) (a':C->C).
        (!x x'. x IN u /\ x' IN u /\ (!y. y IN u ==> b x y = b x' y)
                ==> x = x') /\
        (!x. x IN u ==> f x IN u') /\
        (!y. y IN u' ==> j y IN u) /\
        (!x. x IN u ==> a x IN u) /\
        (!y. y IN u' ==> a' y IN u') /\
        (!y x. y IN u' /\ x IN u ==> b (j y) x = b' y (f x)) /\
        (!x y. x IN u /\ y IN u ==> b (a x) y = b x (a y)) /\
        (!x y. x IN u' /\ y IN u' ==> b' (a' x) y = b' x (a' y)) /\
        (!x. x IN u ==> a' (f x) = f (a x))
        ==> !y. y IN u' ==> j (a' y) = a (j y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["nd"; "fu"; "ju"; "au"; "au'"; "adj"; "sa"; "sa'"; "rel"]
          (CONJUNCTS th))) THEN
  X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a':C->C) y IN u' /\ (j:C->B) (a' y) IN u /\ j y IN u /\
    (a:B->B) (j y) IN u`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  USE_THEN "nd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:B->C) z IN u' /\ (a:B->B) z IN u /\ f (a z) IN u'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "adj" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "sa'" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "rel" (fun th -> ASM_SIMP_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN
  USE_THEN "sa" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "adj" (fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The stable image (FLT/ml_aut_cut_alg.ml) of a map that is the             *)
(* identity on the carrier is the carrier.                                   *)
(* ------------------------------------------------------------------------- *)

let MLSEP_STABLE_IMAGE_ID = prove
 (`!(G:B group) f.
        (!x. x IN group_carrier G ==> f x = x)
        ==> module_stable_image G f = group_carrier G`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n x. x IN group_carrier G ==> ITER n (f:B->B) x = x`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  REWRITE_TAC[module_stable_image; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [SIMP_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Separation of corners along an intertwining map. The setting is that of   *)
(* MLRCOMB_CORNER_INTERTWINING: T, T' the operator subalgebras of commuting  *)
(* families on the modules (W,e), (W',e'), each with an idempotent splitting *)
(* and a residue map pik, pik' of the corner of es i0, es' i0' to a field k  *)
(* that restricts to kappa on the scalars, and w a module homomorphism from  *)
(* W to W'. If every generator op gn of T has a partner t' in T' with        *)
(* w o op gn = t' o w and the same residue, then es' i0' o w kills the       *)
(* complement of the corner of es i0: es' i0' (w x) = es' i0' (w (es i0 x))  *)
(* for every x of W.                                                         *)
(* ------------------------------------------------------------------------- *)

let MLSEP_CORNER_SEPARATION = prove
 (`!(r:A ring) (W:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
    (W':C group) (e':A->C->C) (gens':H->bool) (op':H->C->C)
    (k:K ring) (kappa:A->K) (w:B->C)
    n (es:num->B->B) ms i0 pik n' (es':num->C->C) ms' i0' pik'.
        module r (W,e) /\
        (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
        (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                    ==> op gn (op gn' x) = op gn' (op gn x)) /\
        module r (W',e') /\
        (!gn. gn IN gens'
              ==> module_homomorphism r ((W',e'),(W',e')) (op' gn)) /\
        (!gn gn' x. gn IN gens' /\ gn' IN gens' /\ x IN group_carrier W'
                    ==> op' gn (op' gn' x) = op' gn' (op' gn x)) /\
        module_homomorphism r ((W,e),(W',e')) w /\
        field k /\ ring_homomorphism (r,k) kappa /\
        IMAGE kappa (ring_carrier r) = ring_carrier k /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) n es ms /\
        i0 < n /\
        ring_homomorphism
          (ihara_corner_ring
             (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) (es i0),k)
          pik /\
        (!c. c IN ring_carrier r
             ==> pik (ring_mul
                       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                       (es i0) (RESTRICTION (group_carrier W) (e c))) =
                 kappa c) /\
        ihara_idempotent_splitting
          (cohcarrier_heckedata_op_subalgebra r (W',e') gens' op')
          n' es' ms' /\
        i0' < n' /\
        ring_homomorphism
          (ihara_corner_ring
             (cohcarrier_heckedata_op_subalgebra r (W',e') gens' op')
             (es' i0'),k) pik' /\
        (!c. c IN ring_carrier r
             ==> pik' (ring_mul
                        (cohcarrier_heckedata_op_subalgebra r (W',e') gens'
                           op')
                        (es' i0') (RESTRICTION (group_carrier W') (e' c))) =
                 kappa c) /\
        (!gn. gn IN gens
              ==> ?t'. t' IN ring_carrier
                             (cohcarrier_heckedata_op_subalgebra r (W',e')
                                gens' op') /\
                       (!x. x IN group_carrier W
                            ==> w (op gn x) = t' (w x)) /\
                       pik' (ring_mul
                              (cohcarrier_heckedata_op_subalgebra r (W',e')
                                 gens' op') (es' i0') t') =
                       pik (ring_mul
                             (cohcarrier_heckedata_op_subalgebra r (W,e) gens
                                op)
                             (es i0)
                             (RESTRICTION (group_carrier W) (op gn))))
        ==> !x. x IN group_carrier W
                ==> es' i0' (w x) = es' i0' (w (es i0 x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN
    LABEL_TAC "gpart" (last cs)) THEN
  MP_TAC(ISPECL [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  MP_TAC(ISPECL [`r:A ring`; `W':C group`; `e':A->C->C`; `gens':H->bool`;
                 `op':H->C->C`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra r (W:B group,e:A->B->B)
           (gens:G->bool) op` THEN
  ABBREV_TAC
   `tb' = cohcarrier_heckedata_op_subalgebra r (W':C group,e':A->C->C)
            (gens':H->bool) op'` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  (* The map w as a homomorphism *)
  MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM
   (ASSUME `module_homomorphism (r:A ring)
      ((W:B group,e:A->B->B),(W':C group,e':A->C->C)) (w:B->C)`)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN MP_TAC th) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_SMUL
   (ASSUME `module_homomorphism (r:A ring)
      ((W:B group,e:A->B->B),(W':C group,e':A->C->C)) (w:B->C)`)) THEN
  (* The idempotents *)
  SUBGOAL_THEN
   `(es:num->B->B) i0 IN ring_carrier tb /\
    ring_mul tb (es i0) (es i0) = es i0 /\
    (es':num->C->C) i0' IN ring_carrier tb' /\
    ring_mul tb' (es' i0') (es' i0') = es' i0' /\
    maximal_ideal tb' ((ms':num->(C->C)->bool) i0')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ihara_idempotent_splitting tb' n'
       (es':num->C->C) (ms':num->(C->C)->bool)` THEN
    UNDISCH_TAC `ihara_idempotent_splitting tb n
       (es:num->B->B) (ms:num->(B->B)->bool)` THEN
    REWRITE_TAC[ihara_idempotent_splitting] THEN
    UNDISCH_TAC `i0 < n` THEN UNDISCH_TAC `i0' < n'` THEN
    SMT_TAC[];
    ALL_TAC] THEN
  (* The characters b |-> pik(es i0 b) and b |-> pik'(es' i0' b) *)
  MP_TAC(ISPECL [`tb':(C->C)ring`; `(es':num->C->C) i0'`; `k:K ring`;
                 `pik':(C->C)->K`] MLRCOMB_CORNER_CHARACTER) THEN
  MP_TAC(ISPECL [`tb:(B->B)ring`; `(es:num->B->B) i0`; `k:K ring`;
                 `pik:(B->B)->K`] MLRCOMB_CORNER_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  STRIP_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_SUB th)) THEN
    MP_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] th)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(pik:(B->B)->K) (ring_0 tb) = ring_0 k` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(pik:(B->B)->K) (ring_mul tb ((es:num->B->B) i0) (ring_0 tb))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The maximal ideal ms' i0' lies in the kernel of the character *)
  MP_TAC(ISPECL [`tb':(C->C)ring`; `n':num`; `es':num->C->C`;
                 `ms':num->(C->C)->bool`; `i0':num`; `k:K ring`;
                 `pik':(C->C)->K`] MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?c:A. c IN ring_carrier r /\ (kappa:A->K) c = y`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:K) IN ring_carrier k` THEN
      UNDISCH_TAC `IMAGE (kappa:A->K) (ring_carrier r) = ring_carrier k` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION (group_carrier W') ((e':A->C->C) c)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
    `s = t ==> !b:X. b IN s ==> b IN t`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "msk") THEN
  (* Every element of tb has a partner in tb' with the same residue *)
  SUBGOAL_THEN
   `!t:B->B. t IN ring_carrier tb
        ==> ?t':C->C. t' IN ring_carrier tb' /\
                      (!x. x IN group_carrier W
                           ==> (w:B->C) (t x) = t' (w x)) /\
                      (pik':(C->C)->K)
                        (ring_mul tb' ((es':num->C->C) i0') t') =
                      (pik:(B->B)->K)
                        (ring_mul tb ((es:num->B->B) i0) t)`
  (LABEL_TAC "part") THENL
   [EXPAND_TAC "tb" THEN MATCH_MP_TAC MLRCOMB_OP_SUBALGEBRA_INDUCT THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `gn:G` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> USE_THEN "gpart" (MP_TAC o C MATCH_MP th)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t':C->C` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (group_carrier W') ((e':A->C->C) c)` THEN
      ASM_SIMP_TAC[RESTRICTION];
      EXISTS_TAC `ring_0 tb':C->C` THEN ASM_SIMP_TAC[RING_0];
      EXISTS_TAC `ring_1 tb':C->C` THEN ASM_SIMP_TAC[RING_1];
      X_GEN_TAC `a:B->B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a':C->C` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ring_neg tb' (a':C->C)` THEN ASM_SIMP_TAC[RING_NEG];
      MAP_EVERY X_GEN_TAC [`a:B->B`; `b:B->B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':C->C` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `b':C->C` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_add tb' (a':C->C) b'` THEN ASM_SIMP_TAC[RING_ADD];
      MAP_EVERY X_GEN_TAC [`a:B->B`; `b:B->B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':C->C` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `b':C->C` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_mul tb' (a':C->C) b'` THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  (* The element s = 1 - es i0: an idempotent that es i0 kills *)
  ABBREV_TAC `s:B->B = ring_sub tb (ring_1 tb) ((es:num->B->B) i0)` THEN
  SUBGOAL_THEN
   `(s:B->B) IN ring_carrier tb /\ ring_mul tb s s = s /\
    ring_mul tb ((es:num->B->B) i0) s = ring_0 tb`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [UNDISCH_THEN
       `ring_sub tb (ring_1 tb) ((es:num->B->B) i0) = (s:B->B)`
       (K ALL_TAC) THEN
      ASM_SIMP_TAC[RING_SUB; RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tb:(B->B)ring`; `(es:num->B->B) i0`] (RING_RULE
     `!(tr:X ring) u.
        u IN ring_carrier tr /\ ring_mul tr u u = u
        ==> ring_mul tr (ring_sub tr (ring_1 tr) u)
                        (ring_sub tr (ring_1 tr) u) =
            ring_sub tr (ring_1 tr) u /\
            ring_mul tr u (ring_sub tr (ring_1 tr) u) = ring_0 tr`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Its partner s' has residue 0 *)
  USE_THEN "part" (MP_TAC o SPEC `s:B->B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':C->C`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "sp") MP_TAC))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* So 1 - s' has residue 1 and lies outside ms' i0' *)
  SUBGOAL_THEN
   `(pik':(C->C)->K)
      (ring_mul tb' ((es':num->C->C) i0') (ring_sub tb' (ring_1 tb') s')) =
    ring_1 k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_1; RING_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub tb' (ring_1 tb') (s':C->C) IN (ms':num->(C->C)->bool) i0')`
  ASSUME_TAC THENL
   [DISCH_THEN(fun th -> USE_THEN "msk" (MP_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  (* Hence v' (1 - s') (es' i0') = es' i0' for some v' *)
  MP_TAC(ISPECL [`tb':(C->C)ring`; `(es':num->C->C) i0'`;
                 `(ms':num->(C->C)->bool) i0'`;
                 `ring_sub tb' (ring_1 tb') (s':C->C)`]
    IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC
     [`tb':(C->C)ring`; `n':num`; `ms':num->(C->C)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':C->C`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vp"))) THEN
  (* A point x of W; s x = x - es i0 x; s' fixes z = w (s x) *)
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(es:num->B->B) i0 x IN group_carrier W /\
    (s:B->B) x IN group_carrier W /\
    s x = group_div W x (es i0 x) /\
    s (s x) = s x`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `p /\ q /\ r /\ (q ==> u) ==> p /\ q /\ r /\ u`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      UNDISCH_THEN
       `ring_sub tb (ring_1 tb) ((es:num->B->B) i0) = (s:B->B)`
       (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `ring_mul tb (s:B->B) s x` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (aconv
          `!a b x. x IN group_carrier W
                   ==> ring_mul tb (a:B->B) b x = a (b x)` o concl)) THEN
        ASM_REWRITE_TAC[];
        AP_THM_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:B->C) ((s:B->B) x) IN group_carrier W' /\
    (s':C->C) (w (s x)) = w (s x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "sp" (MP_TAC o SPEC `(s:B->B) x`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `z:C = (w:B->C) ((s:B->B) x)` THEN
  (* es' i0' z is the identity: es' i0' = (1 - s') (v' es' i0') *)
  SUBGOAL_THEN
   `ring_sub tb' (ring_1 tb') (s':C->C) IN ring_carrier tb' /\
    ring_mul tb' (v':C->C) ((es':num->C->C) i0') IN ring_carrier tb' /\
    es' i0' z IN group_carrier W' /\
    v' (es' i0' (z:C)) IN group_carrier W'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s':C->C) ((v':C->C) ((es':num->C->C) i0' z)) = v' (es' i0' z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`tb':(C->C)ring`; `s':C->C`;
      `ring_mul tb' (v':C->C) ((es':num->C->C) i0')`] (RING_RULE
     `!(tr:X ring) t q.
        t IN ring_carrier tr /\ q IN ring_carrier tr
        ==> ring_mul tr t q = ring_mul tr q t`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `z:C`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(es':num->C->C) i0' z = group_id W'` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`tb':(C->C)ring`; `v':C->C`;
      `ring_sub tb' (ring_1 tb') (s':C->C)`; `(es':num->C->C) i0'`]
     (RING_RULE
     `!(tr:X ring) v d e.
        v IN ring_carrier tr /\ d IN ring_carrier tr /\
        e IN ring_carrier tr /\
        ring_mul tr (ring_mul tr v d) e = e
        ==> ring_mul tr d (ring_mul tr v e) = e`)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "vp" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `z:C`) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* z = w x - w (es i0 x), and es' i0' is additive *)
  SUBGOAL_THEN
   `group_div W' ((w:B->C) x) (w ((es:num->B->B) i0 x)) = z`
  ASSUME_TAC THENL
   [UNDISCH_THEN `(w:B->C) ((s:B->B) x) = z` (SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      aconv (lhs(concl th)) `(s:B->B) x`)) THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (W':C group,W') ((es':num->C->C) i0')`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ACCEPT_TAC
     (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM
       (MATCH_MP th
         (ASSUME `(es':num->C->C) i0' IN ring_carrier tb'`))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:B->C) x IN group_carrier W' /\
    w ((es:num->B->B) i0 x) IN group_carrier W' /\
    (es':num->C->C) i0' (w x) IN group_carrier W' /\
    es' i0' (w (es i0 x)) IN group_carrier W'`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`(w:B->C) x`; `(w:B->C) ((es:num->B->B) i0 x)`]
   (MATCH_MP GROUP_HOMOMORPHISM_DIV
     (ASSUME `group_homomorphism (W':C group,W')
                ((es':num->C->C) i0')`))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`W':C group`; `(es':num->C->C) i0' ((w:B->C) x)`;
    `(es':num->C->C) i0' ((w:B->C) ((es:num->B->B) i0 x))`]
   GROUP_DIV_EQ_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MESON_TAC[]);;

(* ========================================================================= *)
(* 2. THE OPERATOR OF THE CENTRAL ELEMENTS IN ANY ORDER.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The actions of the matrices modulo two different primes of sq on the      *)
(* functions on the product of the pairs of lines commute: they move         *)
(* different coordinates of a point. No condition on the function.           *)
(* ------------------------------------------------------------------------- *)

let MLSEP_COORD_ACT_COMMUTE = prove
 (`!sq q1 q2 (s1:int^2^2) (s2:int^2^2)
    (fn:(num->(int^2->bool)#(int^2->bool))->A).
        prime q1 /\ prime q2 /\ q1 IN sq /\ q2 IN sq /\ ~(q1 = q2) /\
        s1 IN group_carrier(general_linear_group (integer_mod_ring q1)) /\
        s2 IN group_carrier(general_linear_group (integer_mod_ring q2))
        ==> ml_xi_coord_act sq q1 s1 (ml_xi_coord_act sq q2 s2 fn) =
            ml_xi_coord_act sq q2 s2 (ml_xi_coord_act sq q1 s1 fn)`,
  let upd q s =
    vsubst [q,`q:num`; s,`s:int^2^2`]
     `\r. if r = q
          then mgs_pairs_act q (ring_matrix_inv (integer_mod_ring q) s)
                 ((x:num->(int^2->bool)#(int^2->bool)) q)
          else x r` in
  let u1 = upd `q1:num` `s1:int^2^2` and u2 = upd `q2:num` `s2:int^2^2` in
  let mem u = mk_comb(mk_comb
   (`(IN):(num->(int^2->bool)#(int^2->bool))
          ->((num->(int^2->bool)#(int^2->bool))->bool)->bool`,u),
    `mgs_pairs sq`) in
  let moved q =
    MATCH_MP_TAC MLXI_PAIRS_UPDATE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC q MG_S_PAIRS_TORUS) THEN
    ASM_REWRITE_TAC[mgs_torus_set; group_action] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[MLSHAP_GL_INV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLXI_PAIRS_COORD THEN EXISTS_TAC `sq:num->bool` THEN
      ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q2:num = q1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ml_xi_coord_act; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:num->(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_conj(mem u1,mem u2)) STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [moved `q1:num`; moved `q2:num`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:num` THEN
  ASM_CASES_TAC `r:num = q1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `r:num = q2` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The central element of the coordinate q2 commutes with the action of a    *)
(* matrix modulo another prime q1: the action of the matrix is a map of      *)
(* modules of GL2(Z/q2), and a central sum is natural for such maps          *)
(* (GL2_AFFINE_SUM_NATURAL).                                                 *)
(* ------------------------------------------------------------------------- *)

let MLSEP_COORD_ELT_ACT_COMMUTE = prove
 (`!sq q1 q2 (k:A ring) p (s1:int^2^2) fn.
        prime q1 /\ prime q2 /\ q1 IN sq /\ q2 IN sq /\ ~(q1 = q2) /\
        s1 IN group_carrier(general_linear_group (integer_mod_ring q1)) /\
        fn IN group_carrier
               (FST(product_module (mgs_pairs sq)
                     (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
        ==> ml_xi_coord_act sq q1 s1
              (gl2_affine_sum (integer_mod_ring q2) (ml_xi_units p q2)
                (FST(product_module (mgs_pairs sq)
                      (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
                (ml_xi_coord_act sq q2) fn) =
            gl2_affine_sum (integer_mod_ring q2) (ml_xi_units p q2)
              (FST(product_module (mgs_pairs sq)
                    (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
              (ml_xi_coord_act sq q2) (ml_xi_coord_act sq q1 s1 fn)`,
  let wx = `product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))`
  and act q = vsubst [q,`q:num`]
   `ml_xi_coord_act sq q
    :int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
     ->((num->(int^2->bool)#(int^2->bool))->A)` in
  let a1 = act `q1:num` and a2 = act `q2:num` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q1:num`; `k:A ring`] MLXI_COORD_ACTION) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q2:num`; `k:A ring`] MLXI_COORD_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "gm2" o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "gm1" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q2`; `ml_xi_units p q2`; wx; wx; a2; a2;
    mk_comb(a1,`s1:int^2^2`);
    `fn:(num->(int^2->bool)#(int^2->bool))->A`]
   GL2_AFFINE_SUM_NATURAL) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               ML_XI_UNITS_SUBGROUP; PRIME_IMP_NZ] THEN
  REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
   [USE_THEN "gm1" (MP_TAC o SPEC `s1:int^2^2` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`s2:int^2^2`; `x:(num->(int^2->bool)#(int^2->bool))->A`] THEN
    STRIP_TAC THEN MATCH_MP_TAC MLSEP_COORD_ACT_COMMUTE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The central elements of two different coordinates commute on the          *)
(* functions on the product of the pairs of lines: the central element of    *)
(* q2 is a map of modules of GL2(Z/q1) by the lemma above, and the central   *)
(* sum of q1 is natural for it.                                              *)
(* ------------------------------------------------------------------------- *)

let MLSEP_COORD_ELT_COMMUTE = prove
 (`!sq q1 q2 (k:A ring) p fn.
        prime q1 /\ prime q2 /\ q1 IN sq /\ q2 IN sq /\ ~(q1 = q2) /\
        fn IN group_carrier
               (FST(product_module (mgs_pairs sq)
                     (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
        ==> gl2_affine_sum (integer_mod_ring q2) (ml_xi_units p q2)
              (FST(product_module (mgs_pairs sq)
                    (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
              (ml_xi_coord_act sq q2)
              (gl2_affine_sum (integer_mod_ring q1) (ml_xi_units p q1)
                (FST(product_module (mgs_pairs sq)
                      (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
                (ml_xi_coord_act sq q1) fn) =
            gl2_affine_sum (integer_mod_ring q1) (ml_xi_units p q1)
              (FST(product_module (mgs_pairs sq)
                    (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
              (ml_xi_coord_act sq q1)
              (gl2_affine_sum (integer_mod_ring q2) (ml_xi_units p q2)
                (FST(product_module (mgs_pairs sq)
                      (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
                (ml_xi_coord_act sq q2) fn)`,
  let wx = `product_module (mgs_pairs sq)
             (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))`
  and act q = vsubst [q,`q:num`]
   `ml_xi_coord_act sq q
    :int^2^2->((num->(int^2->bool)#(int^2->bool))->A)
     ->((num->(int^2->bool)#(int^2->bool))->A)`
  and e2 =
   `gl2_affine_sum (integer_mod_ring q2) (ml_xi_units p q2)
      (FST(product_module (mgs_pairs sq)
            (\x:num->(int^2->bool)#(int^2->bool). ring_module (k:A ring))))
      (ml_xi_coord_act sq q2)` in
  let a1 = act `q1:num` and a2 = act `q2:num` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q1:num`; `k:A ring`] MLXI_COORD_ACTION) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `q2:num`; `k:A ring`] MLXI_COORD_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "gm2" o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "gm1" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `integer_mod_ring q2`; `ml_xi_units p q2`; wx;
                 a2] GL2_AFFINE_SUM_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               ML_XI_UNITS_SUBGROUP; PRIME_IMP_NZ] THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(LABEL_TAC "h2" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q1`; `ml_xi_units p q1`; wx; wx; a1; a1;
    e2; `fn:(num->(int^2->bool)#(int^2->bool))->A`]
   GL2_AFFINE_SUM_NATURAL) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               ML_XI_UNITS_SUBGROUP; PRIME_IMP_NZ] THEN
  REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
   [USE_THEN "h2" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
     [`s1:int^2^2`; `x:(num->(int^2->bool)#(int^2->bool))->A`] THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MLSEP_COORD_ELT_ACT_COMMUTE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The operator of an endomorphism of the coefficients depends only on the   *)
(* values of the endomorphism on the functions: every class is the image of  *)
(* a crossed homomorphism f, the operator of u on it is the image of u o f,  *)
(* and the values of f are functions.                                        *)
(* ------------------------------------------------------------------------- *)

let MLSEP_XI_OP_EQ = prove
 (`!N m (xs:P->bool) a x0 (k:A ring) u u' z.
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0 /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u' /\
     (!fn. fn IN group_carrier
                  (FST(product_module xs (\x:P. ring_module k)))
           ==> u fn = u' fn) /\
     z IN group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
           (ring_module k)))
     ==> ml_xi_op k N m xs a x0 u z = ml_xi_op k N m xs a x0 u' z`,
  let cl u = ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                     `x0:P`; `k:A ring`; u] ML_XI_OP_CLAUSES in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["n0"; "m0"; "cop"; "tor"; "hu"; "hu'"; "agree"; "zin"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "car1" o el 1 o CONJUNCTS) THEN
  MP_TAC(cl `u':(P->A)->(P->A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "vu'" o el 2 o CONJUNCTS) THEN
  MP_TAC(cl `u:(P->A)->(P->A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "vu" (el 2 cs) THEN LABEL_TAC "su" (el 3 cs)) THEN
  USE_THEN "su" (MP_TAC o SPEC `z:int^2^2->A`) THEN
  ANTS_TAC THENL [USE_THEN "zin" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->P->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "fc") (SUBST_ALL_TAC o SYM))) THEN
  USE_THEN "vu" (fun th -> USE_THEN "fc" (fun fc ->
    SUBST1_TAC(CONJUNCT2(MATCH_MP th fc)))) THEN
  USE_THEN "vu'" (fun th -> USE_THEN "fc" (fun fc ->
    SUBST1_TAC(CONJUNCT2(MATCH_MP th fc)))) THEN
  MATCH_MP_TAC ML_XI_RESTRICT_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "agree" MATCH_MP_TAC THEN
  USE_THEN "fc" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
  USE_THEN "car1" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The composite of the central elements of the coordinates along a list     *)
(* without repetitions of primes of sq depends, on the functions, only on    *)
(* the set of the list: they preserve the functions and commute pairwise.    *)
(* ------------------------------------------------------------------------- *)

let MLSEP_AFFINE_SUMS_LIST = prove
 (`!sq (k:A ring) p l1 l2 fn.
        FINITE sq /\ (!r. r IN sq ==> prime r) /\
        PAIRWISE (\a b. ~(a = b)) l1 /\ PAIRWISE (\a b. ~(a = b)) l2 /\
        set_of_list l1 = set_of_list l2 /\ set_of_list l1 SUBSET sq /\
        fn IN group_carrier
               (FST(product_module (mgs_pairs sq)
                     (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
        ==> gl2_affine_sums (\q. integer_mod_ring q) (\q. ml_xi_units p q)
              (FST(product_module (mgs_pairs sq)
                    (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
              (ml_xi_coord_act sq) l1 fn =
            gl2_affine_sums (\q. integer_mod_ring q) (\q. ml_xi_units p q)
              (FST(product_module (mgs_pairs sq)
                    (\x:num->(int^2->bool)#(int^2->bool). ring_module k)))
              (ml_xi_coord_act sq) l2 fn`,
  let cw = `group_carrier
             (FST(product_module (mgs_pairs sq)
                   (\x:num->(int^2->bool)#(int^2->bool).
                        ring_module (k:A ring))))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[gl2_affine_sums] THEN
  W(fun (asl,w) ->
    let e = rand(rator(rator(lhs w))) in
    MP_TAC(ISPECL [e; `sq:num->bool`; cw] MLSEP_ITLIST_COMMUTING)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`a:num`; `x:(num->(int^2->bool)#(int^2->bool))->A`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`sq:num->bool`; `a:num`; `k:A ring`; `p:num`]
        MLXI_COORD_ELT_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o
        MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`a:num`; `b:num`;
        `x:(num->(int^2->bool)#(int^2->bool))->A`] THEN
      STRIP_TAC THEN ASM_CASES_TAC `a:num = b` THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MLSEP_COORD_ELT_COMMUTE THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l1:num list`; `l2:num list`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE OPERATOR OF THE LEVEL ALONG ANY LIST. For a finite set sq of primes   *)
(* that do not divide N and a list l without repetitions whose set is sq,    *)
(* ml_xi_level k p N sq is the composite along l of the operators of one     *)
(* prime (ML_XI_LEVEL has this for l = list_of_set sq).                      *)
(* ------------------------------------------------------------------------- *)

let ML_XI_LEVEL_LIST = prove
 (`!N sq (k:A ring) p l.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     PAIRWISE (\a b. ~(a = b)) l /\ set_of_list l = sq
     ==> !z. z IN group_carrier(FST(cohcarrier_h1
                  (N * nproduct sq (\r. r) EXP 2)
                  (group_carrier(unit_group(integer_mod_ring
                    (N * nproduct sq (\r. r) EXP 2))))
                  (ring_module k)))
             ==> ml_xi_level k p N sq z =
                 ITLIST
                  (\q w. ml_xi_prime k p
                          (N * nproduct (sq DELETE q) (\r. r) EXP 2) q w)
                  l z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (lb,c) -> LABEL_TAC lb c)
     (zip ["n0"; "fin"; "pr"; "pw"; "sl"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `~(nproduct sq (\r. r) = 0) /\ coprime(nproduct sq (\r. r),N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`]
    MLXI_ELTS_LIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "el") THEN
  USE_THEN "el" (MP_TAC o SPEC `list_of_set (sq:num->bool)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEM_LIST_OF_SET]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs") (LABEL_TAC "os")) THEN
  USE_THEN "el" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hl") (LABEL_TAC "ol")) THEN
  X_GEN_TAC `z:int^2^2->A` THEN DISCH_TAC THEN
  USE_THEN "ol" (fun th ->
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
  REWRITE_TAC[ml_xi_level; ml_xi_elts] THEN
  MATCH_MP_TAC MLSEP_XI_OP_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `fn:(num->(int^2->bool)#(int^2->bool))->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC MLSEP_AFFINE_SUMS_LIST THEN
  ASM_SIMP_TAC[MLSEP_PAIRWISE_LIST_OF_SET; SET_OF_LIST_OF_SET;
               SUBSET_REFL] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* AT THE EMPTY SET the operator is the identity of the classes of the level *)
(* N: the product of the empty set is 1 and the composite along the empty    *)
(* list is the identity (the last clause of ML_XI_LEVEL).                    *)
(* ------------------------------------------------------------------------- *)

let ML_XI_LEVEL_EMPTY = prove
 (`!N (k:A ring) p.
     ~(N = 0)
     ==> !z. z IN group_carrier(FST(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N)))
                  (ring_module k)))
             ==> ml_xi_level k p N {} z = z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`N:num`; `{}:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[NPRODUCT_CLAUSES; LIST_OF_SET_EMPTY; ITLIST] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The level with one more prime: N (q m)^2 = (N q^2) m^2 for the product m  *)
(* of a finite set that does not contain q.                                  *)
(* ------------------------------------------------------------------------- *)

let MLSEP_NPRODUCT_INSERT_LEVEL = prove
 (`!N q sq.
        FINITE sq /\ ~(q IN sq)
        ==> N * nproduct (q INSERT sq) (\r. r) EXP 2 =
            (N * q EXP 2) * nproduct sq (\r. r) EXP 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN
  CONV_TAC NUM_RING);;

(* ------------------------------------------------------------------------- *)
(* ONE MORE PRIME. For a prime q outside sq that does not divide N, the      *)
(* operator of q INSERT sq at the level N is the operator of the one prime q *)
(* at the level N m^2 (m the product of sq) after the operator of sq at the  *)
(* level N q^2: the list with q in front of list_of_set sq is a list of      *)
(* q INSERT sq without repetitions (ML_XI_LEVEL_LIST), and for the primes of *)
(* sq the levels N (q m / r)^2 and (N q^2) (m / r)^2 are equal.              *)
(* ------------------------------------------------------------------------- *)

let ML_XI_LEVEL_INSERT = prove
 (`!N sq (k:A ring) p q.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     prime q /\ ~(q divides N) /\ ~(q IN sq)
     ==> !z. z IN group_carrier(FST(cohcarrier_h1
                  ((N * q EXP 2) * nproduct sq (\r. r) EXP 2)
                  (group_carrier(unit_group(integer_mod_ring
                    ((N * q EXP 2) * nproduct sq (\r. r) EXP 2))))
                  (ring_module k)))
             ==> ml_xi_level k p N (q INSERT sq) z =
                 ml_xi_prime k p (N * nproduct sq (\r. r) EXP 2) q
                   (ml_xi_level k p (N * q EXP 2) sq z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (lb,c) -> LABEL_TAC lb c)
     (zip ["n0"; "fin"; "pr"; "pq"; "qn"; "qs"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `sq:num->bool`]
    MLSEP_NPRODUCT_INSERT_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "lev")] THEN
  MP_TAC(ISPECL
   [`N:num`; `(q:num) INSERT sq`; `k:A ring`; `p:num`;
    `CONS (q:num) (list_of_set sq)`] ML_XI_LEVEL_LIST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; PAIRWISE; set_of_list; GSYM ALL_MEM;
                 MEM_LIST_OF_SET; SET_OF_LIST_OF_SET;
                 MLSEP_PAIRWISE_LIST_OF_SET] THEN
    REWRITE_TAC[IN_INSERT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "lev" (fun lev ->
    LABEL_TAC "ll" (REWRITE_RULE[lev; ITLIST] th))) THEN
  X_GEN_TAC `z:int^2^2->A` THEN DISCH_TAC THEN
  USE_THEN "ll" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  SUBGOAL_THEN `((q:num) INSERT sq) DELETE q = sq` SUBST1_TAC THENL
   [USE_THEN "qs" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`N * q EXP 2`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    ASM_SMT_TAC[PRIME_0; PRIME_DIVPROD_EQ; PRIME_DIVEXP;
                  DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP (last(CONJUNCTS th)))) THEN
  MATCH_MP_TAC MLSEP_ITLIST_EQ THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `y:int^2^2->A`] THEN
  ASM_SIMP_TAC[MEM_LIST_OF_SET] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((q:num) INSERT sq) DELETE a = q INSERT (sq DELETE a)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(a:num) IN sq` THEN USE_THEN "qs" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `sq DELETE (a:num)`]
    MLSEP_NPRODUCT_INSERT_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ========================================================================= *)
(* 3. WITH NO INSERTED PRIME THE CUT IS THE WHOLE MODULE. In the setting of  *)
(* FLT/ml_aut_cut.ml (the 24 variables and the 49 conditions of the          *)
(* three theorems of that file) with INs = {}: the level equation gives      *)
(* N0 = N, the operator of the empty set is the identity of H^1(N)           *)
(* (ML_XI_LEVEL_EMPTY), es i0 fixes the classes e x, and e is injective, so  *)
(* the operator X on Mo is the identity; the identity is then an adjoint of  *)
(* X, so the adjoint Xs is the identity too (MLCF_ADJOINT_UNIQUE); hence     *)
(* S = Xs o X is the identity on Mo and its stable image is Mo.              *)
(* ========================================================================= *)

let mlsep_empty_tm =
  list_mk_forall(mlct_vars,
    mk_imp(list_mk_conj(mlct_hyps @ [`(INs:num->bool) = {}`]),
      mk_eq(mlct_parse mlct_s_a,
            mlct_parse ("group_carrier " ^ mlcm_s_mo))));;

let ML_CUT_EMPTY = mlxp_prove
 (mlsep_empty_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MP_TAC(last cs) THEN MP_TAC(end_itlist CONJ (butlast cs))) THEN
  mlxp_corner_tac mlct_labs THEN mlct_block_tac THEN mlct_pairing_tac THEN
  mlct_operator_tac THEN
  (* no inserted prime: INs = {} and N0 = N *)
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `N0:num = N` SUBST_ALL_TAC THENL
   [USE_THEN "lev" (MP_TAC o REWRITE_RULE[NPRODUCT_CLAUSES]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  (* the operator X (read off the goal) is the identity on Mo: "xid" *)
  W(fun (asl,w) ->
    let xv,body = dest_abs(rand(lhs w)) in
    let x_tm = rator(rand body) in
    let mem = list_mk_icomb "IN" [xv; rhs w] in
    SUBGOAL_THEN
     (mk_forall(xv,mk_imp(mem,mk_eq(mk_comb(x_tm,xv),xv))))
     (LABEL_TAC "xid") THENL
     [X_GEN_TAC xv THEN DISCH_TAC THEN
      MLCM_USE ["ein"; "esfix"; "csubs"; "xe"; "einj"; "n0"] (fun ths ->
        let xin = ASSUME mem in
        let ex_cor = MATCH_MP (el 0 ths) xin in
        let fix = MATCH_MP (el 1 ths) ex_cor in
        let ex_h1 = MATCH_MP (el 2 ths) ex_cor in
        let xe = MATCH_MP (el 3 ths) xin in
        let emp = MATCH_MP
         (MATCH_MP (ISPECL [`N:num`; `O:R ring`; `p:num`] ML_XI_LEVEL_EMPTY)
                   (el 5 ths)) ex_h1 in
        let es_tm = rator(lhs(concl fix)) in
        let eq = TRANS (CONJUNCT2 xe) (TRANS (AP_TERM es_tm emp) fix) in
        ACCEPT_TAC(MATCH_MP (el 4 ths)
          (CONJ (CONJUNCT1 xe) (CONJ xin eq))));
      ALL_TAC]) THEN
  (* the identity is an adjoint of X, so Xs is the identity on Mo: "xsid" *)
  W(fun (asl,w) ->
    let xv,body = dest_abs(rand(lhs w)) in
    let xs_tm = rator body and x_tm = rator(rand body) in
    MLCM_CTX_TAC ["O"; mlcm_s_mo; mlct_s_eo; mlct_s_bl] (fun ts ->
      MP_TAC(BETA_RULE(ISPECL (ts @ [x_tm; xs_tm; mk_abs(xv,xv)])
        MLCF_ADJOINT_UNIQUE)))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MLCM_HYPS_TAC; MLCM_HYPS_TAC; MLCM_HYPS_TAC; MLCM_HYPS_TAC;
      SIMP_TAC[];
      MLCM_HYPS_TAC;
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (fun yin ->
        USE_THEN "xid" (fun th -> SUBST1_TAC(MATCH_MP th yin)))) THEN
      REFL_TAC];
    DISCH_THEN(LABEL_TAC "xsid")] THEN
  (* S = Xs o X is the identity on Mo; its stable image is Mo *)
  MATCH_MP_TAC MLSEP_STABLE_IMAGE_ID THEN GEN_TAC THEN
  DISCH_THEN(fun xin ->
    CONV_TAC(LAND_CONV(TRY_CONV BETA_CONV)) THEN
    USE_THEN "xid" (fun th -> SUBST1_TAC(MATCH_MP th xin)) THEN
    USE_THEN "xsid" (fun th -> ACCEPT_TAC(MATCH_MP th xin))));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_sep_saved_interface;;
type_invention_error := ml_aut_cut_sep_saved_tie;;
