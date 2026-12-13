(* ========================================================================= *)
(* Koszul complexes over a finite index set, and Wiebe's colon ideals.       *)
(*                                                                           *)
(* For a ring r, an r-module M, a finite index set k and x : num -> r, the   *)
(* p-chains are the families m indexed by the p-subsets t of k, and          *)
(*   koszul_differential r M k x p m t =                                     *)
(*     sum over i IN k DIFF t of (koszul_sign r i t * x i) . m(i INSERT t)   *)
(* on p-subsets t (RESTRICTION elsewhere), where koszul_sign r i t is        *)
(* (-1)^#{j IN t | j < i}. koszul_cycles and koszul_boundaries take a        *)
(* submodule N: they are the cycles and boundaries modulo N, that is, the    *)
(* homology of K(x; M/N) without forming M/N. koszul_minor r g t u is the    *)
(* minor of g with rows t and columns u, a sum over the bijections t -> u    *)
(* with the sign of their inversions. These five are the constants.          *)
(*                                                                           *)
(* - KOSZUL_DIFFERENTIAL_DIFFERENTIAL: d o d = 0.                            *)
(* - KOSZUL_PEEL_ONE_CYCLES, KOSZUL_PEEL_ONE_BOUNDARIES: if x_j is regular   *)
(*   on M/N, cycles modulo N + x_j M on k DELETE j lift to cycles modulo N   *)
(*   on k, and a cycle modulo N that is a boundary modulo N + x_j M on       *)
(*   k DELETE j is a boundary modulo N. KOSZUL_PEEL does the same for the    *)
(*   indices h(0), ..., h(n-1) when x(h 0), ..., x(h(n-1)) is weakly regular *)
(*   on M/N.                                                                 *)
(* - KOSZUL_ACYCLIC_WEAKLY_REGULAR: if x_0, ..., x_(n-1) is weakly regular   *)
(*   on M/N, every cycle modulo N of positive degree is a boundary modulo N. *)
(* - KOSZUL_CYCLES_TOP, KOSZUL_BOUNDARIES_TOP: the top degree.               *)
(* - KOSZUL_MINORS_CYCLE: if the rows t of g are relations among the y_j,    *)
(*   the minors of g with rows t form a cycle of K(y; r).                    *)
(* - WIEBE_COLON_IDEALS:                                                     *)
(*   if f = g x with                                                         *)
(*   x = (x_0, ..., x_(n-1)) and f weakly regular sequences in r, in the     *)
(*   given order, then ((f) : (x)) = (f) + (det g) and                       *)
(*   ((f) : (det g)) = (x). The n x n minors of the                          *)
(*   n x 2n matrix [g | -1] form a cycle of the Koszul complex of the        *)
(*   concatenated sequence (x, f) (WIEBE_TATE_CYCLE), and its value at the   *)
(*   rows is det g. Peeling off f or x and the acyclicity of the rest give   *)
(*   the two inclusions that need regularity; the same cycle at the          *)
(*   (n-1)-subsets of the x indices gives x_j det g IN (f) and the other     *)
(*   two. The first identity is used in Tate's lemma, with r = O[[x]],       *)
(*   x the variables and f regular: a module_regular_sequence is             *)
(*   module_weakly_regular by definition.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 38 theorems of this file are kept.  *)

needs "Algebra/regular.ml";;
needs "Library/ring_det.ml";;

(* ------------------------------------------------------------------------- *)
(* The sign of an index relative to a set; parity of inversions.             *)
(* ------------------------------------------------------------------------- *)

let koszul_sign = new_definition
 `koszul_sign (r:A ring) (i:num) (t:num->bool) =
        if EVEN(CARD {j | j IN t /\ j < i}) then ring_1 r else ring_neg r
          (ring_1 r)`;;

(* ------------------------------------------------------------------------- *)
(* Minors with rows and columns indexed by finite sets.                      *)
(* ------------------------------------------------------------------------- *)

let koszul_minor = new_definition
 `koszul_minor (r:A ring) (g:num->num->A) (t:num->bool) (u:num->bool) =
        ring_sum r
         {f | (!i. i IN t ==> f i IN u) /\ (!i. ~(i IN t) ==> f i = i) /\
              (!i j. i IN t /\ j IN t /\ f i = f j ==> i = j) /\
              (!y. y IN u ==> ?i. i IN t /\ f i = y)}
         (\f. ring_mul r
                (if EVEN(CARD {(i,j) | i,j | i IN t /\ j IN t /\ i <
                               j /\ f j < f i})
                 then ring_1 r else ring_neg r (ring_1 r))
                (ring_product r t (\i. g i (f i))))`;;

let KOSZUL_MINOR_DIAG = prove
 (`!(r:A ring) g t. FINITE t ==> koszul_minor r g t t = ring_det r t g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[koszul_minor; ring_det] THEN
  SUBGOAL_THEN
   `{f | (!i. i IN t ==> f i IN t) /\ (!i. ~(i IN t) ==> f i = i) /\
         (!i j. i IN t /\ j IN t /\ f i = f j ==> i = j) /\
         (!y. y IN t ==> ?i. i IN t /\ f i = y)} =
    {p:num->num | p permutes t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `p:num->num` THEN
    ASM_SIMP_TAC[PERMUTES_FINITE_INJECTIVE] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `IMAGE (p:num->num) t = t` MP_TAC THENL
     [MATCH_MP_TAC PERMUTES_IMAGE THEN
      ASM_SIMP_TAC[PERMUTES_FINITE_INJECTIVE] THEN ASM_MESON_TAC[];
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[]];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[ring_sign] THEN
    MP_TAC(ISPECL [`p:num->num`; `t:num->bool`] EVENPERM_INVERSIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let FINITE_KOSZUL_BIJECTIONS = prove
 (`!t u. FINITE t /\ FINITE u
         ==> FINITE {f:num->num | (!i. i IN t ==> f i IN u) /\
                                  (!i. ~(i IN t) ==> f i = i) /\
                                  (!i j. i IN t /\ j IN t /\ f i = f j
                                         ==> i = j) /\
                                  (!y. y IN u ==> ?i. i IN t /\ f i = y)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\g:num->num i. if i IN t then g i else i)
          {g | (!i. i IN t ==> g i IN u) /\ (!i. ~(i IN t) ==> g i = 0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `f:num->num` THEN
    STRIP_TAC THEN EXISTS_TAC `\i. if i IN t then (f:num->num) i else 0` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]]);;

let KOSZUL_BIJECTIONS_INSERT_SUM = prove
 (`!(r:A ring) (w:(num->num)->A) t u k.
        FINITE t /\ FINITE u /\ ~(k IN u) /\ (!f. w f IN ring_carrier r)
        ==> ring_sum r
              {f | (!i. i IN t ==> f i IN k INSERT u) /\
                   (!i. ~(i IN t) ==> f i = i) /\
                   (!i j. i IN t /\ j IN t /\ f i = f j ==> i = j) /\
                   (!y. y IN k INSERT u ==> ?i. i IN t /\ f i = y)} w =
            ring_sum r t
              (\i. ring_sum r
                     {f | (!j. j IN t DELETE i ==> f j IN u) /\
                          (!j. ~(j IN t DELETE i) ==> f j = j) /\
                          (!j j'. j IN t DELETE i /\ j' IN t DELETE i /\
                                  f j = f j' ==> j = j') /\
                          (!y. y IN u ==> ?j. j IN t DELETE i /\ f j = y)}
                     (\f. w(\j. if j = i then k else f j)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FINITE_KOSZUL_BIJECTIONS; FINITE_DELETE];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum r
     (IMAGE (\(i,f:num->num). \j. if j = i then k else f j)
       {i,f | i IN t /\
              f IN {f | (!j. j IN t DELETE i ==> f j IN u) /\
                        (!j. ~(j IN t DELETE i) ==> f j = j) /\
                        (!j j'. j IN t DELETE i /\ j' IN t DELETE i /\
                                f j = f j' ==> j = j') /\
                        (!y. y IN u ==> ?j. j IN t DELETE i /\ f j = y)}})
     (w:(num->num)->A)` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INSERT; IN_DELETE] THEN
    X_GEN_TAC `s:num->num` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `?i. i IN t /\ (s:num->num) i = k` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`i:num`; `\j. if j = i then i else (s:num->num) j`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[];
        ASM_MESON_TAC[];
        ASM_MESON_TAC[];
        ASM_SMT_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `f:num->num`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM; PAIR_EQ;
                IN_DELETE] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `f:num->num`; `i':num`; `f':num->num`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM((fun th -> ASSUME_TAC(REWRITE_RULE[FUN_EQ_THM] th)) o
      check (fun th -> is_eq(concl th) && is_abs(lhs(concl th)))) THEN
    SUBGOAL_THEN `i:num = i'` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:num` THEN
    ASM_CASES_TAC `x:num = i'` THENL
     [ASM_SMT_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]]);;

let KOSZUL_EXTENSION_INVERSIONS = prove
 (`!t u k i (f:num->num).
        FINITE t /\ i IN t /\ ~(k IN u) /\
        (!j. j IN t DELETE i ==> f j IN u) /\
        (!j. ~(j IN t DELETE i) ==> f j = j) /\
        (!j j'. j IN t DELETE i /\ j' IN t DELETE i /\ f j = f j' ==> j = j') /\
        (!y. y IN u ==> ?j. j IN t DELETE i /\ f j = y)
        ==> (EVEN(CARD {(x,y) | x,y | x IN t /\ y IN t /\ x < y /\
                                   (\j. if j = i then k else f j) y <
                                   (\j. if j = i then k else f j) x}) <=>
             (EVEN(CARD {(x,y) | x,y | x IN t DELETE i /\ y IN t DELETE i /\
                                      x < y /\ f y < f x}) <=>
              (EVEN(CARD {j | j IN t /\ j < i}) <=>
               EVEN(CARD {v | v IN u /\ v < k}))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  ABBREV_TAC `X1 = {x | x IN t DELETE i /\ x < i /\ k < (f:num->num) x}` THEN
  ABBREV_TAC `X2 = {y | y IN t DELETE i /\ i < y /\ (f:num->num) y < k}` THEN
  SUBGOAL_THEN `FINITE(X1:num->bool) /\ FINITE(X2:num->bool)`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X1"; "X2"] THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{(x,y) | x,y | x IN t /\ y IN t /\ x < y /\
                  (if y = i then k else (f:num->num) y) <
                  (if x = i then k else f x)} =
    ({(x,y) | x,y | x IN t DELETE i /\ y IN t DELETE i /\ x < y /\ f y < f x}
     UNION IMAGE (\y. (i,y)) X2) UNION IMAGE (\x. (x,i)) X1`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X1"; "X2"] THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNION;
                IN_IMAGE; IN_ELIM_THM; PAIR_EQ; IN_DELETE] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN
    ASM_CASES_TAC `x:num = i` THEN ASM_CASES_TAC `y:num = i` THEN
    ASM_REWRITE_TAC[LT_REFL] THEN ASM_SMT_TAC[LT_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `I0 = {(x,y) | x,y | x IN t DELETE i /\ y IN t DELETE i /\ x < y /\
                                (f:num->num) y < f x}` THEN
  SUBGOAL_THEN `FINITE(I0:num#num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(t:num->bool) CROSS t` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN EXPAND_TAC "I0" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_CROSS; IN_DELETE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(I0:num#num->bool) INTER IMAGE (\y:num. (i:num,y)) X2 = {} /\
    (I0 UNION IMAGE (\y:num. (i:num,y)) X2) INTER IMAGE (\x:num. (x,i)) X1 = {}`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["I0"; "X1"; "X2"] THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNION;
                IN_IMAGE; IN_ELIM_THM; PAIR_EQ; IN_DELETE; IN_INTER;
                NOT_IN_EMPTY] THEN
    MESON_TAC[LT_REFL; LT_ANTISYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (\y:num. (i:num,y)) X2) = CARD (X2:num->bool) /\
    CARD(IMAGE (\x:num. (x,i:num)) X1) = CARD (X1:num->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_UNION; FINITE_UNION; FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`t DELETE (i:num)`; `\x:num. x < i`;
                 `\x:num. (f:num->num) x < k`]
    CARD_PARITY_SYMDIFF) THEN
  ASM_SIMP_TAC[FINITE_DELETE] THEN
  SUBGOAL_THEN
   `{x | x IN t DELETE i /\ ~(x < i <=> (f:num->num) x < k)} =
    (X1:num->bool) UNION X2 /\ X1 INTER X2 = {}`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X1"; "X2"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_INTER; NOT_IN_EMPTY;
                IN_DELETE] THEN
    CONJ_TAC THEN X_GEN_TAC `x:num` THENL [ALL_TAC; ARITH_TAC] THEN
    ASM_CASES_TAC `(x:num) IN t /\ ~(x = i)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((f:num->num) x = k) /\ ~(x = i)` MP_TAC THENL
     [ASM_SMT_TAC[IN_DELETE]; ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_UNION] THEN
  SUBGOAL_THEN `{x | x IN t DELETE i /\ x < i} = {j | j IN t /\ j < (i:num)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE] THEN MESON_TAC[LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {x | x IN t DELETE i /\ (f:num->num) x < k} = CARD
    {v | v IN u /\ v < k}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `{v | v IN u /\ v < k} = IMAGE (f:num->num)
      {x | x IN t DELETE i /\ f x < k}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DELETE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EVEN_ADD] THEN CONV_TAC TAUT);;

let KOSZUL_MINOR_INSERT = prove
 (`!(r:A ring) g t u k.
        FINITE t /\ FINITE u /\ ~(k IN u) /\ (!i j. g i j IN ring_carrier r)
        ==> ring_mul r (koszul_sign r k u) (koszul_minor r g t (k INSERT u)) =
            ring_sum r t
             (\i. ring_mul r (koszul_sign r i (t DELETE i))
                    (ring_mul r (g i k) (koszul_minor r g (t DELETE i) u)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[koszul_minor] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) KOSZUL_BIJECTIONS_INSERT_SUM o
    rand o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[RING_MUL; RING_1; RING_NEG; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `koszul_sign r (k:num) u IN ring_carrier (r:A ring) /\
                (!i t. koszul_sign r (i:num) t IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[koszul_sign] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE {f:num->num | (!i'. i' IN t DELETE i ==> f i' IN u) /\
       (!i'. ~(i' IN t DELETE i) ==> f i' = i') /\
       (!i' j. i' IN t DELETE i /\ j IN t DELETE i /\ f i' = f j ==> i' = j) /\
       (!y. y IN u ==> (?i'. i' IN t DELETE i /\ f i' = y))}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_KOSZUL_BIJECTIONS; FINITE_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P. (if P then ring_1 r else ring_neg r (ring_1 r)) IN
                    ring_carrier (r:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[RING_1; RING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL; RING_PRODUCT] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:num->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_product r t (\i'. (g:num->num->A) i' (if i' = i then k else f i')) =
    ring_mul r (g i k) (ring_product r (t DELETE i) (\i. g i (f i)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `t = (i:num) INSERT (t DELETE i)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    SIMP_TAC[IN_DELETE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:num->bool`; `u:num->bool`; `k:num`; `i:num`; `f:num->num`]
    KOSZUL_EXTENSION_INVERSIONS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{j | j IN t DELETE i /\ j < i} = {j:num | j IN t /\ j < i}`
  (fun th -> REWRITE_TAC[koszul_sign; th]) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE] THEN MESON_TAC[LT_REFL];
    ALL_TAC] THEN
  MAP_EVERY ASM_CASES_TAC
   [`EVEN(CARD {(x,y) | x,y | x IN t DELETE i /\ y IN t DELETE i /\
                              x < y /\ (f:num->num) y < f x})`;
    `EVEN(CARD {j:num | j IN t /\ j < i})`;
    `EVEN(CARD {v:num | v IN u /\ v < k})`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `t DELETE (i:num)`;
                 `\i:num. (g:num->num->A) i (f i)`]
    RING_PRODUCT) THEN
  MP_TAC(ASSUME `!i j. (g:num->num->A) i j IN ring_carrier r`) THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `k:num`]) THEN
  RING_TAC);;

let KOSZUL_MINOR_EQUAL_COLUMNS = prove
 (`!(r:A ring) g t u a b.
        FINITE t /\ FINITE u /\ a IN u /\ b IN u /\ ~(a = b) /\
        (!i. i IN t ==> g i a = g i b)
        ==> koszul_minor r g t u = ring_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[koszul_minor] THEN
  SUBGOAL_THEN
   `FINITE {f:num->num | (!i. i IN t ==> f i IN (u:num->bool)) /\
                         (!i. ~(i IN t) ==> f i = i) /\
                         (!i j. i IN t /\ j IN t /\ f i = f j ==> i = j) /\
                         (!y. y IN u ==> ?i. i IN t /\ f i = y)}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_KOSZUL_BIJECTIONS];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {f:num->num | (!i. i IN t ==> f i IN (u:num->bool)) /\
                      (!i. ~(i IN t) ==> f i = i) /\
             (!i j. i IN t /\ j IN t /\ f i = f j ==> i = j) /\
             (!y. y IN u ==> ?i. i IN t /\ f i = y)}` THEN
  SUBGOAL_THEN `!x:num. x IN u ==> swap(a,b) x IN u` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[swap] THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num. swap(a,b) (swap(a,b) x) = x` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`a:num`; `b:num`] SWAP_IDEMPOTENT) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = \f:num->num.
          ring_mul r
           (if EVEN(CARD {(i,j) | i,j | i IN t /\ j IN t /\ i < j /\ f j < f i})
            then ring_1 r else ring_neg r (ring_1 r))
           (ring_product r t (\i. (g:num->num->A) i (f i)))` THEN
  ABBREV_TAC
   `io = \f:num->num j. if j IN (t:num->bool) then swap(a:num,b) (f j)
    else j` THEN
  ABBREV_TAC
   `S1 = {f | f IN (S:(num->num)->bool) /\
              ?x y. x IN t /\ y IN t /\ x < y /\ (f:num->num) x = a /\ f
                y = b}` THEN
  SUBGOAL_THEN
   `!f:num->num. f IN S
        ==> (io:(num->num)->num->num) f IN S /\ io(io f) = f /\
            (!j. j IN t ==> io f j = swap(a,b) (f j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:num->num` THEN EXPAND_TAC "S" THEN EXPAND_TAC "io" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && is_cond(lhs(concl th)))) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      X_GEN_TAC `y:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `swap(a,b) (y:num)` o check (fun th ->
        is_forall(concl th) && can (find_term is_exists) (concl th))) THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:num->num. f IN S
        ==> ?x y. x IN t /\ y IN t /\ ~(x = y) /\ f x = a /\ f y = b /\
                  (!z. z IN t /\ f z = a ==> z = x) /\
                  (!z. z IN t /\ f z = b ==> z = y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:num->num` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(a:num) IN u`) o SPEC `a:num` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term is_exists) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(b:num) IN u`) o SPEC `b:num` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term is_exists) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:num->num. f IN S ==> (W:(num->num)->A) (io f) = ring_neg r (W f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:num->num` THEN DISCH_TAC THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(f:num->num) IN S`) o
      SPEC `f:num->num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `io:(num->num)->num->num`))
                                   (concl th))) THEN
    SUBGOAL_THEN
     `ring_product r t (\i. (g:num->num->A) i ((io:(num->num)->num->num) f i)) =
      ring_product r t (\i. g i (f i))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[swap] THEN
      ASM_CASES_TAC `(f:num->num) i = a` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(f:num->num) i = b` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{(i,j) | i,j | i IN t /\ j IN t /\ i < j /\
                    (io:(num->num)->num->num) f j < io f i} =
      {(i,j) | i,j | i IN t /\ j IN t /\ i < j /\
                    swap(a,b) ((f:num->num) j) < swap(a,b) (f i)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`t:num->bool`; `f:num->num`; `a:num`; `b:num`]
      INVERSIONS_SWAP_PARITY) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(f:num->num) IN S` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:num->bool`; `\i:num. (g:num->num->A) i (f i)`]
      RING_PRODUCT) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(S1:(num->num)->bool) SUBSET S` ASSUME_TAC THENL
   [EXPAND_TAC "S1" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `S = (S1:(num->num)->bool) UNION IMAGE (io:(num->num)->num->num) S1 /\
    DISJOINT S1 (IMAGE io S1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE] THEN X_GEN_TAC `f:num->num` THEN
        DISCH_TAC THEN EXPAND_TAC "S1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME `(f:num->num) IN S`) o
          SPEC `f:num->num` o check (fun th -> is_forall(concl th) &&
             can (find_term ((=) `a:num`)) (concl th) &&
             not(can (find_term ((=) `io:(num->num)->num->num`))
                 (concl th)))) THEN
        DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num`
          STRIP_ASSUME_TAC)) THEN
        ASM_CASES_TAC `x:num < y` THENL
         [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
          MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `y:num < x` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        DISJ2_TAC THEN EXISTS_TAC `(io:(num->num)->num->num) f` THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(f:num->num) IN S`) o
          SPEC `f:num->num` o check (fun th -> is_forall(concl th) &&
             can (find_term ((=) `io:(num->num)->num->num`)) (concl th) &&
             not(can (find_term ((=) `ring_neg:A ring->A->A`))
                 (concl th)))) THEN
        ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`y:num`; `x:num`] THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[swap] THEN ASM_SMT_TAC[];
        ASM_REWRITE_TAC[UNION_SUBSET] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `f:num->num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(f:num->num) IN S` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ASM_SMT_TAC[]]];
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
      X_GEN_TAC `f:num->num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
        (X_CHOOSE_THEN `h:num->num` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      SUBGOAL_THEN `(h:num->num) IN S` ASSUME_TAC THENL
       [UNDISCH_TAC `(h:num->num) IN S1` THEN EXPAND_TAC "S1" THEN
        SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(h:num->num) IN S`) o
        SPEC `h:num->num` o check (fun th -> is_forall(concl th) &&
           can (find_term ((=) `io:(num->num)->num->num`)) (concl th) &&
           not(can (find_term ((=) `ring_neg:A ring->A->A`)) (concl th)))) THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(h:num->num) IN S`) o
        SPEC `h:num->num` o check (fun th -> is_forall(concl th) &&
           can (find_term ((=) `a:num`)) (concl th) &&
           not(can (find_term ((=) `io:(num->num)->num->num`))
               (concl th)))) THEN
      DISCH_THEN(X_CHOOSE_THEN `x0:num` (X_CHOOSE_THEN `y0:num`
        STRIP_ASSUME_TAC)) THEN
      UNDISCH_TAC `(h:num->num) IN S1` THEN EXPAND_TAC "S1" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x1:num`
        (X_CHOOSE_THEN `y1:num` STRIP_ASSUME_TAC))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x2:num`
        (X_CHOOSE_THEN `y2:num` STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN `x1:num = x0 /\ (y1:num) = y0` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:num->num) x2 = b /\ h y2 = a` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(io:(num->num)->num->num) h x2 = a` THEN
        UNDISCH_TAC `(io:(num->num)->num->num) h y2 = b` THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[swap] THEN
        REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `x2:num = y0 /\ (y2:num) = x0` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S1:(num->num)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:(num->num)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC
                 (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) o
    check (fun th -> is_eq(concl th) && lhs(concl th) =
           `S:(num->num)->bool`)) THEN
  ASM_SIMP_TAC[RING_SUM_UNION; FINITE_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:num->num`; `h:num->num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:num->num) IN S /\ (h:num->num) IN S` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> concl th = `(S1:(num->num)->bool) SUBSET S`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(io:(num->num)->num->num) (io f) = f` (SUBST1_TAC o SYM) THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(f:num->num) IN S`) o
        SPEC `f:num->num` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `io:(num->num)->num->num`)) (concl th) &&
          not(can (find_term ((=) `ring_neg:A ring->A->A`)) (concl th)))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(io:(num->num)->num->num) f = io h`] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `!f. f IN S ==> (W:(num->num)->A) f IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_PRODUCT] THEN
    COND_CASES_TAC THEN SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN S1 ==> (f:num->num) IN S` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_NEG THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_carrier:A ring->A->bool`)) (concl th) &&
      can (find_term ((=) `W:(num->num)->A`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum (r:A ring) (S1:(num->num)->bool) (\f. ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:num->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:num->num) IN S` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM; RING_ADD_RNEG];
    REWRITE_TAC[RING_SUM_0]]);;

let KOSZUL_MINOR_EQ = prove
 (`!(r:A ring) g g' t u.
        (!i j. i IN t /\ j IN u ==> g i j = g' i j)
        ==> koszul_minor r g t u = koszul_minor r g' t u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[koszul_minor] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:num->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[]);;

let KOSZUL_MINOR_INSERT_ZERO = prove
 (`!(r:A ring) g t u k.
        FINITE t /\ FINITE u /\ k IN u /\ (!i j. g i j IN ring_carrier r)
        ==> ring_sum r t
             (\i. ring_mul r (koszul_sign r i (t DELETE i))
                    (ring_mul r (g i k) (koszul_minor r g (t DELETE i) u))) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k'. ~(k' IN (u:num->bool))` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `u:num->bool` num_FINITE_AVOID) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\i j. if j = k' then (g:num->num->A) i k else g i j`;
                 `t:num->bool`; `u:num->bool`; `k':num`]
                   KOSZUL_MINOR_INSERT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `koszul_minor r (\i j. if j = k' then (g:num->num->A) i k else g i j) t
                 (k' INSERT u) = ring_0 r`
  SUBST1_TAC THENL
   [MATCH_MP_TAC KOSZUL_MINOR_EQUAL_COLUMNS THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `k':num`] THEN
    ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(k:num = k')` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `koszul_sign r (k':num) u IN ring_carrier (r:A ring)`
    ASSUME_TAC THENL
   [REWRITE_TAC[koszul_sign] THEN COND_CASES_TAC THEN
    SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC KOSZUL_MINOR_EQ THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Antisymmetric double sums in abelian groups.                              *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUM_ANTISYMMETRIC = prove
 (`!G s (h:num->num->A).
        abelian_group G /\ FINITE s /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) ==> h i j IN group_carrier G) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) ==> h j i = group_inv G (h i j))
        ==> group_sum G s (\i. group_sum G (s DELETE i) (h i)) = group_id G`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SUM_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_DELETE] THEN
  SUBGOAL_THEN
   `{i,j | i IN s /\ j IN s /\ ~(j:num = i)} =
    {(i,j) | i,j | i IN s /\ j IN s /\ i < j} UNION
    IMAGE (\(i,j). (j,i)) {(i,j) | i,j | i IN s /\ j IN s /\ i < j}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNION;
                IN_IMAGE; EXISTS_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    REWRITE_TAC[ARITH_RULE `~(j:num = i) <=> i < j \/ j < i`] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P = {(i,j) | i,j | (i:num) IN s /\ j IN s /\ i < j}` THEN
  SUBGOAL_THEN `FINITE(P:num#num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(s:num->bool) CROSS s` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_CROSS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. (i,j) IN P ==> (i:num) IN s /\ j IN s /\ i < j`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN P UNION IMAGE (\(i,j). j,i) P
        ==> (\(i,j). (h:num->num->A) i j) p IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_UNION; IN_IMAGE; EXISTS_PAIR_THM;
                PAIR_EQ] THEN
    ASM_SMT_TAC[LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT P (IMAGE (\(i,j). (j:num),(i:num)) P)` ASSUME_TAC
  THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[LT_ANTISYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `\(i,j). (h:num->num->A) i j`;
                 `P UNION IMAGE (\(i,j). (j:num),(i:num)) P`]
    ABELIAN_GROUP_SUM_ITERATE) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `G:A group` MONOIDAL_GROUP_ADD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(ISPECL
   [`\(i,j). (h:num->num->A) i j`; `P:num#num->bool`;
    `IMAGE (\(i,j). (j:num),(i:num)) P`]
    (MATCH_MP (INST_TYPE [`:num#num`,`:A`; `:A`,`:B`] ITERATE_UNION) th))) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(!p. p IN P ==> (\(i,j). (h:num->num->A) i j) p IN group_carrier G) /\
    (!p. p IN IMAGE (\(i,j). (j:num),(i:num)) P
         ==> (\(i,j). (h:num->num->A) i j) p IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_UNION]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ABELIAN_GROUP_SUM_ITERATE; FINITE_IMAGE] THEN
  REWRITE_TAC[group_add; GROUP_SUM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_sum G P ((\(i,j). (h:num->num->A) i j) o (\(i,j). j,i)) =
    group_sum G P (\p. group_inv G ((\(i,j). h i j) p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:num) IN s /\ j IN s /\ i < j` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[LT_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_INV; FINITE_RESTRICT] THEN
  REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC GROUP_MUL_RINV THEN REWRITE_TAC[GROUP_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The Koszul differential.                                                  *)
(* ------------------------------------------------------------------------- *)

let koszul_differential = new_definition
 `koszul_differential (r:A ring) (M:B group#(A->B->B)) k (x:num->A) p m =
        RESTRICTION {t | t SUBSET k /\ CARD t = p}
         (\t. group_sum (FST M) (k DIFF t)
                (\i. SND M (ring_mul r (koszul_sign r i t) (x i))
                 (m(i INSERT t))))`;;

let KOSZUL_SIGN = prove
 (`!r i t. koszul_sign (r:A ring) i t IN ring_carrier r`,
  REWRITE_TAC[koszul_sign] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  SIMP_TAC[RING_1; RING_NEG]);;

let KOSZUL_SIGN_INSERT = prove
 (`!r i j t.
        ~(j IN t)
        ==> koszul_sign (r:A ring) i (j INSERT t) =
            if j < i then ring_neg r (koszul_sign r i t)
            else koszul_sign r i t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[koszul_sign] THEN
  SUBGOAL_THEN `FINITE {k | k IN t /\ (k:num) < i}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{k:num | k < i}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(j:num) < i` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `{k | k IN j INSERT t /\ (k:num) < i} = j INSERT {k | k IN t /\ k < i}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; IN_ELIM_THM; EVEN] THEN
    ASM_CASES_TAC `EVEN(CARD {k | k IN t /\ (k:num) < i})` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_NEG_NEG; RING_1];
    SUBGOAL_THEN `{k | k IN j INSERT t /\ (k:num) < i} = {k | k IN t /\ k < i}`
    SUBST1_TAC THENL [ASM SET_TAC[]; REFL_TAC]]);;

let KOSZUL_SIGN_SWAP = prove
 (`!r i j t.
        ~(i IN t) /\ ~(j IN t) /\ ~(i = j)
        ==> ring_mul (r:A ring) (koszul_sign r j t)
                     (koszul_sign r i (j INSERT t)) =
            ring_neg r (ring_mul r (koszul_sign r i t)
                                   (koszul_sign r j (i INSERT t)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KOSZUL_SIGN_INSERT] THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `t:num->bool`] KOSZUL_SIGN) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:num`; `t:num->bool`] KOSZUL_SIGN) THEN
  SPEC_TAC(`koszul_sign (r:A ring) i t`,`a:A`) THEN
  SPEC_TAC(`koszul_sign (r:A ring) j t`,`b:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`)) THEN
  ASM_SIMP_TAC[ARITH_RULE `i:num < j ==> ~(j < i)`] THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_MUL] THEN
  ASM_MESON_TAC[RING_MUL_SYM]);;

let KOSZUL_DIFFERENTIAL_DIFFERENTIAL = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x p m.
        module r M /\ FINITE k /\ (!i. i IN k ==> x i IN ring_carrier r) /\
        (!t. t SUBSET k /\ CARD t = SUC(SUC p)
             ==> m t IN group_carrier(FST M))
        ==> koszul_differential r M k x p
              (koszul_differential r M k x (SUC p) m) =
            RESTRICTION {t | t SUBSET k /\ CARD t = p} (\t. group_id(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `p:num`; `m:(num->bool)->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[koszul_differential; FST; SND; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(t:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN k DIFF t /\ j IN k DIFF t /\ ~(i = j)
          ==> (m:(num->bool)->B) (j INSERT i INSERT t) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES; FINITE_INSERT; IN_INSERT];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (k DIFF t)
      (\i. group_sum G ((k DIFF t) DELETE i)
             (\j. (e:A->B->B)
                    (ring_mul r (ring_mul r (koszul_sign r i t) (x i))
                       (ring_mul r (koszul_sign r j (i INSERT t)) (x j)))
                    ((m:(num->bool)->B) (j INSERT i INSERT t))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_DIFF]) THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(i INSERT t:num->bool) SUBSET k /\ CARD(i INSERT t) = SUC p`
     (fun th -> REWRITE_TAC[th])
    THENL [ASM_SIMP_TAC[CARD_CLAUSES; INSERT_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(k:num->bool) DIFF (i INSERT t) = (k DIFF t) DELETE i`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`G:B group`; `G:B group`] GROUP_SUM_HOMOMORPHIC_IMAGE) o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN];
        MATCH_MP_TAC FINITE_RESTRICT THEN
        ASM_SIMP_TAC[FINITE_DELETE; FINITE_DIFF];
        X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_DELETE; IN_DIFF] THEN
        STRIP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
        ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN ASM_SMT_TAC[IN_DIFF]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_DELETE; IN_DIFF; o_THM] THEN STRIP_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN ASM_SMT_TAC[IN_DIFF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:B group`; `k DIFF t:num->bool`;
    `\i j. (e:A->B->B)
             (ring_mul r (ring_mul r (koszul_sign r i t) (x i))
                (ring_mul r (koszul_sign r j (i INSERT t)) (x j)))
             ((m:(num->bool)->B) (j INSERT i INSERT t))`]
   ABELIAN_GROUP_SUM_ANTISYMMETRIC) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_DIFF] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_DIFF] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN ASM_SMT_TAC[IN_DIFF];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REWRITE_TAC[IN_DIFF] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `i INSERT j INSERT t = j INSERT i INSERT (t:num->bool)`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:(num->bool)->B) (j INSERT i INSERT t) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r (koszul_sign r i t) ((x:num->A) i))
               (ring_mul r (koszul_sign r j (i INSERT t)) (x j))
    IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_NEG_SMUL th)]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `j:num`; `t:num->bool`]
    KOSZUL_SIGN_SWAP) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `t:num->bool`] KOSZUL_SIGN) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:num`; `t:num->bool`] KOSZUL_SIGN) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:num`; `i INSERT t:num->bool`] KOSZUL_SIGN) THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `j INSERT t:num->bool`] KOSZUL_SIGN) THEN
  SUBGOAL_THEN `(x:num->A) i IN ring_carrier r /\ x j IN ring_carrier r`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`koszul_sign (r:A ring) i (j INSERT t)`,`a:A`) THEN
  SPEC_TAC(`koszul_sign (r:A ring) j (i INSERT t)`,`b:A`) THEN
  SPEC_TAC(`koszul_sign (r:A ring) i t`,`c:A`) THEN
  SPEC_TAC(`koszul_sign (r:A ring) j t`,`d:A`) THEN
  SPEC_TAC(`(x:num->A) i`,`u:A`) THEN SPEC_TAC(`(x:num->A) j`,`v:A`) THEN
  CONV_TAC RING_RULE);;

let KOSZUL_SIGN_MUL_SELF = prove
 (`!r i t. ring_mul (r:A ring) (koszul_sign r i t) (koszul_sign r i t) =
           ring_1 r`,
  REWRITE_TAC[koszul_sign] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  SIMP_TAC[RING_MUL_LID; RING_1; RING_NEG; RING_MUL_LNEG; RING_MUL_RNEG;
           RING_NEG_NEG]);;

let KOSZUL_DIFFERENTIAL_EQ = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x p m m'.
        FINITE k /\ (!t. t SUBSET k /\ CARD t = SUC p ==> m t = m' t)
        ==> koszul_differential r M k x p m = koszul_differential r M k x p m'`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[koszul_differential; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(t:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES]);;

let KOSZUL_DIFFERENTIAL_IN_CARRIER = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x p m v.
        v SUBSET k /\ CARD v = p
        ==> koszul_differential r M k x p m v IN group_carrier(FST M)`,
  SIMP_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM; GROUP_SUM]);;

let KOSZUL_DIFFERENTIAL_IN_SUBMODULE = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x p m N v.
        submodule r M N /\ FINITE k /\
        (!i. i IN k ==> x i IN ring_carrier r) /\
        (!t. t SUBSET k /\ CARD t = SUC p ==> m t IN N) /\
        v SUBSET k /\ CARD v = p
        ==> koszul_differential r M k x p m v IN N`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `p:num`; `m:(num->bool)->B`; `N:B->bool`; `v:num->bool`] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM; FST; SND] THEN
  SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES]);;

let KOSZUL_DIFFERENTIAL_SMUL = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x p m a v.
        module r M /\ FINITE k /\ (!i. i IN k ==> x i IN ring_carrier r) /\
        a IN ring_carrier r /\
        (!t. t SUBSET k /\ CARD t = SUC p ==> m t IN group_carrier(FST M)) /\
        v SUBSET k /\ CARD v = p
        ==> koszul_differential r M k x p (\t. SND M a (m t)) v =
            SND M a (koszul_differential r M k x p m v)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `p:num`; `m:(num->bool)->B`; `a:A`; `v:num->bool`] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM; FST; SND] THEN
  SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!i. i IN k DIFF v
        ==> ring_mul r (koszul_sign r i v) ((x:num->A) i) IN ring_carrier r /\
            (m:(num->bool)->B) (i INSERT v) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`G:B group`; `G:B group`] GROUP_SUM_HOMOMORPHIC_IMAGE) o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[FINITE_DIFF];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
  ASM_SIMP_TAC[]);;

let KOSZUL_DIFFERENTIAL_MUL = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x p m m' v.
        module r M /\ FINITE k /\ (!i. i IN k ==> x i IN ring_carrier r) /\
        (!t. t SUBSET k /\ CARD t = SUC p
             ==> m t IN group_carrier(FST M) /\ m' t IN group_carrier(FST M)) /\
        v SUBSET k /\ CARD v = p
        ==> koszul_differential r M k x p (\t. group_mul (FST M) (m t) (m' t))
                                v =
            group_mul (FST M) (koszul_differential r M k x p m v)
                              (koszul_differential r M k x p m' v)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `p:num`; `m:(num->bool)->B`; `m':(num->bool)->B`; `v:num->bool`] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM; FST; SND] THEN
  SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!i. i IN k DIFF v
        ==> ring_mul r (koszul_sign r i v) ((x:num->A) i) IN ring_carrier r /\
            (m:(num->bool)->B) (i INSERT v) IN group_carrier G /\
            (m':(num->bool)->B) (i INSERT v) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (k DIFF v)
      (\i. group_mul G
             ((e:A->B->B) (ring_mul r (koszul_sign r i v) (x i))
                          ((m:(num->bool)->B) (i INSERT v)))
             (e (ring_mul r (koszul_sign r i v) (x i))
                ((m':(num->bool)->B) (i INSERT v))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_MUL) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DIFF] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_SIMP_TAC[]]);;

let KOSZUL_DIFFERENTIAL_INV = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x p m v.
        module r M /\ FINITE k /\ (!i. i IN k ==> x i IN ring_carrier r) /\
        (!t. t SUBSET k /\ CARD t = SUC p ==> m t IN group_carrier(FST M)) /\
        v SUBSET k /\ CARD v = p
        ==> koszul_differential r M k x p (\t. group_inv (FST M) (m t)) v =
            group_inv (FST M) (koszul_differential r M k x p m v)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `p:num`; `m:(num->bool)->B`; `v:num->bool`] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM; FST; SND] THEN
  SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!i. i IN k DIFF v
        ==> ring_mul r (koszul_sign r i v) ((x:num->A) i) IN ring_carrier r /\
            (m:(num->bool)->B) (i INSERT v) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (k DIFF v)
      (\i. group_inv G
             ((e:A->B->B) (ring_mul r (koszul_sign r i v) (x i))
                          ((m:(num->bool)->B) (i INSERT v))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_INV) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_INV THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DIFF] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[]]);;

let KOSZUL_DIFFERENTIAL_DELETE = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x j p m v.
        module r M /\ FINITE k /\ j IN k /\
        (!i. i IN k ==> x i IN ring_carrier r) /\
        (!t. t SUBSET k /\ CARD t = SUC p ==> m t IN group_carrier(FST M)) /\
        v SUBSET k DELETE j /\ CARD v = p
        ==> koszul_differential r M k x p m v =
            group_mul (FST M)
             (SND M (ring_mul r (koszul_sign r j v) (x j)) (m(j INSERT v)))
             (koszul_differential r M (k DELETE j) x p m v)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `j:num`; `p:num`; `m:(num->bool)->B`; `v:num->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(v:num->bool) SUBSET k /\ ~(j IN v) /\ FINITE v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ASM_MESON_TAC[FINITE_SUBSET; FINITE_DELETE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM; FST; SND] THEN
  SUBGOAL_THEN `(k:num->bool) DIFF v = j INSERT ((k DELETE j) DIFF v)`
    SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_mul r (koszul_sign r j v) (x j)) (m(j INSERT v)) IN
    group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    ASM_SIMP_TAC[FINITE_DIFF; FINITE_DELETE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_DELETE]);;

let KOSZUL_DIFFERENTIAL_INSERT = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x j p m s.
        module r M /\ FINITE k /\ j IN k /\
        (!i. i IN k ==> x i IN ring_carrier r) /\
        (!t. t SUBSET k /\ CARD t = SUC(SUC p)
             ==> m t IN group_carrier(FST M)) /\
        s SUBSET k DELETE j /\ CARD s = p
        ==> SND M (koszul_sign r j s)
                  (koszul_differential r M k x (SUC p) m (j INSERT s)) =
            group_inv (FST M)
             (koszul_differential r M (k DELETE j) x p
                (\u. SND M (koszul_sign r j u) (m(j INSERT u))) s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `j:num`; `p:num`; `m:(num->bool)->B`; `s:num->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(s:num->bool) SUBSET k /\ ~(j IN s) /\ FINITE s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ASM_MESON_TAC[FINITE_SUBSET; FINITE_DELETE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j INSERT s:num->bool) SUBSET k /\ CARD(j INSERT s) = SUC p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `s SUBSET k DELETE j /\ CARD(s:num->bool) = p`
  (fun th -> REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM;
                         FST; SND; th]) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(k:num->bool) DIFF (j INSERT s) = (k DELETE j) DIFF s`
    SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!i. i IN (k DELETE j) DIFF s
        ==> i IN k /\ ~(i = j) /\ ~(i IN s) /\
            (x:num->A) i IN ring_carrier r /\
            (m:(num->bool)->B) (i INSERT j INSERT s) IN group_carrier G /\
            m (j INSERT i INSERT s) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_DELETE] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES; FINITE_INSERT; IN_INSERT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`G:B group`; `G:B group`] GROUP_SUM_HOMOMORPHIC_IMAGE) o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[KOSZUL_SIGN];
      MATCH_MP_TAC FINITE_RESTRICT THEN
      ASM_SIMP_TAC[FINITE_DIFF; FINITE_DELETE];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_INV o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN
      ASM_SIMP_TAC[FINITE_DIFF; FINITE_DELETE];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `i INSERT j INSERT s = j INSERT i INSERT (s:num->bool)`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th);
                 GSYM(MATCH_MP MODULE_NEG_SMUL th); RING_MUL; KOSZUL_SIGN]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `j:num`; `s:num->bool`]
    KOSZUL_SIGN_SWAP) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `s:num->bool`] KOSZUL_SIGN) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:num`; `s:num->bool`] KOSZUL_SIGN) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:num`; `i INSERT s:num->bool`] KOSZUL_SIGN) THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `j INSERT s:num->bool`] KOSZUL_SIGN) THEN
  UNDISCH_TAC `(x:num->A) i IN ring_carrier r` THEN
  SPEC_TAC(`koszul_sign (r:A ring) i (j INSERT s)`,`a:A`) THEN
  SPEC_TAC(`koszul_sign (r:A ring) j (i INSERT s)`,`b:A`) THEN
  SPEC_TAC(`koszul_sign (r:A ring) i s`,`c:A`) THEN
  SPEC_TAC(`koszul_sign (r:A ring) j s`,`d:A`) THEN
  SPEC_TAC(`(x:num->A) i`,`u:A`) THEN
  CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* Cycles and boundaries modulo a submodule; peeling off indices.            *)
(* ------------------------------------------------------------------------- *)

let koszul_cycles = new_definition
 `koszul_cycles (r:A ring) (M:B group#(A->B->B)) k (x:num->A) N p =
        {m | (!t. t SUBSET k /\ CARD t = p ==> m t IN group_carrier(FST M)) /\
             (!v. v SUBSET k /\ SUC(CARD v) = p
                  ==> koszul_differential r M k x (CARD v) m v IN N)}`;;

let koszul_boundaries = new_definition
 `koszul_boundaries (r:A ring) (M:B group#(A->B->B)) k (x:num->A) N p =
        {m | (!t. t SUBSET k /\ CARD t = p ==> m t IN group_carrier(FST M)) /\
             ?w. (!t. t SUBSET k /\ CARD t = SUC p ==> w t IN
                  group_carrier(FST M)) /\
                 !t. t SUBSET k /\ CARD t = p
                     ==> group_div (FST M) (m t)
                       (koszul_differential r M k x p w t) IN N}`;;

let KOSZUL_PEEL_ONE_CYCLES = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x j N p c'.
        module r M /\ FINITE k /\ j IN k /\
        (!i. i IN k ==> x i IN ring_carrier r) /\
        submodule r M N /\ module_regular_mod r M N (x j) /\
        c' IN koszul_cycles r M (k DELETE j) x
               (group_setmul (FST M) N
                  (IMAGE (SND M (x j)) (group_carrier(FST M)))) p
        ==> ?c. c IN koszul_cycles r M k x N p /\
                !t. t SUBSET k DELETE j /\ CARD t = p ==> c t = c' t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `j:num`; `N:B->bool`; `p:num`; `c':(num->bool)->B`] THEN
  REWRITE_TAC[koszul_cycles; IN_ELIM_THM; module_regular_mod; FST; SND;
              IN_SETMUL_IMAGE_SMUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "reg"))
   (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "cd")))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(N:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN N ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(k DELETE (j:num))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN k DELETE j ==> (x:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC)
   (SPEC `p:num` num_CASES) THENL
   [EXISTS_TAC `c':(num->bool)->B` THEN REWRITE_TAC[NOT_SUC] THEN
    X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `t:num->bool = {}` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[CARD_EQ_0; FINITE_SUBSET]; ALL_TAC] THEN
    REMOVE_THEN "cc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[EMPTY_SUBSET];
    ALL_TAC] THEN
  REMOVE_THEN "cd"
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:(num->bool)->B`
   (X_CHOOSE_THEN `zcy:(num->bool)->B` (LABEL_TAC "cz0"))) THEN
  SUBGOAL_THEN
   `!v. v SUBSET k DELETE j /\ CARD v = q
        ==> (nn:(num->bool)->B) v IN N /\
            (zcy:(num->bool)->B) v IN group_carrier G /\
            koszul_differential r (G,e) (k DELETE j) x q c' v =
            group_mul G (nn v) ((e:A->B->B) ((x:num->A) j) (zcy v))`
  (LABEL_TAC "cz") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "cz0" (MP_TAC o SPEC `v:num->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* zcy is a cycle modulo N on k DELETE j *)
  SUBGOAL_THEN
   `!s. s SUBSET k DELETE (j:num) /\ SUC(CARD s) = q
        ==> koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
              (x:num->A) (CARD s) (zcy:(num->bool)->B) s IN N`
  (LABEL_TAC "zc") THENL
   [X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    USE_THEN "reg" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                     `x:num->A`; `CARD(s:num->bool)`; `zcy:(num->bool)->B`;
                     `s:num->bool`] KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                   `x:num->A`; `CARD(s:num->bool)`; `zcy:(num->bool)->B`;
                   `(x:num->A) j`; `s:num->bool`] KOSZUL_DIFFERENTIAL_SMUL) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
      USE_THEN "cz" (MP_TAC o C MP
       (CONJ (ASSUME `(t:num->bool) SUBSET k DELETE j`)
             (ASSUME `CARD(t:num->bool) = SUC(CARD(s:num->bool))`)) o
       SPEC `t:num->bool`) THEN SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
        (x:num->A) (CARD(s:num->bool)) (\t. e (x j) ((zcy:(num->bool)->B) t)) =
      koszul_differential r (G,e) (k DELETE j) x (CARD s)
        (\t. group_mul G (group_inv G ((nn:(num->bool)->B) t))
               (koszul_differential r (G,e) (k DELETE j) x (SUC(CARD s)) c' t))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC KOSZUL_DIFFERENTIAL_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
      USE_THEN "cz" (MP_TAC o C MP
         (CONJ (ASSUME `(t:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(t:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `t:num->bool`) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(nn:(num->bool)->B) t IN group_carrier G /\
        (e:A->B->B) ((x:num->A) j) ((zcy:(num->bool)->B) t) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_MESON_TAC[];
          FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`; `x:num->A`;
      `CARD(s:num->bool)`; `\t. group_inv G ((nn:(num->bool)->B) t)`;
      `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
         (x:num->A) (SUC(CARD(s:num->bool))) (c':(num->bool)->B)`;
      `s:num->bool`] KOSZUL_DIFFERENTIAL_MUL)) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_INV THEN
        USE_THEN "cz" (MP_TAC o C MP
         (CONJ (ASSUME `(t:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(t:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `t:num->bool`) THEN
        ASM_MESON_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                       `x:num->A`; `SUC(CARD(s:num->bool))`;
                       `c':(num->bool)->B`; `t:num->bool`]
          KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
        ASM_REWRITE_TAC[FST]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`; `x:num->A`;
      `CARD(s:num->bool)`; `nn:(num->bool)->B`; `s:num->bool`]
     KOSZUL_DIFFERENTIAL_INV) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
      USE_THEN "cz" (MP_TAC o C MP
         (CONJ (ASSUME `(t:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(t:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `t:num->bool`) THEN
      ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`; `x:num->A`;
      `CARD(s:num->bool)`; `c':(num->bool)->B`]
     KOSZUL_DIFFERENTIAL_DIFFERENTIAL) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REMOVE_THEN "cc" MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
        (x:num->A) (CARD(s:num->bool)) (nn:(num->bool)->B) s IN N`
    ASSUME_TAC THENL
     [MATCH_MP_TAC KOSZUL_DIFFERENTIAL_IN_SUBMODULE THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
      USE_THEN "cz" (MP_TAC o C MP
         (CONJ (ASSUME `(t:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(t:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `t:num->bool`) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The lift c *)
  ABBREV_TAC
   `c = \t. if (j:num) IN t
            then (e:A->B->B) (koszul_sign r j (t DELETE j))
                   (group_inv G ((zcy:(num->bool)->B) (t DELETE j)))
            else (c':(num->bool)->B) t` THEN
  SUBGOAL_THEN
   `(!t. ~((j:num) IN t) ==> (c:(num->bool)->B) t = c' t) /\
    (!u. ~((j:num) IN u)
         ==> (c:(num->bool)->B) (j INSERT u) =
             (e:A->B->B) (koszul_sign r j u)
               (group_inv G ((zcy:(num->bool)->B) u)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[IN_INSERT] THEN
    SIMP_TAC[SET_RULE `~((j:num) IN u) ==> (j INSERT u) DELETE j = u`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET k /\ CARD t = SUC q /\ (j:num) IN t
        ==> t DELETE j SUBSET k DELETE j /\ CARD(t DELETE j) = q`
  (LABEL_TAC "tdel") THENL
   [X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(t:num->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[CARD_DELETE] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET k /\ CARD t = SUC q
        ==> (c:(num->bool)->B) t IN group_carrier G`
  (LABEL_TAC "ccar") THENL
   [X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(j:num) IN t` THENL
     [SUBGOAL_THEN `t = (j:num) INSERT (t DELETE j) /\ ~(j IN t DELETE j)`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ONCE_ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      REWRITE_TAC[KOSZUL_SIGN] THEN MATCH_MP_TAC GROUP_INV THEN
      SUBGOAL_THEN
       `(t:num->bool) DELETE j SUBSET k DELETE j /\ CARD(t DELETE j) = q`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "cz" (MP_TAC o C MP (ASSUME
        `(t:num->bool) DELETE j SUBSET k DELETE j /\ CARD(t DELETE j) = q`) o
        SPEC `(t:num->bool) DELETE j`) THEN
      SIMP_TAC[];
      ASM_SIMP_TAC[] THEN USE_THEN "cc" MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `c:(num->bool)->B` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]] THEN
  CONJ_TAC THENL [USE_THEN "ccar" MATCH_ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `v:num->bool` THEN REWRITE_TAC[SUC_INJ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(j:num) IN v` THENL
   [ALL_TAC;
    (* j not in v *)
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                   `x:num->A`; `j:num`; `q:num`; `c:(num->bool)->B`;
                   `v:num->bool`] KOSZUL_DIFFERENTIAL_DELETE) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(USE_THEN "ccar" MATCH_ACCEPT_TAC) THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(v:num->bool) SUBSET k DELETE j` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
        (x:num->A) q (c:(num->bool)->B) v =
      koszul_differential r (G,e) (k DELETE j) x q c' v`
    SUBST1_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC KOSZUL_DIFFERENTIAL_EQ THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "cz" (MP_TAC o C MP
       (CONJ (ASSUME `(v:num->bool) SUBSET k DELETE j`)
             (ASSUME `CARD(v:num->bool) = q`)) o
       SPEC `v:num->bool`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_mul r (koszul_sign r j v) ((x:num->A) j))
        (e (koszul_sign r j v) (group_inv G ((zcy:(num->bool)->B) v))) =
      group_inv G (e (x j) (zcy v))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); KOSZUL_SIGN;
                     RING_MUL; GROUP_INV]) THEN
      SUBGOAL_THEN
       `ring_mul r (ring_mul r (koszul_sign r j v) ((x:num->A) j))
                   (koszul_sign r j v) = x j`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `j:num`; `v:num->bool`]
          KOSZUL_SIGN_MUL_SELF) THEN
        MP_TAC(ISPECL [`r:A ring`; `j:num`; `v:num->bool`] KOSZUL_SIGN) THEN
        UNDISCH_TAC `(x:num->A) j IN ring_carrier r` THEN
        SPEC_TAC(`koszul_sign (r:A ring) j v`,`a:A`) THEN
        SPEC_TAC(`(x:num->A) j`,`b:A`) THEN
        CONV_TAC RING_RULE;
        FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_INV th])];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(nn:(num->bool)->B) v IN group_carrier G /\
      (e:A->B->B) ((x:num->A) j) ((zcy:(num->bool)->B) v) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((nn:(num->bool)->B) v)
        ((e:A->B->B) ((x:num->A) j) ((zcy:(num->bool)->B) v)) =
      group_mul G (e (x j) (zcy v)) (nn v)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                 GROUP_INV]] THEN
  (* j in v *)
  SUBGOAL_THEN
   `v = (j:num) INSERT (v DELETE j) /\ ~(j IN v DELETE j) /\
    v DELETE j SUBSET k DELETE j /\ q = SUC(CARD(v DELETE j))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[]; SET_TAC[]; ASM SET_TAC[];
      ASM_SIMP_TAC[CARD_DELETE] THEN
      SUBGOAL_THEN `~(CARD(v:num->bool) = 0)` MP_TAC THENL
       [ASM_SMT_TAC[CARD_EQ_0; MEMBER_NOT_EMPTY]; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `s = (v:num->bool) DELETE j` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
                (fun th -> concl th = `q = SUC(CARD(s:num->bool))`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check
                (fun th -> concl th = `v = (j:num) INSERT s`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                 `x:num->A`; `j:num`; `CARD(s:num->bool)`;
                 `c:(num->bool)->B`; `s:num->bool`]
    KOSZUL_DIFFERENTIAL_INSERT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "ccar" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
      (x:num->A) (CARD(s:num->bool))
      (\u. (e:A->B->B) (koszul_sign r j u) ((c:(num->bool)->B) (j INSERT u))) =
    koszul_differential r (G,e) (k DELETE j) x (CARD s)
      (\u. group_inv G ((zcy:(num->bool)->B) u))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC KOSZUL_DIFFERENTIAL_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((j:num) IN u)` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(zcy:(num->bool)->B) u IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "cz" (MP_TAC o C MP
       (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
             (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
       SPEC `u:num->bool`) THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); KOSZUL_SIGN; GROUP_INV;
                   KOSZUL_SIGN_MUL_SELF; MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`; `x:num->A`;
    `CARD(s:num->bool)`; `zcy:(num->bool)->B`; `s:num->bool`]
   KOSZUL_DIFFERENTIAL_INV) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
    USE_THEN "cz" (MP_TAC o C MP
       (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
             (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
       SPEC `u:num->bool`) THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
      (x:num->A) (CARD(s:num->bool)) (zcy:(num->bool)->B) s IN N`
  ASSUME_TAC THENL
   [USE_THEN "zc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `koszul_differential (r:A ring) (G:B group,e:A->B->B) k
      (x:num->A) (SUC(CARD(s:num->bool))) (c:(num->bool)->B) (j INSERT s)
    IN group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                   `x:num->A`; `SUC(CARD(s:num->bool))`; `c:(num->bool)->B`;
                   `(j:num) INSERT s`] KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `FINITE(s:num->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; INSERT_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_INV; KOSZUL_DIFFERENTIAL_IN_CARRIER] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `koszul_differential (r:A ring) (G:B group,e:A->B->B) k
      (x:num->A) (SUC(CARD(s:num->bool))) (c:(num->bool)->B) (j INSERT s) =
    (e:A->B->B) (koszul_sign r j s)
      (e (koszul_sign r j s)
         (koszul_differential r (G,e) k x (SUC(CARD s)) c (j INSERT s)))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); KOSZUL_SIGN;
                   KOSZUL_SIGN_MUL_SELF; MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  ASM_REWRITE_TAC[KOSZUL_SIGN]);;

let KOSZUL_PEEL_ONE_BOUNDARIES = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x j N p c.
        module r M /\ FINITE k /\ j IN k /\
        (!i. i IN k ==> x i IN ring_carrier r) /\
        submodule r M N /\ module_regular_mod r M N (x j) /\
        c IN koszul_cycles r M k x N p /\
        c IN koszul_boundaries r M (k DELETE j) x
               (group_setmul (FST M) N
                  (IMAGE (SND M (x j)) (group_carrier(FST M)))) p
        ==> c IN koszul_boundaries r M k x N p`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `j:num`; `N:B->bool`; `p:num`; `c:(num->bool)->B`] THEN
  REWRITE_TAC[koszul_cycles; koszul_boundaries; IN_ELIM_THM;
              module_regular_mod; FST; SND; IN_SETMUL_IMAGE_SMUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "reg"))
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "cd"))
     (CONJUNCTS_THEN2 (LABEL_TAC "bc")
        (X_CHOOSE_THEN `w:(num->bool)->B`
          (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wd"))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(N:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN N ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(k DELETE (j:num))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN k DELETE j ==> (x:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "cc" MATCH_ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "wd"
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:(num->bool)->B`
   (X_CHOOSE_THEN `zcy:(num->bool)->B` (LABEL_TAC "bz"))) THEN
  (* The witness W *)
  ABBREV_TAC
   `W = \t. if (j:num) IN t
            then (e:A->B->B) (koszul_sign r j (t DELETE j))
                   ((zcy:(num->bool)->B) (t DELETE j))
            else (w:(num->bool)->B) t` THEN
  SUBGOAL_THEN
   `(!t. ~((j:num) IN t) ==> (W:(num->bool)->B) t = w t) /\
    (!u. ~((j:num) IN u)
         ==> (W:(num->bool)->B) (j INSERT u) =
             (e:A->B->B) (koszul_sign r j u) ((zcy:(num->bool)->B) u))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_INSERT] THEN
    SIMP_TAC[SET_RULE `~((j:num) IN u) ==> (j INSERT u) DELETE j = u`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET k /\ CARD t = SUC p /\ (j:num) IN t
        ==> t DELETE j SUBSET k DELETE j /\ CARD(t DELETE j) = p`
  (LABEL_TAC "tdel") THENL
   [X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(t:num->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[CARD_DELETE] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET k /\ CARD t = SUC p
        ==> (W:(num->bool)->B) t IN group_carrier G`
  (LABEL_TAC "Wcar") THENL
   [X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(j:num) IN t` THENL
     [SUBGOAL_THEN `t = (j:num) INSERT (t DELETE j) /\ ~(j IN t DELETE j)`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ONCE_ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      REWRITE_TAC[KOSZUL_SIGN] THEN
      SUBGOAL_THEN
       `(t:num->bool) DELETE j SUBSET k DELETE j /\ CARD(t DELETE j) = p`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "bz" (MP_TAC o C MP (ASSUME
        `(t:num->bool) DELETE j SUBSET k DELETE j /\ CARD(t DELETE j) = p`) o
        SPEC `(t:num->bool) DELETE j`) THEN
      SIMP_TAC[];
      ASM_SIMP_TAC[] THEN USE_THEN "wc" MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `W:(num->bool)->B` THEN
  CONJ_TAC THENL [USE_THEN "Wcar" MATCH_ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(t:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `(j:num) IN t` THENL
   [ALL_TAC;
    (* j not in t *)
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                   `x:num->A`; `j:num`; `p:num`; `W:(num->bool)->B`;
                   `t:num->bool`] KOSZUL_DIFFERENTIAL_DELETE) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(USE_THEN "Wcar" MATCH_ACCEPT_TAC) THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(t:num->bool) SUBSET k DELETE j` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
        (x:num->A) p (W:(num->bool)->B) t =
      koszul_differential r (G,e) (k DELETE j) x p w t`
    SUBST1_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC KOSZUL_DIFFERENTIAL_EQ THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "bz" (MP_TAC o C MP
       (CONJ (ASSUME `(t:num->bool) SUBSET k DELETE j`)
             (ASSUME `CARD(t:num->bool) = p`)) o
       SPEC `t:num->bool`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_mul r (koszul_sign r j t) ((x:num->A) j))
        (e (koszul_sign r j t) ((zcy:(num->bool)->B) t)) =
      e (x j) (zcy t)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); KOSZUL_SIGN;
                     RING_MUL]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `j:num`; `t:num->bool`]
        KOSZUL_SIGN_MUL_SELF) THEN
      MP_TAC(ISPECL [`r:A ring`; `j:num`; `t:num->bool`] KOSZUL_SIGN) THEN
      UNDISCH_TAC `(x:num->A) j IN ring_carrier r` THEN
      SPEC_TAC(`koszul_sign (r:A ring) j t`,`a:A`) THEN
      SPEC_TAC(`(x:num->A) j`,`b:A`) THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:(num->bool)->B) t IN group_carrier G /\
      koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
        (x:num->A) p (w:(num->bool)->B) t IN group_carrier G /\
      (e:A->B->B) (x j) ((zcy:(num->bool)->B) t) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "cc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                       `x:num->A`; `p:num`; `w:(num->bool)->B`;
                       `t:num->bool`] KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
        ASM_REWRITE_TAC[FST];
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div G ((c:(num->bool)->B) t)
        (group_mul G ((e:A->B->B) ((x:num->A) j) ((zcy:(num->bool)->B) t))
          (koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
             x p (w:(num->bool)->B) t)) =
      group_mul G
        (group_div G (c t) (koszul_differential r (G,e) (k DELETE j) x p w t))
        (group_inv G (e (x j) (zcy t)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_INV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID; GROUP_MUL;
                 GROUP_INV]] THEN
  (* j in t *)
  SUBGOAL_THEN
   `t = (j:num) INSERT (t DELETE j) /\ ~(j IN t DELETE j) /\
    t DELETE j SUBSET k DELETE j /\ t DELETE j SUBSET k /\
    p = SUC(CARD(t DELETE j))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM SET_TAC[]; SET_TAC[]; ASM SET_TAC[]; ASM SET_TAC[];
      ASM_SIMP_TAC[CARD_DELETE] THEN
      SUBGOAL_THEN `~(CARD(t:num->bool) = 0)` MP_TAC THENL
       [ASM_SMT_TAC[CARD_EQ_0; MEMBER_NOT_EMPTY]; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `s = (t:num->bool) DELETE j` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `p = SUC(CARD(s:num->bool))`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `t = (j:num) INSERT s`)) THEN
  SUBGOAL_THEN `FINITE(s:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  (* the cycle condition of c at s, split off j *)
  SUBGOAL_THEN
   `koszul_differential (r:A ring) (G:B group,e:A->B->B) k (x:num->A)
      (CARD(s:num->bool)) (c:(num->bool)->B) s IN N`
  ASSUME_TAC THENL
   [USE_THEN "cd" (MP_TAC o C MP
      (CONJ (ASSUME `(s:num->bool) SUBSET k`) (REFL `SUC(CARD(s:num->bool))`)) o
      SPEC `s:num->bool`) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                 `x:num->A`; `j:num`; `CARD(s:num->bool)`;
                 `c:(num->bool)->B`; `s:num->bool`]
    KOSZUL_DIFFERENTIAL_DELETE) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "cc" MATCH_ACCEPT_TAC;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  (* d'(c)(s) via the decomposition of c on k DELETE j *)
  SUBGOAL_THEN
   `!u. u SUBSET k DELETE j /\ CARD u = SUC(CARD(s:num->bool))
        ==> (c:(num->bool)->B) u =
            group_mul G
             (group_mul G ((nn:(num->bool)->B) u)
                ((e:A->B->B) ((x:num->A) j) ((zcy:(num->bool)->B) u)))
             (koszul_differential r (G,e) (k DELETE j) x
                (SUC(CARD s)) (w:(num->bool)->B) u)`
  (LABEL_TAC "cdec") THENL
   [X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
    USE_THEN "bz" (MP_TAC o C MP
       (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
             (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
       SPEC `u:num->bool`) THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `(c:(num->bool)->B) u IN group_carrier G /\
      koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
        (x:num->A) (SUC(CARD(s:num->bool))) (w:(num->bool)->B) u
      IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "cc" MATCH_MP_TAC THEN ASM SET_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                       `x:num->A`; `SUC(CARD(s:num->bool))`;
                       `w:(num->bool)->B`; `u:num->bool`]
          KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
        ASM_REWRITE_TAC[FST]];
      ALL_TAC] THEN
    REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID;
                 GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
      (x:num->A) (CARD(s:num->bool)) (c:(num->bool)->B) s =
    group_mul G
     (koszul_differential r (G,e) (k DELETE j) x (CARD s)
        (nn:(num->bool)->B) s)
     ((e:A->B->B) (x j)
        (koszul_differential r (G,e) (k DELETE j) x (CARD s)
           (zcy:(num->bool)->B) s))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN
     `!u. u SUBSET k DELETE j /\ CARD u = SUC(CARD(s:num->bool))
          ==> (nn:(num->bool)->B) u IN group_carrier G /\
              (zcy:(num->bool)->B) u IN group_carrier G /\
              (e:A->B->B) ((x:num->A) j) (zcy u) IN group_carrier G /\
              group_mul G (nn u) (e (x j) (zcy u)) IN group_carrier G /\
              koszul_differential (r:A ring) (G,e) (k DELETE j) x
                 (SUC(CARD s)) (w:(num->bool)->B) u IN group_carrier G`
    (LABEL_TAC "car5") THENL
     [X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
      USE_THEN "bz" (MP_TAC o C MP
         (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `u:num->bool`) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(nn:(num->bool)->B) u IN group_carrier G /\
                    (e:A->B->B) ((x:num->A) j) ((zcy:(num->bool)->B) u) IN
                    group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[];
          FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                     `x:num->A`; `SUC(CARD(s:num->bool))`;
                     `w:(num->bool)->B`; `u:num->bool`]
        KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
        (x:num->A) (CARD(s:num->bool))
        (\u. group_mul G
              (group_mul G ((nn:(num->bool)->B) u)
                 ((e:A->B->B) (x j) ((zcy:(num->bool)->B) u)))
              (koszul_differential r (G,e) (k DELETE j) x
                 (SUC(CARD s)) (w:(num->bool)->B) u)) s` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC KOSZUL_DIFFERENTIAL_EQ THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
      USE_THEN "cdec" (MP_TAC o C MP
         (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `u:num->bool`) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`; `x:num->A`;
      `CARD(s:num->bool)`;
      `\u. group_mul G ((nn:(num->bool)->B) u)
             ((e:A->B->B) ((x:num->A) j) ((zcy:(num->bool)->B) u))`;
      `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
         (x:num->A) (SUC(CARD(s:num->bool))) (w:(num->bool)->B)`;
      `s:num->bool`] KOSZUL_DIFFERENTIAL_MUL)) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
      USE_THEN "car5" (MP_TAC o C MP
         (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `u:num->bool`) THEN
      SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`; `x:num->A`;
      `CARD(s:num->bool)`; `w:(num->bool)->B`]
     KOSZUL_DIFFERENTIAL_DIFFERENTIAL) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "wc" MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`; `x:num->A`;
      `CARD(s:num->bool)`; `nn:(num->bool)->B`;
      `\u. (e:A->B->B) ((x:num->A) j) ((zcy:(num->bool)->B) u)`;
      `s:num->bool`] KOSZUL_DIFFERENTIAL_MUL)) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
      USE_THEN "car5" (MP_TAC o C MP
         (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `u:num->bool`) THEN
      SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`; `x:num->A`;
      `CARD(s:num->bool)`; `zcy:(num->bool)->B`; `(x:num->A) j`;
      `s:num->bool`] KOSZUL_DIFFERENTIAL_SMUL) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
      USE_THEN "car5" (MP_TAC o C MP
         (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `u:num->bool`) THEN
      SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                     `x:num->A`; `CARD(s:num->bool)`; `nn:(num->bool)->B`;
                     `s:num->bool`] KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST];
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                     `x:num->A`; `CARD(s:num->bool)`; `zcy:(num->bool)->B`;
                     `s:num->bool`] KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST]];
    ALL_TAC] THEN
  (* notation *)
  ABBREV_TAC `beta = (e:A->B->B) (koszul_sign r j s)
              ((c:(num->bool)->B) (j INSERT s))` THEN
  ABBREV_TAC `delta = koszul_differential (r:A ring) (G:B group,e:A->B->B)
                        (k DELETE j) (x:num->A) (CARD(s:num->bool))
                        (zcy:(num->bool)->B) s` THEN
  ABBREV_TAC `nu = koszul_differential (r:A ring) (G:B group,e:A->B->B)
                     (k DELETE j) (x:num->A) (CARD(s:num->bool))
                     (nn:(num->bool)->B) s` THEN
  SUBGOAL_THEN `(c:(num->bool)->B) (j INSERT s) IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "cc" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARD_CLAUSES; INSERT_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(beta:B) IN group_carrier G /\ (delta:B) IN group_carrier G /\
    (nu:B) IN N`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["beta"; "delta"; "nu"] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_REWRITE_TAC[KOSZUL_SIGN];
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                     `x:num->A`; `CARD(s:num->bool)`; `zcy:(num->bool)->B`;
                     `s:num->bool`] KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST];
      MATCH_MP_TAC KOSZUL_DIFFERENTIAL_IN_SUBMODULE THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
      USE_THEN "bz" (MP_TAC o C MP
         (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
               (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
         SPEC `u:num->bool`) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* beta * delta in N by regularity *)
  SUBGOAL_THEN `group_mul G (beta:B) (delta:B) IN N` ASSUME_TAC THENL
   [USE_THEN "reg" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_mul r (koszul_sign r j s) ((x:num->A) j))
        ((c:(num->bool)->B) (j INSERT s)) = e (x j) beta`
    ASSUME_TAC THENL
     [EXPAND_TAC "beta" THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; KOSZUL_SIGN;
                     MATCH_MP MODULE_SMUL_SMUL_SYM th]);
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) && rator(concl th) = `(IN) (group_mul G
        ((e:A->B->B) (ring_mul r (koszul_sign r j s) ((x:num->A) j))
           ((c:(num->bool)->B) (j INSERT s)))
        (group_mul G nu (e (x j) delta)))`)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(e:A->B->B) ((x:num->A) j) (beta:B) IN group_carrier G /\
      e (x j) (delta:B) IN group_carrier G /\ (nu:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) ((x:num->A) j) (beta:B)) (e (x j) (delta:B)) =
      group_mul G (group_mul G (e (x j) beta) (group_mul G nu (e (x j) delta)))
                  (group_inv G nu)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (nu:B) ((e:A->B->B) ((x:num->A) j) (delta:B)) =
        group_mul G (e (x j) delta) nu`
      SUBST1_TAC THENL [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                   GROUP_INV; GROUP_MUL];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    ALL_TAC] THEN
  (* d_k(W)(j INSERT s) via the insert formula *)
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                 `x:num->A`; `j:num`; `CARD(s:num->bool)`;
                 `W:(num->bool)->B`; `s:num->bool`]
    KOSZUL_DIFFERENTIAL_INSERT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "Wcar" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
      (x:num->A) (CARD(s:num->bool))
      (\u. (e:A->B->B) (koszul_sign r j u) ((W:(num->bool)->B) (j INSERT u))) =
    koszul_differential r (G,e) (k DELETE j) x (CARD s) (zcy:(num->bool)->B)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC KOSZUL_DIFFERENTIAL_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((j:num) IN u)` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(zcy:(num->bool)->B) u IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "bz" (MP_TAC o C MP
       (CONJ (ASSUME `(u:num->bool) SUBSET k DELETE j`)
             (ASSUME `CARD(u:num->bool) = SUC(CARD(s:num->bool))`)) o
       SPEC `u:num->bool`) THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); KOSZUL_SIGN;
                   KOSZUL_SIGN_MUL_SELF; MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `koszul_differential (r:A ring) (G:B group,e:A->B->B) k
      (x:num->A) (SUC(CARD(s:num->bool))) (W:(num->bool)->B) (j INSERT s)
    IN group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                   `x:num->A`; `SUC(CARD(s:num->bool))`; `W:(num->bool)->B`;
                   `(j:num) INSERT s`] KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARD_CLAUSES; INSERT_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN group_carrier G
          ==> z = (e:A->B->B) (koszul_sign r j s) (e (koszul_sign r j s) z)`
  (LABEL_TAC "twice") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); KOSZUL_SIGN;
                   KOSZUL_SIGN_MUL_SELF; MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div G ((c:(num->bool)->B) (j INSERT s))
      (koszul_differential (r:A ring) (G:B group,e:A->B->B) k
        (x:num->A) (SUC(CARD(s:num->bool))) (W:(num->bool)->B) (j INSERT s))
    IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  USE_THEN "twice" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th o check
    (fun th -> rator(concl th) =
     `(IN) (group_div G ((c:(num->bool)->B) (j INSERT s))
      (koszul_differential (r:A ring) (G:B group,e:A->B->B) k
        (x:num->A) (SUC(CARD(s:num->bool))) (W:(num->bool)->B)
          (j INSERT s)))`))) THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  REWRITE_TAC[KOSZUL_SIGN] THEN
  FIRST_ASSUM(fun th ->
              ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_DIV th; KOSZUL_SIGN]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_INV]);;

let KOSZUL_CYCLES_DELETE = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x j N p c.
        module r M /\ FINITE k /\ j IN k /\
        (!i. i IN k ==> x i IN ring_carrier r) /\ submodule r M N /\
        c IN koszul_cycles r M k x N p
        ==> c IN koszul_cycles r M (k DELETE j) x
                   (group_setmul (FST M) N
                      (IMAGE (SND M (x j)) (group_carrier(FST M)))) p`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `j:num`; `N:B->bool`; `p:num`; `c:(num->bool)->B`] THEN
  REWRITE_TAC[koszul_cycles; IN_ELIM_THM; IN_SETMUL_IMAGE_SMUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "cd"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "cc" MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:num->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `(v:num->bool) SUBSET k /\ ~((j:num) IN v)` STRIP_ASSUME_TAC
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                 `x:num->A`; `j:num`; `CARD(v:num->bool)`; `c:(num->bool)->B`;
                 `v:num->bool`] KOSZUL_DIFFERENTIAL_DELETE) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "cc" MATCH_ACCEPT_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(c:(num->bool)->B) (j INSERT v) IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "cc" MATCH_MP_TAC THEN
    SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; INSERT_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`koszul_differential (r:A ring) (G:B group,e:A->B->B) k (x:num->A)
       (CARD(v:num->bool)) (c:(num->bool)->B) v`;
    `group_inv G ((e:A->B->B) (koszul_sign r j v)
                    ((c:(num->bool)->B) (j INSERT v)))`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_INV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_REWRITE_TAC[KOSZUL_SIGN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(e:A->B->B) ((x:num->A) j)
       (group_inv G (e (koszul_sign r j v) ((c:(num->bool)->B) (j INSERT v)))) =
    group_inv G (e (ring_mul r (koszul_sign r j v) (x j)) (c (j INSERT v)))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_INV th; MATCH_MP MODULE_SMUL th;
                   MATCH_MP MODULE_MUL_SMUL th; KOSZUL_SIGN]) THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
    ASM_SIMP_TAC[KOSZUL_SIGN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_mul r (koszul_sign r j v) ((x:num->A) j))
       ((c:(num->bool)->B) (j INSERT v)) IN group_carrier G /\
    koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
      (x:num->A) (CARD(v:num->bool)) (c:(num->bool)->B) v IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN];
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k DELETE (j:num)`;
                     `x:num->A`; `CARD(v:num->bool)`; `c:(num->bool)->B`;
                     `v:num->bool`] KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G
      ((e:A->B->B) (ring_mul r (koszul_sign r j v) ((x:num->A) j))
         ((c:(num->bool)->B) (j INSERT v)))
      (koszul_differential (r:A ring) (G:B group,e:A->B->B) (k DELETE j)
         x (CARD(v:num->bool)) c v) =
    group_mul G
      (koszul_differential r (G,e) (k DELETE j) x (CARD v) c v)
      (e (ring_mul r (koszul_sign r j v) (x j)) (c (j INSERT v)))`
  SUBST1_TAC THENL [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID; GROUP_INV;
               GROUP_MUL]);;

let KOSZUL_PEEL = prove
 (`!(r:A ring) (M:B group#(A->B->B)) x n (h:num->num) k N p.
        module r M /\ FINITE k /\ (!i. i IN k ==> x i IN ring_carrier r) /\
        submodule r M N /\
        (!i. i < n ==> h i IN k) /\
        (!i j. i < n /\ j < n /\ h i = h j ==> i = j) /\
        module_weakly_regular_from r M N (list_of_seq (x o h) n)
        ==> (!c'. c' IN koszul_cycles r M (k DIFF IMAGE h {i | i < n}) x
                         (module_seq_span M N (list_of_seq (x o h) n)) p
                  ==> ?c. c IN koszul_cycles r M k x N p /\
                          !t. t SUBSET k DIFF IMAGE h {i | i < n} /\ CARD t = p
                              ==> c t = c' t) /\
            (!c. c IN koszul_cycles r M k x N p /\
                 c IN koszul_boundaries r M (k DIFF IMAGE h {i | i < n}) x
                        (module_seq_span M N (list_of_seq (x o h) n)) p
                 ==> c IN koszul_boundaries r M k x N p)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `x:num->A`] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; IMAGE_CLAUSES; DIFF_EMPTY; LIST_OF_SEQ;
                module_seq_span] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `c':(num->bool)->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`h:num->num`; `k:num->bool`; `N:B->bool`; `p:num`] THEN
  REWRITE_TAC[LIST_OF_SEQ; module_weakly_regular_from; module_seq_span] THEN
  REWRITE_TAC[o_THM; FST; SND] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM o_ASSOC]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(h:num->num) o SUC`; `k DELETE ((h:num->num) 0)`;
    `group_setmul G (N:B->bool) (IMAGE ((e:A->B->B) ((x:num->A) (h 0)))
                                       (group_carrier G))`;
    `p:num`]) THEN
  REWRITE_TAC[GSYM o_ASSOC; FST; SND] THEN
  SUBGOAL_THEN `!i. i < SUC n ==> (h:num->num) i IN k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:num->num) 0 IN k` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x:num->A) ((h:num->num) 0) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; o_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        DISCH_TAC THEN
        SUBGOAL_THEN `SUC i = 0` MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
          ARITH_TAC]];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `SUC i = SUC j` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `k DIFF IMAGE (h:num->num) {i | i < SUC n} =
    (k DELETE h 0) DIFF IMAGE (h o SUC) {i | i < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_DELETE; IN_IMAGE;
                IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `y:num` THEN
    SUBGOAL_THEN
     `(?i. y = (h:num->num) i /\ i < SUC n) <=>
      y = h 0 \/ (?i. y = h (SUC i) /\ i < n)`
    (fun th -> REWRITE_TAC[th] THEN CONV_TAC TAUT) THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
       (SPEC `i:num` num_CASES) THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[];
        DISJ2_TAC THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC];
      STRIP_TAC THENL
       [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ihc") (LABEL_TAC "ihb")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c':(num->bool)->B` THEN DISCH_TAC THEN
    USE_THEN "ihc" (MP_TAC o SPEC `c':(num->bool)->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:(num->bool)->B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                   `x:num->A`; `(h:num->num) 0`; `N:B->bool`; `p:num`;
                   `c1:(num->bool)->B`] KOSZUL_PEEL_ONE_CYCLES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(num->bool)->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:(num->bool)->B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(c1:(num->bool)->B) t` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    X_GEN_TAC `c:(num->bool)->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                   `x:num->A`; `(h:num->num) 0`; `N:B->bool`; `p:num`;
                   `c:(num->bool)->B`] KOSZUL_PEEL_ONE_BOUNDARIES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ihb" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`;
                   `x:num->A`; `(h:num->num) 0`; `N:B->bool`; `p:num`;
                   `c:(num->bool)->B`] KOSZUL_CYCLES_DELETE) THEN
    ASM_REWRITE_TAC[FST; SND]]);;

let KOSZUL_CYCLES_TOP = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x N c.
        module r M /\ submodule r M N /\ FINITE k /\
        (!i. i IN k ==> x i IN ring_carrier r)
        ==> (c IN koszul_cycles r M k x N (CARD k) <=>
             c k IN group_carrier(FST M) /\
             !i. i IN k ==> SND M (x i) (c k) IN N)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `N:B->bool`; `c:(num->bool)->B`] THEN
  STRIP_TAC THEN REWRITE_TAC[koszul_cycles; IN_ELIM_THM] THEN
  SUBGOAL_THEN `!t. t SUBSET k /\ CARD t = CARD k <=> t = (k:num->bool)`
  (fun th -> REWRITE_TAC[th; FORALL_UNWIND_THM2]) THENL
   [GEN_TAC THEN EQ_TAC THENL
     [ASM_MESON_TAC[CARD_SUBSET_EQ]; SIMP_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(c:(num->bool)->B) k IN group_carrier G` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i a. i IN k /\ a IN ring_carrier r
          ==> ((e:A->B->B) (ring_mul r (koszul_sign r i (k DELETE i)) a)
                 ((c:(num->bool)->B) k) IN N <=>
               e a (c k) IN N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) a ((c:(num->bool)->B) k) IN group_carrier G`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th;
                                       KOSZUL_SIGN]) THEN
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `(e:A->B->B) a ((c:(num->bool)->B) k) =
        e (koszul_sign r i (k DELETE i))
          (e (koszul_sign r i (k DELETE i)) (e a (c k)))`
      SUBST1_TAC THENL
       [FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); KOSZUL_SIGN;
                       KOSZUL_SIGN_MUL_SELF; MATCH_MP MODULE_1_SMUL th]);
        ALL_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
    ASM_REWRITE_TAC[KOSZUL_SIGN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> koszul_differential r (G,e) k x (CARD(k DELETE i)) c (k DELETE i) =
            (e:A->B->B) (ring_mul r (koszul_sign r i (k DELETE i)) (x i))
              ((c:(num->bool)->B) k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM; FST; SND] THEN
    REWRITE_TAC[DELETE_SUBSET] THEN
    SUBGOAL_THEN `k DIFF (k DELETE i) = {i:num}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GROUP_SUM_SING] THEN
    SUBGOAL_THEN `i INSERT (k DELETE i) = (k:num->bool)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_mul r (koszul_sign r i (k DELETE i)) (x i))
        ((c:(num->bool)->B) k) IN group_carrier G`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k DELETE (i:num)`) THEN
    ASM_SIMP_TAC[DELETE_SUBSET; CARD_DELETE] THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN `~(CARD(k:num->bool) = 0)` MP_TAC THENL
       [ASM_MESON_TAC[CARD_EQ_0; MEMBER_NOT_EMPTY]; ARITH_TAC];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `v:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i:num. i IN k /\ v = k DELETE i` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
       [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `((k:num->bool) DIFF v) HAS_SIZE (SUC 0)` MP_TAC THENL
       [ASM_SIMP_TAC[HAS_SIZE; FINITE_DIFF; CARD_DIFF] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[HAS_SIZE_CLAUSES] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `w:num->bool`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `a:num` THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

let KOSZUL_BOUNDARIES_TOP = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x N c.
        module r M /\ submodule r M N /\ FINITE k
        ==> (c IN koszul_boundaries r M k x N (CARD k) <=> c k IN N)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `N:B->bool`; `c:(num->bool)->B`] THEN
  STRIP_TAC THEN REWRITE_TAC[koszul_boundaries; IN_ELIM_THM] THEN
  SUBGOAL_THEN `!t. t SUBSET k /\ CARD t = CARD k <=> t = (k:num->bool)`
  (fun th -> REWRITE_TAC[th; FORALL_UNWIND_THM2]) THENL
   [GEN_TAC THEN EQ_TAC THENL
     [ASM_MESON_TAC[CARD_SUBSET_EQ]; SIMP_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. ~(t SUBSET k /\ CARD t = SUC(CARD(k:num->bool)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`t:num->bool`; `k:num->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. koszul_differential (r:A ring) (G:B group,e:A->B->B) k (x:num->A)
          (CARD k) w k = group_id G`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM; SUBSET_REFL;
                FST; SND; DIFF_EQ_EMPTY] THEN
    GEN_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `(c:(num->bool)->B) k IN group_carrier G` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID]; ASM SET_TAC[]]);;

let KOSZUL_CYCLES_LINEAR = prove
 (`!(r:A ring) (M:B group#(A->B->B)) k x N p c1 c2 a b.
        module r M /\ submodule r M N /\ FINITE k /\
        (!i. i IN k ==> x i IN ring_carrier r) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c1 IN koszul_cycles r M k x N p /\ c2 IN koszul_cycles r M k x N p
        ==> (\t. group_mul (FST M) (SND M a (c1 t)) (SND M b (c2 t))) IN
            koszul_cycles r M k x N p`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:num->bool`; `x:num->A`;
    `N:B->bool`; `p:num`; `c1:(num->bool)->B`; `c2:(num->bool)->B`;
    `a:A`; `b:A`] THEN
  REWRITE_TAC[koszul_cycles; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:num->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `p:num`)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`; `x:num->A`;
    `CARD(v:num->bool)`; `\t. (e:A->B->B) a ((c1:(num->bool)->B) t)`;
    `\t. (e:A->B->B) b ((c2:(num->bool)->B) t)`; `v:num->bool`]
   KOSZUL_DIFFERENTIAL_MUL)) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`; `x:num->A`;
    `CARD(v:num->bool)`; `c1:(num->bool)->B`; `a:A`; `v:num->bool`]
   KOSZUL_DIFFERENTIAL_SMUL) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `k:num->bool`; `x:num->A`;
    `CARD(v:num->bool)`; `c2:(num->bool)->B`; `b:A`; `v:num->bool`]
   KOSZUL_DIFFERENTIAL_SMUL) THEN
  REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  CONJ_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Minors of relations as cycles.                                            *)
(* ------------------------------------------------------------------------- *)

let KOSZUL_MINORS_CYCLE = prove
 (`!(r:A ring) k y g t.
        FINITE k /\ FINITE t /\
        (!i. i IN k ==> y i IN ring_carrier r) /\
        (!i j. g i j IN ring_carrier r) /\
        (!i. i IN t ==> ring_sum r k (\j. ring_mul r (g i j) (y j)) = ring_0 r)
        ==> (\u. koszul_minor r g t u) IN
            koszul_cycles r (ring_module r) k y {ring_0 r} (CARD t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[koszul_cycles; IN_ELIM_THM; RING_MODULE_FST_SND;
              RING_ADDITIVE_GROUP] THEN
  CONJ_TAC THENL [REWRITE_TAC[koszul_minor; RING_SUM]; ALL_TAC] THEN
  X_GEN_TAC `v:num->bool` THEN STRIP_TAC THEN REWRITE_TAC[IN_SING] THEN
  SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!u w. koszul_minor (r:A ring) g u w IN ring_carrier r`
  ASSUME_TAC THENL [REWRITE_TAC[koszul_minor; RING_SUM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM;
                  RING_MODULE_FST_SND] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_DIFF] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (k DIFF v)
      (\l. ring_mul r ((y:num->A) l)
             (ring_sum r t
                (\i. ring_mul r (koszul_sign r i (t DELETE i))
                       (ring_mul r (g i l)
                          (koszul_minor r g (t DELETE i) v)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `g:num->num->A`; `t:num->bool`;
                   `v:num->bool`; `l:num`] KOSZUL_MINOR_INSERT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
      ==> ring_mul r (ring_mul r a b) c = ring_mul r b (ring_mul r a c)`) THEN
    ASM_SIMP_TAC[KOSZUL_SIGN];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r k
      (\l. ring_mul r ((y:num->A) l)
             (ring_sum r t
                (\i. ring_mul r (koszul_sign r i (t DELETE i))
                       (ring_mul r (g i l)
                          (koszul_minor r g (t DELETE i) v)))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(l:num) IN v` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `g:num->num->A`; `t:num->bool`;
                   `v:num->bool`; `l:num`] KOSZUL_MINOR_INSERT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r k
      (\l. ring_sum r t
             (\i. ring_mul r
                    (ring_mul r (koszul_sign r i (t DELETE i))
                       (koszul_minor r g (t DELETE i) v))
                    (ring_mul r (g i l) ((y:num->A) l))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
      d IN ring_carrier r
      ==> ring_mul r d (ring_mul r a (ring_mul r b c)) =
          ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
    ASM_SIMP_TAC[KOSZUL_SIGN];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  BETA_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; KOSZUL_SIGN]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL; KOSZUL_SIGN]);;

let KOSZUL_MINOR_SHIFT = prove
 (`!(r:A ring) g t u m.
        koszul_minor r g t (IMAGE (\j. m + j) u) =
        koszul_minor r (\i j. g i (m + j)) t u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[koszul_minor] THEN
  ABBREV_TAC
   `S0 = {f | (!i. i IN t ==> f i IN u) /\ (!i. ~(i IN t) ==> f i = i) /\
              (!i j. i IN t /\ j IN t /\ f i = f j ==> i = j) /\
              (!y. y IN u ==> ?i. i IN t /\ (f:num->num) i = y)}` THEN
  SUBGOAL_THEN
   `{f | (!i. i IN t ==> (f:num->num) i IN IMAGE (\j. (m:num) + j) u) /\
         (!i. ~(i IN t) ==> f i = i) /\
         (!i j. i IN t /\ j IN t /\ f i = f j ==> i = j) /\
         (!y. y IN IMAGE (\j. m + j) u ==> ?i. i IN t /\ f i = y)} =
    IMAGE (\(f:num->num) (i:num). if i IN t then m + f i else i) S0`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:num->num` THEN
    EXPAND_TAC "S0" THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a")
        (CONJUNCTS_THEN2 (LABEL_TAC "b")
          (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "d")))) THEN
      SUBGOAL_THEN `!i. i IN t ==> m <= (f:num->num) i /\ f i - m IN u`
      (LABEL_TAC "e") THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "a" (MP_TAC o C MP (ASSUME `(i:num) IN t`) o SPEC `i:num`) THEN
        DISCH_THEN(X_CHOOSE_THEN `z:num` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[ADD_SUB2; LE_ADD];
        ALL_TAC] THEN
      EXISTS_TAC `\i. if i IN t then (f:num->num) i - m else i` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) IN t` THEN
        ASM_REWRITE_TAC[] THENL
         [USE_THEN "e" (MP_TAC o C MP (ASSUME `(i:num) IN t`) o
            SPEC `i:num`) THEN
          ARITH_TAC;
          USE_THEN "b" (MP_TAC o C MP (ASSUME `~((i:num) IN t)`) o
            SPEC `i:num`) THEN
          MESON_TAC[]];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "e" (MP_TAC o C MP (ASSUME `(i:num) IN t`) o SPEC `i:num`) THEN
        MESON_TAC[];
        SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN BETA_TAC THEN STRIP_TAC THEN
        USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(if (i:num) IN t then (f:num->num) i - m else i) =
                     (if j IN t then f j - m else j)` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "e" (MP_TAC o C MP (ASSUME `(i:num) IN t`) o SPEC `i:num`) THEN
        USE_THEN "e" (MP_TAC o C MP (ASSUME `(j:num) IN t`) o SPEC `j:num`) THEN
        ARITH_TAC;
        X_GEN_TAC `z:num` THEN DISCH_TAC THEN BETA_TAC THEN
        USE_THEN "d" (MP_TAC o SPEC `m + z:num`) THEN
        ANTS_TAC THENL
         [EXISTS_TAC `z:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `h:num->num` (CONJUNCTS_THEN2 (LABEL_TAC "fh")
        (CONJUNCTS_THEN2 (LABEL_TAC "a")
          (CONJUNCTS_THEN2 (LABEL_TAC "b")
            (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "d")))))) THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        EXISTS_TAC `(h:num->num) i` THEN
        USE_THEN "fh" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fh" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
        USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(f:num->num) i = f j` THEN
        USE_THEN "fh" (fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[EQ_ADD_LCANCEL];
        X_GEN_TAC `y:num` THEN
        DISCH_THEN(X_CHOOSE_THEN `z:num` STRIP_ASSUME_TAC) THEN
        USE_THEN "d" (MP_TAC o C MP (ASSUME `(z:num) IN u`) o SPEC `z:num`) THEN
        DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "fh" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "S0" THEN REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`f1:num->num`; `f2:num->num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
      STRIP_ASSUME_TAC (LABEL_TAC "eq"))) THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) IN t` THENL
     [USE_THEN "eq" (MP_TAC o SPEC `i:num`) THEN
      REWRITE_TAC[ASSUME `(i:num) IN t`; EQ_ADD_LCANCEL];
      ASM_SMT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:num->num` THEN
  EXPAND_TAC "S0" THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  BINOP_TAC THENL
   [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    ASM_CASES_TAC `(i:num) IN t` THEN ASM_CASES_TAC `(j:num) IN t` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL];
    MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Wiebe's colon ideals.                                                     *)
(* ------------------------------------------------------------------------- *)

let LIST_OF_SEQ_EQ_ON = prove
 (`!(f:num->A) g n.
        (!i. i < n ==> f i = g i) ==> list_of_seq f n = list_of_seq g n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[list_of_seq] THEN
  DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC]);;

let SET_OF_LIST_LIST_OF_SEQ = prove
 (`!(f:num->A) n. set_of_list (list_of_seq f n) = {f i | i | i < n}`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; SET_OF_LIST_APPEND; set_of_list] THEN
  REWRITE_TAC[EXTENSION; IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM;
              LT] THEN
  MESON_TAC[]);;

let MODULE_SEQ_SPAN_RING_MODULE_LIST_OF_SEQ = prove
 (`!(r:A ring) f n.
        (!i. i < n ==> f i IN ring_carrier r)
        ==> module_seq_span (ring_module r) {ring_0 r} (list_of_seq f n) =
            ideal_generated r {f i | i | i < n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                 `list_of_seq (f:num->A) n`] MODULE_SEQ_SPAN_TRIVIAL) THEN
  REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; GSYM IN_SET_OF_LIST; SET_OF_LIST_LIST_OF_SEQ] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MODULE_IDEAL_PRODUCT_RING_MODULE; SET_OF_LIST_LIST_OF_SEQ] THEN
  SIMP_TAC[IDEAL_PROD_CARRIER; RING_IDEAL_IDEAL_GENERATED]);;

let KOSZUL_DIFFERENTIAL_RING_IDEAL = prove
 (`!(r:A ring) k x p w v.
        FINITE k /\ (!i. i IN k ==> x i IN ring_carrier r) /\
        (!t. t SUBSET k /\ CARD t = SUC p ==> w t IN ring_carrier r) /\
        v SUBSET k /\ CARD v = p
        ==> koszul_differential r (ring_module r) k x p w v IN
            ideal_generated r (IMAGE x (k DIFF v))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[koszul_differential; RESTRICTION; IN_ELIM_THM;
                  RING_MODULE_FST_SND] THEN
  SUBGOAL_THEN `FINITE(v:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_DIFF] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; KOSZUL_SIGN] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DIFF] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[IN_DIFF];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; CARD_CLAUSES]]);;

let WIEBE_TATE_CYCLE = prove
 (`!(r:A ring) n (x:num->A) f g y C.
        (!i. i < n ==> x i IN ring_carrier r) /\
        (!i j. i < n /\ j < n ==> g i j IN ring_carrier r) /\
        (!i. i < n
             ==> f i = ring_sum r {j | j < n} (\j. ring_mul r (g i j) (x j))) /\
        y = (\i. if i < n then x i else f(i - n)) /\
        C = (\i l. if l < n then (if i < n then g i l else ring_0 r)
                   else if l = n + i then ring_neg r (ring_1 r) else ring_0 r)
        ==> (\u. koszul_minor r C {i | i < n} u) IN
            koszul_cycles r (ring_module r) {i | i < n + n} y {ring_0 r} n /\
            koszul_minor r C {i | i < n} {i | i < n} =
            ring_det r {i | i < n} g /\
            koszul_minor r C {i | i < n} (IMAGE (\j. n + j) {i | i < n}) =
            ring_product r {i | i < n} (\i. ring_neg r (ring_1 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (f:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. (C:num->num->A) i j IN ring_carrier r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_NEG; RING_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `{i:num | i < n + n}`; `y:num->A`;
                   `C:num->num->A`; `{i:num | i < n}`] KOSZUL_MINORS_CYCLE) THEN
    REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{l:num | l < n + n} = {l | l < n} UNION IMAGE (\j. n + j) {j | j < n}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN EQ_TAC THENL
       [DISCH_TAC THEN ASM_CASES_TAC `l:num < n` THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `l - n:num` THEN ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_NUMSEG_LT; FINITE_IMAGE] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                  NOT_IN_EMPTY] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o
      lhand o snd) THEN
    ANTS_TAC THENL [ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_sum r {l | l < n}
        (\l. ring_mul r ((C:num->num->A) i l) ((y:num->A) l)) = (f:num->A) i /\
      ring_sum r {j | j < n}
        ((\l. ring_mul r ((C:num->num->A) i l) ((y:num->A) l)) o
         (\j. n + j)) = ring_neg r (f i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum r {j | j < n}
            (\j. ring_mul r ((g:num->num->A) i j) ((x:num->A) j))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
          SIMP_TAC[];
          CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        TRANS_TAC EQ_TRANS
         `ring_sum r {j | j < n}
            (\j. if j = i then ring_neg r ((f:num->A) i) else ring_0 r)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
          REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[EQ_ADD_LCANCEL; ARITH_RULE `~(n + j < n:num)`;
                          ADD_SUB2] THEN
          COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_MUL_LZERO; RING_1];
          REWRITE_TAC[RING_SUM_DELTA] THEN
          ASM_SIMP_TAC[IN_ELIM_THM; RING_NEG]]];
      MATCH_MP_TAC RING_ADD_RNEG THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[KOSZUL_MINOR_DIAG; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC RING_DET_EQ THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[KOSZUL_MINOR_SHIFT] THEN
    ASM_SIMP_TAC[KOSZUL_MINOR_DIAG; FINITE_NUMSEG_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_DIAGONAL o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EQ_ADD_LCANCEL] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

let WIEBE_COLON_IDEALS = prove
 (`!(r:A ring) n (x:num->A) f g.
        (!i. i < n ==> x i IN ring_carrier r) /\
        (!i j. i < n /\ j < n ==> g i j IN ring_carrier r) /\
        (!i. i < n
             ==> f i = ring_sum r {j | j < n} (\j. ring_mul r (g i j) (x j))) /\
        module_weakly_regular r (ring_module r) (list_of_seq x n) /\
        module_weakly_regular r (ring_module r) (list_of_seq f n)
        ==> ideal_quotient r (ideal_generated r {f i | i | i < n})
                             {x i | i | i < n} =
            ideal_generated r
              (ring_det r {i | i < n} g INSERT {f i | i | i < n}) /\
            ideal_quotient r (ideal_generated r {f i | i | i < n})
                             {ring_det r {i | i < n} g} =
            ideal_generated r {x i | i | i < n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (f:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUM]; ALL_TAC] THEN
  ABBREV_TAC `y = \i. if i < n then (x:num->A) i else f(i - n)` THEN
  ABBREV_TAC
   `C = \i l. if l < n then (if i < n then (g:num->num->A) i l else ring_0 r)
              else if l = n + i then ring_neg r (ring_1 r) else ring_0 r` THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`; `x:num->A`; `f:num->A`;
                 `g:num->num->A`; `y:num->A`; `C:num->num->A`]
    WIEBE_TATE_CYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `tmu = \u. koszul_minor (r:A ring) C {i:num | i < n} u` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_product (r:A ring) {i:num | i < n} (\i. ring_neg r (ring_1 r)) IN
    ring_carrier r /\
    ring_mul r (ring_product r {i:num | i < n} (\i. ring_neg r (ring_1 r)))
               (ring_product r {i:num | i < n} (\i. ring_neg r (ring_1 r))) =
    ring_1 r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_PRODUCT] THEN
    TRANS_TAC EQ_TRANS
     `ring_product (r:A ring) {i:num | i < n}
        (\i. ring_mul r (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_MUL THEN
      SIMP_TAC[FINITE_NUMSEG_LT; RING_NEG; RING_1];
      MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
      SIMP_TAC[RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_MUL_LID;
               RING_1; RING_NEG]];
    ALL_TAC] THEN
  ABBREV_TAC `eps = ring_product (r:A ring) {i:num | i < n}
                      (\i. ring_neg r (ring_1 r))` THEN
  SUBGOAL_THEN
   `(tmu:(num->bool)->A) {i | i < n} = ring_det r {i | i < n} g /\
    tmu (IMAGE (\j. n + j) {i | i < n}) = eps`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tmu" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n + n ==> (y:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:num->A) o (\j. n + j) = f /\
    list_of_seq ((y:num->A) o (\j. j)) n = list_of_seq x n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "y" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      REWRITE_TAC[ARITH_RULE `~(n + j < n:num)`; ADD_SUB2];
      MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN EXPAND_TAC "y" THEN
      SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{i:num | i < n + n} DIFF IMAGE (\j. n + j) {i | i < n} = {i | i < n} /\
    {i:num | i < n + n} DIFF IMAGE (\j. j) {i | i < n} =
    IMAGE (\j. n + j) {i | i < n}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `l:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_CASES_TAC `l:num < n` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l - n:num` o
        GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
      ASM_ARITH_TAC;
      DISCH_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN ASM_ARITH_TAC;
      STRIP_TAC THEN EXISTS_TAC `l - n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o
        GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
      ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[NOT_EXISTS_THM] THEN ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_seq_span (ring_module r) {ring_0 r} (list_of_seq (f:num->A) n) =
    ideal_generated r {f i | i | i < n} /\
    module_seq_span (ring_module r) {ring_0 r} (list_of_seq (x:num->A) n) =
    ideal_generated r {x i | i | i < n}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SEQ_SPAN_RING_MODULE_LIST_OF_SEQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule (r:A ring) (ring_module r) {ring_0 r}`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_additive_group(r:A ring)`;
                   `ring_mul(r:A ring)`]
      SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_weakly_regular_from (r:A ring) (ring_module r) {ring_0 r}
      (list_of_seq (f:num->A) n) /\
    module_weakly_regular_from r (ring_module r) {ring_0 r}
      (list_of_seq (x:num->A) n)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_weakly_regular; RING_MODULE_FST_SND;
                                RING_ADDITIVE_GROUP]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`; `y:num->A`;
                 `n:num`; `\j:num. n + j`; `{i:num | i < n + n}`;
                 `{ring_0(r:A ring)}`; `n:num`] KOSZUL_PEEL) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ARITH_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fs")
                             (LABEL_TAC "fi"))] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`; `y:num->A`;
                 `n:num`; `\j:num. j`; `{i:num | i < n + n}`;
                 `{ring_0(r:A ring)}`; `n:num`] KOSZUL_PEEL) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ARITH_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xs")
                             (LABEL_TAC "xi"))] THEN
  SUBGOAL_THEN
   `{i:num | i < n + n} DIFF {i | i < n} = IMAGE (\j. n + j) {i | i < n}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (aconv `IMAGE (\j:num. j) {i:num | i < n}`))
          (concl th))) THEN
    REWRITE_TAC[IMAGE_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (y:num->A) (IMAGE (\j. n + j) {i | i < n}) = {f i | i | i < n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; ASSUME `(y:num->A) o (\j. n + j) = f`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (y:num->A) i = x i` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (y:num->A) {i | i < n} = {x i | i | i < n}`
    ASSUME_TAC THENL
   [MP_TAC(ASSUME `!i. i < n ==> (y:num->A) i = x i`) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN koszul_boundaries r (ring_module r) {i | i < n + n} y
               {ring_0 r} n
        ==> ?w. (!t. t SUBSET {i | i < n + n} /\ CARD t = SUC n
                     ==> w t IN ring_carrier r) /\
                (!t. t SUBSET {i | i < n + n} /\ CARD t = n
                     ==> c t = koszul_differential (r:A ring) (ring_module r)
                                 {i | i < n + n} (y:num->A) n w t)`
  (LABEL_TAC "bev") THENL
   [GEN_TAC THEN
    REWRITE_TAC[koszul_boundaries; IN_ELIM_THM; RING_MODULE_FST_SND;
                RING_ADDITIVE_GROUP; IN_SING] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w:(num->bool)->A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `w:(num->bool)->A` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:(num->bool)->A) t IN ring_carrier r /\
      koszul_differential (r:A ring) (ring_module r) {i | i < n + n}
        (y:num->A) n w t IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `(c:(num->bool)->A) t`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                     `{i:num | i < n + n}`; `y:num->A`; `n:num`;
                     `w:(num->bool)->A`; `t:num->bool`]
        KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
      REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num->bool` o check (fun th ->
      can (find_term ((=) `group_div:(A)group->A->A->A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ring_mul r ((x:num->A) j) (ring_det r {i:num | i < n} g) IN
            ideal_generated r {(f:num->A) i | i | i < n}`
  (LABEL_TAC "k3") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{i:num | i < n} DELETE j SUBSET {i | i < n + n} DELETE j /\
      {i:num | i < n} DELETE j SUBSET {i | i < n + n} /\
      SUC(CARD({i:num | i < n} DELETE j)) = n /\
      j INSERT ({i:num | i < n} DELETE j) = {i | i < n} /\
      ({i:num | i < n + n} DELETE j) DIFF ({i | i < n} DELETE j) =
      IMAGE (\j. n + j) {i | i < n} /\
      j < n + n`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_DELETE; IN_ELIM_THM] THEN ARITH_TAC;
        REWRITE_TAC[SUBSET; IN_DELETE; IN_ELIM_THM] THEN ARITH_TAC;
        MP_TAC(ASSUME `j:num < n`) THEN
        SIMP_TAC[CARD_DELETE; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 CARD_NUMSEG_LT] THEN
        ARITH_TAC;
        MATCH_MP_TAC INSERT_DELETE THEN REWRITE_TAC[IN_ELIM_THM] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[GSYM(ASSUME `{i:num | i < n + n} DIFF {i | i < n} =
                                 IMAGE (\j. n + j) {i | i < n}`)] THEN
        MATCH_MP_TAC(SET_RULE
         `(j:num) IN t ==> (s DELETE j) DIFF (t DELETE j) = s DIFF t`) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ASSUME `j:num < n`) THEN ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ASSUME `(tmu:(num->bool)->A) IN
      koszul_cycles r (ring_module r) {i:num | i < n + n} (y:num->A)
                    {ring_0 r} n`) THEN
    REWRITE_TAC[koszul_cycles; IN_ELIM_THM; RING_MODULE_FST_SND;
                RING_ADDITIVE_GROUP; IN_SING] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mc")
      (MP_TAC o SPEC `{i:num | i < n} DELETE j`)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                   `{i:num | i < n + n}`; `y:num->A`; `j:num`;
                   `CARD({i:num | i < n} DELETE j)`; `tmu:(num->bool)->A`;
                   `{i:num | i < n} DELETE j`] KOSZUL_DIFFERENTIAL_DELETE) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                MODULE_RING_MODULE; FINITE_NUMSEG_LT] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ASSUME `j INSERT ({i:num | i < n} DELETE j) = {i | i < n}`;
                ASSUME `(tmu:(num->bool)->A) {i | i < n} =
                        ring_det r {i | i < n} g`;
                MP (SPEC `j:num` (ASSUME `!i. i < n ==> (y:num->A) i = x i`))
                   (ASSUME `j:num < n`)] THEN
    SUBGOAL_THEN
     `koszul_differential r (ring_module r) ({i:num | i < n + n} DELETE j)
        (y:num->A) (CARD({i:num | i < n} DELETE j)) (tmu:(num->bool)->A)
        ({i | i < n} DELETE j) IN ideal_generated r
          {(f:num->A) i | i | i < n} /\
      koszul_differential r (ring_module r) ({i:num | i < n + n} DELETE j)
        (y:num->A) (CARD({i:num | i < n} DELETE j)) (tmu:(num->bool)->A)
        ({i | i < n} DELETE j) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `{i:num | i < n + n} DELETE j`; `y:num->A`;
                       `CARD({i:num | i < n} DELETE j)`; `tmu:(num->bool)->A`;
                       `{i:num | i < n} DELETE j`]
          KOSZUL_DIFFERENTIAL_RING_IDEAL) THEN
        REWRITE_TAC[ASSUME `({i:num | i < n + n} DELETE j) DIFF
                            ({i | i < n} DELETE j) =
                            IMAGE (\j. n + j) {i | i < n}`;
                    ASSUME `IMAGE (y:num->A) (IMAGE (\j. n + j) {i | i < n}) =
                            {f i | i | i < n}`] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
         [MP_TAC(ASSUME `!i. i < n + n ==> (y:num->A) i IN ring_carrier r`) THEN
          REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN MESON_TAC[];
          X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
          USE_THEN "mc" MATCH_MP_TAC THEN CONJ_TAC THENL
           [MATCH_MP_TAC SUBSET_TRANS THEN
            EXISTS_TAC `{i:num | i < n + n} DELETE j` THEN
            ASM_REWRITE_TAC[DELETE_SUBSET];
            ASM_REWRITE_TAC[]]];
        MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                       `{i:num | i < n + n} DELETE j`; `y:num->A`;
                       `CARD({i:num | i < n} DELETE j)`; `tmu:(num->bool)->A`;
                       `{i:num | i < n} DELETE j`]
          KOSZUL_DIFFERENTIAL_IN_CARRIER) THEN
        REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `koszul_sign r j ({i:num | i < n} DELETE j) IN ring_carrier r /\
      (x:num->A) j IN ring_carrier r /\
      ring_det r {i:num | i < n} g IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[KOSZUL_SIGN; RING_DET] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        aconv (concl th) `!i. i < n ==> (x:num->A) i IN ring_carrier r`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(MESON[]
     `!z. a = z /\ z IN s ==> (a:A) IN s`) THEN
    EXISTS_TAC
     `ring_mul r (koszul_sign r j ({i:num | i < n} DELETE j))
        (ring_mul r (ring_mul r (koszul_sign r j ({i:num | i < n} DELETE j))
                                ((x:num->A) j))
                    (ring_det r {i:num | i < n} g))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `(s:A) IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ ring_mul r s s = ring_1 r
        ==> ring_mul r a b = ring_mul r s (ring_mul r (ring_mul r s a) b)`) THEN
      ASM_REWRITE_TAC[KOSZUL_SIGN_MUL_SELF];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ideal_generated r {(f:num->A) i | i | i < n}`;
      `koszul_differential r (ring_module r) ({i:num | i < n + n} DELETE j)
        (y:num->A) (CARD({i:num | i < n} DELETE j)) (tmu:(num->bool)->A)
        ({i | i < n} DELETE j)`;
      `ring_mul r (ring_mul r (koszul_sign r j ({i:num | i < n} DELETE j))
                              ((x:num->A) j))
                  (ring_det r {i:num | i < n} g)`]
     RING_IDEAL_ADD_IN_EQ) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_MUL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r (ideal_generated r {(f:num->A) i | i | i < n}) /\
    ring_ideal r (ideal_generated r {(x:num->A) i | i | i < n}) /\
    submodule r (ring_module r)
      (ideal_generated r {(f:num->A) i | i | i < n}) /\
    submodule r (ring_module r)
      (ideal_generated r {(x:num->A) i | i | i < n}) /\
    FINITE {i:num | i < n} /\ FINITE {i:num | i < n + n} /\
    FINITE (IMAGE (\j. n + j) {i:num | i < n}) /\
    CARD {i:num | i < n} = n /\
    CARD (IMAGE (\j. n + j) {i:num | i < n}) = n /\
    {i:num | i < n} SUBSET {i | i < n + n} /\
    IMAGE (\j. n + j) {i:num | i < n} SUBSET {i | i < n + n} /\
    (!i. i IN {i:num | i < n + n} ==> (y:num->A) i IN ring_carrier r) /\
    ring_det r {i:num | i < n} g IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SUBMODULE_RING_MODULE;
                FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RING_DET] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD{i:num | i < n}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN
        SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ARITH_TAC;
        REWRITE_TAC[CARD_NUMSEG_LT]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ARITH_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ideal_quotient r (ideal_generated r {(f:num->A) i | i | i < n})
                {(x:num->A) i | i | i < n} <=>
         a IN ring_carrier r /\
         !i. i < n ==> ring_mul r a (x i) IN
                       ideal_generated r {f i | i | i < n}) /\
    (!a. a IN ideal_quotient r (ideal_generated r {(f:num->A) i | i | i < n})
                {ring_det r {i:num | i < n} g} <=>
         a IN ring_carrier r /\
         ring_mul r a (ring_det r {i:num | i < n} g) IN
         ideal_generated r {f i | i | i < n})`
  (CONJUNCTS_THEN2 (LABEL_TAC "q1") (LABEL_TAC "q2")) THENL
   [REWRITE_TAC[ideal_quotient; IN_ELIM_THM; IN_SING] THEN SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `a:A` THEN
    USE_THEN "q1" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ax")) THEN
    SUBGOAL_THEN
     `(\t:num->bool. (a:A)) IN
      koszul_cycles r (ring_module r) {i:num | i < n} (y:num->A)
        (ideal_generated r {(f:num->A) i | i | i < n}) n`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                     `{i:num | i < n}`; `y:num->A`;
                     `ideal_generated r {(f:num->A) i | i | i < n}`;
                     `\t:num->bool. (a:A)`] KOSZUL_CYCLES_TOP) THEN
      REWRITE_TAC[CARD_NUMSEG_LT; MODULE_RING_MODULE; FINITE_NUMSEG_LT;
                  RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
          `!i. i < n + n ==> (y:num->A) i IN ring_carrier r`)) THEN
        UNDISCH_TAC `i:num < n` THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[MP (SPEC `i:num` (ASSUME `!i. i < n ==> (y:num->A) i = x i`))
                     (ASSUME `i:num < n`)] THEN
      MP_TAC(ISPECL [`r:A ring`; `(x:num->A) i`; `a:A`] RING_MUL_SYM) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
          `!i. i < n ==> (x:num->A) i IN ring_carrier r`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ax" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "fs" (MP_TAC o SPEC `\t:num->bool. (a:A)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(num->bool)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cR"))) THEN
    SUBGOAL_THEN `(c:(num->bool)->A) {i:num | i < n} = a` ASSUME_TAC THENL
     [USE_THEN "cR" (MP_TAC o SPEC `{i:num | i < n}`) THEN
      REWRITE_TAC[SUBSET_REFL; CARD_NUMSEG_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:(num->bool)->A) (IMAGE (\j. n + j) {i:num | i < n}) IN ring_carrier r`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `(c:(num->bool)->A) IN
        koszul_cycles r (ring_module r) {i:num | i < n + n} (y:num->A)
                      {ring_0 r} n`) THEN
      REWRITE_TAC[koszul_cycles; IN_ELIM_THM; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `lam = ring_mul r ((c:(num->bool)->A) (IMAGE (\j. n + j) {i:num | i < n}))
                       eps` THEN
    SUBGOAL_THEN `(lam:A) IN ring_carrier r` ASSUME_TAC THENL
     [EXPAND_TAC "lam" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                   `{i:num | i < n + n}`; `y:num->A`; `{ring_0 r:A}`; `n:num`;
                   `c:(num->bool)->A`; `tmu:(num->bool)->A`; `ring_1 r:A`;
                   `ring_neg r (lam:A)`] KOSZUL_CYCLES_LINEAR) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; MODULE_RING_MODULE;
                FINITE_NUMSEG_LT] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN MATCH_MP_TAC RING_NEG THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `(\t:num->bool.
          ring_add r (ring_mul r (ring_1 r) ((c:(num->bool)->A) t))
                     (ring_mul r (ring_neg r (lam:A))
                      ((tmu:(num->bool)->A) t))) IN
      koszul_boundaries r (ring_module r) (IMAGE (\j. n + j) {i:num | i < n})
          (y:num->A) (ideal_generated r {(x:num->A) i | i | i < n}) n`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                     `IMAGE (\j. n + j) {i:num | i < n}`; `y:num->A`;
                     `ideal_generated r {(x:num->A) i | i | i < n}`;
       `\t:num->bool.
          ring_add r (ring_mul r (ring_1 r) ((c:(num->bool)->A) t))
                     (ring_mul r (ring_neg r (lam:A))
                      ((tmu:(num->bool)->A) t))`]
        KOSZUL_BOUNDARIES_TOP) THEN
      REWRITE_TAC[MODULE_RING_MODULE;
        ASSUME `CARD (IMAGE (\j. n + j) {i:num | i < n}) = n`] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[ASSUME `(tmu:(num->bool)->A) (IMAGE (\j. n + j) {i | i < n}) =
                          eps`] THEN
      MATCH_MP_TAC(MESON[] `!z. a = z /\ z IN s ==> (a:A) IN s`) THEN
      EXISTS_TAC `ring_0 r:A` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `(u:A) IN ring_carrier r /\ e IN ring_carrier r /\ l IN
          ring_carrier r /\
          ring_mul r e e = ring_1 r /\ ring_mul r u e = l
          ==> ring_add r (ring_mul r (ring_1 r) u)
                         (ring_mul r (ring_neg r l) e) = ring_0 r`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
      ALL_TAC] THEN
    USE_THEN "xi" (MP_TAC o SPEC
       `\t:num->bool.
          ring_add r (ring_mul r (ring_1 r) ((c:(num->bool)->A) t))
                     (ring_mul r (ring_neg r (lam:A))
                      ((tmu:(num->bool)->A) t))`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "bev" (MP_TAC o C MP th o SPEC
       `\t:num->bool.
          ring_add r (ring_mul r (ring_1 r) ((c:(num->bool)->A) t))
                     (ring_mul r (ring_neg r (lam:A))
                      ((tmu:(num->bool)->A) t))`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(num->bool)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `{i:num | i < n}`))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `{i:num | i < n + n}`; `y:num->A`; `n:num`;
                   `w:(num->bool)->A`; `{i:num | i < n}`]
      KOSZUL_DIFFERENTIAL_RING_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      MP_TAC(REWRITE_RULE[SYM th2] th1))) THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(MESON[] `!z. a = z /\ z IN s ==> (a:A) IN s`) THEN
    EXISTS_TAC
     `ring_add r (ring_add r (ring_mul r (ring_1 r) a)
                             (ring_mul r (ring_neg r lam)
                                         (ring_det r {i:num | i < n} g)))
                 (ring_mul r (lam:A) (ring_det r {i:num | i < n} g))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `(a:A) IN ring_carrier r /\ l IN ring_carrier r /\ d IN ring_carrier r
        ==> a = ring_add r (ring_add r (ring_mul r (ring_1 r) a)
                                       (ring_mul r (ring_neg r l) d))
                           (ring_mul r l d)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `{(f:num->A) i | i | i < n}`;
                     `ring_det r {i:num | i < n} g INSERT
                      {(f:num->A) i | i | i < n}`]
        IDEAL_GENERATED_MONO) THEN
      REWRITE_TAC[SET_RULE `s SUBSET (x:A) INSERT s`] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_INSERT]];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
       [USE_THEN "q1" (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `ring_det (r:A ring) {i:num | i < n} g`;
                       `(x:num->A) i`] RING_MUL_SYM) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
            `!i. i < n ==> (x:num->A) i IN ring_carrier r`)) THEN
          FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "k3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "q1" (fun th -> REWRITE_TAC[th]) THEN
        SUBGOAL_THEN `(f:num->A) i IN ring_carrier r` ASSUME_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
            `!i. i < n ==> (f:num->A) i IN ring_carrier r`)) THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `i:num` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];
          FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
            `!i. i < n ==> (x:num->A) i IN ring_carrier r`)) THEN
          FIRST_ASSUM ACCEPT_TAC]];
      MATCH_MP_TAC RING_IDEAL_IDEAL_QUOTIENT THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `a:A` THEN
    USE_THEN "q2" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                   `{i:num | i < n + n}`; `y:num->A`; `{ring_0 r:A}`; `n:num`;
                   `tmu:(num->bool)->A`; `tmu:(num->bool)->A`; `a:A`;
                   `ring_0 r:A`] KOSZUL_CYCLES_LINEAR) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; MODULE_RING_MODULE;
                FINITE_NUMSEG_LT; RING_0] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(\t:num->bool.
          ring_add r (ring_mul r (a:A) ((tmu:(num->bool)->A) t))
                     (ring_mul r (ring_0 r) (tmu t))) IN
      koszul_boundaries r (ring_module r) {i:num | i < n}
          (y:num->A) (ideal_generated r {(f:num->A) i | i | i < n}) n`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                     `{i:num | i < n}`; `y:num->A`;
                     `ideal_generated r {(f:num->A) i | i | i < n}`;
       `\t:num->bool.
          ring_add r (ring_mul r (a:A) ((tmu:(num->bool)->A) t))
                     (ring_mul r (ring_0 r) (tmu t))`]
        KOSZUL_BOUNDARIES_TOP) THEN
      REWRITE_TAC[MODULE_RING_MODULE; CARD_NUMSEG_LT] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[ASSUME `(tmu:(num->bool)->A) {i | i < n} =
                          ring_det r {i | i < n} g`] THEN
      MATCH_MP_TAC(MESON[] `!z. a = z /\ z IN s ==> (a:A) IN s`) THEN
      EXISTS_TAC `ring_mul r (a:A) (ring_det r {i:num | i < n} g)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `(a:A) IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_add r (ring_mul r a d) (ring_mul r (ring_0 r) d) =
              ring_mul r a d`) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "fi" (MP_TAC o SPEC
       `\t:num->bool.
          ring_add r (ring_mul r (a:A) ((tmu:(num->bool)->A) t))
                     (ring_mul r (ring_0 r) (tmu t))`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "bev" (MP_TAC o C MP th o SPEC
       `\t:num->bool.
          ring_add r (ring_mul r (a:A) ((tmu:(num->bool)->A) t))
                     (ring_mul r (ring_0 r) (tmu t))`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(num->bool)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o SPEC `IMAGE (\j. n + j) {i:num | i < n}`))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `{i:num | i < n + n}`; `y:num->A`; `n:num`;
                   `w:(num->bool)->A`; `IMAGE (\j. n + j) {i:num | i < n}`]
      KOSZUL_DIFFERENTIAL_RING_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      MP_TAC(REWRITE_RULE[SYM th2] th1))) THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(MESON[] `!z. a = z /\ z IN s ==> (a:A) IN s`) THEN
    EXISTS_TAC `ring_mul r eps (ring_add r (ring_mul r (a:A) eps)
                                           (ring_mul r (ring_0 r) eps))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `(a:A) IN ring_carrier r /\ e IN ring_carrier r /\
        ring_mul r e e = ring_1 r
        ==> a = ring_mul r e (ring_add r (ring_mul r a e)
                                         (ring_mul r (ring_0 r) e))`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN USE_THEN "q2" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
          `!i. i < n ==> (x:num->A) i IN ring_carrier r`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "k3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC RING_IDEAL_IDEAL_QUOTIENT THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SING_SUBSET] THEN FIRST_ASSUM ACCEPT_TAC]]);;
