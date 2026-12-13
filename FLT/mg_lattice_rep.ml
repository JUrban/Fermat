(* ========================================================================= *)
(* The matrix representation on a saturated lattice in a base change of a    *)
(* Tate module: general algebra.                                             *)
(*                                                                           *)
(* 0. A set of size n is the injective image of {i | i < n}                  *)
(*    (HAS_SIZE_INDEX_IMAGE_LT).                                             *)
(* 1. The tensor product of a module with a free module on a finite set k is *)
(*    the sum of copies of the module indexed by k:                          *)
(*    MODULE_ISOMORPHISM_TENSOR_FINITE_FREE_MODULE.                          *)
(* 2. Coordinates of a base change: if the ring s has a finite basis b as a  *)
(*    module over r, then s (x) M is the product of CARD b copies of M, by   *)
(*    an isomorphism of groups that carries the base change of every         *)
(*    endomorphism u of M to u in each coordinate:                           *)
(*    BASE_CHANGE_MODULE_FINITE_FREE_COORDINATES.                            *)
(* 3. A matrix that acts on the free module as the identity modulo an ideal  *)
(*    maps to the identity matrix of the quotient:                           *)
(*    MATRIX_ACTION_CONGRUENT_IMP_COSET_1.                                   *)
(* 4. The representation on a lattice:                                       *)
(*    let s be a ring with a finite basis over the p-adic                    *)
(*    integers, T the Tate module of an abelian group jg on which a group    *)
(*    gg acts, and lo a submodule of s (x) T with a basis of n elements that *)
(*    is saturated at p and stable under gg. Then there are a homomorphism   *)
(*    rc of gg to GL_n(s) and a homomorphism lat of groups from s^n to a     *)
(*    product of copies of T such that lat x vanishes at the level m exactly *)
(*    when x is p^m y, gg acts on lat x as rc on x, a scalar of s acts on x  *)
(*    as an endomorphism of jg on lat x when it does so on lo, the trace and *)
(*    the determinant of rc are those of gg on lo, rc is the identity modulo *)
(*    the m-th power of an ideal with p in it for the elements that fix the  *)
(*    points of jg killed by p^m, and rc is the identity matrix for the      *)
(*    elements that act trivially: TATE_MODULE_LATTICE_MATRIX_REP.           *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

needs "FLT/tatemodulefree.ml";;
needs "FLT/matrixdeformations.ml";;

let mg_lattice_rep_saved_interface = !the_interface;;
let mg_lattice_rep_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A set of size n is the injective image of {i | i < n}.                    *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_INDEX_IMAGE_LT = prove
 (`!(s:A->bool) n.
        s HAS_SIZE n
        ==> ?f. IMAGE f {i:num | i < n} = s /\
                (!i j. i IN {i | i < n} /\ j IN {i | i < n} /\ f i = f j
                       ==> i = j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:num->A` THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1. The tensor product with a finite free module.                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_FINITE_FREE_MODULE = prove
 (`!r (G:B group) (e:A->B->B) (k:K->bool).
        module r (G,e) /\ FINITE k
        ==> module_isomorphism r
             (tensor_module r ((G,e),free_module r k),
              sum_module k (\i. (G,e)))
             (tensor_lift r ((G,e),free_module r k)
                (sum_module k (\i. (G,e)))
                (\x y. RESTRICTION k (\i. e (y i) x)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mg fk" THEN
  USE_THEN "mg" (LABEL_TAC "ab" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:K->bool`]
    MODULE_BILINEAR_FREE_MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[SND] THEN DISCH_THEN(LABEL_TAC "bil") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `free_module (r:A ring) (k:K->bool)`;
    `sum_module (k:K->bool) (\i. (G:B group,e:A->B->B))`;
    `\(x:B) (y:K->A). RESTRICTION (k:K->bool) (\i. (e:A->B->B) (y i) x)`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_SUM_MODULE; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "tv")) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `k:K->bool`]
    MODULE_MONOMORPHISM_TENSOR_FREE_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; SND] THEN
  ABBREV_TAC
   `t = tensor_lift r ((G:B group,e:A->B->B),free_module r (k:K->bool))
          (sum_module k (\i. (G,e)))
          (\x y. RESTRICTION k (\i. e (y i) x))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "th") (LABEL_TAC "tinj")) THEN
  USE_THEN "th" (LABEL_TAC "tg" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [USE_THEN "tg" (ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]);
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:K->B` THEN
  REWRITE_TAC[sum_module; FST] THEN DISCH_THEN(LABEL_TAC "ys") THEN
  SUBGOAL_THEN `!i:K. i IN k ==> (y:K->B) i IN group_carrier G`
  (LABEL_TAC "yk") THENL
   [USE_THEN "ys" MP_TAC THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:K. i IN k
          ==> module_tensor r ((G:B group,e:A->B->B),free_module r k)
                ((y:K->B) i) (free_module_basis r k i) IN
              group_carrier(FST(tensor_module r ((G,e),free_module r k)))`
  (LABEL_TAC "tin") THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`;
      `free_module (r:A ring) (k:K->bool)`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; FST] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_sum (FST(tensor_module r
                    ((G:B group,e:A->B->B),free_module r (k:K->bool)))) k
      (\j. module_tensor r ((G,e),free_module r k) ((y:K->B) j)
                         (free_module_basis r k j))` THEN
  REWRITE_TAC[GROUP_SUM] THEN
  MP_TAC(ISPECL
   [`FST(tensor_module r ((G:B group,e:A->B->B),free_module r (k:K->bool)))`;
    `sum_group (k:K->bool) (\i. (G:B group))`;
    `t:((B#(K->A)->A)->bool)->K->B`; `k:K->bool`;
    `\j. module_tensor r ((G:B group,e:A->B->B),free_module r (k:K->bool))
                       ((y:K->B) j) (free_module_basis r k j)`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `FST(tensor_module r
              ((G:B group,e:A->B->B),free_module r (k:K->bool)))`;
        `SND(tensor_module r
              ((G:B group,e:A->B->B),free_module r (k:K->bool)))`]
       MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE];
      ASM_REWRITE_TAC[ABELIAN_SUM_GROUP];
      USE_THEN "tg" MP_TAC THEN REWRITE_TAC[sum_module; FST];
      MATCH_MP_TAC FINITE_RESTRICT THEN USE_THEN "fk" ACCEPT_TAC;
      USE_THEN "tin" MP_TAC THEN REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:K->bool`; `\i:K. (G:B group)`; `y:K->B`]
    GROUP_SUM_SUM_GROUP_INJECTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "tv" (fun tv -> MP_TAC(ISPECL
   [`(y:K->B) j`; `free_module_basis (r:A ring) (k:K->bool) j`] tv)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; free_module_basis] THEN
  X_GEN_TAC `l:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN
  USE_THEN "mg" (fun mg -> ASM_SIMP_TAC
   [MATCH_MP MODULE_1_SMUL mg; MATCH_MP MODULE_0_SMUL mg]));;

(* ------------------------------------------------------------------------- *)
(* 2. Coordinates of a base change to a ring with a finite basis. With be    *)
(* the coordinates of s in the basis, the map is c (x) x -> (be c i . x)     *)
(* over i < CARD b: the composition of the isomorphisms                      *)
(* s (x) M -> free (x) M -> M (x) free -> sum of copies of M.                *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MODULE_FINITE_FREE_COORDINATES = prove
 (`!(r:A ring) (s:C ring) (h:A->C) (G:B group) (e:A->B->B) b.
        ring_homomorphism (r,s) h /\ module r (G,e) /\ FINITE b /\
        module_basis r (algebra_module (r,s) h) b
        ==> ?kap. group_isomorphism
                   (FST(base_change_module (r,s) h (G,e)),
                    product_group {i | i < CARD b} (\i. G)) kap /\
                  !u z. module_homomorphism r ((G,e),(G,e)) u /\
                        z IN group_carrier
                              (FST(base_change_module (r,s) h (G,e)))
                        ==> kap (base_change_map (r,s) h ((G,e),(G,e)) u z) =
                            RESTRICTION {i | i < CARD b} (\i. u (kap z i))`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom mg fb ba" THEN
  USE_THEN "hom" (LABEL_TAC "ma" o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  ABBREV_TAC `ks = {i:num | i < CARD(b:C->bool)}` THEN
  SUBGOAL_THEN `FINITE (ks:num->bool)` (LABEL_TAC "fks") THENL
   [EXPAND_TAC "ks" THEN REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product_group (ks:num->bool) (\i. (G:B group)) = sum_group ks (\i. G)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_GROUP_EQ_PRODUCT_GROUP THEN
    USE_THEN "fks" ACCEPT_TAC;
    ALL_TAC] THEN
  (* The basis indexed by ks, and the coordinates be. *)
  MP_TAC(ISPECL [`b:C->bool`; `CARD(b:C->bool)`] HAS_SIZE_INDEX_IMAGE_LT) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "qim") (LABEL_TAC "qinj"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:C ring) (h:A->C)`;
    `ks:num->bool`; `q:num->C`]
   MODULE_ISOMORPHISM_FREE_MODULE_INDEXED_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun ali ->
    MP_TAC(MATCH_MP MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN
     (CONJ (ISPECL [`r:A ring`; `ks:num->bool`] MODULE_FREE_MODULE)
           (CONJ (ASSUME `module r
                   (algebra_module (r:A ring,s:C ring) (h:A->C))`) ali)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `be:C->num->A` (LABEL_TAC "bei" o CONJUNCT1)) THEN
  USE_THEN "bei" (LABEL_TAC "beh" o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier s
         ==> (be:C->num->A) c IN
             group_carrier(FST(free_module (r:A ring) ks))) /\
    (!c i. c IN ring_carrier s /\ i IN ks
           ==> (be:C->num->A) c i IN ring_carrier r)`
  (CONJUNCTS_THEN2 (LABEL_TAC "bec1") (LABEL_TAC "bec2")) THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "beh" (MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
      DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`c:C`; `i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:C`) THEN
      ASM_REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The three isomorphisms and their values on pure tensors. *)
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:C ring) (h:A->C)`;
    `(G:B group,e:A->B->B)`; `free_module (r:A ring) (ks:num->bool)`;
    `(G:B group,e:A->B->B)`; `be:C->num->A`; `\x:B. x`]
   MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_ISOMORPHISM_ID] THEN
  DISCH_THEN(LABEL_TAC "i1") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:C ring) (h:A->C)`;
    `(G:B group,e:A->B->B)`; `free_module (r:A ring) (ks:num->bool)`;
    `(G:B group,e:A->B->B)`; `be:C->num->A`; `\x:B. x`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID; FST] THEN
  DISCH_THEN(LABEL_TAC "v1" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (ks:num->bool)`;
    `(G:B group,e:A->B->B)`] MODULE_ISOMORPHISM_TENSOR_SWAP) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN(LABEL_TAC "i2") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`;
    `free_module (r:A ring) (ks:num->bool)`]
   MODULE_BILINEAR_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(LABEL_TAC "bil2" o MATCH_MP MODULE_BILINEAR_SWAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (ks:num->bool)`;
    `(G:B group,e:A->B->B)`;
    `tensor_module r ((G:B group,e:A->B->B),free_module r (ks:num->bool))`;
    `\(y:num->A) (x:B).
        module_tensor r ((G:B group,e:A->B->B),free_module r (ks:num->bool))
                      x y`]
   TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_TENSOR_MODULE; FST] THEN
  DISCH_THEN(LABEL_TAC "v2" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `ks:num->bool`]
    MODULE_ISOMORPHISM_TENSOR_FINITE_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i3") THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `ks:num->bool`]
    MODULE_BILINEAR_FREE_MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[SND] THEN DISCH_THEN(LABEL_TAC "bil3") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`;
    `free_module (r:A ring) (ks:num->bool)`;
    `sum_module (ks:num->bool) (\i. (G:B group,e:A->B->B))`;
    `\(x:B) (y:num->A). RESTRICTION (ks:num->bool) (\i. (e:A->B->B) (y i) x)`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_SUM_MODULE; FST] THEN
  DISCH_THEN(LABEL_TAC "v3" o CONJUNCT2) THEN
  (* The composition kap and its value on pure tensors. *)
  USE_THEN "i1" (fun i1 -> USE_THEN "i2" (fun i2 -> USE_THEN "i3" (fun i3 ->
    LABEL_TAC "ki" (MATCH_MP MODULE_ISOMORPHISM_COMPOSE
      (CONJ (MATCH_MP MODULE_ISOMORPHISM_COMPOSE (CONJ i1 i2)) i3))))) THEN
  USE_THEN "ki" (fun ki ->
    let t = rand(concl ki) in
    ABBREV_TAC(mk_eq(mk_var("kap",type_of t),t))) THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier s /\ x IN group_carrier G
          ==> (kap:((C#B->A)->bool)->num->B)
                (module_tensor r
                  (algebra_module (r:A ring,s:C ring) (h:A->C),
                   (G:B group,e:A->B->B)) c x) =
              RESTRICTION ks (\i. e ((be:C->num->A) c i) x)`
  (LABEL_TAC "kv") THENL
   [MAP_EVERY X_GEN_TAC [`c:C`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "bec1" (fun th -> ASSUME_TAC(MATCH_MP th
      (ASSUME `(c:C) IN ring_carrier s`))) THEN
    EXPAND_TAC "kap" THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "v1" (fun v1 -> MP_TAC(SPECL [`c:C`; `x:B`] v1)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "v2" (fun v2 ->
      MP_TAC(SPECL [`(be:C->num->A) c`; `x:B`] v2)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "v3" (fun v3 ->
      MP_TAC(SPECL [`x:B`; `(be:C->num->A) c`] v3)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  EXISTS_TAC `kap:((C#B->A)->bool)->num->B` THEN
  USE_THEN "ki" (MP_TAC o REWRITE_RULE[MODULE_ISOMORPHISM_GEN]) THEN
  REWRITE_TAC[base_change_module; sum_module; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "kg")) THEN
  USE_THEN "kg" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "kg" (LABEL_TAC "kh" o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  X_GEN_TAC `u:B->B` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(LABEL_TAC "uh") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G:B group`; `e:A->B->B`; `u:B->B`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "bmh" o REWRITE_RULE[base_change_module; FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
   (LABEL_TAC "bmv")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:C ring) (h:A->C)`;
    `(G:B group,e:A->B->B)`; `sum_group (ks:num->bool) (\i. (G:B group))`;
    `(kap:((C#B->A)->bool)->num->B) o
     base_change_map (r:A ring,s:C ring) (h:A->C)
       ((G:B group,e:A->B->B),(G,e)) (u:B->B)`;
    `(\x:num->B. RESTRICTION (ks:num->bool) (\i. (u:B->B) (x i))) o
     (kap:((C#B->A)->bool)->num->B)`]
   GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `FST(tensor_module r (algebra_module (r:A ring,s:C ring) (h:A->C),
                           (G:B group,e:A->B->B)))` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `sum_group (ks:num->bool) (\i. (G:B group))` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_SUM] THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "uh" (ACCEPT_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM);
    MAP_EVERY X_GEN_TAC [`c:C`; `x:B`] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    USE_THEN "uh" (fun uh -> ASSUME_TAC(MATCH_MP
      (REWRITE_RULE[FST] (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER uh))
      (ASSUME `(x:B) IN group_carrier G`))) THEN
    USE_THEN "bmv" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "kv" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "uh" (MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "bec2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 3. A matrix that acts as the identity modulo an ideal.                    *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_CONGRUENT_IMP_COSET_1 = prove
 (`!(a:A ring) J (r:H->A^N^N) g.
        ring_ideal a J /\ ring_matrix a (r g) /\
        (!x i. x IN group_carrier
                     (FST(free_module a {i:num | i < dimindex(:N)})) /\
               i < dimindex(:N)
               ==> ring_sub a (matrix_action a r g x i) (x i) IN J)
        ==> ring_matrix_map (ring_coset a J) (r g) =
            ring_matrix_1 (quotient_ring a J)`,
  REPEAT GEN_TAC THEN INTRO_TAC "idl rm cong" THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; ring_matrix_1; LAMBDA_BETA] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REMOVE_THEN "cong" (MP_TAC o SPECL
   [`free_module_basis (a:A ring) {i:num | i < dimindex(:N)} (j - 1)`;
    `i - 1`]) THEN
  SUBGOAL_THEN
   `i - 1 < dimindex(:N) /\ j - 1 < dimindex(:N) /\
    i - 1 + 1 = i /\ j - 1 + 1 = j /\ (i - 1 = j - 1 <=> i = j)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM;
               MATRIX_ACTION_ENTRIES] THEN
  ASM_REWRITE_TAC[free_module_basis; RESTRICTION; IN_ELIM_THM] THEN
  SUBGOAL_THEN `((r:H->A^N^N) g)$i$j IN ring_carrier a` ASSUME_TAC THENL
   [USE_THEN "rm" (MATCH_MP_TAC o REWRITE_RULE[ring_matrix]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "idl" (fun idl -> REWRITE_TAC
   [MATCH_MP QUOTIENT_RING_0 idl; MATCH_MP QUOTIENT_RING_1 idl]) THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[RING_COSET_EQ; RING_1];
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* 4. The matrix representation on a saturated lattice of a base change of a *)
(* Tate module.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The elements of the base change to a ring on C of the Tate module of a    *)
(* group on X (for this file only; removed at the end).                      *)

new_type_abbrev("mgr_z",`:(C#(num->X)->num->int->bool)->bool`);;

let TATE_MODULE_LATTICE_MATRIX_REP = prove
 (`!(s:C ring) p (i0:(num->int->bool)->C) b (jg:X group) (gg:S group)
    (act:S->(num->X)->num->X) (G:mgr_z group) (e:C->mgr_z->mgr_z) lo d.
     let zp = padic_integer_ring p
     and tm = (tate_module jg p,tate_module_smul jg p) in
     let galo = \g. base_change_map (zp,s) i0 (tm,tm) (act g)
     and lm = (subgroup_generated G lo,e)
     and fm = free_module s {i:num | i < dimindex(:N)} in
     prime p /\ abelian_group jg /\ ~(ring_1 s = ring_0 s) /\
     ring_homomorphism (zp,s) i0 /\
     FINITE b /\ module_basis zp (algebra_module (zp,s) i0) b /\
     group_module zp gg tm act /\
     base_change_module (zp,s) i0 tm = (G,e) /\
     submodule s (G,e) lo /\
     (!z m. z IN group_carrier G /\ e (ring_of_num s (p EXP m)) z IN lo
            ==> z IN lo) /\
     (!g z. g IN group_carrier gg /\ z IN lo ==> galo g z IN lo) /\
     d HAS_SIZE dimindex(:N) /\ module_basis s lm d
     ==> ?(rc:S->C^N^N) lat.
           group_homomorphism (gg,general_linear_group s) rc /\
           group_homomorphism
            (FST fm,
             product_group {i:num | i < CARD b} (\i. tate_module jg p)) lat /\
           (!x m. x IN group_carrier(FST fm)
                  ==> ((!i. i < CARD b ==> lat x i m = group_id jg) <=>
                       ?y. y IN group_carrier(FST fm) /\
                           x = SND fm (ring_of_num s (p EXP m)) y)) /\
           (!g x i. g IN group_carrier gg /\ x IN group_carrier(FST fm) /\
                    i < CARD b
                    ==> lat (matrix_action s rc g x) i = act g (lat x i)) /\
           (!u c. module_homomorphism zp (tm,tm) u /\ c IN ring_carrier s /\
                  (!z. z IN lo
                       ==> base_change_map (zp,s) i0 (tm,tm) u z = e c z)
                  ==> !x i. x IN group_carrier(FST fm) /\ i < CARD b
                            ==> lat (SND fm c x) i = u (lat x i)) /\
           (!g. g IN group_carrier gg
                ==> ring_matrix_trace s (rc g) = module_trace s lm (galo g) /\
                    ring_matrix_det s (rc g) = module_det s lm (galo g)) /\
           (!g m J. g IN group_carrier gg /\ ring_ideal s J /\
                    ring_of_num s (p EXP m) IN J /\
                    (!x. x IN group_carrier(tate_module jg p)
                         ==> act g x m = x m)
                    ==> ring_matrix_map (ring_coset s J) (rc g) =
                        ring_matrix_1 (quotient_ring s J)) /\
           (!g. g IN group_carrier gg /\
                (!x. x IN group_carrier(tate_module jg p) ==> act g x = x)
                ==> rc g = ring_matrix_1 s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  INTRO_TAC "pl ab nt hi fb ba gm bce slo sat stab ds dl" THEN
  ABBREV_TAC `tg = tate_module (jg:X group) p` THEN
  ABBREV_TAC `sm = tate_module_smul (jg:X group) p` THEN
  ABBREV_TAC `ks = {i:num | i < dimindex(:N)}` THEN
  USE_THEN "gm" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[group_module; group_action; FST] th) in
    LABEL_TAC "mt" (el 0 cs) THEN LABEL_TAC "acl" (el 1 cs) THEN
    LABEL_TAC "aid" (el 2 cs) THEN LABEL_TAC "amul" (el 3 cs) THEN
    LABEL_TAC "ahom" (el 4 cs)) THEN
  USE_THEN "hi" (fun hi -> USE_THEN "mt" (fun mt -> USE_THEN "bce" (fun bce ->
    LABEL_TAC "mg" (REWRITE_RULE[bce]
      (MATCH_MP MODULE_BASE_CHANGE_MODULE (CONJ hi mt)))))) THEN
  USE_THEN "slo" (LABEL_TAC "lsg" o CONJUNCT1 o
    GEN_REWRITE_RULE I [submodule]) THEN
  USE_THEN "lsg" (LABEL_TAC "cl" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  USE_THEN "lsg" (LABEL_TAC "los" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "mg" (fun mg -> USE_THEN "slo" (fun sl ->
    LABEL_TAC "ml" (MATCH_MP MODULE_SUBMODULE (CONJ mg sl)))) THEN
  (* The coordinates kap of the base change, with the inverse kai. *)
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:C ring`; `i0:(num->int->bool)->C`;
    `tg:(num->X)group`; `sm:(num->int->bool)->(num->X)->num->X`; `b:C->bool`]
   BASE_CHANGE_MODULE_FINITE_FREE_COORDINATES) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:mgr_z->num->num->X`
   (CONJUNCTS_THEN2 (LABEL_TAC "kgi") (LABEL_TAC "kcw"))) THEN
  USE_THEN "kgi" (MP_TAC o
    REWRITE_RULE[group_isomorphism; group_isomorphisms]) THEN
  DISCH_THEN(X_CHOOSE_THEN `kai:(num->num->X)->mgr_z`
   (CONJUNCTS_THEN2 (LABEL_TAC "kh") (CONJUNCTS_THEN2 (LABEL_TAC "kih")
     (CONJUNCTS_THEN2 (LABEL_TAC "kik") (LABEL_TAC "kki"))))) THEN
  USE_THEN "kh" (LABEL_TAC "khc" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `!y i. y IN group_carrier
                (product_group {i:num | i < CARD(b:C->bool)}
                               (\i. (tg:(num->X)group))) /\
          i < CARD b
          ==> (y:num->num->X) i IN group_carrier tg`
  (LABEL_TAC "pgc") THENL
   [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z i. z IN group_carrier G /\ i < CARD(b:C->bool)
          ==> (kap:mgr_z->num->num->X) z i IN group_carrier tg`
  (LABEL_TAC "kpc") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "pgc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "khc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* An element whose coordinates vanish at the level m is a p^m-th power. *)
  SUBGOAL_THEN
   `!z m. z IN group_carrier G /\
          (!i. i < CARD(b:C->bool)
               ==> (kap:mgr_z->num->num->X) z i m = group_id jg)
          ==> ?z'. z' IN group_carrier G /\
                   z = (e:C->mgr_z->mgr_z) (ring_of_num s (p EXP m)) z'`
  (LABEL_TAC "dv") THENL
   [MAP_EVERY X_GEN_TAC [`z:mgr_z`; `m:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i < CARD(b:C->bool)
          ==> ?y. y IN group_carrier tg /\
                  group_pow tg y (p EXP m) = (kap:mgr_z->num->num->X) z i`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`jg:X group`; `p:num`; `m:num`; `(kap:mgr_z->num->num->X) z i`]
       TATE_MODULE_POW_DIVIDES) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->num->X` (LABEL_TAC "w")) THEN
    ABBREV_TAC
     `wr = RESTRICTION {i:num | i < CARD(b:C->bool)} (w:num->num->X)` THEN
    SUBGOAL_THEN
     `(wr:num->num->X) IN
      group_carrier(product_group {i:num | i < CARD(b:C->bool)}
                                  (\i. (tg:(num->X)group)))`
    (LABEL_TAC "wrc") THENL
     [EXPAND_TAC "wr" THEN
      REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `(kai:(num->num->X)->mgr_z) wr` THEN
    SUBGOAL_THEN `(kai:(num->num->X)->mgr_z) wr IN group_carrier G`
    (LABEL_TAC "kwc") THENL
     [USE_THEN "kih" (MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
        CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "wrc" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "kwc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mg" (fun mg -> USE_THEN "kwc" (fun kwc -> REWRITE_TAC
     [MATCH_MP (MATCH_MP MODULE_OF_NUM_SMUL mg) kwc])) THEN
    TRANS_TAC EQ_TRANS
     `(kai:(num->num->X)->mgr_z) ((kap:mgr_z->num->num->X) z)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "kik" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(kai:(num->num->X)->mgr_z)
       ((kap:mgr_z->num->num->X)
         (group_pow G (kai (wr:num->num->X)) (p EXP m)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN
      USE_THEN "kh" (fun kh -> USE_THEN "kwc" (fun kwc -> REWRITE_TAC
       [MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW kh) kwc])) THEN
      USE_THEN "kki" (fun kki -> USE_THEN "wrc" (fun wrc ->
        REWRITE_TAC[MATCH_MP kki wrc])) THEN
      REWRITE_TAC[GROUP_POW_PRODUCT_GROUP] THEN
      MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
      MAP_EVERY EXISTS_TAC
       [`{i:num | i < CARD(b:C->bool)}`;
        `\i:num. group_carrier(tg:(num->X)group)`] THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "khc" (MP_TAC o SPEC `z:mgr_z`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[PRODUCT_GROUP]];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_POW THEN
        USE_THEN "pgc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN EXPAND_TAC "wr" THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      USE_THEN "kik" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_POW THEN
      USE_THEN "kwc" ACCEPT_TAC];
    ALL_TAC] THEN
  (* The isomorphism lam of the free module with the lattice. *)
  MP_TAC(ISPECL [`d:mgr_z->bool`; `dimindex(:N)`]
    HAS_SIZE_INDEX_IMAGE_LT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->mgr_z`
   (CONJUNCTS_THEN2 (LABEL_TAC "qim") (LABEL_TAC "qinj"))) THEN
  SUBGOAL_THEN `FINITE (ks:num->bool)` (LABEL_TAC "fks") THENL
   [EXPAND_TAC "ks" THEN REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:C ring`; `(subgroup_generated (G:mgr_z group) lo,(e:C->mgr_z->mgr_z))`;
    `ks:num->bool`; `q:num->mgr_z`]
   MODULE_ISOMORPHISM_FREE_MODULE_INDEXED_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let t = rand(lhand w) in
    ABBREV_TAC(mk_eq(mk_var("lam",type_of t),t))) THEN
  DISCH_THEN(LABEL_TAC "lami") THEN
  USE_THEN "lami" (fun lami -> USE_THEN "ml" (fun ml ->
    MP_TAC(MATCH_MP MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN
     (CONJ (ISPECL [`s:C ring`; `ks:num->bool`] MODULE_FREE_MODULE)
           (CONJ ml lami))))) THEN
  REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lai:mgr_z->num->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "laii") (CONJUNCTS_THEN2 (LABEL_TAC "lil")
     (LABEL_TAC "lli")))) THEN
  USE_THEN "lami" (LABEL_TAC "lamh" o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "laii" (LABEL_TAC "laih" o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "lamh" (fun th -> USE_THEN "cl" (fun cl ->
    let th' = REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; FST; SND] th in
    let th'' = REWRITE_RULE[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN]
                (CONJUNCT1 th') in
    LABEL_TAC "lams" (CONJUNCT2 th') THEN
    LABEL_TAC "lamg" (CONJUNCT1 th'') THEN
    LABEL_TAC "lamc"
     (REWRITE_RULE[cl; SUBSET; FORALL_IN_IMAGE] (CONJUNCT2 th'')))) THEN
  USE_THEN "laih" (fun th -> USE_THEN "cl" (fun cl ->
    LABEL_TAC "laic" (REWRITE_RULE[FST; cl]
      (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)))) THEN
  (* The maps of the group on the base change and on the lattice. *)
  SUBGOAL_THEN
   `!g. g IN group_carrier (gg:S group)
        ==> module_homomorphism s
             ((G:mgr_z group,e:C->mgr_z->mgr_z),(G,e))
             (base_change_map (padic_integer_ring p,s)
               (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
               ((act:S->(num->X)->num->X) g))`
  (LABEL_TAC "gah") THENL
   [X_GEN_TAC `g:S` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:C ring`; `i0:(num->int->bool)->C`;
      `tg:(num->X)group`; `sm:(num->int->bool)->(num->X)->num->X`;
      `tg:(num->X)group`; `sm:(num->int->bool)->(num->X)->num->X`;
      `(act:S->(num->X)->num->X) g`] BASE_CHANGE_MAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (gg:S group)
        ==> module_homomorphism s
             ((subgroup_generated (G:mgr_z group) lo,(e:C->mgr_z->mgr_z)),
              (subgroup_generated G lo,e))
             (base_change_map (padic_integer_ring p,s)
               (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
               ((act:S->(num->X)->num->X) g))`
  (LABEL_TAC "gal") THENL
   [X_GEN_TAC `g:S` THEN DISCH_TAC THEN
    USE_THEN "gah" (fun gah -> ASSUME_TAC(MATCH_MP gah
      (ASSUME `(g:S) IN group_carrier gg`))) THEN
    MP_TAC(ISPECL
     [`s:C ring`; `(G:mgr_z group,e:C->mgr_z->mgr_z)`;
      `(G:mgr_z group,e:C->mgr_z->mgr_z)`; `lo:mgr_z->bool`;
      `base_change_map (padic_integer_ring p,s)
        (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
        ((act:S->(num->X)->num->X) g)`]
     MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`s:C ring`; `(subgroup_generated (G:mgr_z group) lo,e:C->mgr_z->mgr_z)`;
      `(G:mgr_z group,e:C->mgr_z->mgr_z)`; `lo:mgr_z->bool`;
      `base_change_map (padic_integer_ring p,s)
        (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
        ((act:S->(num->X)->num->X) g)`]
     MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `z:mgr_z` THEN DISCH_TAC THEN
    USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (gg:S group) /\
        (!x. x IN group_carrier tg ==> (act:S->(num->X)->num->X) g x = x)
        ==> !z. z IN group_carrier G
                ==> base_change_map (padic_integer_ring p,s)
                      (i0:(num->int->bool)->C) ((tg,sm),(tg,sm)) (act g) z =
                    (z:mgr_z)`
  (LABEL_TAC "gfix") THENL
   [X_GEN_TAC `g:S` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:C ring`; `i0:(num->int->bool)->C`;
      `(tg:(num->X)group,sm:(num->int->bool)->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:(num->int->bool)->(num->X)->num->X)`;
      `(act:S->(num->X)->num->X) g`; `\x:num->X. x`] BASE_CHANGE_MAP_EQ) THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:C ring`; `i0:(num->int->bool)->C`;
      `(tg:(num->X)group,sm:(num->int->bool)->(num->X)->num->X)`]
     BASE_CHANGE_MAP_ID) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; FST] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h z. g IN group_carrier (gg:S group) /\ h IN group_carrier gg /\
            z IN group_carrier G
            ==> base_change_map (padic_integer_ring p,s)
                  (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
                  ((act:S->(num->X)->num->X) (group_mul gg g h)) (z:mgr_z) =
                base_change_map (padic_integer_ring p,s) i0
                  ((tg,sm),(tg,sm)) (act g)
                  (base_change_map (padic_integer_ring p,s) i0
                    ((tg,sm),(tg,sm)) (act h) z)`
  (LABEL_TAC "gmul") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ahom" (fun ahom -> ASSUME_TAC(MATCH_MP
      MODULE_HOMOMORPHISM_COMPOSE
      (CONJ (MATCH_MP ahom (ASSUME `(h:S) IN group_carrier gg`))
            (MATCH_MP ahom (ASSUME `(g:S) IN group_carrier gg`))))) THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:C ring`; `i0:(num->int->bool)->C`;
      `(tg:(num->X)group,sm:(num->int->bool)->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:(num->int->bool)->(num->X)->num->X)`;
      `(act:S->(num->X)->num->X) (group_mul gg g h)`;
      `(act:S->(num->X)->num->X) g o (act:S->(num->X)->num->X) h`]
     BASE_CHANGE_MAP_EQ) THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:C ring`; `i0:(num->int->bool)->C`;
      `(tg:(num->X)group,sm:(num->int->bool)->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:(num->int->bool)->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:(num->int->bool)->(num->X)->num->X)`;
      `(act:S->(num->X)->num->X) h`; `(act:S->(num->X)->num->X) g`]
     BASE_CHANGE_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[FST; GROUP_MUL; o_THM];
    ALL_TAC] THEN
  (* The action on the free module through lam, and its matrices rc. *)
  ABBREV_TAC
   `rho = \g. (lai:mgr_z->num->C) o
              base_change_map (padic_integer_ring p,s)
                (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
                ((act:S->(num->X)->num->X) g) o
              (lam:(num->C)->mgr_z)` THEN
  SUBGOAL_THEN
   `!g x. (rho:S->(num->C)->num->C) g x =
          lai (base_change_map (padic_integer_ring p,s)
                (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
                ((act:S->(num->X)->num->X) g) ((lam:(num->C)->mgr_z) x))`
  (LABEL_TAC "rhod") THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier (gg:S group) /\
          x IN group_carrier(FST(free_module (s:C ring) ks))
          ==> (lam:(num->C)->mgr_z) x IN lo /\ lam x IN group_carrier G /\
              base_change_map (padic_integer_ring p,s)
                (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
                ((act:S->(num->X)->num->X) g) (lam x) IN lo`
  (LABEL_TAC "glo") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "lamc" (fun th -> ASSUME_TAC(MATCH_MP th
      (ASSUME `(x:num->C) IN group_carrier(FST(free_module (s:C ring) ks))`)))
    THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "los" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:C ring`; `gg:S group`; `rho:S->(num->C)->num->C`]
    GROUP_MODULE_IMP_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[group_module; group_action; MODULE_FREE_MODULE] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g:S`; `x:num->C`] THEN DISCH_TAC THEN
      USE_THEN "glo" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))
      THEN USE_THEN "laic" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:num->C` THEN DISCH_TAC THEN
      USE_THEN "glo" (MP_TAC o SPECL [`group_id (gg:S group)`; `x:num->C`])
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; STRIP_TAC] THEN
      USE_THEN "gfix" (MP_TAC o SPEC `group_id (gg:S group)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`g:S`; `h:S`; `x:num->C`] THEN STRIP_TAC THEN
      USE_THEN "glo" (MP_TAC o SPECL [`h:S`; `x:num->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `g:S` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(rho:S->(num->C)->num->C) g =
        (lai:mgr_z->num->C) o
        base_change_map (padic_integer_ring p,s)
          (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
          ((act:S->(num->X)->num->X) g) o
        (lam:(num->C)->mgr_z)`
      SUBST1_TAC THENL [EXPAND_TAC "rho" THEN REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(subgroup_generated (G:mgr_z group) lo,(e:C->mgr_z->mgr_z))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(subgroup_generated (G:mgr_z group) lo,(e:C->mgr_z->mgr_z))` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "gal" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:S->C^N^N`
   (CONJUNCTS_THEN2 (LABEL_TAC "rch") (LABEL_TAC "rcv"))) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier (gg:S group) /\
          x IN group_carrier(FST(free_module (s:C ring) ks))
          ==> (lam:(num->C)->mgr_z) (matrix_action s (rc:S->C^N^N) g x) =
              base_change_map (padic_integer_ring p,s)
                (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
                ((act:S->(num->X)->num->X) g) (lam x)`
  (LABEL_TAC "core") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "glo" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))
    THEN USE_THEN "rcv" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
    USE_THEN "rhod" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "lli" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (gg:S group) ==> ring_matrix s ((rc:S->C^N^N) g)`
  (LABEL_TAC "rcm") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `gg:S group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:C ring`; `rc:S->C^N^N`] MATRIX_ACTION_IN_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mai") THEN
  MAP_EVERY EXISTS_TAC
   [`rc:S->C^N^N`;
    `\x:num->C. (kap:mgr_z->num->num->X) ((lam:(num->C)->mgr_z) x)`] THEN
  REWRITE_TAC[] THEN USE_THEN "rch" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [(* lat is a homomorphism. *)
    USE_THEN "lamg" (fun lamg -> USE_THEN "kh" (fun kh ->
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_COMPOSE (CONJ lamg kh)))) THEN
    REWRITE_TAC[o_DEF];
    (* Saturation. *)
    MAP_EVERY X_GEN_TAC [`x:num->C`; `m:num`] THEN DISCH_TAC THEN
    USE_THEN "lamc" (fun th -> FIRST_ASSUM(LABEL_TAC "xl" o MATCH_MP th)) THEN
    USE_THEN "los" (fun th -> USE_THEN "xl" (LABEL_TAC "xg" o MATCH_MP th))
    THEN EQ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "dv" (MP_TAC o SPECL [`(lam:(num->C)->mgr_z) x`; `m:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z':mgr_z`
       (CONJUNCTS_THEN2 (LABEL_TAC "zg") (LABEL_TAC "zeq"))) THEN
      SUBGOAL_THEN `(z':mgr_z) IN lo` (LABEL_TAC "zl") THENL
       [USE_THEN "sat" MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
        USE_THEN "zg" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "zeq" (SUBST1_TAC o SYM) THEN USE_THEN "xl" ACCEPT_TAC;
        ALL_TAC] THEN
      EXISTS_TAC `(lai:mgr_z->num->C) z'` THEN
      USE_THEN "laic" (fun th ->
        USE_THEN "zl" (LABEL_TAC "yf" o MATCH_MP th)) THEN
      USE_THEN "yf" (fun th -> REWRITE_TAC[th]) THEN
      TRANS_TAC EQ_TRANS
       `(lai:mgr_z->num->C) ((lam:(num->C)->mgr_z) x)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "lil" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(lai:mgr_z->num->C)
         ((lam:(num->C)->mgr_z)
           (SND(free_module (s:C ring) ks) (ring_of_num s (p EXP m))
               (lai (z':mgr_z))))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN
        USE_THEN "lams" (fun th -> USE_THEN "yf" (fun yf -> REWRITE_TAC
         [MATCH_MP th
           (CONJ (ISPECL [`s:C ring`; `p EXP m`] RING_OF_NUM) yf)])) THEN
        USE_THEN "lli" (fun th -> USE_THEN "zl" (fun zl ->
          REWRITE_TAC[MATCH_MP th zl])) THEN
        USE_THEN "zeq" ACCEPT_TAC;
        USE_THEN "lil" MATCH_MP_TAC THEN
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN
         (ISPECL [`s:C ring`; `ks:num->bool`] MODULE_FREE_MODULE)) THEN
        USE_THEN "yf" (fun th -> REWRITE_TAC[th; RING_OF_NUM])];
      DISCH_THEN(X_CHOOSE_THEN `y:num->C`
       (CONJUNCTS_THEN2 (LABEL_TAC "yf") SUBST_ALL_TAC)) THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "lamc" (fun th ->
        USE_THEN "yf" (LABEL_TAC "yl" o MATCH_MP th)) THEN
      USE_THEN "los" (fun th ->
        USE_THEN "yl" (LABEL_TAC "yg" o MATCH_MP th)) THEN
      USE_THEN "lams" (fun th -> USE_THEN "yf" (fun yf -> REWRITE_TAC
       [MATCH_MP th
         (CONJ (ISPECL [`s:C ring`; `p EXP m`] RING_OF_NUM) yf)])) THEN
      USE_THEN "mg" (fun mg -> USE_THEN "yg" (fun yg -> REWRITE_TAC
       [MATCH_MP (MATCH_MP MODULE_OF_NUM_SMUL mg) yg])) THEN
      USE_THEN "kh" (fun kh -> USE_THEN "yg" (fun yg -> REWRITE_TAC
       [MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW kh) yg])) THEN
      REWRITE_TAC[GROUP_POW_PRODUCT_GROUP] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      USE_THEN "kpc" (MP_TAC o SPECL
       [`(lam:(num->C)->mgr_z) y`; `i:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN EXPAND_TAC "tg" THEN
      USE_THEN "ab" (fun ab -> SIMP_TAC
       [MATCH_MP IN_TATE_MODULE ab; TATE_MODULE_POW])];
    (* The group acts on lat x as rc on x. *)
    MAP_EVERY X_GEN_TAC [`g:S`; `x:num->C`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "core" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "glo" (MP_TAC o SPECL [`g:S`; `x:num->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "kcw" (fun th -> ASM_SIMP_TAC[th; RESTRICTION; IN_ELIM_THM]);
    (* An endomorphism that is a scalar on the lattice. *)
    MAP_EVERY X_GEN_TAC [`u:(num->X)->num->X`; `c:C`] THEN
    INTRO_TAC "uh cc usc" THEN
    MAP_EVERY X_GEN_TAC [`x:num->C`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "lamc" (fun th -> FIRST_ASSUM(LABEL_TAC "xl" o MATCH_MP th)) THEN
    USE_THEN "los" (fun th -> USE_THEN "xl" (LABEL_TAC "xg" o MATCH_MP th))
    THEN USE_THEN "lams" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "usc" (fun th -> USE_THEN "xl" (fun xl ->
      REWRITE_TAC[GSYM(MATCH_MP th xl)])) THEN
    USE_THEN "kcw" (fun th -> ASM_SIMP_TAC[th; RESTRICTION; IN_ELIM_THM]);
    (* Trace and determinant. *)
    X_GEN_TAC `g:S` THEN DISCH_TAC THEN
    USE_THEN "rcm" (fun th -> FIRST_ASSUM(LABEL_TAC "rm" o MATCH_MP th)) THEN
    USE_THEN "gal" (fun th -> FIRST_ASSUM(LABEL_TAC "gl" o MATCH_MP th)) THEN
    USE_THEN "rm" (fun rm -> USE_THEN "nt" (fun nt ->
      let th = MATCH_MP MODULE_TRACE_DET_CHARPOLY_MATRIX_ACTION
                (CONJ nt rm) in
      REWRITE_TAC[GSYM(CONJUNCT1 th); GSYM(CONJUNCT1(CONJUNCT2 th))])) THEN
    USE_THEN "rm" (MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mah") THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(free_module (s:C ring) ks))
          ==> base_change_map (padic_integer_ring p,s)
                (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
                ((act:S->(num->X)->num->X) g) ((lam:(num->C)->mgr_z) x) =
              lam (matrix_action s (rc:S->C^N^N) g x)`
    (LABEL_TAC "cor") THENL
     [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "core" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s:C ring`; `free_module (s:C ring) (ks:num->bool)`;
      `(subgroup_generated (G:mgr_z group) lo,(e:C->mgr_z->mgr_z))`;
      `matrix_action s (rc:S->C^N^N) g`;
      `base_change_map (padic_integer_ring p,s)
        (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
        ((act:S->(num->X)->num->X) g)`;
      `lam:(num->C)->mgr_z`;
      `IMAGE (free_module_basis (s:C ring) ks) (ks:num->bool)`]
     MODULE_TRACE_ISOMORPHISM) THEN
    MP_TAC(ISPECL
     [`s:C ring`; `free_module (s:C ring) (ks:num->bool)`;
      `(subgroup_generated (G:mgr_z group) lo,(e:C->mgr_z->mgr_z))`;
      `matrix_action s (rc:S->C^N^N) g`;
      `base_change_map (padic_integer_ring p,s)
        (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
        ((act:S->(num->X)->num->X) g)`;
      `lam:(num->C)->mgr_z`;
      `IMAGE (free_module_basis (s:C ring) ks) (ks:num->bool)`]
     MODULE_DET_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    (* Congruence modulo an ideal that holds p^m. *)
    MAP_EVERY X_GEN_TAC [`g:S`; `m:num`; `J:C->bool`] THEN
    INTRO_TAC "gg idl pj fixm" THEN
    MATCH_MP_TAC MATRIX_ACTION_CONGRUENT_IMP_COSET_1 THEN
    USE_THEN "idl" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "rcm" (fun th -> USE_THEN "gg" (fun g ->
      REWRITE_TAC[MATCH_MP th g])) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:num->C`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "glo" (MP_TAC o SPECL [`g:S`; `x:num->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xl") (CONJUNCTS_THEN2
     (LABEL_TAC "xg") (LABEL_TAC "gxl"))) THEN
    USE_THEN "los" (fun th -> USE_THEN "gxl" (LABEL_TAC "gxg" o MATCH_MP th))
    THEN ABBREV_TAC `z = (lam:(num->C)->mgr_z) x` THEN
    ABBREV_TAC
     `gz = base_change_map (padic_integer_ring p,s)
             (i0:(num->int->bool)->C) ((tg,sm),(tg,sm))
             ((act:S->(num->X)->num->X) g) (z:mgr_z)` THEN
    SUBGOAL_THEN `group_div G (gz:mgr_z) z IN lo` (LABEL_TAC "dlo") THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "los" (fun th -> USE_THEN "dlo" (LABEL_TAC "dg" o MATCH_MP th))
    THEN USE_THEN "dv" (MP_TAC o SPECL
     [`group_div G (gz:mgr_z) z`; `m:num`]) THEN
    ANTS_TAC THENL
     [USE_THEN "dg" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `i':num` THEN DISCH_TAC THEN
      USE_THEN "kh" (fun kh -> USE_THEN "gxg" (fun a ->
        USE_THEN "xg" (fun c -> REWRITE_TAC
         [MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_DIV kh) (CONJ a c)]))) THEN
      EXPAND_TAC "gz" THEN
      USE_THEN "kcw" (fun th -> USE_THEN "ahom" (fun ahom ->
        USE_THEN "gg" (fun g -> USE_THEN "xg" (fun c -> REWRITE_TAC
         [MATCH_MP th (CONJ (MATCH_MP ahom g) c)])))) THEN
      REWRITE_TAC[group_div; PRODUCT_GROUP] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      USE_THEN "kpc" (MP_TAC o SPECL [`z:mgr_z`; `i':num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(LABEL_TAC "tt") THEN
      USE_THEN "fixm" (fun th ->
        USE_THEN "tt" (fun tt -> MP_TAC(MATCH_MP th tt))) THEN
      USE_THEN "tt" MP_TAC THEN EXPAND_TAC "tg" THEN
      USE_THEN "ab" (fun ab -> SIMP_TAC
       [MATCH_MP IN_TATE_MODULE ab; TATE_MODULE_MUL_ID; TATE_MODULE_INV;
        GROUP_MUL_RINV]);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':mgr_z`
     (CONJUNCTS_THEN2 (LABEL_TAC "zg") (LABEL_TAC "zeq"))) THEN
    SUBGOAL_THEN `(z':mgr_z) IN lo` (LABEL_TAC "zl") THENL
     [USE_THEN "sat" MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
      USE_THEN "zg" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "zeq" (SUBST1_TAC o SYM) THEN USE_THEN "dlo" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "laic" (fun th -> USE_THEN "zl" (LABEL_TAC "yf" o MATCH_MP th))
    THEN ABBREV_TAC `y = (lai:mgr_z->num->C) z'` THEN
    ABBREV_TAC `c = ring_of_num (s:C ring) (p EXP m)` THEN
    SUBGOAL_THEN `(c:C) IN ring_carrier s` (LABEL_TAC "cc") THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SND(free_module (s:C ring) (ks:num->bool)) c (y:num->C) IN
      group_carrier(FST(free_module s ks))`
    (LABEL_TAC "cyf") THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN
       (ISPECL [`s:C ring`; `ks:num->bool`] MODULE_FREE_MODULE)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `matrix_action s (rc:S->C^N^N) g x =
      group_mul (FST(free_module (s:C ring) ks)) (SND(free_module s ks) c y) x`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(lai:mgr_z->num->C)
         ((lam:(num->C)->mgr_z) (matrix_action s (rc:S->C^N^N) g x))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "lil" MATCH_MP_TAC THEN
        USE_THEN "mai" (fun th -> REWRITE_TAC[th]);
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(lai:mgr_z->num->C)
         ((lam:(num->C)->mgr_z)
           (group_mul (FST(free_module (s:C ring) ks))
                      (SND(free_module s ks) c y) x))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN
        USE_THEN "core" (fun th -> ASM_SIMP_TAC[th]) THEN
        USE_THEN "lamg" (fun th ->
          ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
        USE_THEN "lams" (fun th -> ASM_SIMP_TAC[th]) THEN
        USE_THEN "lli" (fun th ->
          USE_THEN "zl" (fun zl -> MP_TAC(MATCH_MP th zl))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        USE_THEN "zeq" (SUBST1_TAC o SYM) THEN REWRITE_TAC[group_div] THEN
        USE_THEN "gxg" (fun a -> USE_THEN "xg" (fun c -> SIMP_TAC
         [a; c; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
          GROUP_MUL_RID]));
        USE_THEN "lil" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(i:num) IN ks` ASSUME_TAC THENL
     [EXPAND_TAC "ks" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION] THEN
    SUBGOAL_THEN
     `(y:num->C) i IN ring_carrier s /\ (x:num->C) i IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `ks:num->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub s (ring_add s (ring_mul s c ((y:num->C) i)) (x i)) (x i) =
      ring_mul s c (y i)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) (ring_add r a b) b = a`) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
    (* The elements that act trivially. *)
    X_GEN_TAC `g:S` THEN INTRO_TAC "gg fix" THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(free_module (s:C ring) ks))
          ==> matrix_action s (rc:S->C^N^N) g x = x`
    (LABEL_TAC "fixx") THENL
     [X_GEN_TAC `x:num->C` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(lam:(num->C)->mgr_z) (matrix_action s (rc:S->C^N^N) g x) = lam x`
      MP_TAC THENL
       [USE_THEN "core" (fun th -> ASM_SIMP_TAC[th]) THEN
        USE_THEN "gfix" (MP_TAC o SPEC `g:S`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN USE_THEN "los" MATCH_MP_TAC THEN
        USE_THEN "lamc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `lai:mgr_z->num->C`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "rcm" (fun th -> USE_THEN "gg" (fun g ->
      MP_TAC(MATCH_MP RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE
        (MATCH_MP th g)))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fixx" MP_TAC THEN REWRITE_TAC[matrix_action] THEN
    ASM_REWRITE_TAC[]]);;

do_list remove_type_abbrev ["mgr_z"];;
the_interface := mg_lattice_rep_saved_interface;;
type_invention_error := mg_lattice_rep_saved_tie;;
