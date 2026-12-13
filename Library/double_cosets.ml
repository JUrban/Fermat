(* ========================================================================= *)
(* Double cosets h g k of a group, their stabilisers, and sums over cosets.  *)
(*                                                                           *)
(* For subsets h and k of a group G (subgroups in all the theorems):         *)
(*                                                                           *)
(*   group_left_cosets G k           the set of left cosets x k              *)
(*   group_double_coset G h k g      the double coset h g k                  *)
(*   group_double_cosets G h k       the set of double cosets, h\G/k         *)
(*   group_double_stabilizer G h k g the subgroup h INTER g k g^-1, the      *)
(*                                   stabiliser in h of the coset g k        *)
(*   group_rel_index G h k           the index of h INTER k in k             *)
(*                                                                           *)
(* A chosen representative of a coset or double coset c is CHOICE c; the     *)
(* lemmas GROUP_LEFT_COSETS_CHOICE and GROUP_DOUBLE_COSETS_CHOICE say what   *)
(* is known of it, and results that use representatives are proved for any   *)
(* choice. Main results:                                                     *)
(*                                                                           *)
(* The double cosets partition the group (GROUP_DOUBLE_COSETS_EQ,            *)
(* UNIONS_GROUP_DOUBLE_COSETS). The stabiliser is a subgroup, and along a    *)
(* double coset the stabilisers are conjugate, so of one cardinality         *)
(* (GROUP_DOUBLE_STABILIZER_MUL, GROUP_DOUBLE_STABILIZER_CHOICE). The        *)
(* transporter {x IN h | g^-1 x g' IN k} is empty unless h g k = h g' k,     *)
(* and then has as many elements as the stabiliser                           *)
(* (GROUP_DOUBLE_COSET_TRANSPORTER). Refinement of the level: every double   *)
(* coset for k' is the class of a product of representatives               *)
(* (GROUP_DOUBLE_COSETS_REFINE), so h\G/k' is finite if h\G/k is and         *)
(* k' INTER k has finite index in k. The index formula for the weights       *)
(* (GROUP_DOUBLE_COSET_MASS): for a subgroup l of k, the double cosets c for *)
(* (h,l) inside h g k satisfy                                                *)
(*                                                                           *)
(*   sum over c of #(h INTER g k g^-1) / #(h INTER c l c^-1) = [k : l],      *)
(*                                                                           *)
(* by orbit counting for the action of h INTER g k g^-1 on the cosets g x l. *)
(* Sums: a sum over a finite set is the sum over the fibres of a map         *)
(* (ABELIAN_GROUP_SUM_FIBRES), and the sum of a right k-invariant function   *)
(* over chosen representatives of the left cosets of k can be taken over     *)
(* any system of representatives (GROUP_SUM_LEFT_COSETS_REPRESENTATIVES).    *)
(*                                                                           *)
(* This is the group theory behind abstract Hecke operators.                 *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;

let double_cosets_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let group_left_cosets = new_definition
 `group_left_cosets G (k:A->bool) =
        {left_coset G x k | x | x IN group_carrier G}`;;

let group_double_coset = new_definition
 `group_double_coset G h k (g:A) = group_setmul G h (left_coset G g k)`;;

let group_double_cosets = new_definition
 `group_double_cosets G (h:A->bool) k =
        {group_double_coset G h k g | g | g IN group_carrier G}`;;

let group_double_stabilizer = new_definition
 `group_double_stabilizer G h k (g:A) =
        {x | x IN h /\
             group_mul G (group_inv G g) (group_mul G x g) IN k}`;;

let group_rel_index = new_definition
 `group_rel_index G (h:A->bool) k =
        CARD {left_coset G x (h INTER k) | x | x IN k}`;;

(* ------------------------------------------------------------------------- *)
(* Left cosets and their chosen representatives.                             *)
(* ------------------------------------------------------------------------- *)

let IN_GROUP_LEFT_COSETS = prove
 (`!G k (q:A->bool).
        q IN group_left_cosets G k <=>
        ?x. x IN group_carrier G /\ q = left_coset G x k`,
  REWRITE_TAC[group_left_cosets; IN_ELIM_THM]);;

let LEFT_COSET_IN_GROUP_LEFT_COSETS = prove
 (`!G k (x:A).
        x IN group_carrier G ==> left_coset G x k IN group_left_cosets G k`,
  REWRITE_TAC[IN_GROUP_LEFT_COSETS] THEN MESON_TAC[]);;

let LEFT_COSET_CHOICE = prove
 (`!G k (g:A).
        k subgroup_of G /\ g IN group_carrier G
        ==> ?b. b IN k /\
                CHOICE(left_coset G g k) = group_mul G g b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `CHOICE(left_coset G (g:A) k) IN left_coset G g k`
  MP_TAC THENL
   [MATCH_MP_TAC CHOICE_DEF THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[IN_LEFT_COSET_SELF];
    REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[]]);;

let GROUP_LEFT_COSETS_CHOICE = prove
 (`!G k (q:A->bool).
        k subgroup_of G /\ q IN group_left_cosets G k
        ==> CHOICE q IN q /\ CHOICE q IN group_carrier G /\
            left_coset G (CHOICE q) k = q`,
  REWRITE_TAC[IN_GROUP_LEFT_COSETS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `CHOICE(left_coset G (g:A) k) IN left_coset G g k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CHOICE_DEF THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `CHOICE(left_coset G (g:A) k) IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[LEFT_COSET; SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EQ_SYM_EQ] THEN
  UNDISCH_TAC `CHOICE(left_coset G (g:A) k) IN left_coset G g k` THEN
  ASM_SIMP_TAC[IN_LEFT_COSET; LEFT_COSET_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Double cosets.                                                            *)
(* ------------------------------------------------------------------------- *)

let IN_GROUP_DOUBLE_COSET = prove
 (`!G h k (g:A) x.
        x IN group_double_coset G h k g <=>
        ?a b. a IN h /\ b IN k /\ x = group_mul G a (group_mul G g b)`,
  REWRITE_TAC[group_double_coset; left_coset; group_setmul; IN_ELIM_THM;
              IN_SING] THEN
  MESON_TAC[]);;

let IN_GROUP_DOUBLE_COSETS = prove
 (`!G h k (c:A->bool).
        c IN group_double_cosets G h k <=>
        ?g. g IN group_carrier G /\ c = group_double_coset G h k g`,
  REWRITE_TAC[group_double_cosets; IN_ELIM_THM]);;

let GROUP_DOUBLE_COSET_IN_GROUP_DOUBLE_COSETS = prove
 (`!G h k (g:A).
        g IN group_carrier G
        ==> group_double_coset G h k g IN group_double_cosets G h k`,
  REWRITE_TAC[IN_GROUP_DOUBLE_COSETS] THEN MESON_TAC[]);;

let GROUP_DOUBLE_COSET_SUBSET_CARRIER = prove
 (`!G h k (g:A).
        h SUBSET group_carrier G /\ k SUBSET group_carrier G /\
        g IN group_carrier G
        ==> group_double_coset G h k g SUBSET group_carrier G`,
  REWRITE_TAC[SUBSET; IN_GROUP_DOUBLE_COSET] THEN MESON_TAC[GROUP_MUL]);;

let IN_GROUP_DOUBLE_COSET_SELF = prove
 (`!G h k (g:A).
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G
        ==> g IN group_double_coset G h k g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
  MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_id G:A`] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL;
               GROUP_ID]);;

let GROUP_DOUBLE_COSET_MUL = prove
 (`!G h k (g:A) a b.
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        a IN h /\ b IN k
        ==> group_double_coset G h k (group_mul G a (group_mul G g b)) =
            group_double_coset G h k g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN k ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_GROUP_DOUBLE_COSET] THEN X_GEN_TAC `x:A` THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST1_TAC THENL
   [MAP_EVERY EXISTS_TAC [`group_mul G c a:A`; `group_mul G b e:A`];
    MAP_EVERY EXISTS_TAC
     [`group_mul G c (group_inv G a):A`;
      `group_mul G (group_inv G b) e:A`]] THEN
  (REPEAT CONJ_TAC THENL
    [ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
     ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
     ALL_TAC]) THEN
  (SUBGOAL_THEN
    `(a:A) IN group_carrier G /\ b IN group_carrier G /\
     c IN group_carrier G /\ e IN group_carrier G`
   MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  UNDISCH_TAC `(g:A) IN group_carrier G` THEN
  REWRITE_TAC[IMP_IMP] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`e:A`; `c:A`; `b:A`; `a:A`; `g:A`] THEN
  GROUP_TAC);;

let GROUP_DOUBLE_COSET_EQ = prove
 (`!G h k (g:A) x.
        h subgroup_of G /\ k subgroup_of G /\
        g IN group_carrier G /\ x IN group_carrier G
        ==> (group_double_coset G h k x = group_double_coset G h k g <=>
             x IN group_double_coset G h k g)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_GROUP_DOUBLE_COSET_SELF];
    REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[GROUP_DOUBLE_COSET_MUL]]);;

let GROUP_DOUBLE_COSETS_EQ = prove
 (`!G h k (c:A->bool) c'.
        h subgroup_of G /\ k subgroup_of G /\
        c IN group_double_cosets G h k /\ c' IN group_double_cosets G h k
        ==> (c = c' <=> ~(DISJOINT c c'))`,
  REWRITE_TAC[IN_GROUP_DOUBLE_COSETS] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DISJOINT; INTER_IDEMPOT; GSYM MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[IN_GROUP_DOUBLE_COSET_SELF];
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[GROUP_DOUBLE_COSET_SUBSET_CARRIER; SUBSET;
                    SUBGROUP_OF_IMP_SUBSET];
      ASM_MESON_TAC[GROUP_DOUBLE_COSET_EQ]]]);;

let PAIRWISE_DISJOINT_GROUP_DOUBLE_COSETS = prove
 (`!G h (k:A->bool).
        h subgroup_of G /\ k subgroup_of G
        ==> pairwise DISJOINT (group_double_cosets G h k)`,
  REWRITE_TAC[pairwise] THEN MESON_TAC[GROUP_DOUBLE_COSETS_EQ]);;

let UNIONS_GROUP_DOUBLE_COSETS = prove
 (`!G h (k:A->bool).
        h subgroup_of G /\ k subgroup_of G
        ==> UNIONS(group_double_cosets G h k) = group_carrier G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[UNIONS_SUBSET; IN_GROUP_DOUBLE_COSETS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_DOUBLE_COSET_SUBSET_CARRIER; SUBGROUP_OF_IMP_SUBSET];
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_GROUP_DOUBLE_COSETS] THEN
    ASM_MESON_TAC[IN_GROUP_DOUBLE_COSET_SELF]]);;

let GROUP_DOUBLE_COSET_CHOICE = prove
 (`!G h k (g:A).
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G
        ==> ?a b. a IN h /\ b IN k /\
                  CHOICE(group_double_coset G h k g) =
                  group_mul G a (group_mul G g b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IN_GROUP_DOUBLE_COSET] THEN
  MATCH_MP_TAC CHOICE_DEF THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  ASM_MESON_TAC[IN_GROUP_DOUBLE_COSET_SELF]);;

let GROUP_DOUBLE_COSETS_CHOICE = prove
 (`!G h k (c:A->bool).
        h subgroup_of G /\ k subgroup_of G /\
        c IN group_double_cosets G h k
        ==> CHOICE c IN c /\ CHOICE c IN group_carrier G /\
            group_double_coset G h k (CHOICE c) = c`,
  REWRITE_TAC[IN_GROUP_DOUBLE_COSETS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CHOICE_DEF THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[IN_GROUP_DOUBLE_COSET_SELF];
    DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GROUP_DOUBLE_COSET_SUBSET_CARRIER; SUBSET;
                    SUBGROUP_OF_IMP_SUBSET];
      ASM_MESON_TAC[GROUP_DOUBLE_COSET_EQ]]]);;

let LEFT_COSET_SUBSET_GROUP_DOUBLE_COSET = prove
 (`!G h k (g:A) x.
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        x IN group_double_coset G h k g
        ==> left_coset G x k SUBSET group_double_coset G h k g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_DOUBLE_COSET_SUBSET_CARRIER; SUBSET;
                  SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_double_coset G h k (g:A) = group_double_coset G h k x`
  SUBST1_TAC THENL [ASM_MESON_TAC[GROUP_DOUBLE_COSET_EQ]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_GROUP_DOUBLE_COSET; left_coset; group_setmul;
              IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:A` THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`group_id G:A`; `b:A`] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
  SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The stabiliser h INTER g k g^-1 of the coset g k under left               *)
(* multiplication by h.                                                      *)
(* ------------------------------------------------------------------------- *)

let IN_GROUP_DOUBLE_STABILIZER = prove
 (`!G h k (g:A) x.
        x IN group_double_stabilizer G h k g <=>
        x IN h /\ group_mul G (group_inv G g) (group_mul G x g) IN k`,
  REWRITE_TAC[group_double_stabilizer; IN_ELIM_THM]);;

let GROUP_DOUBLE_STABILIZER_SUBSET = prove
 (`!G h k (g:A). group_double_stabilizer G h k g SUBSET h`,
  REWRITE_TAC[SUBSET; IN_GROUP_DOUBLE_STABILIZER] THEN MESON_TAC[]);;

let GROUP_DOUBLE_STABILIZER_SUBGROUP = prove
 (`!G h k (g:A).
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G
        ==> group_double_stabilizer G h k g subgroup_of G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN h ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_GROUP_DOUBLE_STABILIZER] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[IN_SUBGROUP_ID];
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_LINV] THEN
    ASM_MESON_TAC[IN_SUBGROUP_ID];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G g) (group_mul G (group_inv G x) g):A =
      group_inv G (group_mul G (group_inv G g) (group_mul G x g))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(x:A) IN group_carrier G` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(g:A) IN group_carrier G` THEN
      REWRITE_TAC[IMP_IMP] THEN
      SPEC_TAC(`x:A`,`x:A`) THEN SPEC_TAC(`g:A`,`g:A`) THEN GROUP_TAC;
      ASM_MESON_TAC[IN_SUBGROUP_INV]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G g) (group_mul G (group_mul G x y) g):A =
      group_mul G (group_mul G (group_inv G g) (group_mul G x g))
                  (group_mul G (group_inv G g) (group_mul G y g))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(x:A) IN group_carrier G /\ y IN group_carrier G`
      MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(g:A) IN group_carrier G` THEN
      REWRITE_TAC[IMP_IMP] THEN
      MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`y:A`; `x:A`; `g:A`] THEN
      GROUP_TAC;
      ASM_MESON_TAC[IN_SUBGROUP_MUL]]]);;

let GROUP_DOUBLE_STABILIZER_MUL = prove
 (`!G h k (g:A) a b.
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        a IN h /\ b IN k
        ==> group_double_stabilizer G h k
              (group_mul G a (group_mul G g b)) =
            IMAGE (group_conjugation G a) (group_double_stabilizer G h k g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN k ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_GROUP_DOUBLE_STABILIZER] THEN
  STRIP_TAC THEN
  (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
    [ASM_MESON_TAC[]; ALL_TAC]) THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `group_conjugation G (group_inv G a) x:A` THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_RINV] THEN
    REWRITE_TAC[IN_GROUP_DOUBLE_STABILIZER; group_conjugation] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G g)
       (group_mul G
         (group_mul G (group_inv G a)
           (group_mul G x (group_inv G (group_inv G a)))) g):A =
      group_mul G b
       (group_mul G
         (group_mul G (group_inv G (group_mul G a (group_mul G g b)))
           (group_mul G x (group_mul G a (group_mul G g b))))
         (group_inv G b))`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(x:A) IN group_carrier G`; `(b:A) IN group_carrier G`;
        `(a:A) IN group_carrier G`; `(g:A) IN group_carrier G`] THEN
      REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
      MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`x:A`; `b:A`; `a:A`; `g:A`] THEN
      GROUP_TAC;
      ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
    REWRITE_TAC[group_conjugation] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G a (group_mul G g b)))
       (group_mul G (group_mul G a (group_mul G x (group_inv G a)))
                    (group_mul G a (group_mul G g b))):A =
      group_mul G (group_inv G b)
       (group_mul G (group_mul G (group_inv G g) (group_mul G x g)) b)`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(x:A) IN group_carrier G`; `(b:A) IN group_carrier G`;
        `(a:A) IN group_carrier G`; `(g:A) IN group_carrier G`] THEN
      REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
      MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`x:A`; `b:A`; `a:A`; `g:A`] THEN
      GROUP_TAC;
      ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]]]);;

let GROUP_DOUBLE_STABILIZER_FINITE_MUL = prove
 (`!G h k (g:A) a b.
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        a IN h /\ b IN k /\ FINITE(group_double_stabilizer G h k g)
        ==> FINITE(group_double_stabilizer G h k
                    (group_mul G a (group_mul G g b))) /\
            CARD(group_double_stabilizer G h k
                    (group_mul G a (group_mul G g b))) =
            CARD(group_double_stabilizer G h k g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_DOUBLE_STABILIZER_MUL; FINITE_IMAGE] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(a:A) IN group_carrier G /\
    !x. x IN group_double_stabilizer G h k (g:A) ==> x IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_DOUBLE_STABILIZER] THEN
    ASM_MESON_TAC[subgroup_of; SUBSET];
    ASM_MESON_TAC[GROUP_CONJUGATION_EQ]]);;

let GROUP_DOUBLE_STABILIZER_CHOICE = prove
 (`!G h k (g:A).
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        FINITE(group_double_stabilizer G h k g)
        ==> FINITE(group_double_stabilizer G h k
                    (CHOICE(group_double_coset G h k g))) /\
            CARD(group_double_stabilizer G h k
                    (CHOICE(group_double_coset G h k g))) =
            CARD(group_double_stabilizer G h k g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `g:A`]
        GROUP_DOUBLE_COSET_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[GROUP_DOUBLE_STABILIZER_FINITE_MUL]);;

let GROUP_DOUBLE_STABILIZER_FINITE_EQ = prove
 (`!G h k (g:A) g'.
        h subgroup_of G /\ k subgroup_of G /\
        g IN group_carrier G /\ g' IN group_carrier G /\
        group_double_coset G h k g' = group_double_coset G h k g /\
        FINITE(group_double_stabilizer G h k g)
        ==> FINITE(group_double_stabilizer G h k g') /\
            CARD(group_double_stabilizer G h k g') =
            CARD(group_double_stabilizer G h k g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g':A) IN group_double_coset G h k g` MP_TAC THENL
   [ASM_MESON_TAC[GROUP_DOUBLE_COSET_EQ]; ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[GROUP_DOUBLE_STABILIZER_FINITE_MUL]);;

let GROUP_DOUBLE_STABILIZER = prove
 (`!G h k (g:A).
        h SUBSET group_carrier G /\ k SUBSET group_carrier G /\
        g IN group_carrier G
        ==> group_double_stabilizer G h k g =
            h INTER IMAGE (group_conjugation G g) k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_GROUP_DOUBLE_STABILIZER] THEN
  X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN h` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_IMAGE_GROUP_CONJUGATION; group_conjugation;
               GROUP_INV_INV]);;

let GROUP_DOUBLE_STABILIZER_MONO = prove
 (`!G h k l (g:A).
        l SUBSET k
        ==> group_double_stabilizer G h l g SUBSET
            group_double_stabilizer G h k g`,
  REWRITE_TAC[SUBSET; IN_GROUP_DOUBLE_STABILIZER] THEN MESON_TAC[]);;

let CARD_GROUP_DOUBLE_STABILIZER_NONZERO = prove
 (`!G h k (g:A).
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        FINITE(group_double_stabilizer G h k g)
        ==> ~(CARD(group_double_stabilizer G h k g) = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `g:A`]
        GROUP_DOUBLE_STABILIZER_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  SUBGOAL_THEN `group_double_stabilizer G h k (g:A) = {}`
   (fun th -> REWRITE_TAC[th; NOT_IN_EMPTY]) THEN
  ASM_MESON_TAC[CARD_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Left translates of left cosets.                                           *)
(* ------------------------------------------------------------------------- *)

let IMAGE_GROUP_MUL_LEFT_COSET = prove
 (`!G l (a:A) y.
        a IN group_carrier G /\ y IN group_carrier G /\
        l SUBSET group_carrier G
        ==> IMAGE (group_mul G a) (left_coset G y l) =
            left_coset G (group_mul G a y) l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[left_coset; group_setmul; EXTENSION; IN_IMAGE; IN_ELIM_THM;
              IN_SING] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; SUBSET]);;

let CARD_LEFT_COSETS_TRANSLATE = prove
 (`!G k l (g:A).
        k subgroup_of G /\ l subgroup_of G /\ g IN group_carrier G /\
        FINITE {left_coset G x l | x | x IN k}
        ==> FINITE {left_coset G (group_mul G g x) l | x | x IN k} /\
            CARD {left_coset G (group_mul G g x) l | x | x IN k} =
            CARD {left_coset G x l | x | x IN k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN k ==> x IN group_carrier G) /\
    (!x:A. x IN l ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{left_coset G (group_mul G g x) l | x | x IN k} =
    IMAGE (IMAGE (group_mul G (g:A))) {left_coset G x l | x | x IN k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[o_THM; IMAGE_GROUP_MUL_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G /\ y IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IMAGE_GROUP_MUL_LEFT_COSET; LEFT_COSET_EQ; GROUP_MUL;
               SUBGROUP_OF_IMP_SUBSET] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Refinement of the level: every double coset for k' is the class of a      *)
(* product of a representative for k and one of k / (k' INTER k).            *)
(* ------------------------------------------------------------------------- *)

let GROUP_DOUBLE_COSETS_REFINE = prove
 (`!G h k k' (c':A->bool).
        h subgroup_of G /\ k subgroup_of G /\ k' subgroup_of G /\
        c' IN group_double_cosets G h k'
        ==> ?c q. c IN group_double_cosets G h k /\
                  q IN {left_coset G x (k' INTER k) | x | x IN k} /\
                  c' = group_double_coset G h k'
                         (group_mul G (CHOICE c) (CHOICE q))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [IN_GROUP_DOUBLE_COSETS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `g:A`]
        GROUP_DOUBLE_COSET_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(k' INTER k) subgroup_of (G:A group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN k ==> x IN group_carrier G) /\
    (!x:A. x IN k' ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `k' INTER k:A->bool`; `group_inv G b:A`]
        LEFT_COSET_CHOICE) THEN
  ASM_SIMP_TAC[GROUP_INV; IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(u:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `group_double_coset G h k (g:A)` THEN
  EXISTS_TAC `left_coset G (group_inv G b:A) (k' INTER k)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_GROUP_DOUBLE_COSETS] THEN ASM_MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[IN_SUBGROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G a (group_mul G g b))
                (group_mul G (group_inv G b) u):A =
    group_mul G a (group_mul G g u)`
  SUBST1_TAC THENL
   [GROUP_TAC;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_DOUBLE_COSET_MUL THEN
    ASM_REWRITE_TAC[]]);;

let FINITE_GROUP_DOUBLE_COSETS_REFINE = prove
 (`!G h k (k':A->bool).
        h subgroup_of G /\ k subgroup_of G /\ k' subgroup_of G /\
        FINITE(group_double_cosets G h k) /\
        FINITE {left_coset G x (k' INTER k) | x | x IN k}
        ==> FINITE(group_double_cosets G h k')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\(c,q). group_double_coset G h k'
                    (group_mul G (CHOICE c) (CHOICE q):A))
          (group_double_cosets G h k CROSS
           {left_coset G x (k' INTER k) | x | x IN k})` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  X_GEN_TAC `c':A->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `k':A->bool`;
                 `c':A->bool`] GROUP_DOUBLE_COSETS_REFINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` (X_CHOOSE_THEN `q:A->bool`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`c:A->bool`; `q:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transporter from g' to g: empty unless the classes agree, and then    *)
(* a translate of the stabiliser.                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_DOUBLE_COSET_TRANSPORTER = prove
 (`!G h k (g:A) g'.
        h subgroup_of G /\ k subgroup_of G /\
        g IN group_carrier G /\ g' IN group_carrier G /\
        FINITE(group_double_stabilizer G h k g)
        ==> FINITE {x | x IN h /\
                        group_mul G (group_inv G g) (group_mul G x g') IN k} /\
            CARD {x | x IN h /\
                      group_mul G (group_inv G g) (group_mul G x g') IN k} =
            if group_double_coset G h k g = group_double_coset G h k g'
            then CARD(group_double_stabilizer G h k g) else 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN k ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `(g':A) IN group_double_coset G h k g` MP_TAC THENL
     [ASM_MESON_TAC[GROUP_DOUBLE_COSET_EQ]; ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN h /\
           group_mul G (group_inv G g) (group_mul G x g') IN k} =
      IMAGE (\s:A. group_mul G s (group_inv G a))
            (group_double_stabilizer G h k g)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  IN_GROUP_DOUBLE_STABILIZER] THEN
      CONJ_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC]) THENL
       [REWRITE_TAC[IN_IMAGE; IN_GROUP_DOUBLE_STABILIZER] THEN
        EXISTS_TAC `group_mul G x a:A` THEN REPEAT CONJ_TAC THENL
         [GROUP_TAC;
          ASM_MESON_TAC[IN_SUBGROUP_MUL];
          SUBGOAL_THEN
           `group_mul G (group_inv G g)
                        (group_mul G (group_mul G x a) g):A =
            group_mul G
             (group_mul G (group_inv G g)
               (group_mul G x (group_mul G a (group_mul G g b))))
             (group_inv G b)`
          SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check
           (fun th -> is_eq(concl th) && lhand(concl th) = `g':A`)) THEN
          ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
        CONJ_TAC THENL
         [ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G g)
           (group_mul G (group_mul G x (group_inv G a))
                        (group_mul G a (group_mul G g b))):A =
          group_mul G (group_mul G (group_inv G g) (group_mul G x g)) b`
        SUBST1_TAC THENL
         [GROUP_TAC; ASM_MESON_TAC[IN_SUBGROUP_MUL]]];
      ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_REWRITE_TAC[IN_GROUP_DOUBLE_STABILIZER] THEN
      ASM_MESON_TAC[GROUP_MUL_RCANCEL; GROUP_INV]];
    SUBGOAL_THEN
     `{x | x IN h /\
           group_mul G (group_inv G g) (group_mul G x (g':A)) IN k} = {}`
     (fun th -> REWRITE_TAC[th; FINITE_EMPTY; CARD_CLAUSES]) THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[GROUP_DOUBLE_COSET_EQ] THEN
    REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`group_inv G x:A`;
      `group_mul G (group_inv G g) (group_mul G x g'):A`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two functions with the same fibres: sums over their images.               *)
(* ------------------------------------------------------------------------- *)

let NSUM_IMAGE_SAME_FIBRES = prove
 (`!(f:A->B) (g:A->C) s w v.
        (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y)) /\
        (!x. x IN s ==> w(f x) = v(g x))
        ==> (FINITE(IMAGE g s) ==> FINITE(IMAGE f s)) /\
            nsum (IMAGE f s) w = nsum (IMAGE g s) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = \z:C. (f:A->B) (@x. x IN s /\ (g:A->C) x = z)` THEN
  SUBGOAL_THEN `!x. x IN s ==> p((g:A->C) x) = (f:A->B) x` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "p" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(@y. y IN s /\ (g:A->C) y = g x) IN s /\
      g(@y. y IN s /\ (g:A->C) y = g x) = g x`
    STRIP_ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s = IMAGE (p:C->B) (IMAGE (g:A->C) s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SIMP_TAC[FINITE_IMAGE] THEN
  SUBGOAL_THEN
   `nsum (IMAGE (p:C->B) (IMAGE (g:A->C) s)) w = nsum (IMAGE g s) (w o p)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_IMAGE THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The stabiliser s = h INTER g k g^-1 acts on the cosets g x l, x IN k, of  *)
(* a subgroup l of k. Its orbits are the double cosets h y l inside h g k,   *)
(* and the stabiliser of the point y l is h INTER y l y^-1.                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_DOUBLE_STABILIZER = prove
 (`!G h k l (g:A).
        h subgroup_of G /\ k subgroup_of G /\ l subgroup_of G /\
        l SUBSET k /\ g IN group_carrier G
        ==> group_action
             (subgroup_generated G (group_double_stabilizer G h k g))
             {left_coset G (group_mul G g x) l | x | x IN k}
             (IMAGE o group_mul G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN k ==> x IN group_carrier G) /\
    (!x:A. x IN l ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN
  EXISTS_TAC `{left_coset G (x:A) l | x | x IN group_carrier G}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
    MATCH_MP_TAC GROUP_ACTION_LEFT_COSET_MULTIPLICATION THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_mul G g x:A` THEN ASM_SIMP_TAC[GROUP_MUL];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_DOUBLE_STABILIZER_SUBGROUP] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `s:A` THEN REWRITE_TAC[IN_GROUP_DOUBLE_STABILIZER] THEN
    STRIP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:A) IN group_carrier G /\ x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM; IMAGE_GROUP_MUL_LEFT_COSET; GROUP_MUL;
                 SUBGROUP_OF_IMP_SUBSET] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `group_mul G (group_mul G (group_inv G g) (group_mul G s g)) x:A` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN GROUP_TAC]);;

let GROUP_STABILIZER_DOUBLE_STABILIZER = prove
 (`!G h k l (g:A) x.
        h subgroup_of G /\ k subgroup_of G /\ l subgroup_of G /\
        l SUBSET k /\ g IN group_carrier G /\ x IN k
        ==> group_stabilizer
             (subgroup_generated G (group_double_stabilizer G h k g))
             (IMAGE o group_mul G)
             (left_coset G (group_mul G g x) l) =
            group_double_stabilizer G h l (group_mul G g x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN k ==> x IN group_carrier G) /\
    (!x:A. x IN l ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[group_stabilizer; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_DOUBLE_STABILIZER_SUBGROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_GROUP_DOUBLE_STABILIZER] THEN
  X_GEN_TAC `a:A` THEN
  ASM_CASES_TAC `(a:A) IN h` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM; IMAGE_GROUP_MUL_LEFT_COSET; GROUP_MUL;
               SUBGROUP_OF_IMP_SUBSET] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [EQ_SYM_EQ] THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> (p /\ q <=> q)`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G g) (group_mul G a g):A =
    group_mul G x
     (group_mul G
       (group_mul G (group_inv G (group_mul G g x))
                    (group_mul G a (group_mul G g x)))
       (group_inv G x))`
  SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; SUBSET]);;

let GROUP_ORBIT_DOUBLE_STABILIZER = prove
 (`!G h k l (g:A) x x'.
        h subgroup_of G /\ k subgroup_of G /\ l subgroup_of G /\
        l SUBSET k /\ g IN group_carrier G /\ x IN k /\ x' IN k
        ==> (group_orbit
              (subgroup_generated G (group_double_stabilizer G h k g))
              {left_coset G (group_mul G g y) l | y | y IN k}
              (IMAGE o group_mul G)
              (left_coset G (group_mul G g x) l)
              (left_coset G (group_mul G g x') l) <=>
             group_double_coset G h l (group_mul G g x') =
             group_double_coset G h l (group_mul G g x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN k ==> x IN group_carrier G) /\
    (!x:A. x IN l ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G /\ x' IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G g x:A IN group_carrier G /\
    group_mul G g x' IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[group_orbit; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_DOUBLE_STABILIZER_SUBGROUP; GROUP_DOUBLE_COSET_EQ;
               GROUP_MUL] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (r <=> s) ==> (p /\ q /\ r <=> s)`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_DOUBLE_STABILIZER; IN_GROUP_DOUBLE_COSET] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[o_THM; IMAGE_GROUP_MUL_LEFT_COSET; GROUP_MUL;
                 SUBGROUP_OF_IMP_SUBSET; LEFT_COSET_EQ] THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`s:A`;
      `group_mul G (group_inv G (group_mul G s (group_mul G g x)))
                   (group_mul G g x'):A`] THEN
    ASM_REWRITE_TAC[] THEN GROUP_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `a:A` THEN
    ASM_SIMP_TAC[o_THM; IMAGE_GROUP_MUL_LEFT_COSET; GROUP_MUL;
                 SUBGROUP_OF_IMP_SUBSET; LEFT_COSET_EQ] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (group_inv G g) (group_mul G a g):A =
        group_mul G x' (group_mul G (group_inv G b) (group_inv G x))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `group_mul G (group_mul G (group_inv G g) (group_mul G g x'))
                      (group_mul G (group_inv G b) (group_inv G x)):A` THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN GROUP_TAC; GROUP_TAC];
        ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; SUBSET]];
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G (group_mul G a (group_mul G g x)))
          (group_mul G a (group_mul G (group_mul G g x) b)):A = b`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      GROUP_TAC]]);;

let GROUP_DOUBLE_COSETS_WITHIN = prove
 (`!G h k l (g:A).
        h subgroup_of G /\ k subgroup_of G /\ l subgroup_of G /\
        l SUBSET k /\ g IN group_carrier G
        ==> {c | c IN group_double_cosets G h l /\
                 c SUBSET group_double_coset G h k g} =
            IMAGE (\x. group_double_coset G h l (group_mul G g x)) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN k ==> x IN group_carrier G) /\
    (!x:A. x IN l ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_GROUP_DOUBLE_COSETS] THEN
    X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) MP_TAC) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `z:A`) THEN
    ASM_SIMP_TAC[IN_GROUP_DOUBLE_COSET_SELF] THEN
    REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `h:A->bool`; `l:A->bool`; `group_mul G g b:A`; `a:A`;
      `group_id G:A`] GROUP_DOUBLE_COSET_MUL) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL; GROUP_MUL_RID];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_DOUBLE_COSET_IN_GROUP_DOUBLE_COSETS; GROUP_MUL] THEN
    REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN X_GEN_TAC `y:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G x b:A`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    GROUP_TAC]);;

let GROUP_DOUBLE_COSET_ORBIT_STABILIZER = prove
 (`!G h k l (g:A) x.
        h subgroup_of G /\ k subgroup_of G /\ l subgroup_of G /\
        l SUBSET k /\ g IN group_carrier G /\ x IN k /\
        FINITE(group_double_stabilizer G h k g)
        ==> FINITE(group_double_stabilizer G h l
                    (CHOICE(group_double_coset G h l (group_mul G g x)))) /\
            CARD(group_double_stabilizer G h l
                  (CHOICE(group_double_coset G h l (group_mul G g x))))
            divides CARD(group_double_stabilizer G h k g) /\
            CARD(group_double_stabilizer G h k g) DIV
            CARD(group_double_stabilizer G h l
                  (CHOICE(group_double_coset G h l (group_mul G g x)))) =
            CARD(group_orbit
                  (subgroup_generated G (group_double_stabilizer G h k g))
                  {left_coset G (group_mul G g y) l | y | y IN k}
                  (IMAGE o group_mul G)
                  (left_coset G (group_mul G g x) l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:A) IN group_carrier G /\ x IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G
      (group_double_stabilizer G h k (g:A))) =
    group_double_stabilizer G h k g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_DOUBLE_STABILIZER_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_double_stabilizer G h l (group_mul G g x:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `l:A->bool`;
                   `g:A`; `x:A`] GROUP_STABILIZER_DOUBLE_STABILIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_double_stabilizer G h k (g:A)` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[group_stabilizer] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `l:A->bool`;
                 `group_mul G g x:A`] GROUP_DOUBLE_STABILIZER_CHOICE) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (group_double_stabilizer G h k (g:A))`;
    `{left_coset G (group_mul G g y) l | y | (y:A) IN k}`;
    `IMAGE o group_mul (G:A group)`;
    `left_coset G (group_mul G g x:A) l`] ORBIT_STABILIZER_MUL) THEN
  ASM_SIMP_TAC[GROUP_ACTION_DOUBLE_STABILIZER;
               GROUP_STABILIZER_DOUBLE_STABILIZER] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL [NUMBER_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  MATCH_MP_TAC DIV_MULT THEN
  MATCH_MP_TAC CARD_GROUP_DOUBLE_STABILIZER_NONZERO THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The index formula for the weights of the classes: over the double cosets  *)
(* c for (h,l) inside one double coset h g k, the quotients                  *)
(* #(h INTER g k g^-1) / #(h INTER c l c^-1) are whole and add up to [k:l].  *)
(* ------------------------------------------------------------------------- *)

let GROUP_DOUBLE_COSET_MASS = prove
 (`!G h k l (g:A).
        h subgroup_of G /\ k subgroup_of G /\ l subgroup_of G /\
        l SUBSET k /\ g IN group_carrier G /\
        FINITE(group_double_stabilizer G h k g) /\
        FINITE {left_coset G x l | x | x IN k}
        ==> FINITE {c | c IN group_double_cosets G h l /\
                        c SUBSET group_double_coset G h k g} /\
            (!c. c IN group_double_cosets G h l /\
                 c SUBSET group_double_coset G h k g
                 ==> FINITE(group_double_stabilizer G h l (CHOICE c)) /\
                     CARD(group_double_stabilizer G h l (CHOICE c)) divides
                     CARD(group_double_stabilizer G h k g)) /\
            nsum {c | c IN group_double_cosets G h l /\
                      c SUBSET group_double_coset G h k g}
                 (\c. CARD(group_double_stabilizer G h k g) DIV
                      CARD(group_double_stabilizer G h l (CHOICE c))) =
            CARD {left_coset G x l | x | x IN k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `l:A->bool`; `g:A`]
        GROUP_ACTION_DOUBLE_STABILIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `k:A->bool`; `l:A->bool`; `g:A`]
        CARD_LEFT_COSETS_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:A. group_double_coset G h l (group_mul G g x)`;
    `\x:A. group_orbit
            (subgroup_generated G (group_double_stabilizer G h k (g:A)))
            {left_coset G (group_mul G g x) l | x | x IN k}
            (IMAGE o group_mul G)
            (left_coset G (group_mul G g x) l)`;
    `k:A->bool`;
    `\c. CARD(group_double_stabilizer G h k (g:A)) DIV
         CARD(group_double_stabilizer G h l (CHOICE c))`;
    `CARD:((A->bool)->bool)->num`] NSUM_IMAGE_SAME_FIBRES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`subgroup_generated G (group_double_stabilizer G h k (g:A))`;
        `{left_coset G (group_mul G g x) l | x | (x:A) IN k}`;
        `IMAGE o group_mul (G:A group)`;
        `left_coset G (group_mul G g x:A) l`;
        `left_coset G (group_mul G g y:A) l`] GROUP_ORBIT_EQ) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GROUP_ORBIT_DOUBLE_STABILIZER] THEN
      REWRITE_TAC[EQ_SYM_EQ];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_DOUBLE_COSET_ORBIT_STABILIZER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:A. group_orbit
            (subgroup_generated G (group_double_stabilizer G h k (g:A)))
            {left_coset G (group_mul G g x) l | x | x IN k}
            (IMAGE o group_mul G)
            (left_coset G (group_mul G g x) l)) k =
    {group_orbit
       (subgroup_generated G (group_double_stabilizer G h k (g:A)))
       {left_coset G (group_mul G g x) l | x | x IN k}
       (IMAGE o group_mul G) p |
     p | p IN {left_coset G (group_mul G g x) l | x | x IN k}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE
     {group_orbit
       (subgroup_generated G (group_double_stabilizer G h k (g:A)))
       {left_coset G (group_mul G g x) l | x | x IN k}
       (IMAGE o group_mul G) p |
      p | p IN {left_coset G (group_mul G g x) l | x | x IN k}}`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_CARD_GROUP_ORBITS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `l:A->bool`; `g:A`]
        GROUP_DOUBLE_COSETS_WITHIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c:A->bool.
        c IN group_double_cosets G h l /\
        c SUBSET group_double_coset G h k g <=>
        c IN IMAGE (\x. group_double_coset G h l (group_mul G g x)) k`
   (fun th -> REWRITE_TAC[th; SET_RULE `{c:A | c IN s} = s`])
  THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_DOUBLE_COSET_ORBIT_STABILIZER]);;

(* ------------------------------------------------------------------------- *)
(* Translation on either side, and systems of representatives.               *)
(* ------------------------------------------------------------------------- *)

let GROUP_DOUBLE_COSETS_SUBSET_CARRIER = prove
 (`!G h k (c:A->bool).
        h SUBSET group_carrier G /\ k SUBSET group_carrier G /\
        c IN group_double_cosets G h k
        ==> c SUBSET group_carrier G`,
  REWRITE_TAC[IN_GROUP_DOUBLE_COSETS] THEN
  MESON_TAC[GROUP_DOUBLE_COSET_SUBSET_CARRIER]);;

let GROUP_DOUBLE_COSET_OF_MEMBER = prove
 (`!G h k (c:A->bool) y.
        h subgroup_of G /\ k subgroup_of G /\
        c IN group_double_cosets G h k /\ y IN c
        ==> group_double_coset G h k y = c`,
  REWRITE_TAC[IN_GROUP_DOUBLE_COSETS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_DOUBLE_COSET_SUBSET_CARRIER; SUBSET;
                  SUBGROUP_OF_IMP_SUBSET];
    ASM_MESON_TAC[GROUP_DOUBLE_COSET_EQ]]);;

let IN_GROUP_DOUBLE_COSET_MUL_RIGHT = prove
 (`!G h k (g:A) x b.
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        x IN group_carrier G /\ b IN k
        ==> (group_mul G x b IN group_double_coset G h k g <=>
             x IN group_double_coset G h k g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `x:A`;
                 `group_id G:A`; `b:A`] GROUP_DOUBLE_COSET_MUL) THEN
  ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `g:A`]
        GROUP_DOUBLE_COSET_EQ) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `group_mul G x b:A` th) THEN MP_TAC(SPEC `x:A` th)) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN MESON_TAC[]);;

let IN_GROUP_DOUBLE_COSET_MUL_LEFT = prove
 (`!G h k (g:A) x a.
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        x IN group_carrier G /\ a IN h
        ==> (group_mul G a x IN group_double_coset G h k g <=>
             x IN group_double_coset G h k g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `x:A`;
                 `a:A`; `group_id G:A`] GROUP_DOUBLE_COSET_MUL) THEN
  ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_RID; GROUP_MUL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `g:A`]
        GROUP_DOUBLE_COSET_EQ) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `group_mul G a x:A` th) THEN MP_TAC(SPEC `x:A` th)) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN MESON_TAC[]);;

let GROUP_DOUBLE_COSETS_REP_DECOMPOSITION = prove
 (`!G h k (r:(A->bool)->A) g.
        h subgroup_of G /\ k subgroup_of G /\ g IN group_carrier G /\
        (!c. c IN group_double_cosets G h k ==> r c IN c)
        ==> ?c a b. c IN group_double_cosets G h k /\ a IN h /\ b IN k /\
                    g = group_mul G a (group_mul G (r c) b)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `group_double_coset G h k (g:A)` THEN
  ASM_SIMP_TAC[GROUP_DOUBLE_COSET_IN_GROUP_DOUBLE_COSETS] THEN
  ABBREV_TAC `y = (r:(A->bool)->A) (group_double_coset G h k g)` THEN
  SUBGOAL_THEN `(y:A) IN group_double_coset G h k g` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_DOUBLE_COSET_IN_GROUP_DOUBLE_COSETS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_DOUBLE_COSET_SUBSET_CARRIER; SUBSET;
                  SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A) IN group_double_coset G h k y` MP_TAC THENL
   [ASM_MESON_TAC[GROUP_DOUBLE_COSET_EQ; IN_GROUP_DOUBLE_COSET_SELF];
    REWRITE_TAC[IN_GROUP_DOUBLE_COSET]]);;

let GROUP_DOUBLE_COSETS_REP_FREE = prove
 (`!(D:B group) (G:A group) e k r c d x.
        group_homomorphism (D,G) e /\ k subgroup_of G /\
        (!c. c IN group_double_cosets G (group_image (D,G) e) k
             ==> r c IN c) /\
        c IN group_double_cosets G (group_image (D,G) e) k /\
        d IN group_double_cosets G (group_image (D,G) e) k /\
        (!y. y IN group_carrier D /\
             group_mul G (group_inv G (r d)) (group_mul G (e y) (r d)) IN k
             ==> y = group_id D) /\
        x IN group_carrier D /\
        group_mul G (group_inv G (r c)) (group_mul G (e x) (r d)) IN k
        ==> c = d /\ x = group_id D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:B->A) x IN group_image (D,G) e` MP_TAC THENL
   [REWRITE_TAC[group_image] THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
  ABBREV_TAC `h = group_image (D:B group,G:A group) e` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(r:(A->bool)->A) c IN c /\ r d IN d` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:A->bool) SUBSET group_carrier G /\ d SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_DOUBLE_COSETS_SUBSET_CARRIER;
                  SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(A->bool)->A) c IN group_carrier G /\ r d IN group_carrier G /\
    (e:B->A) x IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `c:A->bool`;
                   `d:A->bool`] GROUP_DOUBLE_COSETS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `(r:(A->bool)->A) d` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_double_coset G h k ((r:(A->bool)->A) c) = c`
     (SUBST1_TAC o SYM)
    THENL
     [MATCH_MP_TAC GROUP_DOUBLE_COSET_OF_MEMBER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_DOUBLE_COSET] THEN
    MAP_EVERY EXISTS_TAC
     [`group_inv G ((e:B->A) x)`;
      `group_mul G (group_inv G ((r:(A->bool)->A) c))
                   (group_mul G ((e:B->A) x) (r d))`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN GROUP_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over fibres, and sums of a right k-invariant function over chosen    *)
(* representatives of the left cosets of k: any representatives serve.       *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUM_FIBRES = prove
 (`!G (p:K->L) s t (f:K->A).
        abelian_group G /\ FINITE s /\ FINITE t /\ IMAGE p s SUBSET t /\
        (!x. x IN s ==> f x IN group_carrier G)
        ==> group_sum G t (\y. group_sum G {x | x IN s /\ p x = y} f) =
            group_sum G s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_SUM_RESTRICT_SET] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_ID];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {(p:K->L) x}
              (\y. if p x = y then (f:K->A) x else group_id G)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    REWRITE_TAC[IN_SING; SING_SUBSET] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:L` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[GROUP_SUM_SING]]);;

let GROUP_SUM_LEFT_COSETS_REPRESENTATIVES = prove
 (`!(W:B group) (G:A group) k (t:A->B) (r:J->A) s.
        abelian_group W /\ k subgroup_of G /\
        (!g x. g IN group_carrier G /\ x IN k
               ==> t(group_mul G g x) = t g) /\
        (!i. i IN s ==> r i IN group_carrier G) /\
        (!i j. i IN s /\ j IN s /\
               left_coset G (r i) k = left_coset G (r j) k ==> i = j) /\
        (!g. g IN group_carrier G /\ ~(t g = group_id W)
             ==> ?i. i IN s /\ left_coset G (r i) k = left_coset G g k)
        ==> group_sum W (group_left_cosets G k) (\q. t(CHOICE q)) =
            group_sum W s (\i. t(r i))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum W (IMAGE (\i:J. left_coset G (r i:A) k) s)
                (\q. (t:A->B)(CHOICE q))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LEFT_COSET_IN_GROUP_LEFT_COSETS]; ALL_TAC] THEN
    X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `k:A->bool`; `q:A->bool`]
          GROUP_LEFT_COSETS_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`G:A group`; `k:A->bool`; `(r:J->A) i`]
        LEFT_COSET_CHOICE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The relative index.                                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_REL_INDEX_SUBSET = prove
 (`!G h (k:A->bool).
        k subgroup_of G /\ k SUBSET h ==> group_rel_index G h k = 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_rel_index] THEN
  SUBGOAL_THEN `h INTER k:A->bool = k` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{left_coset G x k | x | (x:A) IN k} = {k}`
   (fun th -> REWRITE_TAC[th; CARD_SING]) THEN
  MATCH_MP_TAC(SET_RULE
   `(?x:A. x IN k) /\ (!x. x IN k ==> (f:A->B) x = a)
    ==> {f x | x IN k} = {a}`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The double cosets for (h,l) that map to a given double coset for (h,k).   *)
(* ------------------------------------------------------------------------- *)

let GROUP_DOUBLE_COSETS_FIBRE = prove
 (`!G h k l (c:A->bool).
        h subgroup_of G /\ k subgroup_of G /\ l subgroup_of G /\
        l SUBSET k /\ c IN group_double_cosets G h k
        ==> {c' | c' IN group_double_cosets G h l /\
                  group_double_coset G h k (CHOICE c') = c} =
            {c' | c' IN group_double_cosets G h l /\ c' SUBSET c}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `d:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(d:A->bool) IN group_double_cosets G h l` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `l:A->bool`; `d:A->bool`]
        GROUP_DOUBLE_COSETS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    REWRITE_TAC[SUBSET; IN_GROUP_DOUBLE_COSET] THEN ASM SET_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC GROUP_DOUBLE_COSET_OF_MEMBER THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

the_interface := double_cosets_interface;;
