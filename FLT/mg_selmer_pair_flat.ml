(* ========================================================================= *)
(* The extension module of a cocycle, and "flat" as a set of admitted        *)
(* cocycles.                                                                 *)
(*                                                                           *)
(* For a group G acting on an abelian group U killed by n and a cocycle c    *)
(* of G in U, the extension of Z/n by U made by c is the group               *)
(* prod_group U (integer_mod_group n) with the action                        *)
(* a (x,k) = (a x + k c(a),k) (cocycle_extension_action). It is a group with *)
(* an action of G by automorphisms (ABELIAN_GROUP_ACTION_COCYCLE_EXTENSION). *)
(* For G the Galois group galois_group (r,w) u, the cocycles whose extension *)
(* module is a flat Galois module over r form the set                        *)
(* selmer_flat_cocycles (r,w) u U act n. Let r be a principal ideal domain   *)
(* and w a field in which the elements fixed by the Galois group are         *)
(* fractions of elements of r. For a flat module U and n > 0 this set is     *)
(* admitted in the sense of selmer_cocycle_condition                         *)
(* (SELMER_COCYCLE_CONDITION_FLAT): a cochain that vanishes on G is flat,    *)
(* its extension being the product of U and the constant module Z/n          *)
(* (SELMER_FLAT_COCYCLES_TRIVIAL); the extension of the coboundary of s is   *)
(* isomorphic to that product by the shear (x,k) |-> (x - k s,k)             *)
(* (SELMER_FLAT_COCYCLES_COBOUNDARY); and the extension of c1 - c2 is the    *)
(* image, under ((x1,x2),k) |-> (x1 - x2,k), of the module (U x U) x Z/n     *)
(* with the actions of c1 and c2, which is a submodule of the product of the *)
(* extensions of c1 and c2 (SELMER_FLAT_COCYCLES_DIV). The set passes to     *)
(* equivariant epimorphic images of U by (x,k) |-> (q x,k)                   *)
(* (SELMER_FLAT_COCYCLES_QUOTIENT), and a flat cocycle with values in a      *)
(* stable subgroup h is flat for h (SELMER_FLAT_COCYCLES_SUBGROUP), since    *)
(* the extension over h is a submodule of the extension over U.              *)
(* ========================================================================= *)

let mg_selmer_pair_flat_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
needs "FLT/mg_selmer_pair.ml";;
type_invention_error := true;;

let mg_selmer_pair_flat_saved_interface = !the_interface;;
prioritize_num();;

let cocycle_extension_action = new_definition
 `cocycle_extension_action (U:B group) (act:K->B->B) (c:K->B) (a:K)
                           (x:B,k:int) =
        group_mul U (act a x) (group_zpow U (c a) k),k`;;

let selmer_flat_cocycles = new_definition
 `selmer_flat_cocycles (r:A ring,w:D ring) (u:A->D) (U:B group)
                       (act:(D->D)->B->B) n =
        {c | flat_galois_module (r,w) u
               (prod_group U (integer_mod_group n))
               (cocycle_extension_action U act c)}`;;

(* ------------------------------------------------------------------------- *)
(* Integer powers of an element killed by n depend on the exponent modulo n  *)
(* only (n = 0 included). The shear (x,k) |-> (x - k s,k) of U x Z/n, for s  *)
(* killed by n, is an isomorphism (its inverse is the shear by -s). The      *)
(* product (G1 x G2) x H is embedded in (G1 x H) x (G2 x H) as the pairs     *)
(* with equal components in H, and for an abelian group U the difference     *)
(* map (U x U) x H -> U x H is an epimorphism.                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_ZPOW_REM_EXPONENT = prove
 (`!G (x:A) n (k:int).
        x IN group_carrier G /\ group_pow G x n = group_id G
        ==> group_zpow G x (k rem &n) = group_zpow G x k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!d:int. (x == y) (mod d) /\ e divides d ==> (x == y) (mod e)`) THEN
  EXISTS_TAC `&n:int` THEN REWRITE_TAC[INT_CONG_LREM; GSYM num_divides] THEN
  CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ASM_MESON_TAC[GROUP_POW_EQ_ID]]);;

let GROUP_ISOMORPHISM_PROD_SHEAR = prove
 (`!(U:B group) n s.
        abelian_group U /\ s IN group_carrier U /\
        group_pow U s n = group_id U
        ==> group_isomorphism
             (prod_group U (integer_mod_group n),
              prod_group U (integer_mod_group n))
             (\(x,k). group_div U x (group_zpow U s k),k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC `\(x:B,k:int). group_mul U x (group_zpow U s k),k` THEN
  SUBGOAL_THEN `!k:int. group_zpow U (s:B) k IN group_carrier U`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISMS; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; INTEGER_MOD_GROUP;
              PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `k:int`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV];
    MAP_EVERY X_GEN_TAC [`x:B`; `k:int`; `y:B`; `l:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_zpow U (s:B) k IN group_carrier U /\
      group_zpow U s l IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_REM_EXPONENT; GROUP_ZPOW_ADD] THEN
    ABELIAN_GROUP_WORD_EQ_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `k:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_zpow U (s:B) k IN group_carrier U` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABELIAN_GROUP_WORD_EQ_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `k:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_zpow U (s:B) k IN group_carrier U` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN ABELIAN_GROUP_WORD_EQ_TAC]);;

let GROUP_MONOMORPHISM_PROD_EQUAL_SND = prove
 (`!(G1:A group) (G2:B group) (H:C group).
        group_monomorphism
         (prod_group (prod_group G1 G2) H,
          prod_group (prod_group G1 H) (prod_group G2 H))
         (\(xs,k). (FST xs,k),(SND xs,k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; PAIR_EQ; FST; SND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let GROUP_EPIMORPHISM_PROD_DIV = prove
 (`!(U:B group) (H:C group).
        abelian_group U
        ==> group_epimorphism
             (prod_group (prod_group U U) H,prod_group U H)
             (\(xs,k). group_div U (FST xs) (SND xs),k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_epimorphism] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; PAIR_EQ; FST; SND] THEN
    CONJ_TAC THENL
     [SIMP_TAC[GROUP_DIV];
      MAP_EVERY X_GEN_TAC
       [`x1:B`; `x2:B`; `k:C`; `y1:B`; `y2:B`; `l:C`] THEN
      STRIP_TAC THEN ABELIAN_GROUP_WORD_EQ_TAC];
    DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]);
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `k:C`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(x:B,group_id U:B),(k:C)` THEN
      ASM_REWRITE_TAC[IN_CROSS; GROUP_ID; PAIR_EQ; FST; SND] THEN
      ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* A flat Galois module depends on its action only through the values at     *)
(* the elements of the Galois group and the points of the carrier; Z/n       *)
(* with the trivial action is flat for n > 0; so is the product of a flat    *)
(* module with Z/n, for any action that is the given one on the first        *)
(* component and trivial on the second.                                      *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_ACTION_EQ = prove
 (`!r w (u:A->D) (M:V group) m m'.
        ring_homomorphism(r,w) u /\ flat_galois_module (r,w) u M m /\
        (!a x. a IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> m' a x = m a x)
        ==> flat_galois_module (r,w) u M m'`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `M:V group`; `m:(D->D)->V->V`;
    `M:V group`; `m':(D->D)->V->V`; `\x:V. x`]
   FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_ID]);;

let FLAT_GALOIS_MODULE_INTEGER_MOD_GROUP = prove
 (`!r w (u:A->D) n.
        field w /\ ring_monomorphism(r,w) u /\ ~(n = 0)
        ==> flat_galois_module (r,w) u (integer_mod_group n)
                               (\(a:D->D) (k:int). k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_GALOIS_MODULE_CONSTANT THEN
  ASM_REWRITE_TAC[FINITE_INTEGER_MOD_GROUP; ABELIAN_INTEGER_MOD_GROUP]);;

let FLAT_GALOIS_MODULE_SPLIT_EXTENSION = prove
 (`!r w (u:A->D) (U:B group) act n m.
        field w /\ ring_monomorphism(r,w) u /\ ~(n = 0) /\
        flat_galois_module (r,w) u U act /\
        (!a x (k:int).
              a IN group_carrier(galois_group(r,w) u) /\
              x IN group_carrier U /\
              k IN group_carrier(integer_mod_group n)
              ==> m a (x,k) = act a x,k)
        ==> flat_galois_module (r,w) u
              (prod_group U (integer_mod_group n)) m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`; `n:num`]
    FLAT_GALOIS_MODULE_INTEGER_MOD_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `U:B group`; `act:(D->D)->B->B`;
    `integer_mod_group n`; `\(a:D->D) (k:int). k`]
   FLAT_GALOIS_MODULE_PROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `\(a:D->D) (x:B,k:int). (act a x:B),k`;
    `m:(D->D)->B#int->B#int`]
   FLAT_GALOIS_MODULE_ACTION_EQ) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The extension module of a cocycle c: the group U x Z/n with the action    *)
(* a (x,k) = (a x + k c(a),k); the flat cocycles of a Galois group.          *)
(* ------------------------------------------------------------------------- *)

let IN_SELMER_FLAT_COCYCLES = prove
 (`!r w (u:A->D) (U:B group) act n c.
        c IN selmer_flat_cocycles (r,w) u U act n <=>
        flat_galois_module (r,w) u
          (prod_group U (integer_mod_group n))
          (cocycle_extension_action U act c)`,
  REWRITE_TAC[selmer_flat_cocycles; IN_ELIM_THM]);;

let ABELIAN_GROUP_ACTION_ZPOW = prove
 (`!(G:K group) (U:B group) act a x (k:int).
        abelian_group_action G U act /\
        a IN group_carrier G /\ x IN group_carrier U
        ==> act a (group_zpow U x k) = group_zpow U (act a x) k`,
  REWRITE_TAC[abelian_group_action] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_SIMP_TAC[]);;

let GROUP_ACTION_COCYCLES_ID = prove
 (`!(G:K group) (U:B group) act c.
        abelian_group_action G U act /\
        c IN group_action_cocycles G U act
        ==> c(group_id G) = group_id U`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP GROUP_ACTION_COCYCLES_VALUE th) THEN MP_TAC th) THEN
  REWRITE_TAC[group_action_cocycles; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`group_id G:K`; `group_id G:K`] o CONJUNCT2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  SUBGOAL_THEN `(c:K->B) (group_id G) IN group_carrier U` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_LID_UNIQUE THEN
  EXISTS_TAC `(c:K->B) (group_id G)` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The extension module is a group with an action of G by automorphisms.     *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_ACTION_COCYCLE_EXTENSION = prove
 (`!(G:K group) (U:B group) act c n.
        abelian_group_action G U act /\
        (!x. x IN group_carrier U ==> group_pow U x n = group_id U) /\
        c IN group_action_cocycles G U act
        ==> abelian_group_action G (prod_group U (integer_mod_group n))
                                 (cocycle_extension_action U act c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ACTION_COCYCLES_VALUE) THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `c:K->B`]
    GROUP_ACTION_COCYCLES_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier G /\ b IN group_carrier G
          ==> (c:K->B) (group_mul G a b) =
              group_mul U (c a) (act a (c b))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c:K->B) IN group_action_cocycles G U act` THEN
    SIMP_TAC[group_action_cocycles; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[abelian_group_action; ABELIAN_PROD_GROUP;
              ABELIAN_INTEGER_MOD_GROUP] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[group_action; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; INTEGER_MOD_GROUP;
              cocycle_extension_action; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:K`; `x:B`; `k:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(act:K->B->B) a x IN group_carrier U /\
      (c:K->B) a IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
    MAP_EVERY X_GEN_TAC [`x:B`; `k:int`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ID; GROUP_MUL_RID];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`; `x:B`; `k:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:K->B) a IN group_carrier U /\ c b IN group_carrier U /\
      (act:K->B->B) b x IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:K->B->B) a (c b) IN group_carrier U /\
      act a (act b x) IN group_carrier U /\
      group_zpow U ((c:K->B) a) k IN group_carrier U /\
      group_zpow U (c b) k IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_zpow U ((act:K->B->B) a ((c:K->B) b)) k IN group_carrier U`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:K group`; `U:B group`; `act:K->B->B`; `a:K`; `(c:K->B) b`;
      `k:int`] ABELIAN_GROUP_ACTION_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW] THEN
    ABELIAN_GROUP_WORD_EQ_TAC;
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:K->B) a IN group_carrier U` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow U ((c:K->B) a) n = group_id U` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `k:int`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(act:K->B->B) a x IN group_carrier U` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
      MAP_EVERY X_GEN_TAC [`x:B`; `k:int`; `y:B`; `l:int`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(act:K->B->B) a x IN group_carrier U /\
        act a y IN group_carrier U /\
        group_zpow U ((c:K->B) a) k IN group_carrier U /\
        group_zpow U (c a) l IN group_carrier U`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_ZPOW_REM_EXPONENT; GROUP_ZPOW_ADD] THEN
      ABELIAN_GROUP_WORD_EQ_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Flat cocycles: a cochain that vanishes on the Galois group is flat (its   *)
(* extension is the product of U and the constant module Z/n).               *)
(* ------------------------------------------------------------------------- *)

let SELMER_FLAT_COCYCLES_TRIVIAL = prove
 (`!r w (u:A->D) (U:B group) act n c.
        field w /\ ring_monomorphism(r,w) u /\ ~(n = 0) /\
        abelian_group_action (galois_group(r,w) u) U act /\
        flat_galois_module (r,w) u U act /\
        (!a. a IN group_carrier(galois_group(r,w) u) ==> c a = group_id U)
        ==> c IN selmer_flat_cocycles (r,w) u U act n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  REWRITE_TAC[IN_SELMER_FLAT_COCYCLES] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `U:B group`; `act:(D->D)->B->B`;
    `n:num`; `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`]
   FLAT_GALOIS_MODULE_SPLIT_EXTENSION) THEN
  ASM_REWRITE_TAC[cocycle_extension_action; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:D->D`; `x:B`; `k:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(act:(D->D)->B->B) a x IN group_carrier U` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The coboundary of a point s is flat: the shear by s carries the product   *)
(* of U and Z/n onto the extension of the coboundary.                        *)
(* ------------------------------------------------------------------------- *)

let SELMER_FLAT_COCYCLES_COBOUNDARY = prove
 (`!r w (u:A->D) (U:B group) act n s.
        field w /\ ring_monomorphism(r,w) u /\ ~(n = 0) /\
        abelian_group_action (galois_group(r,w) u) U act /\
        (!x. x IN group_carrier U ==> group_pow U x n = group_id U) /\
        flat_galois_module (r,w) u U act /\ s IN group_carrier U
        ==> group_action_coboundary (galois_group(r,w) u) U act s IN
            selmer_flat_cocycles (r,w) u U act n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[IN_SELMER_FLAT_COCYCLES] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `U:B group`; `act:(D->D)->B->B`;
    `n:num`; `\(a:D->D) (x:B,k:int). (act a x:B),k`]
   FLAT_GALOIS_MODULE_SPLIT_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`U:B group`; `n:num`; `s:B`]
    GROUP_ISOMORPHISM_PROD_SHEAR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `\(a:D->D) (x:B,k:int). (act a x:B),k`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) act
       (group_action_coboundary
         (galois_group(r:A ring,w:D ring) (u:A->D)) U act s)`;
    `\(x:B,k:int). group_div U x (group_zpow U s k),k`]
   FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS;
              cocycle_extension_action; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:D->D`; `x:B`; `k:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(act:(D->D)->B->B) a x IN group_carrier U /\
    act a s IN group_carrier U /\
    group_zpow U (s:B) k IN group_carrier U`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow U ((act:(D->D)->B->B) a s) k IN group_carrier U`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(r:A ring,w:D ring) (u:A->D)`; `U:B group`;
    `act:(D->D)->B->B`; `a:D->D`; `s:B`; `k:int`]
   ABELIAN_GROUP_ACTION_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; ABELIAN_GROUP_DIV_ZPOW] THEN
  ASM_SIMP_TAC[group_div; GROUP_INV] THEN
  ABELIAN_GROUP_WORD_EQ_TAC);;

(* ------------------------------------------------------------------------- *)
(* The difference of two flat cochains is flat: the module (U x U) x Z/n     *)
(* with the action of c1 on the first and of c2 on the second component is   *)
(* a submodule of the product of the two extensions, and the difference map  *)
(* carries it onto the extension of c1 - c2.                                 *)
(* ------------------------------------------------------------------------- *)

let SELMER_FLAT_COCYCLES_DIV = prove
 (`!r w (u:A->D) (U:B group) act n c1 c2 c.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!s. s IN group_carrier(galois_group(r,w) u) ==> s y = y)
             ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                       ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
        abelian_group_action (galois_group(r,w) u) U act /\
        (!a. a IN group_carrier(galois_group(r,w) u)
             ==> c1 a IN group_carrier U /\ c2 a IN group_carrier U /\
                 c a = group_div U (c1 a) (c2 a)) /\
        c1 IN selmer_flat_cocycles (r,w) u U act n /\
        c2 IN selmer_flat_cocycles (r,w) u U act n
        ==> c IN selmer_flat_cocycles (r,w) u U act n`,
  REWRITE_TAC[IN_SELMER_FLAT_COCYCLES] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c1`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c2`]
   FLAT_GALOIS_MODULE_PROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `prod_group (prod_group (U:B group) (integer_mod_group n))
                (prod_group (U:B group) (integer_mod_group n))`;
    `\(a:D->D) (v1:B#int,v2:B#int).
        cocycle_extension_action (U:B group) (act:(D->D)->B->B) c1 a v1,
        cocycle_extension_action U act c2 a v2`;
    `prod_group (prod_group (U:B group) U) (integer_mod_group n)`;
    `\(a:D->D) (xs:B#B,k:int).
        (group_mul (U:B group) ((act:(D->D)->B->B) a (FST xs))
                   (group_zpow U ((c1:(D->D)->B) a) k),
         group_mul U (act a (SND xs))
                   (group_zpow U ((c2:(D->D)->B) a) k)),k`;
    `\(xs:B#B,k:int). (FST xs,k),(SND xs,k)`]
   FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_PROD_EQUAL_SND] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; FST; SND;
                cocycle_extension_action; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:D->D`; `x1:B`; `x2:B`; `k:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(c1:(D->D)->B) a IN group_carrier U /\
      (c2:(D->D)->B) a IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:(D->D)->B->B) a x1 IN group_carrier U /\
      act a x2 IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
    DISCH_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `prod_group (prod_group (U:B group) U) (integer_mod_group n)`;
    `\(a:D->D) (xs:B#B,k:int).
        (group_mul (U:B group) ((act:(D->D)->B->B) a (FST xs))
                   (group_zpow U ((c1:(D->D)->B) a) k),
         group_mul U (act a (SND xs))
                   (group_zpow U ((c2:(D->D)->B) a) k)),k`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`;
    `\(xs:B#B,k:int). group_div (U:B group) (FST xs) (SND xs),k`]
   FLAT_GALOIS_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_EPIMORPHISM_PROD_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; FST; SND;
              cocycle_extension_action; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:D->D`; `x1:B`; `x2:B`; `k:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c1:(D->D)->B) a IN group_carrier U /\
    (c2:(D->D)->B) a IN group_carrier U /\
    (c:(D->D)->B) a = group_div U (c1 a) (c2 a)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:(D->D)->B->B) a x1 IN group_carrier U /\
    act a x2 IN group_carrier U /\
    group_zpow U ((c1:(D->D)->B) a) k IN group_carrier U /\
    group_zpow U ((c2:(D->D)->B) a) k IN group_carrier U`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_DIV_ZPOW] THEN
  ASM_SIMP_TAC[group_div; GROUP_INV] THEN
  ABELIAN_GROUP_WORD_EQ_TAC);;

(* ------------------------------------------------------------------------- *)
(* "Flat" is an admitted set of cocycles: the flat cocycles form a subgroup  *)
(* of the cochains (the inverse of c is 1 - c and the product of c1 and c2   *)
(* is c1 - (1 - c2), both differences of flat cochains), and it contains the *)
(* coboundaries.                                                             *)
(* ------------------------------------------------------------------------- *)

let SELMER_COCYCLE_CONDITION_FLAT = prove
 (`!(r:A ring) (w:D ring) u (U:B group) act n.
        PID r /\ field w /\ ring_monomorphism (r,w) u /\
        (!y. y IN ring_carrier w /\
             (!s. s IN group_carrier(galois_group (r,w) u) ==> s y = y)
             ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                       ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
        abelian_group_action (galois_group (r,w) u) U act /\
        ~(n = 0) /\
        (!x. x IN group_carrier U ==> group_pow U x n = group_id U) /\
        flat_galois_module (r,w) u U act
        ==> selmer_cocycle_condition (galois_group (r,w) u) U act
              (selmer_flat_cocycles (r,w) u U act n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[selmer_cocycle_condition] THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `s:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC SELMER_FLAT_COCYCLES_COBOUNDARY THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
    `act:(D->D)->B->B`] SUBGROUP_OF_GROUP_ACTION_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_INTER] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_id(product_group
              (group_carrier(galois_group (r:A ring,w:D ring) (u:A->D)))
              (\a:D->D. (U:B group))) IN
    selmer_flat_cocycles (r,w) u U act n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SELMER_FLAT_COCYCLES_TRIVIAL THEN
    ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_action_cocycles
               (galois_group (r:A ring,w:D ring) (u:A->D)) (U:B group) act /\
        c IN selmer_flat_cocycles (r,w) u U act n
        ==> group_inv (product_group
                        (group_carrier(galois_group (r,w) u)) (\a. U)) c IN
            selmer_flat_cocycles (r,w) u U act n`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(D->D)->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
      `act:(D->D)->B->B`; `c:(D->D)->B`] GROUP_ACTION_COCYCLES_VALUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC SELMER_FLAT_COCYCLES_DIV THEN
    MAP_EVERY EXISTS_TAC
     [`group_id(product_group
                 (group_carrier(galois_group (r:A ring,w:D ring) (u:A->D)))
                 (\a:D->D. (U:B group)))`;
      `c:(D->D)->B`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:(D->D)->B) a IN group_carrier U` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; GROUP_ID; group_div;
                 GROUP_MUL_LID; GROUP_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c1:(D->D)->B`; `c2:(D->D)->B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
      `act:(D->D)->B->B`; `c1:(D->D)->B`] GROUP_ACTION_COCYCLES_VALUE) THEN
    MP_TAC(ISPECL
     [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
      `act:(D->D)->B->B`; `c2:(D->D)->B`] GROUP_ACTION_COCYCLES_VALUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SELMER_FLAT_COCYCLES_DIV THEN
    MAP_EVERY EXISTS_TAC
     [`c1:(D->D)->B`;
      `group_inv (product_group
                   (group_carrier(galois_group (r:A ring,w:D ring) (u:A->D)))
                   (\a:D->D. (U:B group))) (c2:(D->D)->B)`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c1:(D->D)->B) a IN group_carrier U /\
      (c2:(D->D)->B) a IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; group_div; GROUP_INV;
                 GROUP_INV_INV]]);;

(* ------------------------------------------------------------------------- *)
(* "Flat" passes to an equivariant epimorphic image q: U -> U'': the map     *)
(* (x,k) |-> (q x,k) carries the extension of c onto the extension of q o c. *)
(* ------------------------------------------------------------------------- *)

let SELMER_FLAT_COCYCLES_QUOTIENT = prove
 (`!(r:A ring) (w:D ring) u (U:B group) act n (U'':C group) act'' q c.
        PID r /\ field w /\ ring_monomorphism (r,w) u /\
        (!y. y IN ring_carrier w /\
             (!s. s IN group_carrier(galois_group (r,w) u) ==> s y = y)
             ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                       ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
        abelian_group_action (galois_group (r,w) u) U act /\
        abelian_group_action (galois_group (r,w) u) U'' act'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier(galois_group (r,w) u) /\
               x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        c IN group_action_cocycles (galois_group (r,w) u) U act /\
        c IN selmer_flat_cocycles (r,w) u U act n
        ==> RESTRICTION (group_carrier(galois_group (r,w) u))
                        (\a. q(c a)) IN
            selmer_flat_cocycles (r,w) u U'' act'' n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SELMER_FLAT_COCYCLES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
    `act:(D->D)->B->B`] ABELIAN_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
    `act:(D->D)->B->B`; `c:(D->D)->B`] GROUP_ACTION_COCYCLES_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (U,U'') (q:B->C) /\
    IMAGE q (group_carrier U) = group_carrier U'' /\
    (!x. x IN group_carrier U ==> q x IN group_carrier U'') /\
    (!x y. x IN group_carrier U /\ y IN group_carrier U
           ==> q(group_mul U x y) = group_mul U'' (q x) (q y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_epimorphism (U,U'') (q:B->C)` THEN
    REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`;
    `prod_group (U'':C group) (integer_mod_group n)`;
    `cocycle_extension_action (U'':C group) (act'':(D->D)->C->C)
       (RESTRICTION (group_carrier(galois_group (r:A ring,w:D ring) (u:A->D)))
                    (\a. (q:B->C) (c a)))`;
    `\(x:B,k:int). (q x:C),k`]
   FLAT_GALOIS_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; PAIR_EQ] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `IMAGE (q:B->C) (group_carrier U) = group_carrier U''` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; PAIR_EQ] THEN
    MESON_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS;
                cocycle_extension_action; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:D->D`; `x:B`; `k:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(act:(D->D)->B->B) a x IN group_carrier U /\
      (c:(D->D)->B) a IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_zpow U ((c:(D->D)->B) a) k IN group_carrier U`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`U:B group`; `U'':C group`; `q:B->C`]
      GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(c:(D->D)->B) a`; `k:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* A flat cocycle of U with values in a stable subgroup h is flat for h:     *)
(* the extension over h is a submodule of the extension over U.              *)
(* ------------------------------------------------------------------------- *)

let SELMER_FLAT_COCYCLES_SUBGROUP = prove
 (`!(r:A ring) (w:D ring) u (U:B group) act n h c.
        PID r /\ field w /\ ring_monomorphism (r,w) u /\
        (!y. y IN ring_carrier w /\
             (!s. s IN group_carrier(galois_group (r,w) u) ==> s y = y)
             ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                       ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
        abelian_group_action (galois_group (r,w) u) U act /\
        h subgroup_of U /\
        (!a x. a IN group_carrier(galois_group (r,w) u) /\ x IN h
               ==> act a x IN h) /\
        c IN group_action_cocycles (galois_group (r,w) u)
                                   (subgroup_generated U h) act /\
        c IN selmer_flat_cocycles (r,w) u U act n
        ==> c IN selmer_flat_cocycles (r,w) u (subgroup_generated U h) act n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SELMER_FLAT_COCYCLES] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`galois_group (r:A ring,w:D ring) (u:A->D)`;
    `subgroup_generated (U:B group) h`;
    `act:(D->D)->B->B`; `c:(D->D)->B`] GROUP_ACTION_COCYCLES_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`;
    `prod_group (subgroup_generated (U:B group) h) (integer_mod_group n)`;
    `cocycle_extension_action (subgroup_generated (U:B group) h)
                              (act:(D->D)->B->B) c`;
    `\v:B#int. v`]
   FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; IMAGE_ID] THEN
    ASM_REWRITE_TAC[PROD_GROUP; CONJUNCT2 SUBGROUP_GENERATED; SUBSET_CROSS;
                    SUBSET_REFL] THEN
    SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS;
                cocycle_extension_action; PAIR_EQ;
                CONJUNCT2 SUBGROUP_GENERATED;
                GROUP_ZPOW_SUBGROUP_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:D->D`; `x:B`; `k:int`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(act:(D->D)->B->B) a x IN h /\ (c:(D->D)->B) a IN h`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_ZPOW]]);;

the_interface := mg_selmer_pair_flat_saved_interface;;
type_invention_error := mg_selmer_pair_flat_saved_tie;;
