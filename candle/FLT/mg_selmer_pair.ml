(* ========================================================================= *)
(* Pairs of a cocycle and a point: a Selmer group with a condition of        *)
(* unramified type at one place, and its six-term exact sequence.            *)
(*                                                                           *)
(* A group G acts on an abelian group U by automorphisms                     *)
(* (abelian_group_action). The data at the marked place are two subsets ip   *)
(* and dp of G (inertia and decomposition) and a subgroup t of U that is     *)
(* fixed by ip and stable under dp (selmer_pair_structure). A set L of       *)
(* admitted cocycles holds the conditions away from that place               *)
(* (selmer_cocycle_condition: the admitted cocycles form a group that        *)
(* contains the coboundaries). The pair cocycles are the (c,x), c an         *)
(* admitted cocycle of G in U and x in U, such that c - dx vanishes on ip    *)
(* and has its values in t on dp (selmer_pair_cocycles); the pair            *)
(* coboundaries are the (ds,s + w), s in U and w in t                        *)
(* (selmer_pair_coboundaries); H^1 is the quotient group                     *)
(* (selmer_pair_cohomology) and H^0 is the group of G-invariants in t        *)
(* (selmer_pair_invariants). These are the cohomology groups in degrees 1    *)
(* and 0 of the cone of C(G,U) + C(dp/ip,t) -> C(dp,U), written out.         *)
(*                                                                           *)
(* For an equivariant epimorphism q: U -> U'' with kernel N, the pieces      *)
(* (N,t meet N,L), (U,t,L) and (U'',q(t),L'') give a six-term sequence       *)
(*   0 -> H^0(N) -> H^0(U) -> H^0(U'') -> H^1(N) -> H^1(U) -> H^1(U'')       *)
(* whose connecting map sends q(w), w in t, to the class of (dw,0). It is    *)
(* exact (SELMER_PAIR_EXACT_INVARIANTS, SELMER_PAIR_EXACT_CONNECTING,        *)
(* SELMER_PAIR_EXACT_SUB, SELMER_PAIR_EXACT_QUOTIENT: each statement is an   *)
(* identity of subgroups of the group of pairs), and so the orders satisfy   *)
(* |H^1(U)| |H^0(N)| |H^0(U'')| <= |H^1(N)| |H^1(U'')| |H^0(U)|              *)
(* (SELMER_PAIR_CARD_LE). The conditions "c vanishes on a subset" and "c     *)
(* has its values in a subgroup on a subset" are admitted and pass to        *)
(* quotients (selmer_typed_condition).                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 59 theorems of this file are kept.  *)

let mg_selmer_pair_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := true;;

let mg_selmer_pair_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A tactic for identities between words in an abelian group: the goal is l  *)
(* = r, with abelian_group H and the carrier memberships of the atoms among  *)
(* the assumptions; group_div is unfolded first. Both sides are brought, by  *)
(* associativity and commutativity, into the product of their literals       *)
(* sorted so that the powers of each atom stand together, and the two sorted *)
(* words are equal in the free group (GROUP_RULE). This is the tactic        *)
(* ABELIAN_GROUP_WORD_TAC of FLT/manin_symbols.ml, which is not a            *)
(* library file.                                                             *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_WORD_EQ_TAC : tactic =
  let deep_simp ths =
    let drop_provers(Simpset(net,prover,_,rewmaker)) =
      Simpset(net,prover,[],rewmaker) in
    ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV
           (drop_provers(basic_ss [])) 12) ths in
  let rec grp tm =
    match tm with
      Comb(Comb(Comb(Const("group_mul",_),v),_),_) -> v
    | Comb(Comb(Const("group_inv",_),v),_) -> v
    | Comb(Const("group_id",_),v) -> v
    | _ -> failwith "ABELIAN_GROUP_WORD_EQ_TAC: no group operation" in
  let main_tac (asl,w) =
    let l,r = dest_eq w in
    let v = try grp l with Failure _ -> grp r in
    let rec lits sgn tm acc =
      match tm with
        Comb(Comb(Comb(Const("group_mul",_),v'),x),y) when v' = v ->
          lits sgn x (lits sgn y acc)
      | Comb(Comb(Const("group_inv",_),v'),x) when v' = v ->
          lits (not sgn) x acc
      | Comb(Const("group_id",_),v') when v' = v -> acc
      | _ -> (tm,sgn)::acc in
    let ty = type_of l in
    let mul_tm = inst [ty,`:A`] `group_mul:A group->A->A->A`
    and inv_tm = inst [ty,`:A`] `group_inv:A group->A->A`
    and id_tm = inst [ty,`:A`] `group_id:A group->A` in
    let canon gp f ls =
      let mk_mul x y = mk_comb(mk_comb(mk_comb(mul_tm,gp),x),y)
      and mk_inv x = mk_comb(mk_comb(inv_tm,gp),x) in
      let ls' = sort (fun p q -> compare p q <= 0) ls in
      if ls' = [] then mk_comb(id_tm,gp) else
      end_itlist mk_mul
       (map (fun (a,s) -> if s then f a else mk_inv (f a)) ls') in
    let ll = lits true l [] and lr = lits true r [] in
    let l' = canon v I ll and r' = canon v I lr in
    let atoms = setify Term.(<=) (map fst (ll @ lr)) in
    let avs = map (fun a -> a,genvar ty) atoms and gv = genvar (type_of v) in
    let gth = GROUP_RULE
     (mk_eq(canon gv (C assoc avs) ll,canon gv (C assoc avs) lr)) in
    let ac_tac =
      FIRST_ASSUM(fun th ->
        if concl th = mk_comb(inst [ty,`:A`] `abelian_group:A group->bool`,v)
        then MP_TAC(GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] th)
        else NO_TAC) THEN
      STRIP_TAC THEN
      deep_simp [GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV_ID;
                 GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL; GROUP_INV;
                 GROUP_ID] in
    (TRANS_TAC EQ_TRANS l' THEN CONJ_TAC THENL
      [ac_tac;
       TRANS_TAC EQ_TRANS r' THEN CONJ_TAC THENL
        [MATCH_ACCEPT_TAC gth ORELSE
         (MATCH_MP_TAC gth THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID]);
         CONV_TAC SYM_CONV THEN ac_tac]]) (asl,w) in
  REWRITE_TAC[group_div] THEN main_tac;;

(* ------------------------------------------------------------------------- *)
(* A group acting on an abelian group by automorphisms; its cocycles of      *)
(* degree one (the crossed homomorphisms) and their coboundaries.            *)
(* ------------------------------------------------------------------------- *)

let abelian_group_action = new_definition
 `abelian_group_action (G:K group) (U:B group) (act:K->B->B) <=>
        abelian_group U /\
        group_action G (group_carrier U) act /\
        !a. a IN group_carrier G ==> group_homomorphism (U,U) (act a)`;;

let group_action_cocycles = new_definition
 `group_action_cocycles (G:K group) (U:B group) (act:K->B->B) =
        {c | c IN group_carrier(product_group (group_carrier G) (\a. U)) /\
             !a h. a IN group_carrier G /\ h IN group_carrier G
                   ==> c(group_mul G a h) =
                       group_mul U (c a) (act a (c h))}`;;

let group_action_coboundary = new_definition
 `group_action_coboundary (G:K group) (U:B group) (act:K->B->B) (s:B) =
        RESTRICTION (group_carrier G) (\a. group_div U (act a s) s)`;;

let ABELIAN_GROUP_ACTION = prove
 (`!(G:K group) (U:B group) act.
        abelian_group_action G U act
        ==> abelian_group U /\
            (!a x. a IN group_carrier G /\ x IN group_carrier U
                   ==> act a x IN group_carrier U) /\
            (!x. x IN group_carrier U ==> act (group_id G) x = x) /\
            (!a h x. a IN group_carrier G /\ h IN group_carrier G /\
                     x IN group_carrier U
                     ==> act (group_mul G a h) x = act a (act h x)) /\
            (!a. a IN group_carrier G ==> act a (group_id U) = group_id U) /\
            (!a x. a IN group_carrier G /\ x IN group_carrier U
                   ==> act a (group_inv U x) = group_inv U (act a x)) /\
            (!a x y. a IN group_carrier G /\ x IN group_carrier U /\
                     y IN group_carrier U
                     ==> act a (group_mul U x y) =
                         group_mul U (act a x) (act a y))`,
  REWRITE_TAC[abelian_group_action; group_action; group_homomorphism] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let GROUP_ACTION_COBOUNDARY = prove
 (`!(G:K group) (U:B group) act s a.
        a IN group_carrier G
        ==> group_action_coboundary G U act s a = group_div U (act a s) s`,
  SIMP_TAC[group_action_coboundary; RESTRICTION]);;

let IN_COCHAIN_GROUP = prove
 (`!(s:K->bool) (U:B group) c.
        c IN group_carrier(product_group s (\a. U)) <=>
        c IN EXTENSIONAL s /\ !a. a IN s ==> c a IN group_carrier U`,
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN REWRITE_TAC[IN]);;

let COCHAIN_GROUP_POINTWISE = prove
 (`!(s:K->bool) (U:B group) x y a.
        a IN s
        ==> group_id (product_group s (\a. U)) a = group_id U /\
            group_inv (product_group s (\a. U)) x a = group_inv U (x a) /\
            group_mul (product_group s (\a. U)) x y a =
            group_mul U (x a) (y a) /\
            group_div (product_group s (\a. U)) x y a =
            group_div U (x a) (y a)`,
  SIMP_TAC[group_div; PRODUCT_GROUP; RESTRICTION]);;

let GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY = prove
 (`!(G:K group) (U:B group) act.
        abelian_group_action G U act
        ==> group_homomorphism
             (U,product_group (group_carrier G) (\a. U))
             (group_action_coboundary G U act)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abelian_group_action] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_action_coboundary;
                RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; group_div] THEN
    MP_TAC(ISPECL [`(act:K->B->B) a`; `group_inv (U:B group)`;
                   `U:B group`; `U:B group`]
      ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION]]);;

let GROUP_ACTION_COBOUNDARY_IN_COCHAINS = prove
 (`!(G:K group) (U:B group) act s.
        abelian_group_action G U act /\ s IN group_carrier U
        ==> group_action_coboundary G U act s IN
            group_carrier(product_group (group_carrier G) (\a. U))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP
    GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let GROUP_ACTION_COBOUNDARY_IN_COCYCLES = prove
 (`!(G:K group) (U:B group) act s.
        abelian_group_action G U act /\ s IN group_carrier U
        ==> group_action_coboundary G U act s IN
            group_action_cocycles G U act`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_action_cocycles; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_IN_COCHAINS] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `h:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(act:K->B->B) a s IN group_carrier U /\
    act h s IN group_carrier U /\
    act a (act h s) IN group_carrier U`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; GROUP_MUL; group_div; GROUP_INV] THEN
  ABELIAN_GROUP_WORD_EQ_TAC);;

let GROUP_ACTION_COBOUNDARY_EQ_ID = prove
 (`!(G:K group) (U:B group) act s.
        abelian_group_action G U act /\ s IN group_carrier U
        ==> (group_action_coboundary G U act s =
             group_id(product_group (group_carrier G) (\a. U)) <=>
             !a. a IN group_carrier G ==> act a s = s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  REWRITE_TAC[group_action_coboundary; PRODUCT_GROUP;
              RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[GROUP_DIV_EQ_ID]);;

let SUBGROUP_OF_GROUP_ACTION_COCYCLES = prove
 (`!(G:K group) (U:B group) act.
        abelian_group_action G U act
        ==> group_action_cocycles G U act subgroup_of
            product_group (group_carrier G) (\a. U)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  REWRITE_TAC[subgroup_of; SUBSET; group_action_cocycles; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; GROUP_MUL; GROUP_MUL_LID;
                 GROUP_ID];
    X_GEN_TAC `c:K->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!a:K. a IN group_carrier G ==> (c:K->B) a IN group_carrier U`
    ASSUME_TAC THENL [ASM_SMT_TAC[IN_COCHAIN_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `h:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:K->B) a IN group_carrier U /\ c h IN group_carrier U /\
      (act:K->B->B) a (c h) IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; GROUP_MUL] THEN
    ABELIAN_GROUP_WORD_EQ_TAC;
    MAP_EVERY X_GEN_TAC [`c1:K->B`; `c2:K->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!a:K. a IN group_carrier G ==> (c1:K->B) a IN group_carrier U) /\
      (!a:K. a IN group_carrier G ==> (c2:K->B) a IN group_carrier U)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_COCHAIN_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `h:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c1:K->B) a IN group_carrier U /\ c1 h IN group_carrier U /\
      (c2:K->B) a IN group_carrier U /\ c2 h IN group_carrier U /\
      (act:K->B->B) a (c1 h) IN group_carrier U /\
      act a (c2 h) IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; GROUP_MUL] THEN
    ABELIAN_GROUP_WORD_EQ_TAC]);;

let ABELIAN_GROUP_ACTION_SUBGROUP = prove
 (`!(G:K group) (U:B group) act h.
        abelian_group_action G U act /\ h subgroup_of U /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h)
        ==> abelian_group_action G (subgroup_generated U h) act`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abelian_group_action; group_action] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `a:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_SIMP_TAC[]) THEN
  ASM SET_TAC[]);;

let GROUP_ACTION_COCYCLES_SUBGROUP = prove
 (`!(G:K group) (U:B group) act h c.
        h subgroup_of U
        ==> (c IN group_action_cocycles G (subgroup_generated U h) act <=>
             c IN group_action_cocycles G U act /\
             !a. a IN group_carrier G ==> c a IN h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; IN_COCHAIN_GROUP] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The data at the marked place, the admitted cocycles, and the groups of    *)
(* pairs. In selmer_pair_structure the subgroup t is fixed by ip and stable  *)
(* under dp. A set L of cocycles is admitted (selmer_cocycle_condition) when *)
(* the cocycles in L form a subgroup of the cochains that contains the       *)
(* coboundaries.                                                             *)
(* ------------------------------------------------------------------------- *)

let selmer_pair_structure = new_definition
 `selmer_pair_structure (G:K group) (ip:K->bool,dp:K->bool) (U:B group)
                        (act:K->B->B) (t:B->bool) <=>
        abelian_group_action G U act /\
        ip SUBSET group_carrier G /\ dp SUBSET group_carrier G /\
        t subgroup_of U /\
        (!a x. a IN ip /\ x IN t ==> act a x = x) /\
        (!a x. a IN dp /\ x IN t ==> act a x IN t)`;;

let selmer_cocycle_condition = new_definition
 `selmer_cocycle_condition (G:K group) (U:B group) (act:K->B->B)
                           (L:(K->B)->bool) <=>
        (group_action_cocycles G U act INTER L) subgroup_of
        product_group (group_carrier G) (\a. U) /\
        (!s. s IN group_carrier U
             ==> group_action_coboundary G U act s IN L)`;;

let selmer_pair_cocycles = new_definition
 `selmer_pair_cocycles (G:K group) (ip:K->bool,dp:K->bool) (U:B group)
                       (act:K->B->B) (t:B->bool) (L:(K->B)->bool) =
        {(c,x) | c IN group_action_cocycles G U act /\ c IN L /\
                 x IN group_carrier U /\
                 (!a. a IN ip
                      ==> c a = group_action_coboundary G U act x a) /\
                 (!a. a IN dp
                      ==> group_div U (c a)
                            (group_action_coboundary G U act x a) IN t)}`;;

let selmer_pair_coboundaries = new_definition
 `selmer_pair_coboundaries (G:K group) (U:B group) (act:K->B->B)
                           (t:B->bool) =
        {(group_action_coboundary G U act s,group_mul U s w) | s,w |
         s IN group_carrier U /\ w IN t}`;;

let selmer_pair_invariants = new_definition
 `selmer_pair_invariants (G:K group) (U:B group) (act:K->B->B)
                         (t:B->bool) =
        {x | x IN t /\ !a. a IN group_carrier G ==> act a x = x}`;;

let selmer_pair_cohomology = new_definition
 `selmer_pair_cohomology (G:K group) (ip:K->bool,dp:K->bool) (U:B group)
                         (act:K->B->B) (t:B->bool) (L:(K->B)->bool) =
        quotient_group
         (subgroup_generated
           (prod_group (product_group (group_carrier G) (\a. U)) U)
           (selmer_pair_cocycles G (ip,dp) U act t L))
         (selmer_pair_coboundaries G U act t)`;;

let selmer_pair_map = new_definition
 `selmer_pair_map (G:K group) (q:B->C) (c:K->B,x:B) =
        RESTRICTION (group_carrier G) (\a. q(c a)),q x`;;

let selmer_typed_condition = new_definition
 `selmer_typed_condition (nr:K->bool,il:K->bool) (U:B group) (u0:B->bool)
                         (fl:(K->B)->bool) =
        {c | (!a. a IN nr ==> c a = group_id U) /\
             (!a. a IN il ==> c a IN u0) /\
             c IN fl}`;;

let IN_SELMER_PAIR_COCYCLES = prove
 (`!(G:K group) ip dp (U:B group) act t L c x.
        (c,x) IN selmer_pair_cocycles G (ip,dp) U act t L <=>
        c IN group_action_cocycles G U act /\ c IN L /\
        x IN group_carrier U /\
        (!a. a IN ip ==> c a = group_action_coboundary G U act x a) /\
        (!a. a IN dp
             ==> group_div U (c a)
                   (group_action_coboundary G U act x a) IN t)`,
  REWRITE_TAC[selmer_pair_cocycles; IN_ELIM_PAIR_THM]);;

let IN_SELMER_PAIR_COBOUNDARIES = prove
 (`!(G:K group) (U:B group) act t c x.
        (c,x) IN selmer_pair_coboundaries G U act t <=>
        ?s w. s IN group_carrier U /\ w IN t /\
              c = group_action_coboundary G U act s /\ x = group_mul U s w`,
  REWRITE_TAC[selmer_pair_coboundaries; IN_ELIM_THM; PAIR_EQ] THEN
  MESON_TAC[]);;

let GROUP_ACTION_COCYCLES_VALUE = prove
 (`!(G:K group) (U:B group) act c.
        c IN group_action_cocycles G U act
        ==> !a. a IN group_carrier G ==> c a IN group_carrier U`,
  SIMP_TAC[group_action_cocycles; IN_ELIM_THM; IN_COCHAIN_GROUP]);;

let GROUP_ACTION_COBOUNDARY_VALUE = prove
 (`!(G:K group) (U:B group) act s.
        abelian_group_action G U act /\ s IN group_carrier U
        ==> !a. a IN group_carrier G
                ==> group_action_coboundary G U act s a IN group_carrier U`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; GROUP_DIV]);;

let SELMER_PAIR_STRUCTURE = prove
 (`!(G:K group) ip dp (U:B group) act t.
        selmer_pair_structure G (ip,dp) U act t
        ==> abelian_group_action G U act /\ t subgroup_of U /\
            (!a. a IN ip ==> a IN group_carrier G) /\
            (!a. a IN dp ==> a IN group_carrier G) /\
            (!x. x IN t ==> x IN group_carrier U) /\
            (!a x. a IN ip /\ x IN t ==> act a x = x) /\
            (!a x. a IN dp /\ x IN t ==> act a x IN t)`,
  REWRITE_TAC[selmer_pair_structure; subgroup_of; SUBSET] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let COCHAIN_GROUP_VALUE = prove
 (`!(s:K->bool) (U:B group) c a.
        c IN group_carrier(product_group s (\a. U)) /\ a IN s
        ==> c a IN group_carrier U`,
  SIMP_TAC[IN_COCHAIN_GROUP]);;

let SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES = prove
 (`!(G:K group) ip dp (U:B group) act t.
        selmer_pair_structure G (ip,dp) U act t
        ==> selmer_pair_coboundaries G U act t subgroup_of
            prod_group (product_group (group_carrier G) (\a. U)) U`,
  REWRITE_TAC[selmer_pair_structure] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY) THEN
  SUBGOAL_THEN `!x:B. x IN t ==> x IN group_carrier U` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; FORALL_PAIR_THM; PROD_GROUP; IN_CROSS;
              IN_SELMER_PAIR_COBOUNDARIES] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_IN_COCHAINS; GROUP_MUL];
    MAP_EVERY EXISTS_TAC [`group_id U:B`; `group_id U:B`] THEN
    ASM_SIMP_TAC[GROUP_ID; IN_SUBGROUP_ID; GROUP_MUL_LID];
    MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `w:B`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`group_inv U s:B`; `group_inv U w:B`] THEN
    SUBGOAL_THEN `(w:B) IN group_carrier U` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV; IN_SUBGROUP_INV] THEN
    ABELIAN_GROUP_WORD_EQ_TAC;
    MAP_EVERY X_GEN_TAC [`c1:K->B`; `x1:B`; `c2:K->B`; `x2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s1:B` (X_CHOOSE_THEN `w1:B` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `s2:B` (X_CHOOSE_THEN `w2:B` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul U s1 s2:B`; `group_mul U w1 w2:B`] THEN
    SUBGOAL_THEN `(w1:B) IN group_carrier U /\ (w2:B) IN group_carrier U`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; IN_SUBGROUP_MUL] THEN
    ABELIAN_GROUP_WORD_EQ_TAC]);;

let SUBGROUP_OF_SELMER_PAIR_COCYCLES = prove
 (`!(G:K group) ip dp (U:B group) act t L.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L
        ==> selmer_pair_cocycles G (ip,dp) U act t L subgroup_of
            prod_group (product_group (group_carrier G) (\a. U)) U`,
  REWRITE_TAC[selmer_cocycle_condition] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE)
   (CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; IN_INTER; SUBSET])
     ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY) THEN
  SUBGOAL_THEN
   `!c x a. (c:K->B) IN group_action_cocycles G U act /\ c IN L /\
            (x:B) IN group_carrier U /\ (a:K) IN group_carrier G
            ==> c a IN group_carrier U /\
                group_action_coboundary G U act x a IN group_carrier U`
  (LABEL_TAC "val") THENL
   [ASM_MESON_TAC[COCHAIN_GROUP_VALUE; GROUP_ACTION_COBOUNDARY_IN_COCHAINS];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; FORALL_PAIR_THM; PROD_GROUP; IN_CROSS;
              IN_SELMER_PAIR_COCYCLES] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; GROUP_DIV_REFL; GROUP_ID;
                 IN_SUBGROUP_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    CONJ_TAC THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE] THEN
    USE_THEN "val" (MP_TAC o SPECL [`c:K->B`; `x:B`; `a:K`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `group_div U (group_inv U ((c:K->B) a))
        (group_inv U (group_action_coboundary G U act x a)) =
      group_inv U (group_div U (c a)
        (group_action_coboundary (G:K group) (U:B group) act x a))`
    SUBST1_TAC THENL
     [ABELIAN_GROUP_WORD_EQ_TAC; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c1:K->B`; `x1:B`; `c2:K->B`; `x2:B`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
  CONJ_TAC THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE] THEN
  USE_THEN "val" (MP_TAC o SPECL [`c1:K->B`; `x1:B`; `a:K`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  USE_THEN "val" (MP_TAC o SPECL [`c2:K->B`; `x2:B`; `a:K`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_div U (group_mul U ((c1:K->B) a) (c2 a))
      (group_mul U (group_action_coboundary G U act x1 a)
                   (group_action_coboundary G U act x2 a)) =
    group_mul U
     (group_div U (c1 a) (group_action_coboundary G U act x1 a))
     (group_div U (c2 a)
        (group_action_coboundary (G:K group) (U:B group) act x2 a))`
  SUBST1_TAC THENL
   [ABELIAN_GROUP_WORD_EQ_TAC; ASM_SIMP_TAC[IN_SUBGROUP_MUL]]);;

let SELMER_PAIR_COBOUNDARIES_SUBSET_COCYCLES = prove
 (`!(G:K group) ip dp (U:B group) act t L.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L
        ==> selmer_pair_coboundaries G U act t SUBSET
            selmer_pair_cocycles G (ip,dp) U act t L`,
  REWRITE_TAC[selmer_cocycle_condition] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY) THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_SELMER_PAIR_COBOUNDARIES;
              IN_SELMER_PAIR_COCYCLES] THEN
  MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `w:B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(w:B) IN group_carrier U` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_IN_COCYCLES; GROUP_MUL] THEN
  CONJ_TAC THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  (SUBGOAL_THEN
    `(a:K) IN group_carrier G /\ (act:K->B->B) a s IN group_carrier U /\
     act a w IN group_carrier U`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; GROUP_ACTION_COBOUNDARY] THENL
   [ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_MUL_RID; GROUP_DIV];
    SUBGOAL_THEN
     `group_div U (group_div U ((act:K->B->B) a s) s)
        (group_mul U (group_div U (act a s) s) (group_div U (act a w) w)) =
      group_inv U (group_div U (act a w) w)`
    SUBST1_TAC THENL
     [ABELIAN_GROUP_WORD_EQ_TAC;
      ASM_SIMP_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_DIV]]]);;

let SUBGROUP_OF_SELMER_PAIR_INVARIANTS = prove
 (`!(G:K group) ip dp (U:B group) act t.
        selmer_pair_structure G (ip,dp) U act t
        ==> selmer_pair_invariants G U act t subgroup_of U`,
  REWRITE_TAC[selmer_pair_structure] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  SUBGOAL_THEN `!x:B. x IN t ==> x IN group_carrier U` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; selmer_pair_invariants; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_INV; IN_SUBGROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A stable subgroup h of U is a piece with the data t INTER h and the same  *)
(* set L: its admitted cocycles are those of L with values in h.             *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_COBOUNDARY_SUBGROUP_GENERATED = prove
 (`!(G:K group) (U:B group) act h.
        group_action_coboundary G (subgroup_generated U h) act =
        group_action_coboundary G U act`,
  REWRITE_TAC[FUN_EQ_THM; group_action_coboundary;
              GROUP_DIV_SUBGROUP_GENERATED]);;

let SELMER_PAIR_STRUCTURE_SUBGROUP = prove
 (`!(G:K group) ip dp (U:B group) act t h.
        selmer_pair_structure G (ip,dp) U act t /\ h subgroup_of U /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h)
        ==> selmer_pair_structure G (ip,dp) (subgroup_generated U h) act
                                  (t INTER h)`,
  REWRITE_TAC[selmer_pair_structure] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_ACTION_SUBGROUP THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
                 SUBGROUP_OF_INTER; INTER_SUBSET];
    ASM SET_TAC[];
    ASM SET_TAC[]]);;

let SELMER_COCYCLE_CONDITION_SUBGROUP = prove
 (`!(G:K group) (U:B group) act L h.
        selmer_cocycle_condition G U act L /\ h subgroup_of U
        ==> selmer_cocycle_condition G (subgroup_generated U h) act L`,
  REWRITE_TAC[selmer_cocycle_condition] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; IN_INTER; SUBSET])
   ASSUME_TAC) ASSUME_TAC) THEN
  REWRITE_TAC[GROUP_ACTION_COBOUNDARY_SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_INTER] THEN
  ASM_SIMP_TAC[GROUP_ACTION_COCYCLES_SUBGROUP] THEN
  SUBGOAL_THEN
   `group_id (product_group (group_carrier G)
                (\a:K. subgroup_generated (U:B group) h)) =
    group_id (product_group (group_carrier G) (\a:K. U)) /\
    group_inv (product_group (group_carrier G)
                (\a:K. subgroup_generated (U:B group) h)) =
    group_inv (product_group (group_carrier G) (\a:K. U)) /\
    group_mul (product_group (group_carrier G)
                (\a:K. subgroup_generated (U:B group) h)) =
    group_mul (product_group (group_carrier G) (\a:K. U))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[PRODUCT_GROUP; CONJUNCT2 SUBGROUP_GENERATED]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; IN_SUBGROUP_ID; IN_SUBGROUP_INV;
               IN_SUBGROUP_MUL] THEN
  ASM_SIMP_TAC[IN_COCHAIN_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_MESON_TAC[IN_COCHAIN_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* An equivariant epimorphism q: U -> U'': the image piece has the data      *)
(* IMAGE q t; the kernel is a stable subgroup; the map on pairs.             *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STRUCTURE_EPIMORPHIC_IMAGE = prove
 (`!(G:K group) ip dp (U:B group) act t (U'':C group) act'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        abelian_group_action G U'' act'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x))
        ==> selmer_pair_structure G (ip,dp) U'' act'' (IMAGE q t)`,
  REWRITE_TAC[group_epimorphism] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [selmer_pair_structure]) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[selmer_pair_structure; th]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `U:B group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  CONJ_TAC THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SMT_TAC[IN_IMAGE]);;

let SELMER_PAIR_KERNEL_STABLE = prove
 (`!(G:K group) (U:B group) act (U'':C group) act'' q.
        abelian_group_action G U act /\ abelian_group_action G U'' act'' /\
        group_homomorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x))
        ==> group_kernel (U,U'') q subgroup_of U /\
            !a x. a IN group_carrier G /\ x IN group_kernel (U,U'') q
                  ==> act a x IN group_kernel (U,U'') q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION)) THEN
  ASM_SIMP_TAC[]);;

let GROUP_HOMOMORPHISM_SELMER_PAIR_MAP = prove
 (`!(G:K group) (U:B group) (U'':C group) q.
        group_homomorphism (U,U'') q
        ==> group_homomorphism
             (prod_group (product_group (group_carrier G) (\a. U)) U,
              prod_group (product_group (group_carrier G) (\a. U'')) U'')
             (selmer_pair_map G q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
              PROD_GROUP; IN_CROSS; selmer_pair_map; PAIR_EQ] THEN
  REWRITE_TAC[IN_COCHAIN_GROUP; RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let SELMER_PAIR_MAP_COBOUNDARY = prove
 (`!(G:K group) (U:B group) act (U'':C group) act'' q s.
        abelian_group_action G U act /\
        group_homomorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        s IN group_carrier U
        ==> RESTRICTION (group_carrier G)
              (\a. q(group_action_coboundary G U act s a)) =
            group_action_coboundary G U'' act'' (q s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  REWRITE_TAC[group_action_coboundary; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]));;

let SELMER_PAIR_MAP_COBOUNDARY_PAIR = prove
 (`!(G:K group) (U:B group) act (U'':C group) act'' q s w.
        abelian_group_action G U act /\
        group_homomorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        s IN group_carrier U /\ w IN group_carrier U
        ==> selmer_pair_map G q
              (group_action_coboundary G U act s,group_mul U s w) =
            (group_action_coboundary G U'' act'' (q s),
             group_mul U'' (q s) (q w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[selmer_pair_map; PAIR_EQ] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `U'':C group`;
                   `act'':K->C->C`; `q:B->C`; `s:B`]
      SELMER_PAIR_MAP_COBOUNDARY) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[]]);;

let SELMER_PAIR_MAP_COBOUNDARIES = prove
 (`!(G:K group) ip dp (U:B group) act t (U'':C group) act'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x))
        ==> IMAGE (selmer_pair_map G q) (selmer_pair_coboundaries G U act t) =
            selmer_pair_coboundaries G U'' act'' (IMAGE q t)`,
  REWRITE_TAC[selmer_pair_structure; group_epimorphism] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN t ==> x IN group_carrier U` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN
    REWRITE_TAC[IN_SELMER_PAIR_COBOUNDARIES] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `w:B`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `U'':C group`;
                   `act'':K->C->C`; `q:B->C`; `s:B`; `w:B`]
      SELMER_PAIR_MAP_COBOUNDARY_PAIR) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_SELMER_PAIR_COBOUNDARIES] THEN
    MAP_EVERY EXISTS_TAC [`(q:B->C) s`; `(q:B->C) w`] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN ASM SET_TAC[];
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_SELMER_PAIR_COBOUNDARIES] THEN
    MAP_EVERY X_GEN_TAC [`c:K->C`; `x:C`] THEN
    DISCH_THEN(X_CHOOSE_THEN `s2:C` (X_CHOOSE_THEN `w2:C`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `?s:B. s IN group_carrier U /\ (q:B->C) s = s2`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?w:B. w IN t /\ (q:B->C) w = w2`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC
     `(group_action_coboundary (G:K group) (U:B group) act s,
       group_mul U s w)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `U'':C group`;
                     `act'':K->C->C`; `q:B->C`; `s:B`; `w:B`]
        SELMER_PAIR_MAP_COBOUNDARY_PAIR) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_SELMER_PAIR_COBOUNDARIES] THEN ASM_SMT_TAC[]]]);;

let SELMER_PAIR_MAP_COCYCLES = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' L'' q z.
        selmer_pair_structure G (ip,dp) U act t /\
        abelian_group_action G U'' act'' /\
        group_homomorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        (!c. c IN group_action_cocycles G U act /\ c IN L
             ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN L'') /\
        z IN selmer_pair_cocycles G (ip,dp) U act t L
        ==> selmer_pair_map G q z IN
            selmer_pair_cocycles G (ip,dp) U'' act'' (IMAGE q t) L''`,
  REWRITE_TAC[FORALL_PAIR_THM; selmer_pair_structure; selmer_pair_map;
              IN_SELMER_PAIR_COCYCLES] THEN
  MAP_EVERY X_GEN_TAC
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `L'':(K->C)->bool`; `q:B->C`; `c:K->B`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
    check (fun th -> rand(rator(concl th)) = `U:B group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `(!a:K. a IN group_carrier G ==> (c:K->B) a IN group_carrier U) /\
    (!a b. a IN group_carrier G /\ b IN group_carrier G
           ==> (c:K->B)(group_mul G a b) =
               group_mul U (c a) (act a (c b))) /\
    (!a:K. a IN group_carrier G
           ==> group_action_coboundary G U act (x:B) a IN group_carrier U)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:K->B) IN group_action_cocycles G U act` THEN
    REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; IN_COCHAIN_GROUP] THEN
    ASM_SMT_TAC[COCHAIN_GROUP_VALUE; GROUP_ACTION_COBOUNDARY_IN_COCHAINS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier G
          ==> (q:B->C) (group_action_coboundary G U act x a) =
              group_action_coboundary G U'' act'' (q x) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `U'':C group`;
                   `act'':K->C->C`; `q:B->C`; `x:B`]
      SELMER_PAIR_MAP_COBOUNDARY) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; IN_COCHAIN_GROUP;
                RESTRICTION_IN_EXTENSIONAL] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
      check (fun th -> rand(rator(concl th)) = `U'':C group`)) THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `group_div U'' ((q:B->C) ((c:K->B) a))
        (group_action_coboundary G U'' act'' (q x) a) =
      q (group_div U (c a) (group_action_coboundary G U act x a))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`U:B group`; `U'':C group`; `q:B->C`]
        GROUP_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The pairs of a stable subgroup h inside the pairs of U.                   *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_GROUP_SUBGROUP_GENERATED = prove
 (`!(s:K->bool) (U:B group) h.
        group_id (prod_group (product_group s (\a. subgroup_generated U h))
                             (subgroup_generated U h)) =
        group_id (prod_group (product_group s (\a. U)) U) /\
        group_inv (prod_group (product_group s (\a. subgroup_generated U h))
                              (subgroup_generated U h)) =
        group_inv (prod_group (product_group s (\a. U)) U) /\
        group_mul (prod_group (product_group s (\a. subgroup_generated U h))
                              (subgroup_generated U h)) =
        group_mul (prod_group (product_group s (\a. U)) U)`,
  REWRITE_TAC[PROD_GROUP; PRODUCT_GROUP; CONJUNCT2 SUBGROUP_GENERATED]);;

let IN_SELMER_PAIR_COBOUNDARIES_SUBGROUP = prove
 (`!(G:K group) (U:B group) act t h c x.
        h subgroup_of U
        ==> ((c,x) IN selmer_pair_coboundaries G (subgroup_generated U h)
                        act t <=>
             ?s w. s IN h /\ w IN t /\
                   c = group_action_coboundary G U act s /\
                   x = group_mul U s w)`,
  SIMP_TAC[IN_SELMER_PAIR_COBOUNDARIES; CONJUNCT2 SUBGROUP_GENERATED;
           GROUP_ACTION_COBOUNDARY_SUBGROUP_GENERATED;
           CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let IN_SELMER_PAIR_COCYCLES_SUBGROUP = prove
 (`!(G:K group) ip dp (U:B group) act t L h c x.
        h subgroup_of U
        ==> ((c,x) IN selmer_pair_cocycles G (ip,dp) (subgroup_generated U h)
                        act t L <=>
             (c,x) IN selmer_pair_cocycles G (ip,dp) U act t L /\
             (!a. a IN group_carrier G ==> c a IN h) /\ x IN h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[IN_SELMER_PAIR_COCYCLES; GROUP_DIV_SUBGROUP_GENERATED;
              GROUP_ACTION_COBOUNDARY_SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[GROUP_ACTION_COCYCLES_SUBGROUP;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM SET_TAC[]);;

let SELMER_PAIR_STRUCTURE_INTER = prove
 (`!(G:K group) ip dp (U:B group) act t h.
        selmer_pair_structure G (ip,dp) U act t /\ h subgroup_of U /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h)
        ==> selmer_pair_structure G (ip,dp) U act (t INTER h)`,
  REWRITE_TAC[selmer_pair_structure] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUBGROUP_OF_INTER] THEN ASM SET_TAC[]);;

let SUBGROUP_OF_SELMER_PAIR_COCYCLES_SUBGROUP = prove
 (`!(G:K group) ip dp (U:B group) act t L h.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        h subgroup_of U /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h)
        ==> selmer_pair_cocycles G (ip,dp) (subgroup_generated U h) act
              (t INTER h) L subgroup_of
            prod_group (product_group (group_carrier G) (\a. U)) U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`;
                 `subgroup_generated (U:B group) h`; `act:K->B->B`;
                 `t INTER h:B->bool`; `L:(K->B)->bool`]
    SUBGROUP_OF_SELMER_PAIR_COCYCLES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SELMER_PAIR_STRUCTURE_SUBGROUP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SELMER_COCYCLE_CONDITION_SUBGROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SELMER_PAIR_GROUP_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:A->bool) SUBSET t ==> z SUBSET s ==> z SUBSET t`) THEN
  REWRITE_TAC[PROD_GROUP; SUBSET; FORALL_PAIR_THM; IN_CROSS;
              IN_COCHAIN_GROUP] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[]);;

let SELMER_PAIR_EXACT_SETUP = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x))
        ==> group_homomorphism (U,U'') q /\
            group_kernel (U,U'') q subgroup_of U /\
            (!a x. a IN group_carrier G /\ x IN group_kernel (U,U'') q
                   ==> act a x IN group_kernel (U,U'') q) /\
            selmer_pair_structure G (ip,dp)
              (subgroup_generated U (group_kernel (U,U'') q)) act
              (t INTER group_kernel (U,U'') q) /\
            selmer_cocycle_condition G
              (subgroup_generated U (group_kernel (U,U'') q)) act L /\
            selmer_pair_structure G (ip,dp) U act
              (t INTER group_kernel (U,U'') q) /\
            selmer_pair_structure G (ip,dp) U'' act'' (IMAGE q t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `U'':C group`;
                 `act'':K->C->C`; `q:B->C`] SELMER_PAIR_KERNEL_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SELMER_PAIR_STRUCTURE_SUBGROUP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SELMER_COCYCLE_CONDITION_SUBGROUP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SELMER_PAIR_STRUCTURE_INTER THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                   `act:K->B->B`; `t:B->bool`; `U'':C group`;
                   `act'':K->C->C`; `q:B->C`]
      SELMER_PAIR_STRUCTURE_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[]]);;

let SELMER_PAIR_COCYCLES_KERNEL = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' q z.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x))
        ==> (z IN selmer_pair_cocycles G (ip,dp)
                    (subgroup_generated U (group_kernel (U,U'') q)) act
                    (t INTER group_kernel (U,U'') q) L <=>
             z IN selmer_pair_cocycles G (ip,dp) U act t L /\
             selmer_pair_map G q z =
             group_id (prod_group
                        (product_group (group_carrier G) (\a. U'')) U''))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `q:B->C`; `c:K->B`; `x:B`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_EXACT_SETUP) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
    check (fun th -> rand(rator(concl th)) = `U:B group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
    check (fun th -> rand(rator(concl th)) = `U'':C group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  ASM_SIMP_TAC[IN_SELMER_PAIR_COCYCLES_SUBGROUP] THEN
  REWRITE_TAC[selmer_pair_map; PROD_GROUP; PAIR_EQ; PRODUCT_GROUP;
              RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[IN_SELMER_PAIR_COCYCLES; IN_INTER; group_kernel;
              IN_ELIM_THM] THEN
  EQ_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ACTION_COCYCLES_VALUE) THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `x:B`]
    GROUP_ACTION_COBOUNDARY_VALUE) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  (SUBGOAL_THEN
    `!a:K. a IN group_carrier G
           ==> (q:B->C) (group_action_coboundary G U act x a) = group_id U''`
   ASSUME_TAC THENL
    [REPEAT STRIP_TAC THEN
     ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; GROUP_DIV_REFL; GROUP_ID];
     ALL_TAC]) THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL; GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* The six-term sequence of an equivariant epimorphism q: U -> U'' with      *)
(* kernel N: exactness, each statement an identity of sets of pairs.         *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_EXACT_INVARIANTS = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' L'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        selmer_cocycle_condition G U'' act'' L'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        (!c. c IN group_action_cocycles G U act /\ c IN L
             ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN L'')
        ==> selmer_pair_invariants G
              (subgroup_generated U (group_kernel (U,U'') q)) act
              (t INTER group_kernel (U,U'') q) =
            selmer_pair_invariants G U act t INTER group_kernel (U,U'') q /\
            IMAGE q (selmer_pair_invariants G U act t) SUBSET
            selmer_pair_invariants G U'' act'' (IMAGE q t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[selmer_pair_invariants] THEN SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; selmer_pair_invariants;
              IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(act'':K->C->C) a ((q:B->C) x) = q ((act:K->B->B) a x)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    AP_TERM_TAC THEN ASM_SIMP_TAC[]]);;

let SELMER_PAIR_EXACT_QUOTIENT = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' L'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        selmer_cocycle_condition G U'' act'' L'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        (!c. c IN group_action_cocycles G U act /\ c IN L
             ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN L'')
        ==> {z | z IN selmer_pair_cocycles G (ip,dp) U act t L /\
                 selmer_pair_map G q z IN
                 selmer_pair_coboundaries G U'' act'' (IMAGE q t)} =
            group_setmul
             (prod_group (product_group (group_carrier G) (\a. U)) U)
             (selmer_pair_cocycles G (ip,dp)
               (subgroup_generated U (group_kernel (U,U'') q)) act
               (t INTER group_kernel (U,U'') q) L)
             (selmer_pair_coboundaries G U act t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `U'':C group`;
                 `act'':K->C->C`; `q:B->C`] SELMER_PAIR_MAP_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(GEN `z:(K->B)#B` (ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `q:B->C`; `z:(K->B)#B`] SELMER_PAIR_COCYCLES_KERNEL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
    SUBGROUP_OF_SELMER_PAIR_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
    SELMER_PAIR_COBOUNDARIES_SUBSET_COCYCLES) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `U'':C group`; `q:B->C`]
    GROUP_HOMOMORPHISM_SELMER_PAIR_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `!z. z IN selmer_pair_cocycles G (ip,dp) U act t L
        ==> z IN group_carrier
              (prod_group (product_group (group_carrier G) (\a:K. U))
                          (U:B group))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier
              (prod_group (product_group (group_carrier G) (\a:K. U))
                          (U:B group))
        ==> selmer_pair_map G (q:B->C) z IN group_carrier
              (prod_group (product_group (group_carrier G) (\a:K. U''))
                          (U'':C group))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_GROUP_SETMUL] THEN
  X_GEN_TAC `z:(K->B)#B` THEN EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:(K->B)#B` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`group_div (prod_group (product_group (group_carrier G) (\a:K. U))
                             (U:B group)) z b`;
      `b:(K->B)#B`] THEN
    SUBGOAL_THEN
     `(b:(K->B)#B) IN selmer_pair_cocycles G (ip,dp) U act t L`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `z IN group_carrier
            (prod_group (product_group (group_carrier G) (\a:K. U))
                        (U:B group)) /\
      b IN group_carrier
            (prod_group (product_group (group_carrier G) (\a:K. U))
                        (U:B group))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_DIV; GROUP_DIV_REFL] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                ==> x = group_mul G (group_div G x y) y`) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:(K->B)#B` (X_CHOOSE_THEN `y:(K->B)#B`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(y:(K->B)#B) IN selmer_pair_cocycles G (ip,dp) U act t L`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `x IN group_carrier
            (prod_group (product_group (group_carrier G) (\a:K. U))
                        (U:B group)) /\
      y IN group_carrier
            (prod_group (product_group (group_carrier G) (\a:K. U))
                        (U:B group))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; GROUP_MUL_LID; FUN_IN_IMAGE]]);;

let SELMER_PAIR_CONNECTING_COCYCLE = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' q w.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        w IN t /\ (!a. a IN group_carrier G ==> act'' a (q w) = q w)
        ==> (group_action_coboundary G U act w,group_id U) IN
            selmer_pair_cocycles G (ip,dp)
              (subgroup_generated U (group_kernel (U,U'') q)) act
              (t INTER group_kernel (U,U'') q) L /\
            (group_action_coboundary G U act w,group_id U) IN
            selmer_pair_coboundaries G U act t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(w:B) IN group_carrier U` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_SELMER_PAIR_COBOUNDARIES] THEN
    MAP_EVERY EXISTS_TAC [`w:B`; `group_inv U w:B`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_MUL_RINV];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `q:B->C`;
    `(group_action_coboundary (G:K group) (U:B group) act w,group_id U)`]
   SELMER_PAIR_COCYCLES_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                   `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
      SELMER_PAIR_COBOUNDARIES_SUBSET_COCYCLES) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[selmer_pair_map; PROD_GROUP; PAIR_EQ] THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `U'':C group`;
                 `act'':K->C->C`; `q:B->C`; `w:B`]
    SELMER_PAIR_MAP_COBOUNDARY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `U'':C group`; `act'':K->C->C`; `(q:B->C) w`]
    GROUP_ACTION_COBOUNDARY_EQ_ID) THEN
  ASM_SIMP_TAC[]);;

let SELMER_PAIR_EXACT_SUB = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' L'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        selmer_cocycle_condition G U'' act'' L'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        (!c. c IN group_action_cocycles G U act /\ c IN L
             ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN L'')
        ==> selmer_pair_cocycles G (ip,dp)
              (subgroup_generated U (group_kernel (U,U'') q)) act
              (t INTER group_kernel (U,U'') q) L INTER
            selmer_pair_coboundaries G U act t =
            group_setmul
             (prod_group (product_group (group_carrier G) (\a. U)) U)
             (selmer_pair_coboundaries G
               (subgroup_generated U (group_kernel (U,U'') q)) act
               (t INTER group_kernel (U,U'') q))
             {(group_action_coboundary G U act w,group_id U) | w |
              w IN t /\ !a. a IN group_carrier G ==> act'' a (q w) = q w}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `q:B->C`] SELMER_PAIR_EXACT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(GEN `w:B` (ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `q:B->C`; `w:B`] SELMER_PAIR_CONNECTING_COCYCLE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `N = group_kernel (U:B group,U'':C group) q` THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `N:B->bool`]
   SUBGROUP_OF_SELMER_PAIR_COCYCLES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`]
    SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`;
                 `subgroup_generated (U:B group) N`; `act:K->B->B`;
                 `t INTER N:B->bool`; `L:(K->B)->bool`]
    SELMER_PAIR_COBOUNDARIES_SUBSET_COCYCLES) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN selmer_pair_coboundaries G (subgroup_generated U N) act
               (t INTER N)
        ==> z IN selmer_pair_coboundaries (G:K group) (U:B group) act t`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    ASM_SIMP_TAC[IN_SELMER_PAIR_COBOUNDARIES_SUBGROUP] THEN
    REWRITE_TAC[IN_SELMER_PAIR_COBOUNDARIES; IN_INTER] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      check (fun th -> concl th = `(N:B->bool) subgroup_of (U:B group)`)) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_GROUP_SETMUL; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `z:(K->B)#B` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(K->B)#B` (X_CHOOSE_THEN `y:(K->B)#B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE o
    check (fun th -> concl th =
      `selmer_pair_structure (G:K group) (ip,dp) (U:B group) act t`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
    check (fun th -> rand(rator(concl th)) = `U:B group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
    check (fun th -> rand(rator(concl th)) = `U'':C group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY o
    check (fun th -> rand(rator(concl th)) = `U:B group`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o
    check (fun th -> concl th =
      `group_homomorphism (U:B group,U'':C group) q`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> concl th =
      `group_homomorphism (U:B group,U'':C group) q`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_INTER] THEN
  MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN
  ASM_SIMP_TAC[IN_SELMER_PAIR_COCYCLES_SUBGROUP] THEN
  REWRITE_TAC[IN_SELMER_PAIR_COBOUNDARIES] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "vals") ASSUME_TAC))
   (X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `w0:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `(w0:B) IN group_carrier U /\ (q:B->C) s IN group_carrier U'' /\
    q w0 IN group_carrier U''`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:B->C) (group_inv U w0) = q s` ASSUME_TAC THENL
   [UNDISCH_TAC `group_mul U s w0 IN (N:B->bool)` THEN EXPAND_TAC "N" THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_RULE
     `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                ==> (group_mul G x y = group_id G <=> group_inv G y = x)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier G ==> (act'':K->C->C) a ((q:B->C) s) = q s`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "vals" (MP_TAC o SPEC `a:K`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    EXPAND_TAC "N" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(act:K->B->B) a s IN group_carrier U /\
      (act'':K->C->C) a ((q:B->C) s) IN group_carrier U''`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
  EXISTS_TAC
   `(group_action_coboundary (G:K group) (U:B group) act (group_mul U s w0),
     group_mul U (group_mul U s w0) (group_id U))` THEN
  EXISTS_TAC
   `(group_action_coboundary (G:K group) (U:B group) act (group_inv U w0),
     group_id U)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SELMER_PAIR_COBOUNDARIES_SUBGROUP] THEN
    MAP_EVERY EXISTS_TAC [`group_mul U s w0:B`; `group_id U:B`] THEN
    ASM_SIMP_TAC[IN_INTER; IN_SUBGROUP_ID];
    EXISTS_TAC `group_inv U w0:B` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[PROD_GROUP; PAIR_EQ] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC(GROUP_RULE
       `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                  ==> x = group_mul G (group_mul G x y) (group_inv G y)`) THEN
      ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_IN_COCHAINS];
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL]]]);;

let SELMER_PAIR_EXACT_CONNECTING = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' L'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        selmer_cocycle_condition G U'' act'' L'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        (!c. c IN group_action_cocycles G U act /\ c IN L
             ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN L'')
        ==> {w | w IN t /\
                 (!a. a IN group_carrier G ==> act'' a (q w) = q w) /\
                 (group_action_coboundary G U act w,group_id U) IN
                 selmer_pair_coboundaries G
                  (subgroup_generated U (group_kernel (U,U'') q)) act
                  (t INTER group_kernel (U,U'') q)} =
            group_setmul U (t INTER group_kernel (U,U'') q)
                           (selmer_pair_invariants G U act t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `q:B->C`] SELMER_PAIR_EXACT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE o
    check (fun th -> concl th =
      `selmer_pair_structure (G:K group) (ip,dp) (U:B group) act t`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
    check (fun th -> rand(rator(concl th)) = `U:B group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY o
    check (fun th -> rand(rator(concl th)) = `U:B group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> concl th =
      `group_homomorphism (U:B group,U'':C group) q`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `!x:B. x IN group_kernel (U:B group,U'':C group) q
          ==> x IN group_carrier U /\ (q:B->C) x = group_id U''`
  ASSUME_TAC THENL [SIMP_TAC[group_kernel; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `N = group_kernel (U:B group,U'':C group) q` THEN
  SUBGOAL_THEN `(t INTER N:B->bool) subgroup_of U` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_GROUP_SETMUL] THEN
  X_GEN_TAC `w:B` THEN ASM_SIMP_TAC[IN_SELMER_PAIR_COBOUNDARIES_SUBGROUP] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `w1:B` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `(w:B) IN group_carrier U /\ (w1:B) IN group_carrier U /\
      (s:B) IN group_carrier U`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w1:B) IN t INTER N` THEN REWRITE_TAC[IN_INTER] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:B) IN t INTER N` ASSUME_TAC THENL
     [SUBGOAL_THEN `s = group_inv U (w1:B)` SUBST1_TAC THENL
       [UNDISCH_TAC `group_id U = group_mul U (s:B) w1` THEN
        ASM_SIMP_TAC[GROUP_RULE
         `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                    ==> (group_id G = group_mul G x y <=>
                         x = group_inv G y)`];
        ASM_SIMP_TAC[IN_SUBGROUP_INV]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`s:B`; `group_mul U (group_inv U s) w:B`] THEN
    ASM_REWRITE_TAC[selmer_pair_invariants; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(s:B) IN t INTER N` THEN REWRITE_TAC[IN_INTER] THEN
      STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV];
      MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`;
                     `group_mul U (group_inv U s) w:B`]
        GROUP_ACTION_COBOUNDARY_EQ_ID) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_MUL_LINV THEN
      ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_IN_COCHAINS];
      MATCH_MP_TAC(GROUP_RULE
       `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                  ==> y = group_mul G x (group_mul G (group_inv G x) y)`) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
     (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[IN_INTER])
      (CONJUNCTS_THEN2
       (STRIP_ASSUME_TAC o REWRITE_RULE[selmer_pair_invariants;
                                        IN_ELIM_THM])
       SUBST1_TAC)))) THEN
    SUBGOAL_THEN
     `(x:B) IN group_carrier U /\ (y:B) IN group_carrier U /\
      (q:B->C) x = group_id U''`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_action_coboundary G U act (y:B) =
      group_id (product_group (group_carrier (G:K group)) (\a. (U:B group)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_EQ_ID]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_MUL];
      X_GEN_TAC `a:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_LID] THEN
      SUBGOAL_THEN
       `(act'':K->C->C) a ((q:B->C) y) = q ((act:K->B->B) a y)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        AP_TERM_TAC THEN ASM_SIMP_TAC[]];
      MAP_EVERY EXISTS_TAC [`x:B`; `group_inv U x:B`] THEN
      ASM_SIMP_TAC[IN_INTER; IN_SUBGROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID;
                   GROUP_ACTION_COBOUNDARY_IN_COCHAINS]]]);;

(* ------------------------------------------------------------------------- *)
(* The orders. Three counting facts: a homomorphism on a subgroup whose      *)
(* image lies in a finite group, the order of the pair cohomology group      *)
(* (Lagrange), and the inequality of the six-term sequence.                  *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_COUNT_ARITH_PREIMAGE = prove
 (`!z m n0 kq mv sm b zq.
        m * n0 = z /\ mv * n0 = kq /\ sm * mv = m * b /\ sm <= zq
        ==> z * b <= zq * kq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rand o concl))) THEN
  TRANS_TAC LE_TRANS `sm * mv * n0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN
    SUBGOAL_THEN `(m * n0) * b = (m * b) * n0` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_AC];
    ASM_REWRITE_TAC[LE_MULT_RCANCEL]]);;

let SELMER_PAIR_COUNT_ARITH = prove
 (`!h1 h1' h1'' h h' h'' z z' z'' b b' b'' k i.
        z * b'' <= z'' * k /\ k * i = z' * b /\ i * h = b' * h'' * h' /\
        z = h1 * b /\ z' = h1' * b' /\ z'' = h1'' * b'' /\
        ~(b = 0) /\ ~(b' = 0) /\ ~(b'' = 0)
        ==> h1 * h' * h'' <= h1' * h1'' * h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `b' * (k * h'' * h') = b' * (h1' * b * h)` MP_TAC THENL
   [SUBGOAL_THEN `b' * k * h'' * h' = k * (i * h)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    SUBGOAL_THEN `k * i * h = (k * i) * h` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC];
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `b'' * (h1 * b) <= b'' * (h1'' * k)` MP_TAC THENL
   [UNDISCH_TAC `z * b'' <= z'' * k` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN REWRITE_TAC[MULT_AC];
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `b * (h1 * h' * h'') <= b * (h1' * h1'' * h)` MP_TAC THENL
   [TRANS_TAC LE_TRANS `(h1'' * k) * (h' * h'')` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `b * h1 * h' * h'' = (h1 * b) * (h' * h'')`
      SUBST1_TAC THENL
       [REWRITE_TAC[MULT_AC]; ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
      MATCH_MP_TAC EQ_IMP_LE THEN
      SUBGOAL_THEN `(h1'' * k) * h' * h'' = h1'' * (k * h'' * h')`
      SUBST1_TAC THENL
       [REWRITE_TAC[MULT_AC]; ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC]]];
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]]);;

let CARD_SUBGROUP_PREIMAGE_LE = prove
 (`!G H (f:A->B) s u v.
        group_homomorphism (G,H) f /\ s subgroup_of G /\
        u subgroup_of H /\ v subgroup_of H /\ v SUBSET u /\ FINITE u /\
        IMAGE f s SUBSET u /\ FINITE {x | x IN s /\ f x IN v}
        ==> FINITE s /\
            CARD s * CARD v <= CARD u * CARD {x | x IN s /\ f x IN v}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `kq = {x:A | x IN s /\ (f:A->B) x IN v}` THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (f:A->B) s) /\ FINITE(v:B->bool)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id H IN (v:B->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `(kq:A->bool) subgroup_of G` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `kq = s INTER {x:A | x IN group_carrier G /\ (f:A->B) x IN v}`
    SUBST1_TAC THENL
     [EXPAND_TAC "kq" THEN ASM SET_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `H:B group` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) kq = IMAGE f s INTER v /\
    kq INTER group_kernel (G,H) f = s INTER group_kernel (G,H) (f:A->B) /\
    (group_kernel (G,H) (f:A->B) INTER s) SUBSET kq`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kq" THEN REWRITE_TAC[group_kernel] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`; `H:B group`;
                   `f:A->B`] CARD_EQ_GROUP_IMAGE_KERNEL) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED; group_image;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_KERNEL_FROM_SUBGROUP_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP CARD_FINITE_CONG) THEN
    MATCH_MP_TAC CARD_MUL_FINITE THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `f:A->B`; `s:A->bool`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `f:A->B`; `kq:A->bool`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`H:B group`; `IMAGE (f:A->B) s`; `v:B->bool`]
    CARD_GROUP_SETMUL_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_setmul H (IMAGE (f:A->B) s) v) <= CARD(u:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`CARD(s:A->bool)`; `CARD(IMAGE (f:A->B) s)`;
    `CARD(s INTER group_kernel (G,H) (f:A->B))`; `CARD(kq:A->bool)`;
    `CARD(IMAGE (f:A->B) s INTER v)`;
    `CARD(group_setmul H (IMAGE (f:A->B) s) v)`; `CARD(v:B->bool)`;
    `CARD(u:B->bool)`] SELMER_PAIR_COUNT_ARITH_PREIMAGE) THEN
  ASM_REWRITE_TAC[]);;

let FINITE_SELMER_PAIR_COBOUNDARIES = prove
 (`!(G:K group) (U:B group) act t.
        FINITE(group_carrier U) /\ t SUBSET group_carrier U
        ==> FINITE(selmer_pair_coboundaries G U act t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
   `IMAGE (\(s:B,w:B). group_action_coboundary (G:K group) U act s,
                       group_mul U s w)
          (group_carrier U CROSS group_carrier U)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_SELMER_PAIR_COBOUNDARIES;
              IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  ASM SET_TAC[]);;

let CARD_SELMER_PAIR_COHOMOLOGY = prove
 (`!(G:K group) ip dp (U:B group) act t L.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        FINITE(selmer_pair_cocycles G (ip,dp) U act t L)
        ==> CARD(group_carrier(selmer_pair_cohomology G (ip,dp) U act t L)) *
            CARD(selmer_pair_coboundaries G U act t) =
            CARD(selmer_pair_cocycles G (ip,dp) U act t L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
    SUBGROUP_OF_SELMER_PAIR_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`]
    SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
    SELMER_PAIR_COBOUNDARIES_SUBSET_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  SUBGOAL_THEN
   `selmer_pair_coboundaries G U act t normal_subgroup_of
    subgroup_generated
     (prod_group (product_group (group_carrier (G:K group))
                                (\a. (U:B group))) U)
     (selmer_pair_cocycles G (ip,dp) U act t L)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 ABELIAN_PROD_GROUP; ABELIAN_PRODUCT_GROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[selmer_pair_cohomology; QUOTIENT_GROUP] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (prod_group (product_group (group_carrier (G:K group))
                                 (\a. (U:B group))) U)
      (selmer_pair_cocycles G (ip,dp) U act t L)`;
    `selmer_pair_coboundaries (G:K group) (U:B group) act t`]
   LAGRANGE_THEOREM_RIGHT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               NORMAL_SUBGROUP_IMP_SUBGROUP]);;

let GROUP_HOMOMORPHISM_SELMER_PAIR_CONNECTING = prove
 (`!(G:K group) (U:B group) act.
        abelian_group_action G U act
        ==> group_homomorphism
             (U,prod_group (product_group (group_carrier G) (\a. U)) U)
             (\w. group_action_coboundary G U act w,group_id U)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRED; GROUP_HOMOMORPHISM_TRIVIAL] THEN
  ASM_SIMP_TAC[ETA_AX; GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY]);;

let SELMER_PAIR_COUNT_ARITH_INTER = prove
 (`!i j e a h t s b' h' h''.
        i * j = b' * e /\ e * h = a /\ a = h'' * t /\ j * h = s /\
        s * h' = t * h /\ ~(t = 0)
        ==> i * h = b' * h'' * h'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `t * (i * h) = t * (b' * h'' * h')` MP_TAC THENL
   [SUBGOAL_THEN `t * i * h = i * (t * h)` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `t * h`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `s:num`)) THEN
    SUBGOAL_THEN `i * (j * h) * h' = (i * j) * (h * h')` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b' * e) * h * h' = b' * (e * h) * h'` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC];
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL]]);;

let SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES_SUBGROUP = prove
 (`!(G:K group) ip dp (U:B group) act t h.
        selmer_pair_structure G (ip,dp) U act t /\
        h subgroup_of U /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h)
        ==> selmer_pair_coboundaries G (subgroup_generated U h) act
              (t INTER h) subgroup_of
            prod_group (product_group (group_carrier G) (\a. U)) U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`;
                 `subgroup_generated (U:B group) h`; `act:K->B->B`;
                 `t INTER h:B->bool`]
    SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SELMER_PAIR_STRUCTURE_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SELMER_PAIR_GROUP_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:A->bool) SUBSET t ==> z SUBSET s ==> z SUBSET t`) THEN
  REWRITE_TAC[PROD_GROUP; SUBSET; FORALL_PAIR_THM; IN_CROSS;
              IN_COCHAIN_GROUP] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[]);;

let SELMER_PAIR_CARD_INTER = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' L'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        selmer_cocycle_condition G U'' act'' L'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        (!c. c IN group_action_cocycles G U act /\ c IN L
             ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN L'') /\
        FINITE(group_carrier U)
        ==> CARD(selmer_pair_cocycles G (ip,dp)
                  (subgroup_generated U (group_kernel (U,U'') q)) act
                  (t INTER group_kernel (U,U'') q) L INTER
                 selmer_pair_coboundaries G U act t) *
            CARD(selmer_pair_invariants G U act t) =
            CARD(selmer_pair_coboundaries G
                  (subgroup_generated U (group_kernel (U,U'') q)) act
                  (t INTER group_kernel (U,U'') q)) *
            CARD(selmer_pair_invariants G U'' act'' (IMAGE q t)) *
            CARD(selmer_pair_invariants G
                  (subgroup_generated U (group_kernel (U,U'') q)) act
                  (t INTER group_kernel (U,U'') q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `L'':(K->C)->bool`; `q:B->C`] SELMER_PAIR_EXACT_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `L'':(K->C)->bool`; `q:B->C`] SELMER_PAIR_EXACT_CONNECTING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `L'':(K->C)->bool`; `q:B->C`] SELMER_PAIR_EXACT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `q:B->C`] SELMER_PAIR_EXACT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE o
    check (fun th -> concl th =
      `selmer_pair_structure (G:K group) (ip,dp) (U:B group) act t`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
    check (fun th -> rand(rator(concl th)) = `U:B group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION o
    check (fun th -> rand(rator(concl th)) = `U'':C group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> concl th =
      `group_homomorphism (U:B group,U'':C group) q`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`]
    GROUP_HOMOMORPHISM_SELMER_PAIR_CONNECTING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `eps = \w:B. group_action_coboundary (G:K group) (U:B group) act w,
                group_id U` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!w:B. w IN group_carrier U
          ==> ((eps:B->(K->B)#B) w =
               group_id (prod_group (product_group (group_carrier G)
                                                   (\a:K. U)) (U:B group)) <=>
               !a:K. a IN group_carrier G ==> (act:K->B->B) a w = w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "eps" THEN REWRITE_TAC[PROD_GROUP; PAIR_EQ] THEN
    ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_kernel (U:B group,U'':C group) q <=>
          x IN group_carrier U /\ (q:B->C) x = group_id U''`
  ASSUME_TAC THENL [SIMP_TAC[group_kernel; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `N = group_kernel (U:B group,U'':C group) q` THEN
  ABBREV_TAC
   `ea = {w:B | w IN t /\
                !a:K. a IN group_carrier G
                      ==> (act'':K->C->C) a ((q:B->C) w) = q w}` THEN
  ABBREV_TAC `h0 = selmer_pair_invariants (G:K group) (U:B group) act t` THEN
  ABBREV_TAC
   `hq = selmer_pair_invariants (G:K group) (U'':C group) act''
           (IMAGE (q:B->C) t)` THEN
  ABBREV_TAC
   `bk = selmer_pair_coboundaries (G:K group) (subgroup_generated U N)
           act (t INTER N:B->bool)` THEN
  ABBREV_TAC
   `pg = prod_group (product_group (group_carrier (G:K group))
                                   (\a:K. (U:B group))) U` THEN
  SUBGOAL_THEN
   `{(group_action_coboundary (G:K group) (U:B group) act w,group_id U) | w |
     w IN t /\
     !a:K. a IN group_carrier G ==> (act'':K->C->C) a ((q:B->C) w) = q w} =
    IMAGE (eps:B->(K->B)#B) ea`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ea"; "eps"] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w:B | w IN ea /\ (eps:B->(K->B)#B) w IN bk} =
    group_setmul U (t INTER N) h0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term (fun u -> u = `group_setmul (U:B group)`))
          (rand(concl th)))) THEN
    MAP_EVERY EXPAND_TAC ["ea"; "eps"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ea:B->bool) subgroup_of U` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ea = t INTER {x:B | x IN group_carrier U /\ (q:B->C) x IN hq}`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ea"; "hq"] THEN
      REWRITE_TAC[selmer_pair_invariants; EXTENSION; IN_INTER;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `w:B` THEN EQ_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `U'':C group` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "hq" THEN
      MATCH_MP_TAC SUBGROUP_OF_SELMER_PAIR_INVARIANTS THEN
      MAP_EVERY EXISTS_TAC [`ip:K->bool`; `dp:K->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h0:B->bool) subgroup_of U` ASSUME_TAC THENL
   [EXPAND_TAC "h0" THEN MATCH_MP_TAC SUBGROUP_OF_SELMER_PAIR_INVARIANTS THEN
    MAP_EVERY EXISTS_TAC [`ip:K->bool`; `dp:K->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t INTER N:B->bool) subgroup_of U` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `group_setmul U (t INTER N) (h0:B->bool) subgroup_of U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL_NORMAL_SUBGROUP_LEFT THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ea:B->bool) /\ FINITE(h0:B->bool) /\ FINITE(t INTER N:B->bool) /\
    FINITE(group_setmul U (t INTER N) (h0:B->bool)) /\ FINITE(N:B->bool)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (U:B group)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(bk:(K->B)#B->bool) subgroup_of pg /\ FINITE bk`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["bk"; "pg"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC [`ip:K->bool`; `dp:K->bool`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SELMER_PAIR_COBOUNDARIES THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; INTER_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (eps:B->(K->B)#B) ea subgroup_of pg /\ FINITE(IMAGE eps ea)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `U:B group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`pg:((K->B)#B)group`; `bk:(K->B)#B->bool`;
               `IMAGE (eps:B->(K->B)#B) ea`] CARD_GROUP_SETMUL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`U:B group`; `pg:((K->B)#B)group`; `eps:B->(K->B)#B`;
               `ea:B->bool`] CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ea INTER group_kernel (U,pg) (eps:B->(K->B)#B) = h0`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ea"; "h0"] THEN
    REWRITE_TAC[selmer_pair_invariants; group_kernel; EXTENSION; IN_INTER;
                IN_ELIM_THM] THEN
    X_GEN_TAC `w:B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(act'':K->C->C) a ((q:B->C) w) = q ((act:K->B->B) a w)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      AP_TERM_TAC THEN ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`U:B group`; `U'':C group`; `q:B->C`; `ea:B->bool`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (q:B->C) ea = hq /\ ea INTER N = t INTER (N:B->bool)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MAP_EVERY EXPAND_TAC ["ea"; "hq"] THEN
    REWRITE_TAC[selmer_pair_invariants; EXTENSION; IN_INTER; IN_IMAGE;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `w:B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(w:B) IN N` THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`U:B group`; `pg:((K->B)#B)group`; `eps:B->(K->B)#B`;
               `group_setmul U (t INTER N) (h0:B->bool)`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (eps:B->(K->B)#B) (group_setmul U (t INTER N) h0) =
    bk INTER IMAGE eps ea /\
    group_setmul U (t INTER N) h0 INTER group_kernel (U,pg) eps = h0`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [SUBGOAL_THEN
     `(!w:B. w IN h0 ==> w IN ea /\ w IN group_carrier U /\
                         (eps:B->(K->B)#B) w = group_id pg) /\
      (!w:B. w IN ea /\ w IN group_carrier U /\ eps w = group_id pg
             ==> w IN h0) /\
      (!w:B. w IN ea ==> w IN group_carrier U) /\
      group_id pg IN (bk:(K->B)#B->bool)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
      MAP_EVERY EXPAND_TAC ["ea"; "h0"] THEN
      REWRITE_TAC[selmer_pair_invariants; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THENL
       [SUBGOAL_THEN
         `(act'':K->C->C) a ((q:B->C) w) = q ((act:K->B->B) a w)`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_SIMP_TAC[];
          AP_TERM_TAC THEN ASM_SIMP_TAC[]];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun u -> u = `group_setmul (U:B group)`))
          (rand(concl th)) && is_eq(concl th) &&
      not(can (find_term (fun u -> u = `CARD:(B->bool)->num`))
              (concl th)))) THEN
    REWRITE_TAC[group_kernel; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_TAC THEN CONJ_TAC THEN GEN_TAC THEN ASM_SMT_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`U:B group`; `t INTER N:B->bool`; `h0:B->bool`]
    CARD_GROUP_SETMUL_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t INTER N) INTER h0 = h0 INTER (N:B->bool)` SUBST1_TAC THENL
   [EXPAND_TAC "h0" THEN REWRITE_TAC[selmer_pair_invariants] THEN SET_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `~(CARD(t INTER N:B->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_NONEMPTY THEN EXISTS_TAC `U:B group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`CARD(group_setmul pg (bk:(K->B)#B->bool) (IMAGE (eps:B->(K->B)#B) ea))`;
    `CARD((bk:(K->B)#B->bool) INTER IMAGE (eps:B->(K->B)#B) ea)`;
    `CARD(IMAGE (eps:B->(K->B)#B) ea)`; `CARD(ea:B->bool)`;
    `CARD(h0:B->bool)`; `CARD(t INTER N:B->bool)`;
    `CARD(group_setmul U (t INTER N) (h0:B->bool))`;
    `CARD(bk:(K->B)#B->bool)`; `CARD(h0 INTER N:B->bool)`;
    `CARD(hq:C->bool)`] SELMER_PAIR_COUNT_ARITH_INTER) THEN
  ASM_REWRITE_TAC[]);;

let SELMER_PAIR_CARD_LE = prove
 (`!(G:K group) ip dp (U:B group) act t L (U'':C group) act'' L'' q.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        abelian_group_action G U'' act'' /\
        selmer_cocycle_condition G U'' act'' L'' /\
        group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x)) /\
        (!c. c IN group_action_cocycles G U act /\ c IN L
             ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN L'') /\
        FINITE(group_carrier U) /\
        FINITE(selmer_pair_cocycles G (ip,dp)
                (subgroup_generated U (group_kernel (U,U'') q)) act
                (t INTER group_kernel (U,U'') q) L) /\
        FINITE(selmer_pair_cocycles G (ip,dp) U'' act'' (IMAGE q t) L'')
        ==> FINITE(selmer_pair_cocycles G (ip,dp) U act t L) /\
            CARD(group_carrier(selmer_pair_cohomology G (ip,dp) U act t L)) *
            CARD(selmer_pair_invariants G
                  (subgroup_generated U (group_kernel (U,U'') q)) act
                  (t INTER group_kernel (U,U'') q)) *
            CARD(selmer_pair_invariants G U'' act'' (IMAGE q t)) <=
            CARD(group_carrier(selmer_pair_cohomology G (ip,dp)
                  (subgroup_generated U (group_kernel (U,U'') q)) act
                  (t INTER group_kernel (U,U'') q) L)) *
            CARD(group_carrier(selmer_pair_cohomology G (ip,dp) U'' act''
                  (IMAGE q t) L'')) *
            CARD(selmer_pair_invariants G U act t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `L'':(K->C)->bool`; `q:B->C`] SELMER_PAIR_CARD_INTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `L'':(K->C)->bool`; `q:B->C`] SELMER_PAIR_EXACT_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
    `q:B->C`] SELMER_PAIR_EXACT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE o
    check (fun th -> concl th =
      `selmer_pair_structure (G:K group) (ip,dp) (U:B group) act t`)) THEN
  ABBREV_TAC `N = group_kernel (U:B group,U'':C group) q` THEN
  ABBREV_TAC
   `pg = prod_group (product_group (group_carrier (G:K group))
                                   (\a:K. (U:B group))) U` THEN
  ABBREV_TAC
   `pq = prod_group (product_group (group_carrier (G:K group))
                                   (\a:K. (U'':C group))) U''` THEN
  ABBREV_TAC `zs = selmer_pair_cocycles (G:K group) (ip,dp) (U:B group)
                     act t L` THEN
  ABBREV_TAC `bs = selmer_pair_coboundaries (G:K group) (U:B group) act t` THEN
  ABBREV_TAC `zk = selmer_pair_cocycles (G:K group) (ip,dp)
                     (subgroup_generated (U:B group) N) act (t INTER N) L` THEN
  ABBREV_TAC `bk = selmer_pair_coboundaries (G:K group)
                     (subgroup_generated (U:B group) N) act (t INTER N)` THEN
  ABBREV_TAC `zq = selmer_pair_cocycles (G:K group) (ip,dp) (U'':C group)
                     act'' (IMAGE (q:B->C) t) L''` THEN
  ABBREV_TAC `bq = selmer_pair_coboundaries (G:K group) (U'':C group)
                     act'' (IMAGE (q:B->C) t)` THEN
  ABBREV_TAC `qm = selmer_pair_map (G:K group) (q:B->C)` THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
    SUBGROUP_OF_SELMER_PAIR_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`]
    SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `N:B->bool`]
   SUBGROUP_OF_SELMER_PAIR_COCYCLES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`;
                 `subgroup_generated (U:B group) N`; `act:K->B->B`;
                 `t INTER N:B->bool`; `L:(K->B)->bool`]
    SELMER_PAIR_COBOUNDARIES_SUBSET_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `N:B->bool`]
   SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U'':C group`;
                 `act'':K->C->C`; `IMAGE (q:B->C) t`; `L'':(K->C)->bool`]
    SUBGROUP_OF_SELMER_PAIR_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U'':C group`;
                 `act'':K->C->C`; `IMAGE (q:B->C) t`]
    SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U'':C group`;
                 `act'':K->C->C`; `IMAGE (q:B->C) t`; `L'':(K->C)->bool`]
    SELMER_PAIR_COBOUNDARIES_SUBSET_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `U'':C group`; `q:B->C`]
    GROUP_HOMOMORPHISM_SELMER_PAIR_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (qm:(K->B)#B->(K->C)#C) zs SUBSET zq` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `z:(K->B)#B` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
      `t:B->bool`; `L:(K->B)->bool`; `U'':C group`; `act'':K->C->C`;
      `L'':(K->C)->bool`; `q:B->C`; `z:(K->B)#B`]
     SELMER_PAIR_MAP_COCYCLES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(bs:(K->B)#B->bool) /\ FINITE(bk:(K->B)#B->bool) /\
    FINITE(bq:(K->C)#C->bool)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "bs" THEN MATCH_MP_TAC FINITE_SELMER_PAIR_COBOUNDARIES THEN
      ASM_REWRITE_TAC[SUBSET];
      ASM_SMT_TAC[FINITE_SUBSET];
      ASM_SMT_TAC[FINITE_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pg:((K->B)#B)group`; `pq:((K->C)#C)group`;
    `qm:(K->B)#B->(K->C)#C`; `zs:(K->B)#B->bool`; `zq:(K->C)#C->bool`;
    `bq:(K->C)#C->bool`] CARD_SUBGROUP_PREIMAGE_LE) THEN
  ASM_SIMP_TAC[FINITE_GROUP_SETMUL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`pg:((K->B)#B)group`; `zk:(K->B)#B->bool`;
                 `bs:(K->B)#B->bool`] CARD_GROUP_SETMUL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
    CARD_SELMER_PAIR_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`;
                 `subgroup_generated (U:B group) N`; `act:K->B->B`;
                 `t INTER N:B->bool`; `L:(K->B)->bool`]
    CARD_SELMER_PAIR_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U'':C group`;
                 `act'':K->C->C`; `IMAGE (q:B->C) t`; `L'':(K->C)->bool`]
    CARD_SELMER_PAIR_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(CARD(bs:(K->B)#B->bool) = 0) /\ ~(CARD(bk:(K->B)#B->bool) = 0) /\
    ~(CARD(bq:(K->C)#C->bool) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_NONEMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC SELMER_PAIR_COUNT_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(zs:(K->B)#B->bool)`; `CARD(zk:(K->B)#B->bool)`;
    `CARD(zq:(K->C)#C->bool)`; `CARD(bs:(K->B)#B->bool)`;
    `CARD(bk:(K->B)#B->bool)`; `CARD(bq:(K->C)#C->bool)`;
    `CARD(group_setmul pg (zk:(K->B)#B->bool) bs)`;
    `CARD((zk:(K->B)#B->bool) INTER bs)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The typed condition: the cocycles of an admitted set fl that vanish on a  *)
(* subset nr and have their values in a subgroup u0 on a subset il. It is    *)
(* admitted when nr acts trivially and the displacements of il lie in u0;    *)
(* it passes to quotients with the image of u0 and to stable subgroups with  *)
(* the trace of u0.                                                          *)
(* ------------------------------------------------------------------------- *)

let SELMER_COCYCLE_CONDITION_TYPED = prove
 (`!(G:K group) (U:B group) act nr il u0 fl.
        abelian_group_action G U act /\
        nr SUBSET group_carrier G /\ il SUBSET group_carrier G /\
        (!a x. a IN nr /\ x IN group_carrier U ==> act a x = x) /\
        u0 subgroup_of U /\
        (!a x. a IN il /\ x IN group_carrier U
               ==> group_div U (act a x) x IN u0) /\
        selmer_cocycle_condition G U act fl
        ==> selmer_cocycle_condition G U act
              (selmer_typed_condition (nr,il) U u0 fl)`,
  REWRITE_TAC[selmer_cocycle_condition] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[subgroup_of; IN_INTER; SUBSET] o
    check (fun th -> can (find_term (fun u ->
      u = `group_action_cocycles (G:K group) (U:B group) act`))
     (concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_INTER; selmer_typed_condition;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COCHAIN_GROUP_POINTWISE; GROUP_ACTION_COBOUNDARY;
               GROUP_DIV_REFL; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID;
               IN_SUBGROUP_ID; IN_SUBGROUP_INV; IN_SUBGROUP_MUL]);;

let SELMER_TYPED_CONDITION_QUOTIENT = prove
 (`!(G:K group) (U:B group) act nr il u0 fl (U'':C group) fl'' q.
        group_homomorphism (U,U'') q /\
        nr SUBSET group_carrier G /\ il SUBSET group_carrier G /\
        (!c. c IN group_action_cocycles G U act /\ c IN fl
             ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN fl'')
        ==> !c. c IN group_action_cocycles G U act /\
                c IN selmer_typed_condition (nr,il) U u0 fl
                ==> RESTRICTION (group_carrier G) (\a. q(c a)) IN
                    selmer_typed_condition (nr,il) U'' (IMAGE q u0) fl''`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:K->B` THEN
  REWRITE_TAC[selmer_typed_condition; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ASM_SIMP_TAC[RESTRICTION; FUN_IN_IMAGE]);;

let SELMER_TYPED_CONDITION_SUBGROUP_COCYCLE = prove
 (`!(G:K group) (U:B group) act nr il u0 fl h c.
        h subgroup_of U /\ il SUBSET group_carrier G /\
        c IN group_action_cocycles G (subgroup_generated U h) act
        ==> (c IN selmer_typed_condition (nr,il) (subgroup_generated U h)
                                         (u0 INTER h) fl <=>
             c IN selmer_typed_condition (nr,il) U u0 fl)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a:K. a IN il ==> (c:K->B) a IN h` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:K->B) IN group_action_cocycles G (subgroup_generated U h) act` THEN
    ASM_SIMP_TAC[GROUP_ACTION_COCYCLES_SUBGROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[selmer_typed_condition; IN_ELIM_THM;
              CONJUNCT2 SUBGROUP_GENERATED; IN_INTER] THEN
  ASM_SMT_TAC[]);;

the_interface := mg_selmer_pair_saved_interface;;
type_invention_error := mg_selmer_pair_saved_tie;;
