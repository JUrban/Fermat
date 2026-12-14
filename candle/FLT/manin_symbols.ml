(* ========================================================================= *)
(* Cohomology of the subgroups of the modular group by coset functions:      *)
(* Shapiro's lemma for crossed homomorphisms and the presentation            *)
(*                                                                           *)
(*      Hom(gm, M) = W / (W^S + W^U)                                         *)
(*                                                                           *)
(* for a subgroup gm of SL2(Z) containing -I and a module M without          *)
(* elements of order 2 or 3, where W is the module of the functions on       *)
(* gm\SL2(Z) with values in M, on which SL2(Z) acts by translation, and S,   *)
(* U = S T are the generators of orders 2 and 3 of PSL2(Z). This is the      *)
(* first part of the theory of Manin symbols (Manin, Parabolic points and    *)
(* zeta functions of modular curves, 1972; Merel, Universal Fourier          *)
(* expansions of modular forms, 1994), in the cohomological form.            *)
(*                                                                           *)
(* The file proves:                                                          *)
(*                                                                           *)
(*   For a group G, a subgroup h and a module M with the trivial action of   *)
(*   h (group_coinduced G h M (\y x. x): the functions on G with values in   *)
(*   M that are constant on the cosets h x; GROUP_COINDUCED_TRIVIAL_MODULE,  *)
(*   IN_CROSSED_HOMOMORPHISMS_COINDUCED):                                    *)
(*                                                                           *)
(*   GROUP_SHAPIRO_CROSSED_HOMOMORPHISM, GROUP_SHAPIRO_CROSSED_PRINCIPAL,    *)
(*   GROUP_SHAPIRO_CROSSED_PREIMAGE, GROUP_SHAPIRO_CROSSED_CONJUGATE         *)
(*       Shapiro's lemma in degree 1, explicitly: z |-> (y |-> z y 1) maps   *)
(*       the crossed homomorphisms of G in the coinduced module onto the     *)
(*       homomorphisms h -> M, with the principal ones as kernel, and        *)
(*       z (a x a^-1) 1 = z x a. All by the rule z (a b) x = z a x +         *)
(*       z b (x a); the preimage of f is x |-> f(p(x a)) - f(p(x)) with p    *)
(*       the projection group_subgroup_part of G to h.                       *)
(*   GROUP_COINDUCED_NORM_KERNEL_2, GROUP_COINDUCED_NORM_KERNEL_3 (and the   *)
(*   forms _TORSION_FREE)                                                    *)
(*       for s with s^2 (s^3) central in h: a function a with a + s a = 0    *)
(*       (a + s a + s s a = 0) that vanishes at the fixed points of s on     *)
(*       h\G is s b - b; b is written down on each orbit after choosing one  *)
(*       of its points.                                                      *)
(*   group_coset_sum, group_coset_pushforward, GROUP_COSET_SUM_ACTION,       *)
(*   GROUP_COSET_PUSHFORWARD_HOMOMORPHISM, GROUP_COSET_SUM_PUSHFORWARD,      *)
(*   GROUP_TRANSFER_COSET_PUSHFORWARD                                        *)
(*       sums over cosets: invariance under translation; for h' inside h of  *)
(*       finite index the pushforward (sum over the fibres of h'\G -> h\G)  *)
(*       is a homomorphism of G-modules, the sum over h'\G is the sum over   *)
(*       h\G of the pushforward, and the pushforward of a crossed            *)
(*       homomorphism induces the transfer from h' to h.                     *)
(*                                                                           *)
(*   For SL2(Z), with S = sl2_s and U = S T (the generators used by          *)
(*   FLT/psl2zpresent.ml):                                                   *)
(*                                                                           *)
(*   SL2_INTEGER_NONABELIAN_CROSSED_HOMOMORPHISM_EXISTS_S_ST, .._EQ_S_ST     *)
(*       a crossed homomorphism into a group H with an action of SL2(Z) by   *)
(*       automorphisms (-I acting trivially) exists, uniquely, with given    *)
(*       values a at S and b at U whenever a S(a) = 1 and b U(b) U(U(b)) =   *)
(*       1: from the presentation, applied to the permutations v |-> a S(v)  *)
(*       and v |-> b U(v) of H.                                              *)
(*   sl2_crossed_hom, SL2_CROSSED_HOM, SL2_CROSSED_HOM_UNIQUE                *)
(*       the same for modules, as a constant.                                *)
(*   sl2_coset_module, sl2_coset_cocycle, sl2_coset_hom, SL2_COSET_COCYCLE,  *)
(*   SL2_COSET_HOM_LINEAR, SL2_COSET_HOM_EQ_ID, SL2_COSET_HOM_SURJECTIVE,    *)
(*   SL2_COSET_COCYCLE_COHOMOLOGOUS, SL2_COSET_HOM_PRESENTATION              *)
(*       the presentation: w |-> u_w, the homomorphism of the crossed        *)
(*       homomorphism with z(S) = 0 and z(U) = U w - w, is linear with       *)
(*       kernel W^S + W^U (no hypothesis on M) and onto Hom(gm, M) (M        *)
(*       without elements of order 2 or 3): a crossed homomorphism z has     *)
(*       z(-I) = 0, so z(S) = S v - v by the norm kernel of S, and z minus   *)
(*       the coboundary of v has the value U w - w at U by the norm kernel   *)
(*       of U; the kernel is read off from Shapiro's lemma.                  *)
(*   SL2_COSET_HOM_RESTRICTION, SL2_COSET_HOM_TRANSFER                       *)
(*       for gm' inside gm: u_w restricts, and u of the pushforward of w is  *)
(*       the transfer of u_w.                                                *)
(*                                                                           *)
(* The coefficient module M is any module over any ring; for an abelian      *)
(* group H take the Z-module (H,\k x. group_zpow H x k). Homomorphisms       *)
(* gm -> M are the crossed homomorphisms for the trivial action,             *)
(* crossed_homomorphisms (subgroup_generated G gm) M (\y x. x)               *)
(* (CROSSED_HOMOMORPHISMS_TRIVIAL). Sums over cosets are indexed, as in      *)
(* GROUP_COINDUCED_TRACE_NATURAL, by the left cosets x h, the function       *)
(* being evaluated at the inverse of the chosen element.                     *)
(*                                                                           *)
(* The file needs psl2zpresent.ml (SL2_INTEGER_HOMOMORPHISM_EXISTS_S_ST, the *)
(* presentation of SL2(Z) by S and S T) and sl2crossedlift.ml                *)
(* (SL2_INTEGER_GENERATED_S_ST, CROSSED_HOMOMORPHISMS_EQ_GENERATED and       *)
(* SL2_INTEGER_CROSSED_HOMOMORPHISM_EXISTS_S_ST). Library/sl2z.ml gives      *)
(* sl2_s, sl2_t and, through Library/matrix_groups.ml, the files             *)
(* grouptheory.ml, modules.ml, permutations.ml and symmetric_group.ml, whose *)
(* theorems are cited; Library/group_cohomology.ml gives the crossed         *)
(* homomorphisms, the coinduced modules and the transfer.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 51 theorems of this file are kept.  *)

let manin_symbols_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/sl2z.ml";;
needs "FLT/psl2zpresent.ml";;
needs "Library/group_cohomology.ml";;
needs "FLT/sl2crossedlift.ml";;
type_invention_error := true;;

let manin_symbols_saved_interface = !the_interface;;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* A tactic for identities between words in an abelian group: the goal l =   *)
(* r, with abelian_group H and the carrier memberships of the atoms among    *)
(* the assumptions. Both sides are brought, by associativity and             *)
(* commutativity, into the product of their literals sorted so that the      *)
(* powers of each atom stand together, and the two sorted words are equal in *)
(* the free group (GROUP_TAC).                                               *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_WORD_TAC : tactic =
  let rec grp tm =
    match tm with
      Comb(Comb(Comb(Const("group_mul",_),v),_),_) -> v
    | Comb(Comb(Const("group_inv",_),v),_) -> v
    | Comb(Const("group_id",_),v) -> v
    | _ -> failwith "ABELIAN_GROUP_WORD_TAC: no group operation" in
  fun (asl,w) ->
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
      DEEP_ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV_ID;
                        GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL; GROUP_INV;
                        GROUP_ID] in
    (TRANS_TAC EQ_TRANS l' THEN CONJ_TAC THENL
      [ac_tac;
       TRANS_TAC EQ_TRANS r' THEN CONJ_TAC THENL
        [MATCH_ACCEPT_TAC gth ORELSE
         (MATCH_MP_TAC gth THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID]);
         CONV_TAC SYM_CONV THEN ac_tac]]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The module coinduced from a subgroup h of G by a module M with the        *)
(* trivial action of h: the functions on G with values in M that are         *)
(* constant on the cosets h x.                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_COINDUCED_TRIVIAL_MODULE = prove
 (`!r (G:K group) h (M:B group#(A->B->B)).
        h subgroup_of G /\ module r M
        ==> group_module r G (group_coinduced G h M (\y:K x:B. x))
                             (group_coinduced_action G) /\
            (!f. f IN group_carrier(FST(group_coinduced G h M
                                          (\y:K x:B. x))) <=>
                 EXTENSIONAL (group_carrier G) f /\
                 (!x. x IN group_carrier G ==> f x IN group_carrier(FST M)) /\
                 (!y x. y IN h /\ x IN group_carrier G
                        ==> f(group_mul G y x) = f x)) /\
            group_id(FST(group_coinduced G h M (\y:K x:B. x))) =
            RESTRICTION (group_carrier G) (\x. group_id(FST M)) /\
            group_inv(FST(group_coinduced G h M (\y:K x:B. x))) =
            (\f. RESTRICTION (group_carrier G)
                             (\x. group_inv (FST M) (f x))) /\
            group_mul(FST(group_coinduced G h M (\y:K x:B. x))) =
            (\f f'. RESTRICTION (group_carrier G)
                                (\x. group_mul (FST M) (f x) (f' x))) /\
            SND(group_coinduced G h M (\y:K x:B. x)) =
            (\a f. RESTRICTION (group_carrier G) (\x. SND M a (f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated G h)
                   (M:B group#(A->B->B)) (\y:K x:B. x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `\y:K x:B. x`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MODULE_COINDUCED] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; GSYM CONJ_ASSOC]);;

let GROUP_COINDUCED_MONO = prove
 (`!r (G:K group) h h' (M:B group#(A->B->B)).
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h /\ module r M
        ==> group_carrier(FST(group_coinduced G h M (\y:K x:B. x))) SUBSET
            group_carrier(FST(group_coinduced G h' M (\y:K x:B. x))) /\
            group_id(FST(group_coinduced G h M (\y:K x:B. x))) =
            group_id(FST(group_coinduced G h' M (\y:K x:B. x))) /\
            group_inv(FST(group_coinduced G h M (\y:K x:B. x))) =
            group_inv(FST(group_coinduced G h' M (\y:K x:B. x))) /\
            group_mul(FST(group_coinduced G h M (\y:K x:B. x))) =
            group_mul(FST(group_coinduced G h' M (\y:K x:B. x))) /\
            crossed_homomorphisms G (group_coinduced G h M (\y:K x:B. x))
                                    (group_coinduced_action G) SUBSET
            crossed_homomorphisms G (group_coinduced G h' M (\y:K x:B. x))
                                    (group_coinduced_action G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h':K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(group_coinduced G h M (\y:K x:B. x))) SUBSET
    group_carrier(FST(group_coinduced G h' (M:B group#(A->B->B))
                        (\y:K x:B. x)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:K->B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; crossed_homomorphisms; IN_ELIM_THM] THEN
  X_GEN_TAC `z:K->K->B` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  REMOVE_THEN "mem" (MP_TAC o SPEC `a:K`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

let GROUP_COINDUCED_ACTION_CENTRAL = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) c f.
        h subgroup_of G /\ module r M /\ c IN h /\
        (!x. x IN group_carrier G ==> group_mul G c x = group_mul G x c) /\
        f IN group_carrier(FST(group_coinduced G h M (\y:K x:B. x)))
        ==> group_coinduced_action G c f = f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[group_coinduced_action; RESTRICTION_UNIQUE] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `(f:K->B)(group_mul G c x)` THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GROUP_COINDUCED_TORSION_FREE_2 = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) f.
        h subgroup_of G /\ module r M /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v v = group_id(FST M)
             ==> v = group_id(FST M)) /\
        f IN group_carrier(FST(group_coinduced G h M (\y:K x:B. x))) /\
        group_mul (FST(group_coinduced G h M (\y:K x:B. x))) f f =
        group_id(FST(group_coinduced G h M (\y:K x:B. x)))
        ==> f = group_id(FST(group_coinduced G h M (\y:K x:B. x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION_UNIQUE_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tf")
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "sq"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  REMOVE_THEN "tf" MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A crossed homomorphism of G into the coinduced module, pointwise.         *)
(* ------------------------------------------------------------------------- *)

let IN_CROSSED_HOMOMORPHISMS_COINDUCED = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) z.
        h subgroup_of G /\ module r M
        ==> (z IN crossed_homomorphisms G
                    (group_coinduced G h M (\y:K x:B. x))
                    (group_coinduced_action G) <=>
             EXTENSIONAL (group_carrier G) z /\
             (!a. a IN group_carrier G
                  ==> EXTENSIONAL (group_carrier G) (z a)) /\
             (!a x. a IN group_carrier G /\ x IN group_carrier G
                    ==> z a x IN group_carrier(FST M)) /\
             (!a y x. a IN group_carrier G /\ y IN h /\ x IN group_carrier G
                      ==> z a (group_mul G y x) = z a x) /\
             (!a b x. a IN group_carrier G /\ b IN group_carrier G /\
                      x IN group_carrier G
                      ==> z (group_mul G a b) x =
                          group_mul (FST M) (z a x)
                                            (z b (group_mul G x a))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[group_coinduced_action; RESTRICTION_UNIQUE_ALT;
    MESON[IN] `!s (f:K->K->B). f IN EXTENSIONAL s <=> EXTENSIONAL s f`] THEN
  SIMP_TAC[RESTRICTION] THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let CROSSED_HOMOMORPHISM_COINDUCED_PRIMITIVE = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) z.
        h subgroup_of G /\ module r M /\
        z IN crossed_homomorphisms G (group_coinduced G h M (\y:K x:B. x))
                                     (group_coinduced_action G)
        ==> (!x. x IN group_carrier G
                 ==> z (group_id G) x = group_id(FST M)) /\
            (!a x. a IN group_carrier G /\ x IN group_carrier G
                   ==> z (group_mul G x a) (group_id G) =
                       group_mul (FST M) (z x (group_id G)) (z a x)) /\
            (!y x. y IN h /\ x IN group_carrier G
                   ==> z (group_mul G y x) (group_id G) =
                       group_mul (FST M) (z y (group_id G))
                                         (z x (group_id G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced G h (M:B group#(A->B->B)) (\y:K x:B. x)`;
                 `group_coinduced_action (G:K group):K->(K->B)->(K->B)`;
                 `z:K->K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `z:K->K->B`] IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "coc")) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:K`; `x:K`] THEN STRIP_TAC THEN
    REMOVE_THEN "coc" (MP_TAC o SPECL [`x:K`; `a:K`; `group_id G:K`]) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID];
    DISCH_THEN(LABEL_TAC "c2") THEN
    MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
    REMOVE_THEN "c2" (MP_TAC o SPECL [`x:K`; `y:K`]) THEN
    REMOVE_THEN "inv" (MP_TAC o SPECL [`x:K`; `y:K`; `group_id G:K`]) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The crossed homomorphisms are closed under the pointwise operations       *)
(* (SUBMODULE_CROSSED_HOMOMORPHISMS, written out).                           *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISMS_POINTWISE = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> (!z z'. z IN crossed_homomorphisms G M act /\
                    z' IN crossed_homomorphisms G M act
                    ==> RESTRICTION (group_carrier G)
                          (\x. group_mul (FST M) (z x) (z' x)) IN
                        crossed_homomorphisms G M act) /\
            (!z. z IN crossed_homomorphisms G M act
                 ==> RESTRICTION (group_carrier G)
                       (\x. group_inv (FST M) (z x)) IN
                     crossed_homomorphisms G M act) /\
            (!a z. a IN ring_carrier r /\ z IN crossed_homomorphisms G M act
                   ==> RESTRICTION (group_carrier G) (\x. SND M a (z x)) IN
                       crossed_homomorphisms G M act)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  REWRITE_TAC[SUBMODULE_GEN; product_module; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`product_group (group_carrier G) (\i:K. FST(M:B group#(A->B->B)))`;
      `crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
      `z:K->B`; `z':K->B`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[PRODUCT_GROUP];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`product_group (group_carrier G) (\i:K. FST(M:B group#(A->B->B)))`;
      `crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
      `z:K->B`] IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[PRODUCT_GROUP];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Shapiro's lemma in degree 1 for crossed homomorphisms, explicitly: the    *)
(* map z |-> (y |-> z y 1) from the crossed homomorphisms of G in the        *)
(* coinduced module to the homomorphisms h -> M; it is onto, its kernel is   *)
(* the principal crossed homomorphisms, and its value at a conjugate         *)
(* a x a^-1 in h is z x a.                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_SHAPIRO_CROSSED_HOMOMORPHISM = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) z.
        h subgroup_of G /\ module r M /\
        z IN crossed_homomorphisms G (group_coinduced G h M (\y:K x:B. x))
                                     (group_coinduced_action G)
        ==> RESTRICTION h (\y. z y (group_id G)) IN
            crossed_homomorphisms (subgroup_generated G h) M (\y:K x:B. x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `z:K->K->B`] CROSSED_HOMOMORPHISM_COINDUCED_PRIMITIVE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `z:K->K->B`] IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_SUBGROUP_MUL; GROUP_ID]);;

let GROUP_SHAPIRO_CROSSED_CONJUGATE = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) z a x.
        h subgroup_of G /\ module r M /\
        z IN crossed_homomorphisms G (group_coinduced G h M (\y:K x:B. x))
                                     (group_coinduced_action G) /\
        a IN group_carrier G /\ x IN group_carrier G /\
        group_conjugation G a x IN h
        ==> z (group_conjugation G a x) (group_id G) = z x a`,
  REWRITE_TAC[group_conjugation] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `z:K->K->B`] CROSSED_HOMOMORPHISM_COINDUCED_PRIMITIVE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `z:K->K->B`] IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "val")
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "coc"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1")
   (CONJUNCTS_THEN2 (LABEL_TAC "c2") (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  SUBGOAL_THEN
   `group_inv G a IN group_carrier G /\
    group_mul G x (group_inv G a) IN group_carrier G /\
    group_mul G a x IN group_carrier G /\
    group_id G IN group_carrier (G:K group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:K->K->B) a (group_id G) IN group_carrier(FST(M:B group#(A->B->B))) /\
    z x a IN group_carrier(FST M) /\
    z (group_inv G a) (group_mul G a x) IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:K->K->B) (group_inv G a) (group_mul G a x) =
    group_inv (FST(M:B group#(A->B->B))) (z a (group_id G))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "coc" (MP_TAC o SPECL
     [`group_inv G (a:K)`; `a:K`; `group_mul G (a:K) x`]) THEN
    REMOVE_THEN "inv" (MP_TAC o SPECL
     [`a:K`; `group_mul G a (group_mul G x (group_inv G (a:K)))`;
      `group_id G:K`]) THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `group_mul G (a:K) x`) THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_MUL_RID; GROUP_MUL;
                 GSYM GROUP_MUL_ASSOC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "c2" (MP_TAC o SPECL
   [`group_mul G x (group_inv G (a:K))`; `a:K`]) THEN
  REMOVE_THEN "coc" (MP_TAC o SPECL [`x:K`; `group_inv G (a:K)`; `a:K`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ABELIAN_GROUP_WORD_TAC);;

let GROUP_SHAPIRO_CROSSED_PRINCIPAL = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) z.
        h subgroup_of G /\ module r M /\
        z IN crossed_homomorphisms G (group_coinduced G h M (\y:K x:B. x))
                                     (group_coinduced_action G)
        ==> ((!y. y IN h ==> z y (group_id G) = group_id(FST M)) <=>
             z IN principal_crossed_homomorphisms G
                    (group_coinduced G h M (\y:K x:B. x))
                    (group_coinduced_action G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `z:K->K->B`] CROSSED_HOMOMORPHISM_COINDUCED_PRIMITIVE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `z:K->K->B`] IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez")
   (CONJUNCTS_THEN2 (LABEL_TAC "eza")
     (CONJUNCTS_THEN2 (LABEL_TAC "val") (K ALL_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier G) (\x:K. (z:K->K->B) x (group_id G))` THEN
    MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION; GROUP_ID]; ALL_TAC] THEN
      REMOVE_THEN "c2" (K ALL_TAC) THEN
      MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
      REMOVE_THEN "c3" (MP_TAC o SPECL [`y:K`; `x:K`]) THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_ID; GROUP_MUL_LID];
      DISCH_THEN(K ALL_TAC) THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN
      X_GEN_TAC `a:K` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(z:K->K->B) x (group_id G) IN
        group_carrier(FST(M:B group#(A->B->B))) /\
        z a x IN group_carrier(FST M)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
      REMOVE_THEN "c2" (MP_TAC o SPECL [`a:K`; `x:K`]) THEN
      ASM_SIMP_TAC[group_coinduced_action; RESTRICTION; GROUP_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN ABELIAN_GROUP_WORD_TAC];
    DISCH_THEN(X_CHOOSE_THEN `w:K->B`
     (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wv") (LABEL_TAC "wi"))) THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    REMOVE_THEN "wi" (MP_TAC o SPECL [`y:K`; `group_id G:K`]) THEN
    ASM_SIMP_TAC[RESTRICTION; group_coinduced_action; GROUP_ID;
                 GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL_RINV]]);;

let GROUP_SHAPIRO_CROSSED_PREIMAGE = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) f.
        h subgroup_of G /\ module r M /\
        f IN crossed_homomorphisms (subgroup_generated G h) M (\y:K x:B. x)
        ==> ?z. z IN crossed_homomorphisms G
                      (group_coinduced G h M (\y:K x:B. x))
                      (group_coinduced_action G) /\
                RESTRICTION h (\y. z y (group_id G)) = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                 `M:B group#(A->B->B)`; `\y:K x:B. x`; `f:K->B`]
        CROSSED_HOMOMORPHISM_ID) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "f1") THEN
  UNDISCH_TAC
   `f IN crossed_homomorphisms (subgroup_generated G h)
          (M:B group#(A->B->B)) (\y:K x:B. x)` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [crossed_homomorphisms] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ef")
   (CONJUNCTS_THEN2 (LABEL_TAC "fv") (LABEL_TAC "fm"))) THEN
  FIRST_ASSUM(fun th ->
    CONJUNCTS_THEN2 (LABEL_TAC "s1")
     (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "s3"))
     (MATCH_MP GROUP_SUBGROUP_PART th)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier G)
     (\a:K. RESTRICTION (group_carrier G)
       (\x:K. group_mul (FST M)
               (group_inv (FST(M:B group#(A->B->B)))
                          ((f:K->B)(group_subgroup_part G h x)))
               (f(group_subgroup_part G h (group_mul G x a)))))` THEN
  CONJ_TAC THENL
   [W(fun (_,w) -> MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`; lhand w]
     IN_CROSSED_HOMOMORPHISMS_COINDUCED)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
             GROUP_MUL] THEN
    SUBGOAL_THEN
     `!u:K. u IN group_carrier G
            ==> (f:K->B)(group_subgroup_part G h u) IN
                group_carrier(FST(M:B group#(A->B->B)))`
    (LABEL_TAC "fs") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:K`; `x:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      MAP_EVERY X_GEN_TAC [`a:K`; `y:K`; `x:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(y:K) IN group_carrier G /\
        (f:K->B) y IN group_carrier(FST(M:B group#(A->B->B))) /\
        f(group_subgroup_part G h x) IN group_carrier(FST M) /\
        f(group_subgroup_part G h (group_mul G x a)) IN group_carrier(FST M)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
      ABELIAN_GROUP_WORD_TAC;
      MAP_EVERY X_GEN_TAC [`a:K`; `b:K`; `x:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(f:K->B)(group_subgroup_part G h x) IN
        group_carrier(FST(M:B group#(A->B->B))) /\
        f(group_subgroup_part G h (group_mul G x a)) IN
        group_carrier(FST M) /\
        f(group_subgroup_part G h (group_mul G (group_mul G x a) b)) IN
        group_carrier(FST M)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN ABELIAN_GROUP_WORD_TAC];
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM]; ALL_TAC] THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_MUL_LID; GROUP_INV_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Norm kernels in the coinduced module of a trivial module. Let s be an     *)
(* element of G with s^2 (or s^3) central and in h, so that s permutes the   *)
(* cosets h x in orbits of 1 or 2 (1 or 3) points. A function a with         *)
(* a + s a = 0 (a + s a + s s a = 0) that vanishes at the fixed points has   *)
(* the form s b - b: on each orbit of two points {x, x s} put b = - a at     *)
(* the chosen point and b = 0 at the other one, and similarly for three.     *)
(* The vanishing holds when M has no element of order 2 (3). The lemma       *)
(* GROUP_COINDUCED_NORM_KERNEL_LIFT is the case without fixed points, for    *)
(* any action of h on M.                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_COINDUCED_NORM_KERNEL_2 = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) s a.
        h subgroup_of G /\ module r M /\
        s IN group_carrier G /\ group_mul G s s IN h /\
        (!x. x IN group_carrier G
             ==> group_mul G x (group_mul G s s) =
                 group_mul G (group_mul G s s) x) /\
        a IN group_carrier(FST(group_coinduced G h M (\y:K x:B. x))) /\
        group_mul (FST(group_coinduced G h M (\y:K x:B. x))) a
          (group_coinduced_action G s a) =
        group_id(FST(group_coinduced G h M (\y:K x:B. x))) /\
        (!x. x IN group_carrier G /\
             group_mul G (group_mul G x s) (group_inv G x) IN h
             ==> a x = group_id(FST M))
        ==> ?b. b IN group_carrier(FST(group_coinduced G h M
                                         (\y:K x:B. x))) /\
                a = group_mul (FST(group_coinduced G h M (\y:K x:B. x)))
                      (group_coinduced_action G s b)
                      (group_inv (FST(group_coinduced G h M (\y:K x:B. x)))
                                 b)`,
  let divmul = prove
   (`!G x y:K. x IN group_carrier G /\ y IN group_carrier G
               ==> group_mul G (group_mul G x y) (group_inv G y) = x`,
    SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
             GROUP_MUL_RID]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION; group_coinduced_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cen")
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "ae")
        (CONJUNCTS_THEN2 (LABEL_TAC "av") (LABEL_TAC "ai")))
      (CONJUNCTS_THEN2 (LABEL_TAC "nrm") (LABEL_TAC "fix")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier G
        ==> group_mul (FST M) ((a:K->B) w) (a (group_mul G w s)) =
            group_id(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "n2") THENL
   [X_GEN_TAC `w:K` THEN DISCH_TAC THEN
    REMOVE_THEN "nrm" (MP_TAC o SPEC `w:K`) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    REMOVE_THEN "nrm" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier G
         ==> right_coset G h (group_mul G (group_mul G w s) s) =
             right_coset G h (w:K)) /\
    (!y w. y IN h /\ w IN group_carrier G
           ==> right_coset G h (group_mul G y w) = right_coset G h (w:K)) /\
    (!w. w IN group_carrier G
         ==> (right_coset G h (group_mul G w s) = right_coset G h (w:K) <=>
              group_mul G (group_mul G w s) (group_inv G w) IN h))`
  (CONJUNCTS_THEN2 (LABEL_TAC "k1")
    (CONJUNCTS_THEN2 (LABEL_TAC "k2") (LABEL_TAC "k3"))) THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (group_mul G w s) s = group_mul G (group_mul G s s) (w:K)`
      SUBST1_TAC THENL [ASM_SMT_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divmul];
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divmul];
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div]];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = \w:K. right_coset G h w =
              CHOICE {right_coset G h w,
                      right_coset G h (group_mul G w s)}` THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier G /\
         ~(right_coset G h (group_mul G w s) = right_coset G h (w:K))
         ==> ((P:K->bool)(group_mul G w s) <=> ~P w)) /\
    (!y w. y IN h /\ w IN group_carrier G
           ==> ((P:K->bool)(group_mul G y w) <=> P w))`
  (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THENL
   [EXPAND_TAC "P" THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL] THEN
      SUBGOAL_THEN
       `{right_coset (G:K group) h (group_mul G w s), right_coset G h w} =
        {right_coset G h w, right_coset G h (group_mul G w s)}`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPEC
       `{right_coset (G:K group) h w, right_coset G h (group_mul G w s)}`
       CHOICE_DEF) THEN
      REWRITE_TAC[NOT_INSERT_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN
       `group_mul (G:K group) (group_mul G y w) s =
        group_mul G y (group_mul G w s)`
      SUBST1_TAC THENL [ASM_SMT_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier G)
     (\w:K. if (P:K->bool) w
            then group_inv (FST(M:B group#(A->B->B))) ((a:K->B) w)
            else group_id(FST M))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV];
      MAP_EVERY X_GEN_TAC [`y:K`; `w:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION_UNIQUE_ALT; group_coinduced_action] THEN
  X_GEN_TAC `w:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:K->B) w IN group_carrier(FST(M:B group#(A->B->B))) /\
    a(group_mul G w s) IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
  ASM_CASES_TAC
   `right_coset G h (group_mul G w s) = right_coset G h (w:K)`
  THENL
   [SUBGOAL_THEN
     `group_mul G (group_mul G w s) (group_inv G w) IN (h:K->bool)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G w s =
      group_mul G (group_mul G (group_mul G w s) (group_inv G w)) (w:K)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    REMOVE_THEN "p1" (MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "n2" (MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_CASES_TAC `(P:K->bool) w` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[GROUP_INV_INV; GROUP_MUL_LID; GROUP_INV];
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_INV; GROUP_MUL] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
      ASM_SIMP_TAC[GROUP_MUL]]]);;

let GROUP_COINDUCED_NORM_KERNEL_3 = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) s a.
        h subgroup_of G /\ module r M /\
        s IN group_carrier G /\ group_mul G s (group_mul G s s) IN h /\
        (!x. x IN group_carrier G
             ==> group_mul G x (group_mul G s (group_mul G s s)) =
                 group_mul G (group_mul G s (group_mul G s s)) x) /\
        a IN group_carrier(FST(group_coinduced G h M (\y:K x:B. x))) /\
        group_mul (FST(group_coinduced G h M (\y:K x:B. x))) a
          (group_mul (FST(group_coinduced G h M (\y:K x:B. x)))
            (group_coinduced_action G s a)
            (group_coinduced_action G s (group_coinduced_action G s a))) =
        group_id(FST(group_coinduced G h M (\y:K x:B. x))) /\
        (!x. x IN group_carrier G /\
             group_mul G (group_mul G x s) (group_inv G x) IN h
             ==> a x = group_id(FST M))
        ==> ?b. b IN group_carrier(FST(group_coinduced G h M
                                         (\y:K x:B. x))) /\
                a = group_mul (FST(group_coinduced G h M (\y:K x:B. x)))
                      (group_coinduced_action G s b)
                      (group_inv (FST(group_coinduced G h M (\y:K x:B. x)))
                                 b)`,
  let divmul = prove
   (`!G x y:K. x IN group_carrier G /\ y IN group_carrier G
               ==> group_mul G (group_mul G x y) (group_inv G y) = x`,
    SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
             GROUP_MUL_RID])
  and divdiv = prove
   (`!G x y s:K.
        x IN group_carrier G /\ y IN group_carrier G /\ s IN group_carrier G
        ==> group_mul G (group_mul G x s) (group_inv G (group_mul G y s)) =
            group_mul G x (group_inv G y)`,
    GROUP_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION; group_coinduced_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cen")
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "ae")
        (CONJUNCTS_THEN2 (LABEL_TAC "av") (LABEL_TAC "ai")))
      (CONJUNCTS_THEN2 (LABEL_TAC "nrm") (LABEL_TAC "fix")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `group_mul G s s IN group_carrier (G:K group) /\
    group_mul G s (group_mul G s s) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier G
        ==> group_mul (FST M) ((a:K->B) w)
             (group_mul (FST M) (a (group_mul G w s))
               (a (group_mul G w (group_mul G s s)))) =
            group_id(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "n3") THENL
   [X_GEN_TAC `w:K` THEN DISCH_TAC THEN
    REMOVE_THEN "nrm" (MP_TAC o SPEC `w:K`) THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GSYM GROUP_MUL_ASSOC];
    REMOVE_THEN "nrm" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier G
         ==> right_coset G h
               (group_mul G w (group_mul G s (group_mul G s s))) =
             right_coset G h (w:K)) /\
    (!w. w IN group_carrier G
         ==> (a:K->B)(group_mul G w (group_mul G s (group_mul G s s))) =
             a w) /\
    (!y w. y IN h /\ w IN group_carrier G
           ==> right_coset G h (group_mul G y w) = right_coset G h (w:K)) /\
    (!w. w IN group_carrier G /\
         right_coset G h (group_mul G w s) = right_coset G h (w:K)
         ==> group_mul G (group_mul G w s) (group_inv G w) IN h) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> (right_coset G h (group_mul G x s) =
                right_coset G h (group_mul G y s) <=>
                right_coset G h x = right_coset G h (y:K)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "k1")
    (CONJUNCTS_THEN2 (LABEL_TAC "a3")
      (CONJUNCTS_THEN2 (LABEL_TAC "k2")
        (CONJUNCTS_THEN2 (LABEL_TAC "k3") (LABEL_TAC "k0"))))) THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [REMOVE_THEN "cen" (MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divmul];
      REMOVE_THEN "cen" (MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divmul];
      UNDISCH_TAC
       `right_coset G h (group_mul G w s) = right_coset G h (w:K)` THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div];
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; divdiv]];
    REMOVE_THEN "cen" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier G /\
        ~(right_coset G h (group_mul G w s) = right_coset G h (w:K))
        ==> ~(right_coset G h (group_mul G w (group_mul G s s)) =
              right_coset G h w) /\
            ~(right_coset G h (group_mul G w (group_mul G s s)) =
              right_coset G h (group_mul G w s))`
  (LABEL_TAC "k4") THENL
   [X_GEN_TAC `w:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G w s IN group_carrier (G:K group) /\
      group_mul G w (group_mul G s s) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    CONJ_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THENL
     [TRANS_TAC EQ_TRANS
       `right_coset G h
         (group_mul G (group_mul G w (group_mul G s s)) (s:K))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        REMOVE_THEN "k0" (MP_TAC o SPECL
         [`group_mul G w (group_mul G s (s:K))`; `w:K`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        SUBGOAL_THEN
         `group_mul G (group_mul G w (group_mul G s s)) s =
          group_mul G w (group_mul G s (group_mul G s (s:K)))`
        SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
        USE_THEN "k1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REMOVE_THEN "k0" (MP_TAC o SPECL [`group_mul G w (s:K)`; `w:K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G w s) s = group_mul G w (group_mul G s (s:K))`
      SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    REMOVE_THEN "k0" (K ALL_TAC)] THEN
  ABBREV_TAC
   `csel = \w:K. CHOICE {right_coset G h w,
                         right_coset G h (group_mul G w s),
                         right_coset G h (group_mul G w (group_mul G s s))}`
  THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier G
         ==> (csel:K->K->bool)(group_mul G w s) = csel w) /\
    (!y w. y IN h /\ w IN group_carrier G
           ==> (csel:K->K->bool)(group_mul G y w) = csel w) /\
    (!w. w IN group_carrier G
         ==> (csel:K->K->bool) w = right_coset G h w \/
             csel w = right_coset G h (group_mul G w s) \/
             csel w = right_coset G h (group_mul G w (group_mul G s s)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "q1")
    (CONJUNCTS_THEN2 (LABEL_TAC "q2") (LABEL_TAC "tri"))) THENL
   [EXPAND_TAC "csel" THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
      AP_TERM_TAC THEN SET_TAC[];
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC];
      MP_TAC(ISPEC
       `{right_coset (G:K group) h w, right_coset G h (group_mul G w s),
         right_coset G h (group_mul G w (group_mul G s s))}` CHOICE_DEF) THEN
      REWRITE_TAC[NOT_INSERT_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  ABBREV_TAC
   `b = RESTRICTION (group_carrier G)
         (\w:K. if right_coset G h w = (csel:K->K->bool) w
                then group_id(FST(M:B group#(A->B->B)))
                else if right_coset G h (group_mul G w (group_mul G s s)) =
                        csel w
                then (a:K->B)(group_mul G w (group_mul G s s))
                else group_inv (FST M) (a w))` THEN
  SUBGOAL_THEN
   `EXTENSIONAL (group_carrier G) (b:K->B) /\
    (!w. w IN group_carrier G
         ==> b w =
             if right_coset G h w = (csel:K->K->bool) w
             then group_id(FST(M:B group#(A->B->B)))
             else if right_coset G h (group_mul G w (group_mul G s s)) =
                     csel w
             then (a:K->B)(group_mul G w (group_mul G s s))
             else group_inv (FST M) (a w))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bf")) THENL
   [EXPAND_TAC "b" THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier G
         ==> (b:K->B) w IN group_carrier(FST(M:B group#(A->B->B)))) /\
    (!y w. y IN h /\ w IN group_carrier G
           ==> (b:K->B)(group_mul G y w) = b w)`
  (CONJUNCTS_THEN2 (LABEL_TAC "bv") (LABEL_TAC "bi")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `w:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`y:K`; `w:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  EXISTS_TAC `b:K->B` THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[RESTRICTION_UNIQUE_ALT; group_coinduced_action] THEN
  X_GEN_TAC `w:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul G w s IN group_carrier (G:K group) /\
    (a:K->B) w IN group_carrier(FST(M:B group#(A->B->B))) /\
    a(group_mul G w s) IN group_carrier(FST M) /\
    a(group_mul G w (group_mul G s s)) IN group_carrier(FST M) /\
    (b:K->B) w IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_CASES_TAC
   `right_coset G h (group_mul G w s) = right_coset G h (w:K)`
  THENL
   [REMOVE_THEN "bf" (K ALL_TAC) THEN
    REMOVE_THEN "k3" (MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(b:K->B)(group_mul G w s) = b w` SUBST1_TAC THENL
     [SUBGOAL_THEN
       `group_mul G w s =
        group_mul G (group_mul G (group_mul G w s) (group_inv G w)) (w:K)`
      SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
      USE_THEN "bi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "fix" (MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RINV];
    ALL_TAC] THEN
  REMOVE_THEN "k4" (MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REMOVE_THEN "bf" (fun th ->
    MP_TAC(SPEC `w:K` th) THEN MP_TAC(SPEC `group_mul G w (s:K)` th)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "tri" (MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID];
    ASM_SIMP_TAC[GROUP_INV_INV; GROUP_MUL_LID; GROUP_INV];
    SUBGOAL_THEN
     `(a:K->B) w =
      group_inv (FST(M:B group#(A->B->B)))
       (group_mul (FST M) (a(group_mul G w s))
                          (a(group_mul G w (group_mul G s s))))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ABELIAN_GROUP_WORD_TAC]]);;

let GROUP_COINDUCED_NORM_KERNEL_2_TORSION_FREE = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) s a.
        h subgroup_of G /\ module r M /\
        s IN group_carrier G /\ group_mul G s s IN h /\
        (!x. x IN group_carrier G
             ==> group_mul G x (group_mul G s s) =
                 group_mul G (group_mul G s s) x) /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v v = group_id(FST M)
             ==> v = group_id(FST M)) /\
        a IN group_carrier(FST(group_coinduced G h M (\y:K x:B. x))) /\
        group_mul (FST(group_coinduced G h M (\y:K x:B. x))) a
          (group_coinduced_action G s a) =
        group_id(FST(group_coinduced G h M (\y:K x:B. x)))
        ==> ?b. b IN group_carrier(FST(group_coinduced G h M
                                         (\y:K x:B. x))) /\
                a = group_mul (FST(group_coinduced G h M (\y:K x:B. x)))
                      (group_coinduced_action G s b)
                      (group_inv (FST(group_coinduced G h M (\y:K x:B. x)))
                                 b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_COINDUCED_NORM_KERNEL_2 THEN EXISTS_TAC `r:A ring` THEN
  POP_ASSUM MP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cen")
     (CONJUNCTS_THEN2 (LABEL_TAC "tf") MP_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "cen" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION; group_coinduced_action] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "ae")
     (CONJUNCTS_THEN2 (LABEL_TAC "av") (LABEL_TAC "ai")))
   (LABEL_TAC "nrm")) THEN
  X_GEN_TAC `x:K` THEN STRIP_TAC THEN
  REMOVE_THEN "tf" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  REMOVE_THEN "nrm" (MP_TAC o SPEC `x:K`) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `(a:K->B)(group_mul G x s) = a x` SUBST1_TAC THENL
   [SUBGOAL_THEN
     `group_mul G x s =
      group_mul G (group_mul G (group_mul G x s) (group_inv G x)) (x:K)`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    USE_THEN "ai" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

let GROUP_COINDUCED_NORM_KERNEL_3_TORSION_FREE = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) s a.
        h subgroup_of G /\ module r M /\
        s IN group_carrier G /\ group_mul G s (group_mul G s s) IN h /\
        (!x. x IN group_carrier G
             ==> group_mul G x (group_mul G s (group_mul G s s)) =
                 group_mul G (group_mul G s (group_mul G s s)) x) /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v (group_mul (FST M) v v) = group_id(FST M)
             ==> v = group_id(FST M)) /\
        a IN group_carrier(FST(group_coinduced G h M (\y:K x:B. x))) /\
        group_mul (FST(group_coinduced G h M (\y:K x:B. x))) a
          (group_mul (FST(group_coinduced G h M (\y:K x:B. x)))
            (group_coinduced_action G s a)
            (group_coinduced_action G s (group_coinduced_action G s a))) =
        group_id(FST(group_coinduced G h M (\y:K x:B. x)))
        ==> ?b. b IN group_carrier(FST(group_coinduced G h M
                                         (\y:K x:B. x))) /\
                a = group_mul (FST(group_coinduced G h M (\y:K x:B. x)))
                      (group_coinduced_action G s b)
                      (group_inv (FST(group_coinduced G h M (\y:K x:B. x)))
                                 b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_COINDUCED_NORM_KERNEL_3 THEN EXISTS_TAC `r:A ring` THEN
  POP_ASSUM MP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cen")
     (CONJUNCTS_THEN2 (LABEL_TAC "tf") MP_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "cen" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION; group_coinduced_action] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "ae")
     (CONJUNCTS_THEN2 (LABEL_TAC "av") (LABEL_TAC "ai")))
   (LABEL_TAC "nrm")) THEN
  X_GEN_TAC `x:K` THEN STRIP_TAC THEN
  REMOVE_THEN "tf" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  REMOVE_THEN "nrm" (MP_TAC o SPEC `x:K`) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `(a:K->B)(group_mul G x s) = a x /\
    a(group_mul G x (group_mul G s s)) = a x`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_mul G x s =
        group_mul G (group_mul G (group_mul G x s) (group_inv G x)) (x:K)`
      SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
      USE_THEN "ai" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `group_mul G x (group_mul G s s) =
        group_mul G
         (group_mul G (group_mul G (group_mul G x s) (group_inv G x))
                      (group_mul G (group_mul G x s) (group_inv G x))) (x:K)`
      SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
      USE_THEN "ai" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over cosets. For a function f on G that is constant on the cosets    *)
(* h x, with values in an abelian group H, group_coset_sum G h H f is the    *)
(* sum of f over h\G: as in GROUP_COINDUCED_TRACE_NATURAL the index set is   *)
(* the set of left cosets x h, and f is evaluated at the inverse of the      *)
(* chosen element of each. For h' inside h, group_coset_pushforward G h h'   *)
(* H f is the function on h\G whose value at h x is the sum of f over the    *)
(* fibre of h'\G -> h\G: the sum over the left cosets u h' in h of           *)
(* f(u^-1 x) (for homomorphisms: the transfer; for coinduced modules: the    *)
(* corestriction).                                                           *)
(* ------------------------------------------------------------------------- *)

let group_coset_sum = new_definition
 `group_coset_sum (G:K group) h (H:B group) (f:K->B) =
        group_sum H {left_coset G x h | x | x IN group_carrier G}
                    (\c. f(group_inv G (@y. y IN c)))`;;

let group_coset_pushforward = new_definition
 `group_coset_pushforward (G:K group) h h' (H:B group) (f:K->B) =
        RESTRICTION (group_carrier G)
         (\x. group_coset_sum (subgroup_generated G h) h' H
                (\u. f(group_mul G u x)))`;;

let GROUP_COSET_SUM_ACTION = prove
 (`!(G:K group) h (H:B group) f a.
        h subgroup_of G /\ abelian_group H /\ a IN group_carrier G /\
        (!y x. y IN h /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x)
        ==> group_coset_sum G h H (group_coinduced_action G a f) =
            group_coset_sum G h H f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_coset_sum] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `group_inv G (a:K)`]
        LEFT_COSETS_LEFT_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "lc"))) THEN
  USE_THEN "im" (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC; o_THM] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`]
        LEFT_COSET_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = @y:K. y IN left_coset G x h` THEN STRIP_TAC THEN
  REMOVE_THEN "lc" (MP_TAC o SPEC `p:K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`;
                 `group_mul G (group_inv G a) (p:K)`]
        LEFT_COSET_REPRESENTATIVE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ABBREV_TAC
   `q = @y:K. y IN left_coset G (group_mul G (group_inv G a) p) h` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G (group_inv G a) p)) (q:K) IN h`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(q:K) IN left_coset G (group_mul G (group_inv G a) p) h` THEN
    ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET; GROUP_MUL;
                 GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[group_coinduced_action] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
  SUBGOAL_THEN
   `group_inv G (q:K) =
    group_mul G
     (group_inv G
       (group_mul G (group_inv G (group_mul G (group_inv G a) p)) q))
     (group_mul G (group_inv G p) a)`
  SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_MUL; GROUP_INV]);;

let GROUP_COSET_PUSHFORWARD = prove
 (`!r (G:K group) h h' (M:B group#(A->B->B)) f.
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h /\ module r M /\
        f IN group_carrier(FST(group_coinduced G h' M (\y:K x:B. x)))
        ==> group_coset_pushforward G h h' (FST M) f IN
            group_carrier(FST(group_coinduced G h M (\y:K x:B. x))) /\
            (!x. x IN group_carrier G
                 ==> group_coset_pushforward G h h' (FST M) f x =
                     group_sum (FST M)
                       {left_coset (subgroup_generated G h) u h' | u |
                        u IN h}
                       (\c. f(group_mul G (group_inv G (@y. y IN c)) x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h':K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fe")
   (CONJUNCTS_THEN2 (LABEL_TAC "fv") (LABEL_TAC "fi"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  SUBGOAL_THEN
   `(!y:K. y IN h ==> y IN group_carrier G) /\ (!y:K. y IN h' ==> y IN h)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
        CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `h' subgroup_of subgroup_generated G (h:K->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> group_coset_pushforward G h h' (FST M) (f:K->B) x =
            group_sum (FST(M:B group#(A->B->B)))
              {left_coset (subgroup_generated G h) u h' | u | u IN h}
              (\c. f(group_mul G (group_inv G (@y. y IN c)) x))`
  (LABEL_TAC "pf") THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    REWRITE_TAC[group_coset_pushforward; group_coset_sum;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_coset_pushforward;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_SUM];
    ALL_TAC;
    FIRST_ASSUM ACCEPT_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:K) IN group_carrier G /\ group_mul G y x IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  REWRITE_TAC[group_coset_pushforward] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `group_coset_sum (subgroup_generated G h) h' (FST(M:B group#(A->B->B)))
      (group_coinduced_action (subgroup_generated G h) y
        (\u:K. (f:K->B)(group_mul G u x)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_coset_sum] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `u:K` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (h:K->bool)`; `h':K->bool`; `u:K`]
          LEFT_COSET_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `p = @y:K. y IN left_coset (subgroup_generated G h) u h'` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_SUBGROUP_INV; GROUP_MUL_ASSOC; GROUP_INV];
    MATCH_MP_TAC GROUP_COSET_SUM_ACTION THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    MAP_EVERY X_GEN_TAC [`v:K`; `u:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G v u) x = group_mul G v (group_mul G u (x:K))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
    USE_THEN "fi" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]]);;

let GROUP_COSET_REPRESENTATIVE_IN_SUBGROUP = prove
 (`!(G:K group) h h'.
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h
        ==> !c. c IN {left_coset (subgroup_generated G h) u h' | u | u IN h}
                ==> (@y. y IN c) IN h /\
                    (@y. y IN c) IN group_carrier G /\
                    group_inv G (@y. y IN c) IN h /\
                    group_inv G (@y. y IN c) IN group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `u:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
        CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:K->bool)`; `h':K->bool`; `u:K`]
        LEFT_COSET_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = @y:K. y IN left_coset (subgroup_generated G h) u h'` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET o
    check (fun th -> rand(concl th) = `G:K group` &&
                     lhand(concl th) = `h:K->bool`)) THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_INV]);;

let GROUP_COSET_PUSHFORWARD_ACTION = prove
 (`!r (G:K group) h h' (M:B group#(A->B->B)) f a.
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h /\ module r M /\
        f IN group_carrier(FST(group_coinduced G h' M (\y:K x:B. x))) /\
        a IN group_carrier G
        ==> group_coset_pushforward G h h' (FST M)
              (group_coinduced_action G a f) =
            group_coinduced_action G a
              (group_coset_pushforward G h h' (FST M) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `h':K->bool`]
        GROUP_COSET_REPRESENTATIVE_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rep") THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
        CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[group_coset_pushforward] THEN
  GEN_REWRITE_TAC RAND_CONV [group_coinduced_action] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
  REWRITE_TAC[group_coset_sum; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "rep" (MP_TAC o SPEC `c:K->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[group_coinduced_action] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_MUL_ASSOC]);;

let GROUP_COSET_PUSHFORWARD_EXPLICIT = prove
 (`!(G:K group) h h' (H:B group) f x.
        h subgroup_of G /\ x IN group_carrier G
        ==> group_coset_pushforward G h h' H f x =
            group_sum H
              {left_coset (subgroup_generated G h) u h' | u | u IN h}
              (\c. f(group_mul G (group_inv G (@y. y IN c)) x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
        CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[group_coset_pushforward; group_coset_sum;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let GROUP_COSET_PUSHFORWARD_HOMOMORPHISM = prove
 (`!r (G:K group) h h' (M:B group#(A->B->B)).
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h /\ module r M /\
        FINITE {left_coset (subgroup_generated G h) u h' | u | u IN h}
        ==> group_module_homomorphism r G
             (group_coinduced G h' M (\y:K x:B. x),
              group_coinduced G h M (\y:K x:B. x))
             (group_coinduced_action G,group_coinduced_action G)
             (group_coset_pushforward G h h' (FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `h':K->bool`]
        GROUP_COSET_REPRESENTATIVE_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rep") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `h':K->bool`;
                   `M:B group#(A->B->B)`; `x:K->B`]
          GROUP_COSET_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC;
    ALL_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COSET_PUSHFORWARD_ACTION THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h':K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THENL
   [MAP_EVERY X_GEN_TAC [`f1:K->B`; `f2:K->B`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [group_coset_pushforward] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_COSET_PUSHFORWARD_EXPLICIT] THEN
    REWRITE_TAC[group_coset_sum; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:B group#(A->B->B)))
        {left_coset (subgroup_generated G h) u h' | u | u IN h}
        (\c. group_mul (FST M)
               ((f1:K->B)(group_mul G (group_inv G (@y. y IN c)) x))
               ((f2:K->B)(group_mul G (group_inv G (@y. y IN c)) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "rep" (MP_TAC o SPEC `c:K->bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
      MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
        REMOVE_THEN "rep" (MP_TAC o SPEC `c:K->bool`) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]]];
    MAP_EVERY X_GEN_TAC [`a:A`; `f1:K->B`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [group_coset_pushforward] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_COSET_PUSHFORWARD_EXPLICIT] THEN
    REWRITE_TAC[group_coset_sum; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
      `(SND(M:B group#(A->B->B))) (a:A)`;
      `{left_coset (subgroup_generated G h) u h' | u | u IN (h:K->bool)}`;
      `\c:K->bool. (f1:K->B)(group_mul G (group_inv G (@y. y IN c)) x)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                       `SND(M:B group#(A->B->B))`; `a:A`]
              GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
        ASM_REWRITE_TAC[PAIR];
        MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
        REMOVE_THEN "rep" (MP_TAC o SPEC `c:K->bool`) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `c:K->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of G-modules maps crossed homomorphisms to                 *)
(* crossed homomorphisms.                                                    *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISMS_MODULE_MAP = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C)) act act' f z.
        group_module r G M act /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        z IN crossed_homomorphisms G M act
        ==> RESTRICTION (group_carrier G) (\a. f(z a)) IN
            crossed_homomorphisms G N act'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              crossed_homomorphisms; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]);;

let CROSSED_HOMOMORPHISMS_COSET_PUSHFORWARD = prove
 (`!r (G:K group) h h' (M:B group#(A->B->B)) z.
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h /\ module r M /\
        FINITE {left_coset (subgroup_generated G h) u h' | u | u IN h} /\
        z IN crossed_homomorphisms G (group_coinduced G h' M (\y:K x:B. x))
                                     (group_coinduced_action G)
        ==> RESTRICTION (group_carrier G)
              (\a. group_coset_pushforward G h h' (FST M) (z a)) IN
            crossed_homomorphisms G (group_coinduced G h M (\y:K x:B. x))
                                    (group_coinduced_action G)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CROSSED_HOMOMORPHISMS_MODULE_MAP THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `group_coinduced G h' (M:B group#(A->B->B)) (\y:K x:B. x)`;
    `group_coinduced_action (G:K group):K->(K->B)->(K->B)`] THEN
  ASM_SIMP_TAC[GROUP_COSET_PUSHFORWARD_HOMOMORPHISM;
               GROUP_COINDUCED_TRIVIAL_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* A sum over a finite set whose terms telescope along a permutation p of    *)
(* the set.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUM_PERMUTATION_TELESCOPE = prove
 (`!(H:B group) (q:A->bool) (p:A->A) (f:A->B) (e:A->B).
        abelian_group H /\ FINITE q /\ IMAGE p q = q /\
        (!x y. x IN q /\ y IN q /\ p x = p y ==> x = y) /\
        (!x. x IN q ==> f x IN group_carrier H /\ e x IN group_carrier H)
        ==> group_sum H q (\x. group_mul H (group_inv H (e (p x)))
                                           (group_mul H (f (p x)) (e x))) =
            group_sum H q f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN q ==> (p:A->A) x IN q` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A->B. group_sum H q (\x. u((p:A->A) x)) = group_sum H q u`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`H:B group`; `p:A->A`; `u:A->B`; `q:A->bool`]
      GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:B group`; `q:A->bool`;
                 `\x:A. group_inv H ((e:A->B) ((p:A->A) x))`;
                 `\x:A. group_mul H ((f:A->B) ((p:A->A) x)) ((e:A->B) x)`]
     ABELIAN_GROUP_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV; GROUP_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`H:B group`; `q:A->bool`;
                 `\x:A. (f:A->B) ((p:A->A) x)`; `e:A->B`]
     ABELIAN_GROUP_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`H:B group`; `q:A->bool`;
                 `\x:A. (e:A->B) ((p:A->A) x)`] ABELIAN_GROUP_SUM_INV) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`H:B group`; `q:A->bool`; `f:A->B`] GROUP_SUM) THEN
  MP_TAC(ISPECL [`H:B group`; `q:A->bool`; `e:A->B`] GROUP_SUM) THEN
  SPEC_TAC(`group_sum H q (f:A->B)`,`b:B`) THEN
  SPEC_TAC(`group_sum H q (e:A->B)`,`a:B`) THEN
  REPEAT STRIP_TAC THEN ABELIAN_GROUP_WORD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Transfer and pushforward. For a crossed homomorphism z of G in the        *)
(* functions on h'\G, the transfer from h' to h of the homomorphism          *)
(* y |-> z y 1 is the homomorphism of the pushed-forward crossed             *)
(* homomorphism: the transfer elements telescope along the permutation of    *)
(* the cosets of h' in h.                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_COSET_PUSHFORWARD = prove
 (`!r (G:K group) h h' (M:B group#(A->B->B)) z s.
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h /\ module r M /\
        FINITE {left_coset (subgroup_generated G h) u h' | u | u IN h} /\
        z IN crossed_homomorphisms G (group_coinduced G h' M (\y:K x:B. x))
                                     (group_coinduced_action G) /\
        s IN h
        ==> group_sum (FST M)
              {left_coset (subgroup_generated G h) u h' | u | u IN h}
              (\c. z (group_transfer_element (subgroup_generated G h) s c)
                     (group_id G)) =
            group_coset_pushforward G h h' (FST M) (z s) (group_id G)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h':K->bool`; `M:B group#(A->B->B)`;
                 `z:K->K->B`] IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "val")
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "coc"))) THEN
  SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
        CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `h' subgroup_of subgroup_generated G (h:K->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `h':K->bool`]
        GROUP_COSET_REPRESENTATIVE_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rep") THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `h':K->bool`;
                 `FST(M:B group#(A->B->B))`; `(z:K->K->B) s`; `group_id G:K`]
        GROUP_COSET_PUSHFORWARD_EXPLICIT) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B)))
     {left_coset (subgroup_generated G h) u h' | u | u IN h}
     (\c. (z:K->K->B) s (group_inv G (@y. y IN c)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> USE_THEN "rep" (fun rep ->
      STRIP_ASSUME_TAC(MATCH_MP rep th))) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID]] THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:K->bool)`; `h':K->bool`; `s:K`]
        LEFT_COSETS_LEFT_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`;
    `{left_coset (subgroup_generated G h) u h' | u | u IN (h:K->bool)}`;
    `left_coset (subgroup_generated G (h:K->bool)) s`;
    `\c:K->bool. (z:K->K->B) s (group_inv G (@y. y IN c))`;
    `\c:K->bool. (z:K->K->B) (@y. y IN c) (group_inv G (@y. y IN c))`]
   ABELIAN_GROUP_SUM_PERMUTATION_TELESCOPE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> USE_THEN "rep" (fun rep ->
      STRIP_ASSUME_TAC(MATCH_MP rep th))) THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:K->bool)`; `h':K->bool`; `s:K`;
                 `c:K->bool`] GROUP_TRANSFER_ELEMENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ABBREV_TAC
   `t = group_transfer_element (subgroup_generated G h) s (c:K->bool)` THEN
  ABBREV_TAC `r1 = @y:K. y IN c` THEN
  ABBREV_TAC
   `r2 = @y:K. y IN left_coset (subgroup_generated G h) s c` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(r1:K) IN group_carrier G /\ r2 IN group_carrier G /\
    t IN group_carrier G /\ s IN group_carrier G /\
    group_inv G r1 IN group_carrier G /\
    group_inv G r2 IN group_carrier G /\
    group_id G IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_ID] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:K->K->B) r2 (group_inv G r2) IN
    group_carrier(FST(M:B group#(A->B->B))) /\
    z t (group_id G) IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G r2) s = group_mul G t (group_inv G (r1:K))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul G (group_inv G r2)
       (group_mul G (group_mul G s r1) (group_inv G (r1:K)))` THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `group_mul G r2 (t:K)`)) THEN
    GROUP_TAC;
    ALL_TAC] THEN
  USE_THEN "coc" (MP_TAC o SPECL [`r2:K`; `t:K`; `group_inv G (r2:K)`]) THEN
  USE_THEN "coc" (MP_TAC o SPECL [`s:K`; `r1:K`; `group_inv G (r2:K)`]) THEN
  REMOVE_THEN "coc" (K ALL_TAC) THEN
  USE_THEN "inv" (MP_TAC o SPECL [`r1:K`; `t:K`; `group_inv G (r1:K)`]) THEN
  REMOVE_THEN "inv" (K ALL_TAC) THEN
  ASM_SIMP_TAC[GROUP_MUL_LINV] THEN
  REPEAT(DISCH_THEN(K ALL_TAC)) THEN ABELIAN_GROUP_WORD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sum over h'\G is the sum over h\G of the pushforward: the cosets of   *)
(* h' in G are the products r(c) r(d) h' of the chosen elements of the       *)
(* cosets c of h in G and d of h' in h.                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_COSET_SUM_PUSHFORWARD = prove
 (`!(G:K group) h h' (H:B group) f.
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h /\
        abelian_group H /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        FINITE {left_coset (subgroup_generated G h) u h' | u | u IN h} /\
        (!x. x IN group_carrier G ==> f x IN group_carrier H) /\
        (!y x. y IN h' /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x)
        ==> group_coset_sum G h H (group_coset_pushforward G h h' H f) =
            group_coset_sum G h' H f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y:K. y IN h ==> y IN group_carrier G) /\ (!y:K. y IN h' ==> y IN h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN {left_coset G x h | x | x IN group_carrier G}
        ==> (@y:K. y IN c) IN group_carrier G /\
            left_coset G (@y. y IN c) h = c`
  (LABEL_TAC "rc") THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`]
          LEFT_COSET_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN {left_coset (subgroup_generated G h) u h' | u | u IN h}
        ==> (@y:K. y IN d) IN h /\ (@y. y IN d) IN group_carrier G /\
            left_coset G (@y. y IN d) h' = d`
  (LABEL_TAC "rd") THENL
   [REWRITE_TAC[FORALL_IN_GSPEC; LEFT_COSET_SUBGROUP_GENERATED] THEN
    X_GEN_TAC `u:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h':K->bool`; `u:K`]
          LEFT_COSET_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `p = @y:K. y IN left_coset G u h'` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_mul G (group_inv G u) (p:K) IN h'` ASSUME_TAC THENL
     [UNDISCH_TAC `(p:K) IN left_coset G u h'` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `p = group_mul G u (group_mul G (group_inv G u) (p:K))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_coset_sum] THEN
  TRANS_TAC EQ_TRANS
   `group_sum H {left_coset G x h | x | x IN group_carrier G}
     (\c. group_sum H
            {left_coset (subgroup_generated G h) u h' | u | u IN h}
            (\d. (f:K->B)(group_mul G (group_inv G (@y. y IN d))
                                     (group_inv G (@y. y IN c)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> USE_THEN "rc" (fun rc ->
      STRIP_ASSUME_TAC(MATCH_MP rc th))) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_COSET_PUSHFORWARD_EXPLICIT THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_SUM_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c:K->bool`; `d:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> USE_THEN "rc" (fun rc -> STRIP_ASSUME_TAC(MATCH_MP rc th)))
     (fun th -> USE_THEN "rd" (fun rd -> STRIP_ASSUME_TAC(MATCH_MP rd th))))
    THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{left_coset G x h' | x | x IN group_carrier G} =
    IMAGE (\(c,d). left_coset G
                    (group_mul G (@y:K. y IN c) (@y. y IN d)) h')
     {c,j | c IN {left_coset G x h | x | x IN group_carrier G} /\
            j IN {left_coset (subgroup_generated G h) u h' | u | u IN h}}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:K` THEN
      DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`]
            LEFT_COSET_REPRESENTATIVE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `p = @y:K. y IN left_coset G x h` THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_mul G (group_inv G p) (x:K) IN h` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `group_mul G (group_inv G p) (x:K) =
          group_inv G (group_mul G (group_inv G x) p)`
        SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
        MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(p:K) IN left_coset G x h` THEN
        ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET];
        ALL_TAC] THEN
      ABBREV_TAC `u = group_mul G (group_inv G p) (x:K)` THEN
      SUBGOAL_THEN
       `left_coset (subgroup_generated G h) u h' IN
        {left_coset (subgroup_generated G h) u h' | u | (u:K) IN h}`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `u:K` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th -> USE_THEN "rd" (fun rd ->
        STRIP_ASSUME_TAC(MATCH_MP rd th))) THEN
      EXISTS_TAC `left_coset G x (h:K->bool)` THEN
      EXISTS_TAC `left_coset (subgroup_generated G h) u (h':K->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC
       `q = @y:K. y IN left_coset (subgroup_generated G h) u h'` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:K` THEN
        ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G x) (group_mul G p q) =
        group_mul G (group_inv G u) (q:K)`
      SUBST1_TAC THENL [EXPAND_TAC "u" THEN GROUP_TAC; ALL_TAC] THEN
      UNDISCH_TAC
       `left_coset G (q:K) h' = left_coset (subgroup_generated G h) u h'` THEN
      REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
      DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[LEFT_COSET_EQ];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                  IN_ELIM_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:K->bool`; `d:K->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (fun th -> USE_THEN "rc" (fun rc -> STRIP_ASSUME_TAC(MATCH_MP rc th)))
       (fun th -> USE_THEN "rd" (fun rd -> STRIP_ASSUME_TAC(MATCH_MP rd th))))
      THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_mul G (@y:K. y IN c) (@y. y IN d)` THEN
      ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`c1:K->bool`; `d1:K->bool`; `c2:K->bool`; `d2:K->bool`] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2
       (fun th -> USE_THEN "rc" (fun rc -> STRIP_ASSUME_TAC(MATCH_MP rc th)))
       (fun th -> USE_THEN "rd" (fun rd -> STRIP_ASSUME_TAC(MATCH_MP rd th))))
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2
        (fun th -> USE_THEN "rc" (fun rc -> STRIP_ASSUME_TAC(MATCH_MP rc th)))
        (fun th -> USE_THEN "rd" (fun rd ->
           STRIP_ASSUME_TAC(MATCH_MP rd th))))
       MP_TAC)) THEN
    MAP_EVERY ABBREV_TAC
     [`p1 = @y:K. y IN c1`; `q1 = @y:K. y IN d1`;
      `p2 = @y:K. y IN c2`; `q2 = @y:K. y IN d2`] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c1:K->bool) = c2` ASSUME_TAC THENL
     [SUBGOAL_THEN `left_coset G (p1:K) h = left_coset G p2 h` MP_TAC THENL
       [ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G p1) (p2:K) =
          group_mul G q1
           (group_mul G
             (group_mul G (group_inv G (group_mul G p1 q1))
                          (group_mul G p2 q2))
             (group_inv G q2))`
        SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
        REPEAT(MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[]) THEN
        MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(p1:K) = p2` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `left_coset G (q1:K) h' = left_coset G q2 h'` MP_TAC THENL
     [ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G q1) (q2:K) =
        group_mul G (group_inv G (group_mul G p2 q1)) (group_mul G p2 q2)`
      SUBST1_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:K->bool`; `d:K->bool`] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> USE_THEN "rc" (fun rc -> STRIP_ASSUME_TAC(MATCH_MP rc th)))
   (fun th -> USE_THEN "rd" (fun rd -> STRIP_ASSUME_TAC(MATCH_MP rd th))))
  THEN
  MAP_EVERY ABBREV_TAC [`p = @y:K. y IN c`; `q = @y:K. y IN d`] THEN
  MP_TAC(ISPECL [`G:K group`; `h':K->bool`; `group_mul G p (q:K)`]
        LEFT_COSET_REPRESENTATIVE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ABBREV_TAC `w = @y:K. y IN left_coset G (group_mul G p q) h'` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G p q)) (w:K) IN h'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:K) IN left_coset G (group_mul G p q) h'` THEN
    ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv G (w:K) =
    group_mul G
     (group_inv G (group_mul G (group_inv G (group_mul G p q)) w))
     (group_mul G (group_inv G q) (group_inv G p))`
  SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_MUL; GROUP_INV]);;

(* ========================================================================= *)
(* THE MODULAR GROUP.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* -I is central of order 2, and S^2 = (S T)^3 = -I, in the form of          *)
(* products (SL2_S_ST_RELATIONS has them as powers).                         *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_NEG_CENTRAL = prove
 (`(ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN
   group_carrier(special_linear_group integer_ring) /\
   (!x. x IN group_carrier(special_linear_group integer_ring)
        ==> group_mul (special_linear_group integer_ring)
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x =
            group_mul (special_linear_group integer_ring)
              x (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))) /\
   group_mul (special_linear_group integer_ring)
     (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
     (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
   group_id(special_linear_group integer_ring)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_THEN(K ALL_TAC) THEN
  SUBST1_TAC(ISPEC `x:int^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let SL2_S_ST_PRODUCTS = prove
 (`sl2_s IN group_carrier(special_linear_group integer_ring) /\
   group_mul (special_linear_group integer_ring) sl2_s sl2_t IN
   group_carrier(special_linear_group integer_ring) /\
   group_mul (special_linear_group integer_ring) sl2_s sl2_s =
   ring_mat2 (--(&1)) (&0) (&0) (--(&1)) /\
   group_mul (special_linear_group integer_ring)
     (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
     (group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
       (group_mul (special_linear_group integer_ring) sl2_s sl2_t)) =
   ring_mat2 (--(&1)) (&0) (&0) (--(&1))`,
  REWRITE_TAC[sl2_s; sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Lemma A1 for modules: sl2_crossed_hom M act a b is the crossed            *)
(* homomorphism of SL2(Z) in M with the values a at S and b at S T. It       *)
(* exists when -I acts trivially, a + S a = 0 and b + U b + U U b = 0        *)
(* (SL2_INTEGER_CROSSED_HOMOMORPHISM_EXISTS_S_ST), and every crossed         *)
(* homomorphism f is the one of its values f S and f (S T). The two sums     *)
(* are the value of f at -I.                                                 *)
(* ------------------------------------------------------------------------- *)

let sl2_crossed_hom = new_definition
 `sl2_crossed_hom (M:B group#(A->B->B)) (act:int^2^2->B->B) a b =
        @f. f IN crossed_homomorphisms (special_linear_group integer_ring)
                   M act /\
            f sl2_s = a /\
            f (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
            b`;;

let SL2_CROSSED_HOM = prove
 (`!r (M:B group#(A->B->B)) (act:int^2^2->B->B) a b.
        group_module r (special_linear_group integer_ring) M act /\
        (!x. x IN group_carrier(FST M)
             ==> act (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x = x) /\
        a IN group_carrier(FST M) /\ b IN group_carrier(FST M) /\
        group_mul (FST M) a (act sl2_s a) = group_id(FST M) /\
        group_mul (FST M) b
         (group_mul (FST M)
           (act (group_mul (special_linear_group integer_ring) sl2_s sl2_t) b)
           (act (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
             (act (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                  b))) =
        group_id(FST M)
        ==> sl2_crossed_hom M act a b IN
            crossed_homomorphisms (special_linear_group integer_ring)
              M act /\
            sl2_crossed_hom M act a b sl2_s = a /\
            sl2_crossed_hom M act a b
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
            b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[sl2_crossed_hom] THEN
  CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC SL2_INTEGER_CROSSED_HOMOMORPHISM_EXISTS_S_ST THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);;

let SL2_CROSSED_HOM_UNIQUE = prove
 (`!r (M:B group#(A->B->B)) (act:int^2^2->B->B) f.
        group_module r (special_linear_group integer_ring) M act /\
        f IN crossed_homomorphisms (special_linear_group integer_ring) M act
        ==> sl2_crossed_hom M act (f sl2_s)
             (f (group_mul (special_linear_group integer_ring) sl2_s sl2_t)) =
            f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sl2_crossed_hom M act ((f:int^2^2->B) sl2_s)
     (f (group_mul (special_linear_group integer_ring) sl2_s sl2_t)) IN
    crossed_homomorphisms (special_linear_group integer_ring)
      (M:B group#(A->B->B)) act /\
    sl2_crossed_hom M act (f sl2_s)
     (f (group_mul (special_linear_group integer_ring) sl2_s sl2_t)) sl2_s =
    f sl2_s /\
    sl2_crossed_hom M act (f sl2_s)
     (f (group_mul (special_linear_group integer_ring) sl2_s sl2_t))
     (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
    f (group_mul (special_linear_group integer_ring) sl2_s sl2_t)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[sl2_crossed_hom] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `f:int^2^2->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CROSSED_HOMOMORPHISMS_EQ_GENERATED THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `M:B group#(A->B->B)`; `act:int^2^2->B->B`;
    `{sl2_s,
      group_mul (special_linear_group integer_ring) sl2_s sl2_t}`] THEN
  ASM_REWRITE_TAC[SL2_INTEGER_GENERATED_S_ST; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let SL2_INTEGER_CROSSED_HOMOMORPHISM_NEG = prove
 (`!r (M:B group#(A->B->B)) (act:int^2^2->B->B) f.
        group_module r (special_linear_group integer_ring) M act /\
        f IN crossed_homomorphisms (special_linear_group integer_ring) M act
        ==> f (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
            group_mul (FST M) (f sl2_s) (act sl2_s (f sl2_s)) /\
            f (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
            group_mul (FST M)
             (f (group_mul (special_linear_group integer_ring) sl2_s sl2_t))
             (group_mul (FST M)
               (act (group_mul (special_linear_group integer_ring)
                      sl2_s sl2_t)
                 (f (group_mul (special_linear_group integer_ring)
                      sl2_s sl2_t)))
               (act (group_mul (special_linear_group integer_ring)
                      sl2_s sl2_t)
                 (act (group_mul (special_linear_group integer_ring)
                        sl2_s sl2_t)
                   (f (group_mul (special_linear_group integer_ring)
                        sl2_s sl2_t)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  UNDISCH_TAC
   `(f:int^2^2->B) IN
    crossed_homomorphisms (special_linear_group integer_ring)
      (M:B group#(A->B->B)) act` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ss") (LABEL_TAC "uuu")))) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "ss" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "uuu" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REMOVE_THEN "ss" (K ALL_TAC) THEN ASM_SIMP_TAC[GROUP_MUL]]);;

(* ========================================================================= *)
(* THE FUNCTIONS ON THE COSETS OF A SUBGROUP OF THE MODULAR GROUP.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a subgroup gm of SL2(Z) and a module M, sl2_coset_module gm M is the  *)
(* module of the functions on SL2(Z) with values in M that are constant on   *)
(* the cosets gm x, with the action (a f)(x) = f(x a) of SL2(Z). When gm     *)
(* contains -I these are the functions on the cosets of the image of gm in   *)
(* PSL2(Z), and -I acts trivially.                                           *)
(* ------------------------------------------------------------------------- *)

let sl2_coset_module = new_definition
 `sl2_coset_module gm (M:B group#(A->B->B)) =
        group_coinduced (special_linear_group integer_ring) gm M
                        (\y:int^2^2 x:B. x)`;;

let SL2_COSET_MODULE = prove
 (`!r gm (M:B group#(A->B->B)).
        gm subgroup_of special_linear_group integer_ring /\ module r M
        ==> group_module r (special_linear_group integer_ring)
              (sl2_coset_module gm M)
              (group_coinduced_action (special_linear_group integer_ring)) /\
            (!f. f IN group_carrier(FST(sl2_coset_module gm M)) <=>
                 EXTENSIONAL
                  (group_carrier(special_linear_group integer_ring)) f /\
                 (!x. x IN group_carrier(special_linear_group integer_ring)
                      ==> f x IN group_carrier(FST M)) /\
                 (!y x. y IN gm /\
                        x IN group_carrier(special_linear_group integer_ring)
                        ==> f(group_mul (special_linear_group integer_ring)
                                y x) = f x)) /\
            group_id(FST(sl2_coset_module gm M)) =
            RESTRICTION (group_carrier(special_linear_group integer_ring))
                        (\x. group_id(FST M)) /\
            group_inv(FST(sl2_coset_module gm M)) =
            (\f. RESTRICTION
                  (group_carrier(special_linear_group integer_ring))
                  (\x. group_inv (FST M) (f x))) /\
            group_mul(FST(sl2_coset_module gm M)) =
            (\f f'. RESTRICTION
                     (group_carrier(special_linear_group integer_ring))
                     (\x. group_mul (FST M) (f x) (f' x))) /\
            SND(sl2_coset_module gm M) =
            (\a f. RESTRICTION
                    (group_carrier(special_linear_group integer_ring))
                    (\x. SND M a (f x)))`,
  REWRITE_TAC[sl2_coset_module; GROUP_COINDUCED_TRIVIAL_MODULE]);;

let SL2_COSET_ACTION_NEG = prove
 (`!r gm (M:B group#(A->B->B)) f.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        f IN group_carrier(FST(sl2_coset_module gm M))
        ==> group_coinduced_action (special_linear_group integer_ring)
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) f = f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COINDUCED_ACTION_CENTRAL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`] THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module; SL2_INTEGER_NEG_CENTRAL]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A3: the norm kernels of S and of U = S T on the coset functions,    *)
(* for a module without elements of order 2, respectively 3.                 *)
(* ------------------------------------------------------------------------- *)

let SL2_COSET_NORM_KERNEL_S = prove
 (`!r gm (M:B group#(A->B->B)) a.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v v = group_id(FST M)
             ==> v = group_id(FST M)) /\
        a IN group_carrier(FST(sl2_coset_module gm M)) /\
        group_mul (FST(sl2_coset_module gm M)) a
          (group_coinduced_action (special_linear_group integer_ring)
             sl2_s a) =
        group_id(FST(sl2_coset_module gm M))
        ==> ?b. b IN group_carrier(FST(sl2_coset_module gm M)) /\
                a = group_mul (FST(sl2_coset_module gm M))
                      (group_coinduced_action
                         (special_linear_group integer_ring) sl2_s b)
                      (group_inv (FST(sl2_coset_module gm M)) b)`,
  REWRITE_TAC[sl2_coset_module] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_COINDUCED_NORM_KERNEL_2_TORSION_FREE THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[SL2_S_ST_PRODUCTS] THEN
  MESON_TAC[SL2_INTEGER_NEG_CENTRAL]);;

let SL2_COSET_NORM_KERNEL_ST = prove
 (`!r gm (M:B group#(A->B->B)) a.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v (group_mul (FST M) v v) = group_id(FST M)
             ==> v = group_id(FST M)) /\
        a IN group_carrier(FST(sl2_coset_module gm M)) /\
        group_mul (FST(sl2_coset_module gm M)) a
         (group_mul (FST(sl2_coset_module gm M))
           (group_coinduced_action (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t) a)
           (group_coinduced_action (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
             (group_coinduced_action (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
               a))) =
        group_id(FST(sl2_coset_module gm M))
        ==> ?b. b IN group_carrier(FST(sl2_coset_module gm M)) /\
                a = group_mul (FST(sl2_coset_module gm M))
                      (group_coinduced_action
                         (special_linear_group integer_ring)
                         (group_mul (special_linear_group integer_ring)
                            sl2_s sl2_t) b)
                      (group_inv (FST(sl2_coset_module gm M)) b)`,
  REWRITE_TAC[sl2_coset_module] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_COINDUCED_NORM_KERNEL_3_TORSION_FREE THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[SL2_S_ST_PRODUCTS] THEN
  MESON_TAC[SL2_INTEGER_NEG_CENTRAL]);;

let SL2_COSET_ACTION_S_ST = prove
 (`!r gm (M:B group#(A->B->B)) f.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        f IN group_carrier(FST(sl2_coset_module gm M))
        ==> group_coinduced_action (special_linear_group integer_ring) sl2_s
             (group_coinduced_action (special_linear_group integer_ring)
                sl2_s f) = f /\
            group_coinduced_action (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
             (group_coinduced_action (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
               (group_coinduced_action (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                 f)) = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `f:int^2^2->B`] SL2_COSET_ACTION_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  ABBREV_TAC `G:(int^2^2)group = special_linear_group integer_ring` THEN
  ABBREV_TAC `u = group_mul G sl2_s sl2_t` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ss") (LABEL_TAC "uuu")))) THEN
  FIRST_ASSUM(LABEL_TAC "wm" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o MATCH_MP GROUP_MODULE_ACTION) THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_coinduced_action G (group_mul G sl2_s sl2_s)
        (f:int^2^2->B)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN REMOVE_THEN "wm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "ss" SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    TRANS_TAC EQ_TRANS
     `group_coinduced_action G (group_mul G u (group_mul G u u))
        (f:int^2^2->B)` THEN
    CONJ_TAC THENL
     [REMOVE_THEN "uuu" (K ALL_TAC) THEN REMOVE_THEN "wm" (fun th ->
        ASM_SIMP_TAC[th; GROUP_MUL]);
      REMOVE_THEN "uuu" SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A4 (the presentation). For a coset function w let z_w =             *)
(* sl2_coset_cocycle gm M w be the crossed homomorphism of SL2(Z) in the     *)
(* coset functions with z_w(S) = 0 and z_w(U) = U w - w (U = S T), and       *)
(* u_w = sl2_coset_hom gm M w the homomorphism x |-> z_w x 1 of gm into M    *)
(* (Shapiro). Then w |-> u_w is linear with kernel W^S + W^U, and it is      *)
(* onto the homomorphisms gm -> M when M has no elements of order 2 or 3.    *)
(* ------------------------------------------------------------------------- *)

let sl2_coset_cocycle = new_definition
 `sl2_coset_cocycle gm (M:B group#(A->B->B)) (w:int^2^2->B) =
        sl2_crossed_hom (sl2_coset_module gm M)
         (group_coinduced_action (special_linear_group integer_ring))
         (group_id(FST(sl2_coset_module gm M)))
         (group_mul (FST(sl2_coset_module gm M))
            (group_coinduced_action (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring) sl2_s sl2_t) w)
            (group_inv (FST(sl2_coset_module gm M)) w))`;;

let sl2_coset_hom = new_definition
 `sl2_coset_hom gm (M:B group#(A->B->B)) (w:int^2^2->B) =
        RESTRICTION gm
         (\x. sl2_coset_cocycle gm M w x
                (group_id(special_linear_group integer_ring)))`;;

let SL2_COSET_COCYCLE = prove
 (`!r gm (M:B group#(A->B->B)) w.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        w IN group_carrier(FST(sl2_coset_module gm M))
        ==> sl2_coset_cocycle gm M w IN
            crossed_homomorphisms (special_linear_group integer_ring)
             (sl2_coset_module gm M)
             (group_coinduced_action (special_linear_group integer_ring)) /\
            sl2_coset_cocycle gm M w sl2_s =
            group_id(FST(sl2_coset_module gm M)) /\
            sl2_coset_cocycle gm M w
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
            group_mul (FST(sl2_coset_module gm M))
              (group_coinduced_action (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                 w)
              (group_inv (FST(sl2_coset_module gm M)) w) /\
            sl2_coset_cocycle gm M w (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
            group_id(FST(sl2_coset_module gm M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B))))
        ==> group_coinduced_action (special_linear_group integer_ring)
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x = x`
  (LABEL_TAC "neg") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SL2_COSET_ACTION_NEG THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "w0") (K ALL_TAC)))))))) THEN
  STRIP_ASSUME_TAC SL2_S_ST_PRODUCTS THEN
  ASSUME_TAC(CONJUNCT1 SL2_INTEGER_NEG_CENTRAL) THEN
  ABBREV_TAC
   `b = group_mul (FST(sl2_coset_module gm M))
          (group_coinduced_action (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring) sl2_s sl2_t) w)
          (group_inv (FST(sl2_coset_module gm (M:B group#(A->B->B)))) w)`
  THEN
  SUBGOAL_THEN
   `b IN group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `sl2_coset_module gm (M:B group#(A->B->B))`;
    `group_coinduced_action (special_linear_group integer_ring):
     int^2^2->(int^2^2->B)->(int^2^2->B)`]
   PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET; principal_crossed_homomorphisms;
                  FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `w:int^2^2->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    SL2_INTEGER_CROSSED_HOMOMORPHISM_NEG) o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_module")) (concl th))) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP th)) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL_RINV] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  REWRITE_TAC[sl2_coset_cocycle] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sl2_coset_module gm (M:B group#(A->B->B))`;
    `group_coinduced_action (special_linear_group integer_ring):
     int^2^2->(int^2^2->B)->(int^2^2->B)`;
    `group_id(FST(sl2_coset_module gm (M:B group#(A->B->B))))`;
    `b:int^2^2->B`] SL2_CROSSED_HOM) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    SL2_INTEGER_CROSSED_HOMOMORPHISM_NEG) o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_module")) (concl th))) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP th o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "sl2_crossed_hom")) (concl th)))) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]);;

let SL2_COSET_COCYCLE_UNIQUE = prove
 (`!r gm (M:B group#(A->B->B)) w z.
        gm subgroup_of special_linear_group integer_ring /\ module r M /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm M)
              (group_coinduced_action (special_linear_group integer_ring)) /\
        z sl2_s = group_id(FST(sl2_coset_module gm M)) /\
        z (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
        group_mul (FST(sl2_coset_module gm M))
          (group_coinduced_action (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t) w)
          (group_inv (FST(sl2_coset_module gm M)) w)
        ==> sl2_coset_cocycle gm M w = z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sl2_coset_cocycle] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SL2_CROSSED_HOM_UNIQUE THEN EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[SL2_COSET_MODULE]);;

let SL2_COSET_HOM = prove
 (`!r gm (M:B group#(A->B->B)) w.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        w IN group_carrier(FST(sl2_coset_module gm M))
        ==> sl2_coset_hom gm M w IN
            crossed_homomorphisms
             (subgroup_generated (special_linear_group integer_ring) gm)
             M (\y:int^2^2 x:B. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sl2_coset_hom] THEN
  MATCH_MP_TAC GROUP_SHAPIRO_CROSSED_HOMOMORPHISM THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module; ETA_AX] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `w:int^2^2->B`] SL2_COSET_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let SL2_COSET_COCYCLE_LINEAR = prove
 (`!r gm (M:B group#(A->B->B)).
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M
        ==> (!w w'. w IN group_carrier(FST(sl2_coset_module gm M)) /\
                    w' IN group_carrier(FST(sl2_coset_module gm M))
                    ==> sl2_coset_cocycle gm M
                          (group_mul (FST(sl2_coset_module gm M)) w w') =
                        RESTRICTION
                         (group_carrier(special_linear_group integer_ring))
                         (\x. group_mul (FST(sl2_coset_module gm M))
                                (sl2_coset_cocycle gm M w x)
                                (sl2_coset_cocycle gm M w' x))) /\
            (!a w. a IN ring_carrier r /\
                   w IN group_carrier(FST(sl2_coset_module gm M))
                   ==> sl2_coset_cocycle gm M
                         (SND(sl2_coset_module gm M) a w) =
                       RESTRICTION
                        (group_carrier(special_linear_group integer_ring))
                        (\x. SND(sl2_coset_module gm M) a
                               (sl2_coset_cocycle gm M w x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_POINTWISE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pm")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ps"))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "wa") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "wsc")))))))) THEN
  STRIP_ASSUME_TAC SL2_S_ST_PRODUCTS THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:int^2^2->B`; `w':int^2^2->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SL2_COSET_COCYCLE_UNIQUE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                   `w:int^2^2->B`] SL2_COSET_COCYCLE) THEN
    MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                   `w':int^2^2->B`] SL2_COSET_COCYCLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    CONJ_TAC THENL
     [USE_THEN "pm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_MUL_LID] THEN
    SUBGOAL_THEN
     `group_coinduced_action (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
        (w:int^2^2->B) IN
      group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
      group_coinduced_action (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
        (w':int^2^2->B) IN
      group_carrier(FST(sl2_coset_module gm M))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABELIAN_GROUP_WORD_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `w:int^2^2->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SL2_COSET_COCYCLE_UNIQUE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                   `w:int^2^2->B`] SL2_COSET_COCYCLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    MAP_EVERY (fun th -> MP_TAC(ISPECL
     [`r:A ring`; `FST(sl2_coset_module gm (M:B group#(A->B->B)))`;
      `SND(sl2_coset_module gm (M:B group#(A->B->B)))`] th))
     [MODULE_SMUL_ID; MODULE_SMUL_MUL; MODULE_SMUL_INV; MODULE_SMUL] THEN
    ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "ps" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV; GROUP_MUL]]);;

let SL2_COSET_HOM_LINEAR = prove
 (`!r gm (M:B group#(A->B->B)).
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M
        ==> module_homomorphism r
             (sl2_coset_module gm M,product_module gm (\x:int^2^2. M))
             (sl2_coset_hom gm M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_COCYCLE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "la") (LABEL_TAC "ls")) THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "mw") (LABEL_TAC "sw")))))) THEN
  SUBGOAL_THEN
   `!x:int^2^2. x IN gm
                ==> x IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASSUME_TAC(ISPEC `special_linear_group integer_ring:(int^2^2)group`
    GROUP_ID) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; product_module; FST; SND; PRODUCT_GROUP;
              IN_CARTESIAN_PRODUCT] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                   `w:int^2^2->B`] SL2_COSET_HOM) THEN
    ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[IN] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`w:int^2^2->B`; `w':int^2^2->B`] THEN STRIP_TAC THEN
    REMOVE_THEN "sw" (K ALL_TAC) THEN REMOVE_THEN "mw" (fun mw ->
      GEN_REWRITE_TAC LAND_CONV [sl2_coset_hom] THEN
      USE_THEN "la" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[sl2_coset_hom; mw] THEN ASM_SIMP_TAC[RESTRICTION]);
    MAP_EVERY X_GEN_TAC [`a:A`; `w:int^2^2->B`] THEN STRIP_TAC THEN
    REMOVE_THEN "mw" (K ALL_TAC) THEN REMOVE_THEN "sw" (fun sw ->
      GEN_REWRITE_TAC LAND_CONV [sl2_coset_hom] THEN
      USE_THEN "ls" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[sl2_coset_hom; sw] THEN ASM_SIMP_TAC[RESTRICTION])]);;

let SL2_COSET_HOM_OF_COCYCLE = prove
 (`!r gm (M:B group#(A->B->B)) w v z.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        w IN group_carrier(FST(sl2_coset_module gm M)) /\
        v IN group_carrier(FST(sl2_coset_module gm M)) /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm M)
              (group_coinduced_action (special_linear_group integer_ring)) /\
        z sl2_s =
        group_mul (FST(sl2_coset_module gm M))
          (group_coinduced_action (special_linear_group integer_ring)
             sl2_s v)
          (group_inv (FST(sl2_coset_module gm M)) v) /\
        z (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
        group_mul (FST(sl2_coset_module gm M))
         (group_mul (FST(sl2_coset_module gm M))
           (group_coinduced_action (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) sl2_s sl2_t) w)
           (group_inv (FST(sl2_coset_module gm M)) w))
         (group_mul (FST(sl2_coset_module gm M))
           (group_coinduced_action (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) sl2_s sl2_t) v)
           (group_inv (FST(sl2_coset_module gm M)) v))
        ==> RESTRICTION gm
              (\x. z x (group_id(special_linear_group integer_ring))) =
            sl2_coset_hom gm M w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(LABEL_TAC "pm" o CONJUNCT1 o
    MATCH_MP CROSSED_HOMOMORPHISMS_POINTWISE) THEN
  FIRST_ASSUM(LABEL_TAC "wc" o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  STRIP_ASSUME_TAC SL2_S_ST_PRODUCTS THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `w:int^2^2->B`] SL2_COSET_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  ABBREV_TAC
   `dv = RESTRICTION (group_carrier(special_linear_group integer_ring))
          (\x. group_mul (FST(sl2_coset_module gm M))
                (group_coinduced_action (special_linear_group integer_ring)
                   x (v:int^2^2->B))
                (group_inv (FST(sl2_coset_module gm (M:B group#(A->B->B))))
                           v))` THEN
  SUBGOAL_THEN
   `(dv:int^2^2->int^2^2->B) IN
    principal_crossed_homomorphisms (special_linear_group integer_ring)
      (sl2_coset_module gm (M:B group#(A->B->B)))
      (group_coinduced_action (special_linear_group integer_ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
    EXISTS_TAC `v:int^2^2->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(dv:int^2^2->int^2^2->B) IN
    crossed_homomorphisms (special_linear_group integer_ring)
      (sl2_coset_module gm (M:B group#(A->B->B)))
      (group_coinduced_action (special_linear_group integer_ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `sl2_coset_module gm (M:B group#(A->B->B))`;
      `group_coinduced_action (special_linear_group integer_ring):
       int^2^2->(int^2^2->B)->(int^2^2->B)`]
     PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z = RESTRICTION (group_carrier(special_linear_group integer_ring))
         (\x. group_mul (FST(sl2_coset_module gm (M:B group#(A->B->B))))
                (sl2_coset_cocycle gm M w x)
                ((dv:int^2^2->int^2^2->B) x))`
  SUBST1_TAC THENL
   [W(fun (_,gl) -> MP_TAC(ISPECL
     [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `sl2_coset_module gm (M:B group#(A->B->B))`;
      `group_coinduced_action (special_linear_group integer_ring):
       int^2^2->(int^2^2->B)->(int^2^2->B)`;
      `{sl2_s,
        group_mul (special_linear_group integer_ring) sl2_s sl2_t}`;
      lhand gl; rand gl] CROSSED_HOMOMORPHISMS_EQ_GENERATED)) THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> q) ==> q`) THEN
    ASM_REWRITE_TAC[SL2_INTEGER_GENERATED_S_ST] THEN CONJ_TAC THENL
     [USE_THEN "pm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coinduced_action (special_linear_group integer_ring) sl2_s
        (v:int^2^2->B) IN
      group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
      group_inv (FST(sl2_coset_module gm M)) v IN
      group_carrier(FST(sl2_coset_module gm M))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN X_GEN_TAC `x:int^2^2` THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN EXPAND_TAC "dv" THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL_LID; GROUP_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[sl2_coset_hom; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    group_id(special_linear_group integer_ring):int^2^2 IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN
    ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
    `dv:int^2^2->int^2^2->B`] GROUP_SHAPIRO_CROSSED_PRINCIPAL) THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module] THEN
  DISCH_THEN(MP_TAC o SPEC `x:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
    `sl2_coset_cocycle gm (M:B group#(A->B->B)) w`]
   IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x:int^2^2`; `group_id(special_linear_group integer_ring):int^2^2`] o
   CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[CONJUNCT1(funpow 4 CONJUNCT2 (MATCH_MP SL2_COSET_MODULE
   (CONJ (ASSUME `(gm:int^2^2->bool) subgroup_of
                  special_linear_group integer_ring`)
         (ASSUME `module r (M:B group#(A->B->B))`))))] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL_RID]);;

let SL2_COSET_HOM_EQ_ID = prove
 (`!r gm (M:B group#(A->B->B)) w.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        w IN group_carrier(FST(sl2_coset_module gm M))
        ==> (sl2_coset_hom gm M w = RESTRICTION gm (\x. group_id(FST M)) <=>
             ?w1 w2.
                w1 IN group_carrier(FST(sl2_coset_module gm M)) /\
                w2 IN group_carrier(FST(sl2_coset_module gm M)) /\
                group_coinduced_action (special_linear_group integer_ring)
                  sl2_s w1 = w1 /\
                group_coinduced_action (special_linear_group integer_ring)
                  (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                  w2 = w2 /\
                w = group_mul (FST(sl2_coset_module gm M)) w1 w2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "wa") (CONJUNCTS_THEN2 (LABEL_TAC "wi")
       (K ALL_TAC))))))) THEN
  STRIP_ASSUME_TAC SL2_S_ST_PRODUCTS THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `w:int^2^2->B`] SL2_COSET_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zs")
   (CONJUNCTS_THEN2 (LABEL_TAC "zu") (K ALL_TAC)))) THEN
  REWRITE_TAC[sl2_coset_hom; RESTRICTION_EXTENSION] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
    `sl2_coset_cocycle gm (M:B group#(A->B->B)) w`]
   GROUP_SHAPIRO_CROSSED_PRINCIPAL) THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `v:int^2^2->B`
     (CONJUNCTS_THEN2 (LABEL_TAC "eq") ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `group_coinduced_action (special_linear_group integer_ring) sl2_s
        (v:int^2^2->B) IN
      group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
      group_coinduced_action (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) sl2_s sl2_t) v IN
      group_carrier(FST(sl2_coset_module gm M)) /\
      group_coinduced_action (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
        (w:int^2^2->B) IN
      group_carrier(FST(sl2_coset_module gm M)) /\
      group_inv (FST(sl2_coset_module gm M)) v IN
      group_carrier(FST(sl2_coset_module gm M)) /\
      group_inv (FST(sl2_coset_module gm M)) w IN
      group_carrier(FST(sl2_coset_module gm M))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    REMOVE_THEN "eq" (fun th ->
      MP_TAC(AP_THM th `sl2_s`) THEN
      MP_TAC(AP_THM th
       `group_mul (special_linear_group integer_ring) sl2_s sl2_t`)) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    DISCH_THEN(LABEL_TAC "eu") THEN DISCH_THEN(LABEL_TAC "es") THEN
    MAP_EVERY EXISTS_TAC
     [`v:int^2^2->B`;
      `group_mul (FST(sl2_coset_module gm M)) w
        (group_inv (FST(sl2_coset_module gm (M:B group#(A->B->B)))) v)`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`FST(sl2_coset_module gm (M:B group#(A->B->B)))`;
        `group_coinduced_action (special_linear_group integer_ring) sl2_s
           (v:int^2^2->B)`; `v:int^2^2->B`] GROUP_DIV_EQ_ID) THEN
      ASM_REWRITE_TAC[group_div] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "es" (ACCEPT_TAC o SYM);
      REMOVE_THEN "es" (K ALL_TAC) THEN REMOVE_THEN "eu" (fun eu ->
        TRANS_TAC EQ_TRANS
         `group_mul (FST(sl2_coset_module gm (M:B group#(A->B->B))))
           (group_mul (FST(sl2_coset_module gm M))
             (group_coinduced_action (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
               (w:int^2^2->B))
             (group_inv (FST(sl2_coset_module gm M)) w))
           (group_mul (FST(sl2_coset_module gm M)) w
             (group_inv (FST(sl2_coset_module gm M))
               (group_coinduced_action (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                 (v:int^2^2->B))))` THEN
        CONJ_TAC THENL
         [ABELIAN_GROUP_WORD_TAC;
          SUBST1_TAC eu THEN ABELIAN_GROUP_WORD_TAC]);
      REMOVE_THEN "es" (K ALL_TAC) THEN REMOVE_THEN "eu" (K ALL_TAC) THEN
      ABELIAN_GROUP_WORD_TAC];
    DISCH_THEN(X_CHOOSE_THEN `w1:int^2^2->B`
     (X_CHOOSE_THEN `w2:int^2^2->B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "s1")
           (CONJUNCTS_THEN2 (LABEL_TAC "u2") (LABEL_TAC "ww"))))))) THEN
    EXISTS_TAC `w1:int^2^2->B` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SL2_COSET_COCYCLE_UNIQUE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
        `sl2_coset_module gm (M:B group#(A->B->B))`;
        `group_coinduced_action (special_linear_group integer_ring):
         int^2^2->(int^2^2->B)->(int^2^2->B)`]
       PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; principal_crossed_homomorphisms;
                      FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coinduced_action (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
        (w1:int^2^2->B) IN
      group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B))))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL_RINV] THEN
    REMOVE_THEN "ww" (K ALL_TAC) THEN ABELIAN_GROUP_WORD_TAC]);;

let SL2_COSET_COCYCLE_COHOMOLOGOUS = prove
 (`!r gm (M:B group#(A->B->B)) z.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v v = group_id(FST M)
             ==> v = group_id(FST M)) /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v (group_mul (FST M) v v) = group_id(FST M)
             ==> v = group_id(FST M)) /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm M)
              (group_coinduced_action (special_linear_group integer_ring))
        ==> ?w v. w IN group_carrier(FST(sl2_coset_module gm M)) /\
                  v IN group_carrier(FST(sl2_coset_module gm M)) /\
                  !x. x IN group_carrier(special_linear_group integer_ring)
                      ==> z x =
                          group_mul (FST(sl2_coset_module gm M))
                           (sl2_coset_cocycle gm M w x)
                           (group_mul (FST(sl2_coset_module gm M))
                             (group_coinduced_action
                                (special_linear_group integer_ring) x v)
                             (group_inv (FST(sl2_coset_module gm M)) v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tf2")
     (CONJUNCTS_THEN2 (LABEL_TAC "tf3") ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_POINTWISE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pm")
   (CONJUNCTS_THEN2 (LABEL_TAC "pi") (K ALL_TAC))) THEN
  FIRST_ASSUM(LABEL_TAC "wc" o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  STRIP_ASSUME_TAC SL2_S_ST_PRODUCTS THEN
  MP_TAC SL2_INTEGER_NEG_CENTRAL THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(special_linear_group integer_ring)
         ==> (z:int^2^2->int^2^2->B) x IN
             group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B))))) /\
    (!x y. x IN group_carrier(special_linear_group integer_ring) /\
           y IN group_carrier(special_linear_group integer_ring)
           ==> z (group_mul (special_linear_group integer_ring) x y) =
               group_mul (FST(sl2_coset_module gm M)) (z x)
                (group_coinduced_action (special_linear_group integer_ring)
                   x (z y)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "zv") (LABEL_TAC "zr")) THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "crossed_homomorphisms")) (concl th) &&
      not(is_forall(concl th)))) THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:int^2^2->int^2^2->B) (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
    group_id(FST(sl2_coset_module gm (M:B group#(A->B->B))))`
  (LABEL_TAC "zn") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
      `(z:int^2^2->int^2^2->B) (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))`]
     GROUP_COINDUCED_TORSION_FREE_2) THEN
    REWRITE_TAC[GSYM sl2_coset_module] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [USE_THEN "zv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "zr" (MP_TAC o SPECL
     [`ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`;
      `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `sl2_coset_module gm (M:B group#(A->B->B))`;
      `group_coinduced_action (special_linear_group integer_ring):
       int^2^2->(int^2^2->B)->(int^2^2->B)`;
      `z:int^2^2->int^2^2->B`] CROSSED_HOMOMORPHISM_ID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
      `(z:int^2^2->int^2^2->B) (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))`]
     SL2_COSET_ACTION_NEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN group_carrier(FST(sl2_coset_module gm M)) /\
         group_mul (FST(sl2_coset_module gm M)) a
           (group_coinduced_action (special_linear_group integer_ring)
              sl2_s a) =
         group_id(FST(sl2_coset_module gm M))
         ==> ?b. b IN group_carrier(FST(sl2_coset_module gm M)) /\
                 a = group_mul (FST(sl2_coset_module gm M))
                       (group_coinduced_action
                          (special_linear_group integer_ring) sl2_s b)
                       (group_inv (FST(sl2_coset_module gm M)) b)) /\
    (!a. a IN group_carrier(FST(sl2_coset_module gm M)) /\
         group_mul (FST(sl2_coset_module gm M)) a
          (group_mul (FST(sl2_coset_module gm M))
            (group_coinduced_action (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) sl2_s sl2_t) a)
            (group_coinduced_action (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
              (group_coinduced_action (special_linear_group integer_ring)
                (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                a))) =
         group_id(FST(sl2_coset_module gm M))
         ==> ?b. b IN group_carrier(FST(sl2_coset_module gm M)) /\
                 (a:int^2^2->B) =
                 group_mul (FST(sl2_coset_module gm M))
                   (group_coinduced_action
                      (special_linear_group integer_ring)
                      (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t) b)
                   (group_inv (FST(sl2_coset_module gm
                      (M:B group#(A->B->B)))) b))`
  (CONJUNCTS_THEN2 (LABEL_TAC "k2") (LABEL_TAC "k3")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SL2_COSET_NORM_KERNEL_S;
      MATCH_MP_TAC SL2_COSET_NORM_KERNEL_ST] THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "tf2" (K ALL_TAC) THEN REMOVE_THEN "tf3" (K ALL_TAC)] THEN
  USE_THEN "k2" (MP_TAC o SPEC `(z:int^2^2->int^2^2->B) sl2_s`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "zv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "zr" (MP_TAC o SPECL [`sl2_s`; `sl2_s`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int^2^2->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zsv"))) THEN
  ABBREV_TAC
   `dv = RESTRICTION (group_carrier(special_linear_group integer_ring))
          (\x. group_mul (FST(sl2_coset_module gm M))
                (group_coinduced_action (special_linear_group integer_ring)
                   x (v:int^2^2->B))
                (group_inv (FST(sl2_coset_module gm (M:B group#(A->B->B))))
                           v))` THEN
  SUBGOAL_THEN
   `(dv:int^2^2->int^2^2->B) IN
    crossed_homomorphisms (special_linear_group integer_ring)
      (sl2_coset_module gm (M:B group#(A->B->B)))
      (group_coinduced_action (special_linear_group integer_ring)) /\
    (!x. x IN group_carrier(special_linear_group integer_ring)
         ==> dv x =
             group_mul (FST(sl2_coset_module gm M))
              (group_coinduced_action (special_linear_group integer_ring)
                 x v)
              (group_inv (FST(sl2_coset_module gm M)) v))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dvx")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
        `sl2_coset_module gm (M:B group#(A->B->B))`;
        `group_coinduced_action (special_linear_group integer_ring):
         int^2^2->(int^2^2->B)->(int^2^2->B)`]
       PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; principal_crossed_homomorphisms;
                      FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `v:int^2^2->B`) THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "dv" THEN SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  ABBREV_TAC
   `z1 = RESTRICTION (group_carrier(special_linear_group integer_ring))
          (\x. group_mul (FST(sl2_coset_module gm (M:B group#(A->B->B))))
                ((z:int^2^2->int^2^2->B) x)
                (RESTRICTION
                  (group_carrier(special_linear_group integer_ring))
                  (\x. group_inv (FST(sl2_coset_module gm M))
                         ((dv:int^2^2->int^2^2->B) x)) x))` THEN
  SUBGOAL_THEN
   `(z1:int^2^2->int^2^2->B) IN
    crossed_homomorphisms (special_linear_group integer_ring)
      (sl2_coset_module gm (M:B group#(A->B->B)))
      (group_coinduced_action (special_linear_group integer_ring)) /\
    (!x. x IN group_carrier(special_linear_group integer_ring)
         ==> z1 x =
             group_mul (FST(sl2_coset_module gm M)) (z x)
              (group_inv (FST(sl2_coset_module gm M)) (dv x)))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z1x")) THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "z1" THEN USE_THEN "pm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ETA_AX] THEN USE_THEN "pi" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ETA_AX];
      EXPAND_TAC "z1" THEN SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
    `v:int^2^2->B`] SL2_COSET_ACTION_NEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(z:int^2^2->int^2^2->B) sl2_s IN
    group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
    (z1:int^2^2->int^2^2->B)
      (group_mul (special_linear_group integer_ring) sl2_s sl2_t) IN
    group_carrier(FST(sl2_coset_module gm M)) /\
    group_inv (FST(sl2_coset_module gm M)) (v:int^2^2->B) IN
    group_carrier(FST(sl2_coset_module gm M)) /\
    group_id(FST(sl2_coset_module gm M)) IN
    group_carrier(FST(sl2_coset_module gm M))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_ID] THEN
    UNDISCH_TAC
     `(z1:int^2^2->int^2^2->B) IN
      crossed_homomorphisms (special_linear_group integer_ring)
        (sl2_coset_module gm (M:B group#(A->B->B)))
        (group_coinduced_action (special_linear_group integer_ring))` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z1:int^2^2->int^2^2->B) sl2_s =
    group_id(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
    z1 (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
    group_id(FST(sl2_coset_module gm M))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sl2_coset_module gm (M:B group#(A->B->B))`;
    `group_coinduced_action (special_linear_group integer_ring):
     int^2^2->(int^2^2->B)->(int^2^2->B)`;
    `z1:int^2^2->int^2^2->B`] SL2_INTEGER_CROSSED_HOMOMORPHISM_NEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  USE_THEN "k3" (MP_TAC o SPEC
   `(z1:int^2^2->int^2^2->B)
      (group_mul (special_linear_group integer_ring) sl2_s sl2_t)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z1u"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
    `w:int^2^2->B`; `z1:int^2^2->int^2^2->B`]
   SL2_COSET_COCYCLE_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "z1u" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "zw")] THEN
  MAP_EVERY EXISTS_TAC [`w:int^2^2->B`; `v:int^2^2->B`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(z:int^2^2->int^2^2->B) x IN
    group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
    group_coinduced_action (special_linear_group integer_ring) x
      (v:int^2^2->B) IN
    group_carrier(FST(sl2_coset_module gm M))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ABELIAN_GROUP_WORD_TAC);;

let SL2_COSET_HOM_SURJECTIVE = prove
 (`!r gm (M:B group#(A->B->B)) f.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v v = group_id(FST M)
             ==> v = group_id(FST M)) /\
        (!v. v IN group_carrier(FST M) /\
             group_mul (FST M) v (group_mul (FST M) v v) = group_id(FST M)
             ==> v = group_id(FST M)) /\
        f IN crossed_homomorphisms
              (subgroup_generated (special_linear_group integer_ring) gm)
              M (\y:int^2^2 x:B. x)
        ==> ?w. w IN group_carrier(FST(sl2_coset_module gm M)) /\
                sl2_coset_hom gm M w = f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tf2")
     (CONJUNCTS_THEN2 (LABEL_TAC "tf3") ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `M:B group#(A->B->B)`; `f:int^2^2->B`]
   GROUP_SHAPIRO_CROSSED_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM sl2_coset_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int^2^2->int^2^2->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
    `z:int^2^2->int^2^2->B`] SL2_COSET_COCYCLE_COHOMOLOGOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "tf2" (K ALL_TAC) THEN REMOVE_THEN "tf3" (K ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->B` (X_CHOOSE_THEN `v:int^2^2->B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zf"))))) THEN
  EXISTS_TAC `w:int^2^2->B` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SL2_COSET_HOM_OF_COCYCLE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `v:int^2^2->B`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `w:int^2^2->B`] SL2_COSET_COCYCLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(LABEL_TAC "wc" o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  STRIP_ASSUME_TAC SL2_S_ST_PRODUCTS THEN
  REMOVE_THEN "zf" (fun th ->
    MP_TAC(SPEC `sl2_s` th) THEN
    MP_TAC(SPEC
     `group_mul (special_linear_group integer_ring) sl2_s sl2_t` th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Lemma A5 (restriction and transfer). For gm' inside gm the coset          *)
(* functions of gm are coset functions of gm', with the same cocycle, and    *)
(* u_w for gm' is the restriction of u_w for gm; the pushforward of a coset  *)
(* function w of gm' has the pushed-forward cocycle, and its homomorphism    *)
(* is the transfer of u_w from gm' to gm.                                    *)
(* ------------------------------------------------------------------------- *)

let SL2_COSET_HOM_RESTRICTION = prove
 (`!r gm gm' (M:B group#(A->B->B)) w.
        gm subgroup_of special_linear_group integer_ring /\
        gm' subgroup_of special_linear_group integer_ring /\
        gm' SUBSET gm /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm' /\ module r M /\
        w IN group_carrier(FST(sl2_coset_module gm M))
        ==> w IN group_carrier(FST(sl2_coset_module gm' M)) /\
            sl2_coset_cocycle gm' M w = sl2_coset_cocycle gm M w /\
            sl2_coset_hom gm' M w = RESTRICTION gm' (sl2_coset_hom gm M w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:int^2^2. x IN gm' ==> x IN gm) /\
    ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2 IN gm`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `gm':int^2^2->bool`; `M:B group#(A->B->B)`]
   GROUP_COINDUCED_MONO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM sl2_coset_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "eid") (CONJUNCTS_THEN2 (LABEL_TAC "einv")
     (CONJUNCTS_THEN2 (LABEL_TAC "emul") (LABEL_TAC "ech"))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `w:int^2^2->B`] SL2_COSET_COCYCLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc")
   (CONJUNCTS_THEN2 (LABEL_TAC "zs")
     (CONJUNCTS_THEN2 (LABEL_TAC "zu") (K ALL_TAC)))) THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SL2_COSET_COCYCLE_UNIQUE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ech" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[sl2_coset_hom] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

the_interface := manin_symbols_saved_interface;;
type_invention_error := manin_symbols_saved_tie;;
