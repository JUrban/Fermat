(* ========================================================================= *)
(* Cocycles of the Galois group of an algebraic closure of Q and the inertia *)
(* groups of its valuations: homomorphisms and flat cocycles on the inertia  *)
(* groups, and the general lemmas that the step statement of the count in    *)
(* cocycles (FLT/mg_selmer_pair_steps.ml) uses.                              *)
(*                                                                           *)
(* k is an algebraically closed field of characteristic 0 that is Galois     *)
(* over its prime field, G = galois_group (subfield_generated k {},k) I, and *)
(* a cocycle c of G in a G-module U (group_action_cocycles G U act) has the  *)
(* extension module prod_group U (integer_mod_group n) with the action       *)
(* cocycle_extension_action U act c; c is flat for the modulus n when that   *)
(* module is a flat Galois module over Z localized at q (selmer_flat_        *)
(* cocycles). The definitions are those of FLT/mg_selmer_pair.ml and of      *)
(* FLT/mg_selmer_pair_flat.ml.                                               *)
(*                                                                           *)
(* A monomorphism of a group of order 2 into itself is the identity, so an   *)
(* action by homomorphisms on such a group is trivial; under the trivial     *)
(* action a cocycle is a homomorphism and every coboundary is trivial; a     *)
(* cocycle with all values 1 is the trivial cocycle; a power of a number     *)
(* that is at least 2; the inertia group lies in the Galois group.           *)
(*                                                                           *)
(* The main statements:                                                      *)
(*  GALOIS_REP_TRIVIAL_ON_INERTIA_AT_ONE_PLACE: a homomorphism of G that is  *)
(*   trivial on the inertia group of one valuation over a prime r is trivial *)
(*   on the inertia group of every valuation over r (the valuations over r   *)
(*   are conjugate: GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE of FLT/galrep.ml      *)
(*   with the definition of galois_rep_unramified_at written out).           *)
(*  SELMER_FLAT_COCYCLE_TRIVIAL_ON_INERTIA: q odd, a in the inertia group of *)
(*   a valuation over q. If c is flat for a modulus n >= 2, the value c a    *)
(*   has q-power order and is fixed by that inertia group, then c a = 1: the *)
(*   element (c a,0) of the extension module is the displacement of (1,1)    *)
(*   under a, it is fixed by the inertia group and has q-power order, so it  *)
(*   is trivial by FLAT_GALOIS_MODULE_INERTIA_FIXED_DISPLACEMENT (FLT/       *)
(*   ml_p_flatconn.ml: a finite flat group scheme over Z_(q), q odd, has no  *)
(*   such elements).                                                         *)
(*  SELMER_FLAT_COCYCLE_UNRAMIFIED_ETALE: its case of the trivial action on  *)
(*   a module killed by q^m with the modulus q^m.                            *)
(*  SELMER_FLAT_COCYCLE_FINITE_LEVEL: a flat cocycle is trivial on the       *)
(*   pointwise stabilizer of a finite subset of k (FLAT_GALOIS_MODULE_       *)
(*   FINITE_LEVEL of FLT/finflat.ml at the extension module and its          *)
(*   element (1,1)).                                                         *)
(*  IN_SELMER_PAIR_COCYCLES_TYPED, SELMER_PAIR_COCYCLES_FST_CARD_LE: the     *)
(*   pairs (c,x) with a typed condition on c, and the bound for the number   *)
(*   of the cocycles that occur in pairs by a finite set that holds them.    *)
(*  SELMER_ETALE_COCYCLE_TRIVIAL_AWAY: under the trivial action a cocycle    *)
(*   that is a coboundary on the inertia group of one valuation over p and   *)
(*   trivial on the inertia groups over the primes outside {p,q} is trivial  *)
(*   on the inertia group of every valuation over every prime other than q.  *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

let mg_selmer_pair_inertia_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_flat.ml";;
type_invention_error := false;;
needs "FLT/ml_p_flatconn.ml";;
type_invention_error := true;;

let mg_selmer_pair_inertia_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Groups of order 2.                                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_MONOMORPHISM_ORDER_2_EQ_ID = prove
 (`!(G:A group) f.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 2 /\
        group_monomorphism (G,G) f
        ==> !x. x IN group_carrier G ==> f x = x`,
  REWRITE_TAC[group_monomorphism] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) (group_id G) = group_id G /\ f x IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(x:A = group_id G) /\ ~((f:A->A) x = group_id G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{group_id (G:A group), x, (f:A->A) x}`; `group_carrier (G:A group)`]
   CARD_SUBSET) THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; GROUP_ID] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC);;

let ABELIAN_GROUP_ACTION_ORDER_2_TRIVIAL = prove
 (`!(G:K group) (U:B group) act.
        abelian_group_action G U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = 2
        ==> !a x. a IN group_carrier G /\ x IN group_carrier U
                  ==> act a x = x`,
  REWRITE_TAC[abelian_group_action] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`U:B group`; `(act:K->B->B) a`]
    GROUP_MONOMORPHISM_ORDER_2_EQ_ID) THEN
  ASM_SIMP_TAC[group_monomorphism] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_ACTION_LINV];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A power of a number that is at least 2; the inertia group lies in the     *)
(* Galois group.                                                             *)
(* ------------------------------------------------------------------------- *)

let EXP_GE_2 = prove
 (`!q m. 2 <= q /\ ~(m = 0) ==> 2 <= q EXP m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 <= n <=> ~(n = 0) /\ ~(n = 1)`;
              EXP_EQ_0; EXP_EQ_1] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `2 <= q` THEN ARITH_TAC);;

let IN_INERTIA_GROUP_IMP_GALOIS_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) b Q a.
        a IN group_carrier(inertia_group (k,l) h b Q)
        ==> a IN group_carrier(galois_group (k,l) h)`,
  REWRITE_TAC[inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Cocycles: membership, and the trivial action.                             *)
(* ------------------------------------------------------------------------- *)

let IN_GROUP_ACTION_COCYCLES = prove
 (`!(G:K group) (U:B group) act c.
        c IN group_action_cocycles G U act <=>
        EXTENSIONAL (group_carrier G) c /\
        (!a. a IN group_carrier G ==> c a IN group_carrier U) /\
        (!a h. a IN group_carrier G /\ h IN group_carrier G
               ==> c(group_mul G a h) = group_mul U (c a) (act a (c h)))`,
  REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP;
              IN_CARTESIAN_PRODUCT; GSYM CONJ_ASSOC]);;

let GROUP_ACTION_COCYCLE_HOMOMORPHISM = prove
 (`!(G:K group) (U:B group) act c.
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> act a x = x) /\
        c IN group_action_cocycles G U act
        ==> group_homomorphism (G,U) c`,
  REWRITE_TAC[IN_GROUP_ACTION_COCYCLES; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let GROUP_ACTION_COBOUNDARY_TRIVIAL = prove
 (`!(G:K group) (U:B group) act x a.
        a IN group_carrier G /\ x IN group_carrier U /\ act a x = x
        ==> group_action_coboundary G U act x a = group_id U`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_action_coboundary; RESTRICTION; GROUP_DIV_REFL]);;

let GROUP_ACTION_COCYCLE_EQ_TRIVIAL = prove
 (`!(G:K group) (U:B group) act c.
        c IN group_action_cocycles G U act /\
        (!a. a IN group_carrier G ==> c a = group_id U)
        ==> c = RESTRICTION (group_carrier G) (\a. group_id U)`,
  REWRITE_TAC[IN_GROUP_ACTION_COCYCLES; RESTRICTION_UNIQUE_ALT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The extension module of a cocycle: the action on (1,1) and on (x,0).      *)
(* ------------------------------------------------------------------------- *)

let COCYCLE_EXTENSION_ACTION_ONE = prove
 (`!(U:B group) (act:K->B->B) c a.
        act a (group_id U) = group_id U /\ c a IN group_carrier U
        ==> cocycle_extension_action U act c a (group_id U,&1) = (c a,&1)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[cocycle_extension_action] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_MUL_LID]);;

let COCYCLE_EXTENSION_ACTION_ZERO = prove
 (`!(U:B group) (act:K->B->B) c a x.
        act a x IN group_carrier U
        ==> cocycle_extension_action U act c a (x,&0) = (act a x,&0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cocycle_extension_action; GROUP_ZPOW_0; GROUP_MUL_RID]);;

let COCYCLE_EXTENSION_ACTION_DISPLACEMENT = prove
 (`!(U:B group) (act:K->B->B) c a n.
        2 <= n /\ act a (group_id U) = group_id U /\
        c a IN group_carrier U
        ==> (group_id U,&1) IN
            group_carrier(prod_group U (integer_mod_group n)) /\
            group_div (prod_group U (integer_mod_group n))
              (cocycle_extension_action U act c a (group_id U,&1))
              (group_id U,&1) = (c a,&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < n /\ 1 < n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= n` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1:int) IN group_carrier(integer_mod_group n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_GROUP; IN_ELIM_THM; INT_POS; INT_OF_NUM_LT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS; GROUP_ID]; ALL_TAC] THEN
  ASM_SIMP_TAC[COCYCLE_EXTENSION_ACTION_ONE] THEN
  REWRITE_TAC[group_div; PROD_GROUP; PAIR_EQ] THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_INV_ID; GROUP_MUL_RID] THEN
  REWRITE_TAC[INTEGER_MOD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of the Galois group that is trivial on the inertia group   *)
(* of one valuation over r is trivial on that of every valuation over r.     *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_TRIVIAL_ON_INERTIA_AT_ONE_PLACE = prove
 (`!(k:D ring) r v mm v' mm' (U:B group) c.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime r /\
        valuation_lies_over k (v,mm) r /\ valuation_lies_over k (v',mm') r /\
        group_homomorphism (galois_group (subfield_generated k {},k) I,U) c /\
        (!a. a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> c a = group_id U)
        ==> !a. a IN group_carrier
                      (inertia_group (subfield_generated k {},k) I
                         (subring_generated k v') mm')
                ==> c a = group_id U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:D ring`; `U:B group`; `c:(D->D)->B`; `r:num`; `v:D->bool`;
    `mm:D->bool`] GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE) THEN
  ASM_REWRITE_TAC[galois_rep_unramified_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`v':D->bool`; `mm':D->bool`; `a:D->D`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A flat cocycle at an odd prime q: a value on the inertia group over q     *)
(* that has q-power order and is fixed by that inertia group is trivial.     *)
(* ------------------------------------------------------------------------- *)

let SELMER_FLAT_COCYCLE_TRIVIAL_ON_INERTIA = prove
 (`!(k:D ring) q v mm (U:B group) act c n e a.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime q /\ ~(q = 2) /\ valuation_lies_over k (v,mm) q /\
        2 <= n /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\y. y)
               U act n /\
        a IN group_carrier
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) mm) /\
        c a IN group_carrier U /\
        group_pow U (c a) (q EXP e) = group_id U /\
        act a (group_id U) = group_id U /\
        (!b. b IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> act b (c a) = c a)
        ==> c a = group_id U`,
  REWRITE_TAC[selmer_flat_cocycles; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`U:B group`; `act:(D->D)->B->B`; `c:(D->D)->B`; `a:D->D`; `n:num`]
   COCYCLE_EXTENSION_ACTION_DISPLACEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:D ring`; `q:num`; `v:D->bool`; `mm:D->bool`;
    `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`;
    `e:num`; `((c:(D->D)->B) a,&0:int)`]
   FLAT_GALOIS_MODULE_INERTIA_FIXED_DISPLACEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN
        MP_TAC(ISPEC `integer_mod_group n` GROUP_ID) THEN
        REWRITE_TAC[INTEGER_MOD_GROUP];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC
         [`a:D->D`; `(group_id (U:B group),&1:int)`] THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`U:B group`; `integer_mod_group n`; `(c:(D->D)->B) a`;
        `group_id (integer_mod_group n)`; `q EXP e`]
       GROUP_POW_PROD_GROUP) THEN
      ASM_REWRITE_TAC[GROUP_ID; GROUP_POW_ID; PROD_GROUP] THEN
      REWRITE_TAC[INTEGER_MOD_GROUP];
      X_GEN_TAC `b:D->D` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`U:B group`; `act:(D->D)->B->B`; `c:(D->D)->B`; `b:D->D`;
        `(c:(D->D)->B) a`] COCYCLE_EXTENSION_ACTION_ZERO) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[PROD_GROUP; INTEGER_MOD_GROUP; PAIR_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* A flat cocycle is trivial on the pointwise stabilizer of a finite set.    *)
(* ------------------------------------------------------------------------- *)

let SELMER_FLAT_COCYCLE_FINITE_LEVEL = prove
 (`!(k:D ring) q (U:B group) act c n.
        field k /\ ring_char k = 0 /\ prime q /\ 2 <= n /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\y. y)
               U act n /\
        (!a. a IN group_carrier
                   (galois_group (subfield_generated k {},k) I)
             ==> c a IN group_carrier U /\
                 act a (group_id U) = group_id U)
        ==> ?s. FINITE s /\ s SUBSET ring_carrier k /\
                !a. a IN group_carrier
                          (galois_group (subfield_generated k {},k) I) /\
                    (!y. y IN s ==> a y = y)
                    ==> c a = group_id U`,
  REWRITE_TAC[selmer_flat_cocycles; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated k (rat_localized_at k q):D ring`; `k:D ring`;
    `\y:D. y`; `prod_group (U:B group) (integer_mod_group n)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`]
   FLAT_GALOIS_MODULE_FINITE_LEVEL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION;
               RAT_LOCALIZED_AT_GALOIS_GROUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:D->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:D->D` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:(D->D)->B) a IN group_carrier U /\
    (act:(D->D)->B->B) a (group_id U) = group_id U`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`U:B group`; `act:(D->D)->B->B`; `c:(D->D)->B`; `a:D->D`; `n:num`]
   COCYCLE_EXTENSION_ACTION_DISPLACEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`a:D->D`; `(group_id (U:B group),&1:int)`]) THEN
  ASM_SIMP_TAC[COCYCLE_EXTENSION_ACTION_ONE; PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The pairs (c,x) with a typed condition on c: membership, and a bound for  *)
(* the number of the cocycles that occur in pairs.                           *)
(* ------------------------------------------------------------------------- *)

let IN_SELMER_PAIR_COCYCLES_TYPED = prove
 (`!(G:K group) ip dp (U:B group) act t nr il u0 fl c x.
        (c,x) IN selmer_pair_cocycles G (ip,dp) U act t
                   (selmer_typed_condition (nr,il) U u0 fl) <=>
        c IN group_action_cocycles G U act /\
        (!a. a IN nr ==> c a = group_id U) /\
        (!a. a IN il ==> c a IN u0) /\
        c IN fl /\
        x IN group_carrier U /\
        (!a. a IN ip ==> c a = group_action_coboundary G U act x a) /\
        (!a. a IN dp
             ==> group_div U (c a) (group_action_coboundary G U act x a)
                 IN t)`,
  REWRITE_TAC[selmer_pair_cocycles; IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[selmer_typed_condition; IN_ELIM_THM; GSYM CONJ_ASSOC]);;

let SELMER_PAIR_COCYCLES_FST_CARD_LE = prove
 (`!(G:K group) ip dp (U:B group) act t nr il u0 fl w n.
        (!c x. c IN group_action_cocycles G U act /\
               (!a. a IN nr ==> c a = group_id U) /\
               (!a. a IN il ==> c a IN u0) /\
               c IN fl /\
               x IN group_carrier U /\
               (!a. a IN ip ==> c a = group_action_coboundary G U act x a)
               ==> c IN w)
        ==> FINITE w /\ CARD w <= n
            ==> FINITE(IMAGE FST
                 (selmer_pair_cocycles G (ip,dp) U act t
                   (selmer_typed_condition (nr,il) U u0 fl))) /\
                CARD(IMAGE FST
                 (selmer_pair_cocycles G (ip,dp) U act t
                   (selmer_typed_condition (nr,il) U u0 fl))) <= n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_CARD_LE_SUBSET THEN
  EXISTS_TAC `w:(K->B)->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; FST;
              IN_SELMER_PAIR_COCYCLES_TYPED] THEN
  MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:B` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trivial action: a cocycle that is a coboundary on a subset is trivial *)
(* there.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_COCYCLE_EQ_COBOUNDARY_TRIVIAL = prove
 (`!(G:K group) (U:B group) act c x ip.
        (!a y. a IN group_carrier G /\ y IN group_carrier U
               ==> act a y = y) /\
        ip SUBSET group_carrier G /\ x IN group_carrier U /\
        (!a. a IN ip ==> c a = group_action_coboundary G U act x a)
        ==> !a. a IN ip ==> c a = group_id U`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The trivial action: a cocycle that is a coboundary on the inertia group   *)
(* of one valuation over p and trivial on a set nr that holds the inertia    *)
(* groups over the primes outside {p,q} is trivial on the inertia group of   *)
(* every valuation over every prime other than q.                            *)
(* ------------------------------------------------------------------------- *)

let SELMER_ETALE_COCYCLE_TRIVIAL_AWAY = prove
 (`!(k:D ring) p q vp mp (U:B group) act c x nr.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (vp,mp) p /\
        (!a y. a IN group_carrier
                     (galois_group (subfield_generated k {},k) I) /\
               y IN group_carrier U
               ==> act a y = y) /\
        c IN group_action_cocycles
               (galois_group (subfield_generated k {},k) I) U act /\
        (!r v mm a.
             prime r /\ ~(r = p) /\ ~(r = q) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> a IN nr) /\
        (!a. a IN nr ==> c a = group_id U) /\
        x IN group_carrier U /\
        (!a. a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vp) mp)
             ==> c a = group_action_coboundary
                         (galois_group (subfield_generated k {},k) I)
                         U act x a)
        ==> !r v mm a.
                prime r /\ ~(r = q) /\
                valuation_lies_over k (v,mm) r /\
                a IN group_carrier
                      (inertia_group (subfield_generated k {},k) I
                         (subring_generated k v) mm)
                ==> c a = group_id U`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `r:num = p` THENL
   [UNDISCH_THEN `r:num = p` SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`k:D ring`; `p:num`; `vp:D->bool`; `mp:D->bool`; `v:D->bool`;
      `mm:D->bool`; `U:B group`; `c:(D->D)->B`]
     GALOIS_REP_TRIVIAL_ON_INERTIA_AT_ONE_PLACE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_ACTION_COCYCLE_HOMOMORPHISM THEN
        EXISTS_TAC `act:(D->D)->B->B` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`galois_group (subfield_generated k {},k) (I:D->D)`;
          `U:B group`; `act:(D->D)->B->B`; `c:(D->D)->B`; `x:B`;
          `group_carrier
            (inertia_group (subfield_generated k {},k) (I:D->D)
               (subring_generated k vp) mp)`]
         GROUP_ACTION_COCYCLE_EQ_COBOUNDARY_TRIVIAL) THEN
        ASM_REWRITE_TAC[SUBSET; IN_INERTIA_GROUP_IMP_GALOIS_GROUP]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `(a:D->D) IN nr` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`r:num`; `v:D->bool`; `mm:D->bool`] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

the_interface := mg_selmer_pair_inertia_saved_interface;;
type_invention_error := mg_selmer_pair_inertia_saved_tie;;
