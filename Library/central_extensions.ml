(* ========================================================================= *)
(* Central extensions of finite groups and the transfer; products; SL_2 over *)
(* finite fields and over Z/n.                                               *)
(*                                                                           *)
(* A central extension of a group H is a group G with an epimorphism f from  *)
(* G onto H whose kernel lies in the centre of G, written                    *)
(*                                                                           *)
(*   group_epimorphism (G,H) f /\                                            *)
(*   group_kernel (G,H) f SUBSET group_centralizer G (group_carrier G).      *)
(*                                                                           *)
(* The subgroup group_kernel (G,H) f INTER derived_subgroup G is an image of *)
(* the Schur multiplier of H; it is trivial for all central extensions of H  *)
(* iff the multiplier is. The file proves, for H finite:                     *)
(*                                                                           *)
(* Central extensions and the transfer.                                      *)
(*   QUOTIENT_GROUP_ISOMORPHIC_SAME_TYPE: a quotient group is isomorphic to  *)
(*     a group on the type of the group itself;                              *)
(*   GROUP_HOMOMORPHISM_TRANSFER, GROUP_TRANSFER_CENTRAL: the transfer of a  *)
(*     homomorphism from a subgroup h of finite index into an abelian group  *)
(*     is a homomorphism on G, and it sends a central element c of G lying   *)
(*     in h to the [G:h]-th power of its image;                              *)
(*   GROUP_CENTRAL_POW_INDEX_IN_DERIVED_SUBGROUP: so the [G:h]-th power of a *)
(*     central element of h INTER [G,G] lies in [h,h];                       *)
(*   GROUP_CENTRAL_EXTENSION_TRANSFER_POW: for a subgroup t of H and c in    *)
(*     kernel INTER [G,G], the [H:t]-th power of c lies in the derived       *)
(*     subgroup of the preimage of t;                                        *)
(*   GROUP_CENTRAL_EXTENSION_POW_CARD: c^|H| = 1 for such c (t trivial);     *)
(*   GROUP_CENTRAL_EXTENSION_CYCLIC_IMP_ABELIAN: a central extension of a    *)
(*     cyclic group is abelian;                                              *)
(*   GROUP_CENTRAL_EXTENSION_CYCLIC_INDEX: if H has a cyclic subgroup of     *)
(*     index prime to p, then kernel INTER [G,G] has no element of order p;  *)
(*   GROUP_CENTRAL_EXTENSION_ELEMENT_ORDER: if kernel INTER [G,G] has no     *)
(*     element of order p, the orders of its elements are prime to p.        *)
(*                                                                           *)
(* Products.                                                                 *)
(*   GROUP_CENTRAL_EXTENSION_PROD_GROUP: if for H1 and for H2 no central     *)
(*     extension has an element of order p in kernel INTER [G,G], and the    *)
(*     exponents of the abelianizations of H1 and H2 are coprime, the same   *)
(*     holds for the product of H1 and H2 (GROUP_CENTRAL_EXTENSION_KERNELS   *)
(*     is the same theorem for two homomorphisms that are jointly onto, and  *)
(*     GROUP_CENTRAL_EXTENSION_ISOMORPHIC moves the conclusion along an      *)
(*     isomorphism of H).                                                    *)
(*                                                                           *)
(* SL_2 over finite fields and over Z/n.                                     *)
(*   SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PERFECT: SL_2(Z/q) is perfect for a  *)
(*     prime q >= 5;                                                         *)
(*   SL2_INTEGER_HOMOMORPHISM_TRIVIAL, SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_   *)
(*     POW_IN_DERIVED_SUBGROUP: a homomorphism on SL_2(Z) that kills         *)
(*     [1,1;0,1] is trivial, so x^n lies in the derived subgroup of          *)
(*     SL_2(Z/n) for every x;                                                *)
(*   QUADRATIC_EXTENSION_RING_EXISTS, .._FIELD_EXISTS, .._MATRIX_            *)
(*     REPRESENTATION: the ring r[X]/(X^2 - b X - c) on the pairs, a field   *)
(*     when r is a field and the polynomial has no root in r, with its norm  *)
(*     and its regular representation by 2 x 2 matrices;                     *)
(*   SPECIAL_LINEAR_GROUP_2_ELEMENT_ORDER_CARD_SUB_1, .._CARD_ADD_1: for a   *)
(*     finite field k with q elements SL_2(k) has elements of order q - 1    *)
(*     and q + 1;                                                            *)
(*   SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_ELEMENT_ORDER_LIFT: for m dividing n *)
(*     the order of an element of SL_2(Z/m) divides the order of one of      *)
(*     SL_2(Z/n);                                                            *)
(*   SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PRIMEPOW_TAME_COPRIME: in a central  *)
(*     extension of SL_2(Z/l^a), l prime, kernel INTER [G,G] has no element  *)
(*     of odd prime order p other than l.                                    *)
(*                                                                           *)
(* The proofs. The transfer of the abelianization map of h is a homomorphism *)
(* from G into an abelian group, so it kills [G,G]; on a central element c   *)
(* of h its value is the [G:h]-th power of the class of c. So c^[G:h] lies   *)
(* in [h,h] for c central in h INTER [G,G], and the criteria follow with h   *)
(* the preimage of a subgroup of H: the kernel itself for POW_CARD, the      *)
(* preimage of a cyclic subgroup, which is abelian, for CYCLIC_INDEX. For a  *)
(* product, G is the product of the kernels of the two projections; these    *)
(* are central extensions of H2 and of H1 with the same kernel, and they     *)
(* commute elementwise when the exponents are coprime, because a commutator  *)
(* of their elements is central and is killed by both exponents. So an       *)
(* element of [G,G] is a product of elements of their derived subgroups.     *)
(* For SL_2(Z/l^a) and an odd prime p other than l, p divides at most one of *)
(* l - 1 and l + 1; the diagonal matrices and the elements of norm 1 of the  *)
(* quadratic extension give elements of orders l - 1 and l + 1 of SL_2(Z/l), *)
(* which lift to SL_2(Z/l^a), so there is a cyclic subgroup of index prime   *)
(* to p, and CYCLIC_INDEX applies.                                           *)
(*                                                                           *)
(* The extension group G lives on an arbitrary type, which the statements    *)
(* keep as a type variable; the commutator subgroup is derived_subgroup of   *)
(* Library/grouptheory.ml, generated by the x^-1 y^-1 x y. The file makes no *)
(* definition.                                                               *)
(* ========================================================================= *)

needs "Library/sl2z.ml";;
needs "Library/primitive.ml";;
needs "Library/finite_fields.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/galois.ml";;

let central_extensions_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Every quotient group is isomorphic to a group on the type of the group    *)
(* itself (by a transversal). This lets a statement that quantifies over all *)
(* groups on one type be applied to quotients.                               *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_GROUP_ISOMORPHIC_SAME_TYPE = prove
 (`!(G:A group) n.
        n normal_subgroup_of G
        ==> ?G':A group. quotient_group G n isomorphic_group G'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`quotient_group (G:A group) n`;
    `IMAGE (\c:A->bool. @x. x IN c)
           (group_carrier(quotient_group (G:A group) n))`]
   ISOMORPHIC_COPY_OF_GROUP) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN MATCH_MP_TAC CARD_EQ_IMAGE THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IMP_CONJ; RIGHT_FORALL_IMP_THM;
               FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RIGHT_COSETS_EQ] THEN
  SUBGOAL_THEN
   `(@z:A. z IN right_coset G n x) IN right_coset G n x /\
    (@z:A. z IN right_coset G n y) IN right_coset G n y`
  MP_TAC THENL
   [CONJ_TAC THEN CONV_TAC SELECT_CONV THEN
    ASM_MESON_TAC[IN_RIGHT_COSET_SELF];
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The transfer. For a subgroup h of finite index in G and a homomorphism f  *)
(* from h to an abelian group H, the map sending a to the sum over the left  *)
(* cosets w of h of f(group_transfer_element G a w) is a homomorphism from G *)
(* to H (the transfer element r(a w)^-1 a r(w), r a system of coset          *)
(* representatives, is in Library/group_cohomology.ml). On a central element *)
(* c of G that lies in h it takes the value f(c)^[G:h], since c fixes every  *)
(* coset and every transfer element of c is c.                               *)
(* ------------------------------------------------------------------------- *)

(* Library form of GROUP_TRANSFER_HOMOMORPHISM (FLT/grouptransfer.ml).       *)
let GROUP_HOMOMORPHISM_TRANSFER = prove
 (`!(G:A group) h (H:B group) (f:A->B).
        abelian_group H /\ h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G h,H) f
        ==> group_homomorphism (G,H)
             (\a. group_sum H {left_coset G x h | x | x IN group_carrier G}
                    (\w. f(group_transfer_element G a w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y. y IN h ==> (y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `group_homomorphism (subgroup_generated G h,H) (f:A->B)` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; GROUP_SUM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN {left_coset G x h | x | x IN group_carrier G}
        ==> left_coset G b w IN
            {left_coset G x h | x | x IN group_carrier G} /\
            group_transfer_element G a (left_coset G b w) IN h /\
            group_transfer_element G b (w:A->bool) IN h /\
            group_transfer_element G (group_mul G a b) w =
            group_mul G (group_transfer_element G a (left_coset G b w))
                        (group_transfer_element G b w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `a:A`; `b:A`; `w:A->bool`]
                  GROUP_TRANSFER_ELEMENT_MUL) THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `b:A`; `w:A->bool`]
                  GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `a:A`;
                   `left_coset G b (w:A->bool)`] GROUP_TRANSFER_ELEMENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum H {left_coset G x h | x | x IN group_carrier G}
      (\w. group_mul H
            ((f:A->B)(group_transfer_element G a (left_coset G b w)))
            (f(group_transfer_element G b (w:A->bool))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `w:A->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!(H:B group) k (u:(A->bool)->B) v c d.
      group_sum H k (\i. group_mul H (u i) (v i)) =
      group_mul H (group_sum H k u) (group_sum H k v) /\
      group_sum H k u = c /\ group_sum H k v = d
      ==> group_sum H k (\i. group_mul H (u i) (v i)) = group_mul H c d`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN ASM_SIMP_TAC[FINITE_RESTRICT];
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `b:A`] LEFT_COSETS_LEFT_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`H:B group`; `left_coset (G:A group) b`;
      `\w:A->bool. (f:A->B)(group_transfer_element G a w)`;
      `{left_coset G x h | x | x IN group_carrier (G:A group)}`]
     GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
    REWRITE_TAC[]]);;

let GROUP_TRANSFER_CENTRAL = prove
 (`!(G:A group) h (H:B group) (f:A->B) c.
        abelian_group H /\ h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G h,H) f /\
        c IN h /\ c IN group_centralizer G (group_carrier G)
        ==> group_sum H {left_coset G x h | x | x IN group_carrier G}
              (\w. f(group_transfer_element G c w)) =
            group_pow H (f c)
              (CARD {left_coset G x h | x | x IN group_carrier G})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(c:A) IN group_carrier G /\
    !y. y IN group_carrier G ==> group_mul G c y = group_mul G y c`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A) IN group_centralizer G (group_carrier G)` THEN
    REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B) c IN group_carrier H` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (subgroup_generated G h,H) (f:A->B)` THEN
    ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum H {left_coset G x (h:A->bool) | x | x IN group_carrier G}
              (\w. (f:A->B) c)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[group_transfer_element] THEN
    SUBGOAL_THEN
     `left_coset G c (left_coset G x (h:A->bool)) = left_coset G x h`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G (group_mul G x c)) x = group_inv G (c:A)`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(c:A) IN group_carrier G`; `(x:A) IN group_carrier G`] THEN
        REWRITE_TAC[IMP_IMP] THEN GROUP_TAC;
        ASM_MESON_TAC[IN_SUBGROUP_INV]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`@y:A. y IN left_coset G x h`,`r:A`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G c (r:A) = group_mul G r c` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    MATCH_MP_TAC GROUP_SUM_CONST THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The classical consequence: if c is central in G and lies in a subgroup h  *)
(* of finite index n and in the derived subgroup of G, then c^n lies in the  *)
(* derived subgroup of h. (The transfer of the projection from h onto its    *)
(* abelianization kills the derived subgroup of G and maps c to the class of *)
(* c^n.)                                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_POW_INDEX_IN_DERIVED_SUBGROUP = prove
 (`!(G:A group) h c.
        h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        c IN h /\ c IN group_centralizer G (group_carrier G) /\
        c IN derived_subgroup G
        ==> group_pow G c (CARD {left_coset G x h | x | x IN group_carrier G})
            IN derived_subgroup (subgroup_generated G h)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `q = right_coset (subgroup_generated G (h:A->bool))
                    (derived_subgroup(subgroup_generated G h))` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated G (h:A->bool),
      abelianization(subgroup_generated G h)) (q:A->A->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[GROUP_EPIMORPHISM_ABELIANIZATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (abelianization(subgroup_generated G (h:A->bool)))
              {left_coset G x h | x | x IN group_carrier G}
              (\w. (q:A->A->bool)(group_transfer_element G c w)) =
    group_id (abelianization(subgroup_generated G h))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`G:A group`; `h:A->bool`;
      `abelianization(subgroup_generated G (h:A->bool))`;
      `q:A->A->bool`] GROUP_HOMOMORPHISM_TRANSFER) THEN
    ASM_REWRITE_TAC[ABELIAN_ABELIANIZATION] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP DERIVED_SUBGROUP_SUBSET_KERNEL
     (CONJ (ISPEC `subgroup_generated G (h:A->bool)` ABELIAN_ABELIANIZATION)
           th))) THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `h:A->bool`;
    `abelianization(subgroup_generated G (h:A->bool))`;
    `q:A->A->bool`; `c:A`] GROUP_TRANSFER_CENTRAL) THEN
  ASM_REWRITE_TAC[ABELIAN_ABELIANIZATION] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(c:A) IN group_carrier(subgroup_generated G h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`c:A`; `CARD {left_coset G x (h:A->bool) | x | x IN group_carrier G}`] o
   MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
  EXPAND_TAC "q" THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC ABELIANIZATION_COSET_EQ_ID THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_SUBGROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* Central extensions of a finite group H: an epimorphism f from G onto H    *)
(* with central kernel. For a subgroup t of H the preimage of t has index    *)
(* [H:t] in G, so for c in the kernel and in the derived subgroup of G the   *)
(* [H:t]-th power of c lies in the derived subgroup of the preimage of t.    *)
(* With t trivial the preimage is the kernel, which is abelian: c^|H| = 1.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_TRANSFER_POW = prove
 (`!(H:A group) t (G:E group) f c.
        FINITE(group_carrier H) /\ t subgroup_of H /\
        group_epimorphism (G,H) f /\
        group_kernel (G,H) f SUBSET group_centralizer G (group_carrier G) /\
        c IN group_kernel (G,H) f /\ c IN derived_subgroup G
        ==> group_pow G c (CARD(group_carrier H) DIV CARD t) IN
            derived_subgroup
             (subgroup_generated G {x | x IN group_carrier G /\ f x IN t})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `y = {x:E | x IN group_carrier G /\ (f:E->A) x IN t}` THEN
  SUBGOAL_THEN `(y:E->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `H:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{left_coset G x (y:E->bool) | x | x IN group_carrier G} =_c
    group_cosets (H:A group) t`
  ASSUME_TAC THENL
   [TRANS_TAC CARD_EQ_TRANS `group_cosets (G:E group) y` THEN
    ASM_SIMP_TAC[CARD_EQ_LEFT_COSETS_GROUP_COSETS] THEN
    EXPAND_TAC "y" THEN MATCH_MP_TAC CARD_EQ_GROUP_COSETS_PREIMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_cosets (H:A group) t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GROUP_COSETS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {left_coset G x (y:E->bool) | x | x IN group_carrier G}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_FINITE_CONG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {left_coset G x (y:E->bool) | x | x IN group_carrier G} =
    CARD(group_carrier(H:A group)) DIV CARD(t:A->bool)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `CARD(group_cosets (H:A group) t)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[CARD_EQ_CARD]; ALL_TAC] THEN
    REWRITE_TAC[group_cosets] THEN
    MATCH_MP_TAC LAGRANGE_THEOREM_RIGHT_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:E group`; `y:E->bool`; `c:E`]
    GROUP_CENTRAL_POW_INDEX_IN_DERIVED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  EXPAND_TAC "y" THEN
  UNDISCH_TAC `(c:E) IN group_kernel (G,H) (f:E->A)` THEN
  SIMP_TAC[group_kernel; IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN_SUBGROUP_ID]);;

let GROUP_CENTRAL_EXTENSION_POW_CARD = prove
 (`!(H:A group) (G:E group) f c.
        FINITE(group_carrier H) /\ group_epimorphism (G,H) f /\
        group_kernel (G,H) f SUBSET group_centralizer G (group_carrier G) /\
        c IN group_kernel (G,H) f /\ c IN derived_subgroup G
        ==> group_pow G c (CARD(group_carrier H)) = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`H:A group`; `{group_id H:A}`; `G:E group`; `f:E->A`; `c:E`]
        GROUP_CENTRAL_EXTENSION_TRANSFER_POW) THEN
  ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF; CARD_SING; DIV_1; IN_SING] THEN
  SUBGOAL_THEN
   `{x:E | x IN group_carrier G /\ (f:E->A) x = group_id H} =
    group_kernel (G,H) f`
  SUBST1_TAC THENL [REWRITE_TAC[group_kernel]; ALL_TAC] THEN
  SUBGOAL_THEN
   `derived_subgroup(subgroup_generated G (group_kernel (G,H) (f:E->A))) =
    {group_id G}`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `subgroup_generated G (group_kernel (G,H) (f:E->A))`
      DERIVED_SUBGROUP_EQ_TRIVIAL) THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[abelian_group; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_GROUP_KERNEL] THEN
    UNDISCH_TAC
     `group_kernel (G,H) (f:E->A) SUBSET
      group_centralizer G (group_carrier G)` THEN
    REWRITE_TAC[group_centralizer; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[IN_SING]]);;

(* ------------------------------------------------------------------------- *)
(* A central extension of a cyclic group is abelian: G is generated by the   *)
(* kernel together with one element b, so b is central, and then so is every *)
(* element of G.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_CYCLIC_IMP_ABELIAN = prove
 (`!(G:A group) (H:B group) (f:A->B).
        group_epimorphism (G,H) f /\ cyclic_group H /\
        group_kernel (G,H) f SUBSET group_centralizer G (group_carrier G)
        ==> abelian_group G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `?a:B. a IN group_carrier H /\
          !z. z IN group_carrier H ==> ?n. z = group_zpow H a n`
  (X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cyc")))
  THENL
   [UNDISCH_TAC `cyclic_group(H:B group)` THEN
    REWRITE_TAC[CYCLIC_GROUP; EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?b:A. b IN group_carrier G /\ f b = (a:B)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(a:B) IN IMAGE (f:A->B) (group_carrier G)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> ?n z. z IN group_kernel (G,H) (f:A->B) /\
                    x = group_mul G (group_zpow G b n) z`
  (LABEL_TAC "dec") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->B) x IN group_carrier H` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    REMOVE_THEN "cyc" (MP_TAC o SPEC `(f:A->B) x`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
    MAP_EVERY EXISTS_TAC
     [`n:int`; `group_mul G (group_inv G (group_zpow G b n)) (x:A)`] THEN
    SUBGOAL_THEN `group_zpow G (b:A) n IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
        MATCH_MP GROUP_HOMOMORPHISM_MUL th;
        MATCH_MP GROUP_HOMOMORPHISM_INV th;
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_ZPOW];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s subgroup_of G /\ (b:A) IN s /\ group_kernel (G,H) (f:A->B) SUBSET s
        ==> group_carrier G SUBSET s`
  (LABEL_TAC "gen") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REMOVE_THEN "dec" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:int` (X_CHOOSE_THEN `z:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> group_mul G x b = group_mul G b x`
  ASSUME_TAC THENL
   [USE_THEN "gen" (MP_TAC o SPEC `group_centralizer G {b:A}`) THEN
    REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
        ASM_MESON_TAC[];
        UNDISCH_TAC
         `group_kernel (G,H) (f:A->B) SUBSET
          group_centralizer G (group_carrier G)` THEN
        REWRITE_TAC[group_centralizer; SUBSET; IN_ELIM_THM; IN_SING] THEN
        ASM_MESON_TAC[]];
      REWRITE_TAC[group_centralizer; SUBSET; IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "gen" (MP_TAC o SPEC
   `group_centralizer G (group_carrier(G:A group))`) THEN
  ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
  REWRITE_TAC[abelian_group; group_centralizer; SUBSET; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The subgroup criterion in the form that is used: if H has a subgroup t    *)
(* that is cyclic and of index prime to p, then in a central extension of H  *)
(* no element of order p lies in the kernel and in the derived subgroup. For *)
(* the preimage of t is a central extension of t, hence abelian, so c^[H:t]  *)
(* is trivial, and the order of c divides both p and [H:t].                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_CYCLIC_INDEX = prove
 (`!p (H:A group) t (G:E group) f c.
        FINITE(group_carrier H) /\ t subgroup_of H /\
        cyclic_group (subgroup_generated H t) /\
        prime p /\ ~(p divides (CARD(group_carrier H) DIV CARD t)) /\
        group_epimorphism (G,H) f /\
        group_kernel (G,H) f SUBSET group_centralizer G (group_carrier G) /\
        c IN group_kernel (G,H) f /\ c IN derived_subgroup G /\
        group_pow G c p = group_id G
        ==> c = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `(c:E) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:E) IN group_kernel (G,H) (f:E->A)` THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:A group`; `t:A->bool`; `G:E group`; `f:E->A`; `c:E`]
        GROUP_CENTRAL_EXTENSION_TRANSFER_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y = {x:E | x IN group_carrier G /\ (f:E->A) x IN t}` THEN
  SUBGOAL_THEN `(y:E->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `H:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `abelian_group(subgroup_generated G (y:E->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`subgroup_generated G (y:E->bool)`;
      `subgroup_generated H (t:A->bool)`; `f:E->A`]
     GROUP_CENTRAL_EXTENSION_CYCLIC_IMP_ABELIAN) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `t = IMAGE (f:E->A) y` SUBST1_TAC THENL
       [EXPAND_TAC "y" THEN
        UNDISCH_TAC `(t:A->bool) SUBSET group_carrier H` THEN
        UNDISCH_TAC `IMAGE (f:E->A) (group_carrier G) = group_carrier H` THEN
        SET_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC GROUP_EPIMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[group_kernel; group_centralizer; SUBSET; IN_ELIM_THM;
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      UNDISCH_TAC
       `group_kernel (G,H) (f:E->A) SUBSET
        group_centralizer G (group_carrier G)` THEN
      REWRITE_TAC[group_kernel; group_centralizer; SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o
    GEN_REWRITE_RULE I [GSYM DERIVED_SUBGROUP_EQ_TRIVIAL]) THEN
  REWRITE_TAC[IN_SING; CONJUNCT2 SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_EQ_1] THEN
  MP_TAC(ISPECL [`G:E group`; `c:E`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `p:num` th) THEN
    MP_TAC(SPEC `CARD(group_carrier(H:A group)) DIV CARD(t:A->bool)` th)) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[prime]);;

(* ------------------------------------------------------------------------- *)
(* Orders prime to p. If a subgroup s has no element of order p, then the    *)
(* order of an element of finite order of s is prime to p. In a central      *)
(* extension of a finite group H the elements of kernel INTER [G,G] have     *)
(* finite order (dividing |H|), so if none of them has order p then all      *)
(* their orders are prime to p.                                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_ELEMENT_ORDER_PRIME_NOT_DIVIDES = prove
 (`!(G:A group) s p z.
        prime p /\ s subgroup_of G /\
        (!a. a IN s /\ group_pow G a p = group_id G ==> a = group_id G) /\
        z IN s /\ ~(group_element_order G z = 0)
        ==> ~(p divides group_element_order G z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(group_element_order G (z:A) = 0)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_pow G (z:A) j`) THEN
  ASM_SIMP_TAC[IN_SUBGROUP_POW; GROUP_POW_POW; GROUP_POW_EQ_ID] THEN
  SUBGOAL_THEN `(p * j) divides (j * p)` (fun th -> REWRITE_TAC[th]) THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`2`; `p:num`; `j:num`] LE_MULT_RCANCEL) THEN
  ASM_SIMP_TAC[PRIME_GE_2] THEN
  UNDISCH_TAC `~(j = 0)` THEN ARITH_TAC);;

let GROUP_CENTRAL_EXTENSION_ELEMENT_ORDER = prove
 (`!p (H:A group) (G:E group) f z.
        prime p /\ FINITE(group_carrier H) /\
        group_epimorphism (G,H) f /\
        group_kernel (G,H) f SUBSET group_centralizer G (group_carrier G) /\
        (!c. c IN group_kernel (G,H) f /\ c IN derived_subgroup G /\
             group_pow G c p = group_id G
             ==> c = group_id G) /\
        z IN group_kernel (G,H) f /\ z IN derived_subgroup G
        ==> ~(p divides group_element_order G z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  MATCH_MP_TAC GROUP_ELEMENT_ORDER_PRIME_NOT_DIVIDES THEN
  EXISTS_TAC `group_kernel (G,H) (f:E->A) INTER derived_subgroup G` THEN
  REWRITE_TAC[IN_INTER; GSYM CONJ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL; SUBGROUP_DERIVED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:E) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:E) IN group_kernel (G,H) (f:E->A)` THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:A group`; `G:E group`; `f:E->A`; `z:E`]
    GROUP_CENTRAL_EXTENSION_POW_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:E group`; `z:E`; `CARD(group_carrier(H:A group))`]
    GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_ZERO]) THEN
  ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]);;

(* ------------------------------------------------------------------------- *)
(* Commutators x^-1 y^-1 x y (the generators of derived_subgroup) and the    *)
(* centre group_centralizer G (group_carrier G): the commutator with y is    *)
(* multiplicative in x when its value at x commutes with the other factor,   *)
(* and inverting a commutator swaps its arguments. The derived subgroup of a *)
(* product lies in the product of the derived subgroups.                     *)
(* ------------------------------------------------------------------------- *)

let IN_GROUP_CENTRE = prove
 (`!G c:A.
        c IN group_centralizer G (group_carrier G) <=>
        c IN group_carrier G /\
        !x. x IN group_carrier G ==> group_mul G c x = group_mul G x c`,
  REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN MESON_TAC[]);;

let GROUP_COMMUTATOR_MUL_LEFT_EXPAND = prove
 (`!G x x' y:A.
        x IN group_carrier G /\ x' IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_inv G (group_mul G x x'))
              (group_mul G (group_inv G y)
                           (group_mul G (group_mul G x x') y)) =
            group_mul G (group_inv G x')
              (group_mul G
                (group_mul G (group_inv G x)
                   (group_mul G (group_inv G y) (group_mul G x y)))
                (group_mul G x'
                  (group_mul G (group_inv G x')
                     (group_mul G (group_inv G y) (group_mul G x' y)))))`,
  GROUP_TAC);;

let GROUP_COMMUTATOR_MUL_LEFT = prove
 (`!G x x' y:A.
        x IN group_carrier G /\ x' IN group_carrier G /\
        y IN group_carrier G /\
        group_mul G
          (group_mul G (group_inv G x)
             (group_mul G (group_inv G y) (group_mul G x y))) x' =
        group_mul G x'
          (group_mul G (group_inv G x)
             (group_mul G (group_inv G y) (group_mul G x y)))
        ==> group_mul G (group_inv G (group_mul G x x'))
              (group_mul G (group_inv G y)
                           (group_mul G (group_mul G x x') y)) =
            group_mul G
              (group_mul G (group_inv G x)
                 (group_mul G (group_inv G y) (group_mul G x y)))
              (group_mul G (group_inv G x')
                 (group_mul G (group_inv G y) (group_mul G x' y)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_COMMUTATOR_MUL_LEFT_EXPAND] THEN
  ABBREV_TAC `w = group_mul G (group_inv G x)
                    (group_mul G (group_inv G y) (group_mul G x (y:A)))` THEN
  ABBREV_TAC `v = group_mul G (group_inv G x')
                    (group_mul G (group_inv G y) (group_mul G x' (y:A)))` THEN
  SUBGOAL_THEN `(w:A) IN group_carrier G /\ (v:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w"; "v"] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_inv G x') (group_mul G (group_mul G x' w) (v:A))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID]]);;

let GROUP_COMMUTATOR_INV = prove
 (`!G x y:A.
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_inv G (group_mul G (group_inv G x)
                (group_mul G (group_inv G y) (group_mul G x y))) =
            group_mul G (group_inv G y)
                (group_mul G (group_inv G x) (group_mul G y x))`,
  GROUP_TAC);;

let DERIVED_SUBGROUP_PROD_GROUP_SUBSET = prove
 (`!(G1:A group) (G2:B group).
        derived_subgroup (prod_group G1 G2) SUBSET
        derived_subgroup G1 CROSS derived_subgroup G2`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [derived_subgroup] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  REWRITE_TAC[CROSS_SUBGROUP_OF_PROD_GROUP; SUBGROUP_DERIVED_SUBGROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; PROD_GROUP; FORALL_PAIR_THM;
              IN_CROSS] THEN
  SIMP_TAC[COMMUTATOR_IN_DERIVED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* If all commutators of elements of a subgroup h with a fixed y are         *)
(* central, the commutator with y is a homomorphism from h into the centre,  *)
(* so it kills the derived subgroup of h, and the central elements of h. So  *)
(* if x^e is the product of an element of the derived subgroup of h and a    *)
(* central element, then the e-th power of the commutator of x and y is 1.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_COMMUTATOR_CENTRAL_POW_EQ_ID = prove
 (`!(G:A group) h x y e d k.
        h subgroup_of G /\ y IN group_carrier G /\
        (!u. u IN h
             ==> group_mul G (group_inv G u)
                   (group_mul G (group_inv G y) (group_mul G u y)) IN
                 group_centralizer G (group_carrier G)) /\
        x IN h /\ d IN derived_subgroup (subgroup_generated G h) /\
        k IN h /\ k IN group_centralizer G (group_carrier G) /\
        group_pow G x e = group_mul G d k
        ==> group_pow G
             (group_mul G (group_inv G x)
                (group_mul G (group_inv G y) (group_mul G x y))) e =
            group_id G`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = group_centralizer G (group_carrier(G:A group))` THEN
  SUBGOAL_THEN `(z:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER]; ALL_TAC] THEN
  SUBGOAL_THEN `!u:A. u IN h ==> u IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated G h,subgroup_generated G z)
      (\u:A. group_mul G (group_inv G u)
               (group_mul G (group_inv G y) (group_mul G u y)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                 FORALL_IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_COMMUTATOR_MUL_LEFT THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`G:A group`;
      `group_mul G (group_inv G u)
         (group_mul G (group_inv G y) (group_mul G u (y:A)))`]
     IN_GROUP_CENTRE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(subgroup_generated G (z:A->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[abelian_group; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    EXPAND_TAC "z" THEN REWRITE_TAC[IN_GROUP_CENTRE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (h:A->bool)`; `subgroup_generated G (z:A->bool)`;
    `\u:A. group_mul G (group_inv G u)
             (group_mul G (group_inv G y) (group_mul G u y))`]
   DERIVED_SUBGROUP_SUBSET_KERNEL) THEN
  ASM_REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM;
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPEC `d:A`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `e:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(d:A) IN group_carrier G /\ (k:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G k)
      (group_mul G (group_inv G y) (group_mul G k (y:A))) = group_id G`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_COMMUTATOR_EQ_ID] THEN
    MP_TAC(ISPECL [`G:A group`; `k:A`] IN_GROUP_CENTRE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `d:A`; `k:A`; `y:A`]
    GROUP_COMMUTATOR_MUL_LEFT) THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* Central extensions of a product, in an internal form: two homomorphisms   *)
(* f1 : G -> H1 and f2 : G -> H2 that are jointly onto and such that the     *)
(* intersection of their kernels is central (for an epimorphism f onto       *)
(* prod_group H1 H2 with central kernel: f1 = FST o f and f2 = SND o f).     *)
(* Then the kernel of f2 with f1 is a central extension of H1 with the same  *)
(* kernel, and G is the product of the two kernels.                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_KERNEL_RESTRICTION = prove
 (`!(G:E group) (H1:A group) (H2:B group) f1 f2.
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        (!a b. a IN group_carrier H1 /\ b IN group_carrier H2
               ==> ?x. x IN group_carrier G /\ f1 x = a /\ f2 x = b) /\
        group_kernel (G,H1) f1 INTER group_kernel (G,H2) f2 SUBSET
        group_centralizer G (group_carrier G)
        ==> group_epimorphism
             (subgroup_generated G (group_kernel (G,H2) f2),H1) f1 /\
            group_kernel
             (subgroup_generated G (group_kernel (G,H2) f2),H1) f1 =
            group_kernel (G,H1) f1 INTER group_kernel (G,H2) f2 /\
            group_kernel
             (subgroup_generated G (group_kernel (G,H2) f2),H1) f1 SUBSET
            group_centralizer
             (subgroup_generated G (group_kernel (G,H2) f2))
             (group_carrier
               (subgroup_generated G (group_kernel (G,H2) f2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "onto") ASSUME_TAC))) THEN
  SUBGOAL_THEN `group_kernel (G,H2) (f2:E->B) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_KERNEL_FROM_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[group_epimorphism] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
      ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
      REWRITE_TAC[SUBSET; IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      REMOVE_THEN "onto" (MP_TAC o SPECL [`a:A`; `group_id H2:B`]) THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_centralizer; SUBSET; IN_INTER; IN_ELIM_THM;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  UNDISCH_TAC
   `group_kernel (G,H1) (f1:E->A) INTER group_kernel (G,H2) (f2:E->B) SUBSET
    group_centralizer G (group_carrier G)` THEN
  REWRITE_TAC[group_centralizer; SUBSET; IN_INTER; IN_ELIM_THM] THEN
  ASM_SMT_TAC[subgroup_of; SUBSET]);;

let GROUP_CENTRAL_EXTENSION_KERNELS_DECOMPOSITION = prove
 (`!(G:E group) (H1:A group) (H2:B group) f1 f2 x.
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        (!a b. a IN group_carrier H1 /\ b IN group_carrier H2
               ==> ?x. x IN group_carrier G /\ f1 x = a /\ f2 x = b) /\
        x IN group_carrier G
        ==> ?u v. u IN group_kernel (G,H2) f2 /\
                  v IN group_kernel (G,H1) f1 /\
                  x = group_mul G u v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "onto") ASSUME_TAC))) THEN
  SUBGOAL_THEN `(f1:E->A) x IN group_carrier H1` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  REMOVE_THEN "onto" (MP_TAC o SPECL [`(f1:E->A) x`; `group_id H2:B`]) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:E` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`u:E`; `group_mul G (group_inv G u) (x:E)`] THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL
       (ASSUME `group_homomorphism (G,H1) (f1:E->A)`);
      MATCH_MP GROUP_HOMOMORPHISM_INV
       (ASSUME `group_homomorphism (G,H1) (f1:E->A)`)];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* In the same situation, suppose that a^e lies in the derived subgroup of   *)
(* H1 for every a in H1 (e a multiple of the exponent of the abelianization  *)
(* of H1). Then for x in the kernel of f2, x^e is the product of an element  *)
(* of the derived subgroup of that kernel and a central element; so the      *)
(* e-th power of the commutator of x with any y in the kernel of f1 is 1.    *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_KERNEL_POW_DECOMPOSITION = prove
 (`!(G:E group) (H1:A group) (H2:B group) f1 f2 e x.
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        (!a b. a IN group_carrier H1 /\ b IN group_carrier H2
               ==> ?x. x IN group_carrier G /\ f1 x = a /\ f2 x = b) /\
        group_kernel (G,H1) f1 INTER group_kernel (G,H2) f2 SUBSET
        group_centralizer G (group_carrier G) /\
        (!a. a IN group_carrier H1
             ==> group_pow H1 a e IN derived_subgroup H1) /\
        x IN group_kernel (G,H2) f2
        ==> ?d k. d IN derived_subgroup
                        (subgroup_generated G (group_kernel (G,H2) f2)) /\
                  k IN group_kernel (G,H2) f2 /\
                  k IN group_centralizer G (group_carrier G) /\
                  group_pow G x e = group_mul G d k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "onto") (CONJUNCTS_THEN2 (LABEL_TAC "cen")
   (CONJUNCTS_THEN2 (LABEL_TAC "exp") ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`G:E group`; `H1:A group`; `H2:B group`;
                 `f1:E->A`; `f2:E->B`]
    GROUP_CENTRAL_EXTENSION_KERNEL_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = group_kernel (G,H2) (f2:E->B)` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(h:E->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN `!u:E. u IN h ==> u IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:E. u IN group_carrier G ==> (f1:E->A) u IN group_carrier H1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  REMOVE_THEN "exp" (MP_TAC o SPEC `(f1:E->A) x`) THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o
    MATCH_MP DERIVED_SUBGROUP_EPIMORPHIC_IMAGE) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:E` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:E) IN h` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
     (ISPEC `subgroup_generated G (h:E->bool)`
            SUBGROUP_DERIVED_SUBGROUP)) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`d:E`; `group_mul G (group_inv G d) (group_pow G (x:E) e)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G d) (group_pow G (x:E) e) IN h`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; IN_SUBGROUP_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "cen" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GROUP_MUL_LINV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL
       (ASSUME `group_homomorphism (G,H1) (f1:E->A)`);
      MATCH_MP GROUP_HOMOMORPHISM_INV
       (ASSUME `group_homomorphism (G,H1) (f1:E->A)`);
      MATCH_MP GROUP_HOMOMORPHISM_POW
       (ASSUME `group_homomorphism (G,H1) (f1:E->A)`)];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_POW; GROUP_MUL_RINV;
                 GROUP_MUL_LID]]);;

let GROUP_CENTRAL_EXTENSION_KERNELS_COMMUTATOR_POW = prove
 (`!(G:E group) (H1:A group) (H2:B group) f1 f2 e x y.
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        (!a b. a IN group_carrier H1 /\ b IN group_carrier H2
               ==> ?x. x IN group_carrier G /\ f1 x = a /\ f2 x = b) /\
        group_kernel (G,H1) f1 INTER group_kernel (G,H2) f2 SUBSET
        group_centralizer G (group_carrier G) /\
        (!a. a IN group_carrier H1
             ==> group_pow H1 a e IN derived_subgroup H1) /\
        x IN group_kernel (G,H2) f2 /\ y IN group_kernel (G,H1) f1
        ==> group_pow G
             (group_mul G (group_inv G x)
                (group_mul G (group_inv G y) (group_mul G x y))) e =
            group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:E group`; `H1:A group`; `H2:B group`;
                 `f1:E->A`; `f2:E->B`; `e:num`; `x:E`]
    GROUP_CENTRAL_EXTENSION_KERNEL_POW_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:E` (X_CHOOSE_THEN `k:E` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC GROUP_COMMUTATOR_CENTRAL_POW_EQ_ID THEN
  MAP_EVERY EXISTS_TAC
   [`group_kernel (G,H2) (f2:E->B)`; `d:E`; `k:E`] THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
  SUBGOAL_THEN
   `(y:E) IN group_carrier G /\ (f1:E->A) y = group_id H1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:E) IN group_kernel (G,H1) (f1:E->A)` THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:E` THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `(f1:E->A) u IN group_carrier H1 /\ (f2:E->B) y IN group_carrier H2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[IN_INTER; group_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_ID; GROUP_MUL_LID;
    GROUP_MUL_RID; GROUP_MUL_LINV; GROUP_ID;
    MATCH_MP GROUP_HOMOMORPHISM_MUL
     (ASSUME `group_homomorphism (G,H1) (f1:E->A)`);
    MATCH_MP GROUP_HOMOMORPHISM_INV
     (ASSUME `group_homomorphism (G,H1) (f1:E->A)`);
    MATCH_MP GROUP_HOMOMORPHISM_MUL
     (ASSUME `group_homomorphism (G,H2) (f2:E->B)`);
    MATCH_MP GROUP_HOMOMORPHISM_INV
     (ASSUME `group_homomorphism (G,H2) (f2:E->B)`)]);;

(* ------------------------------------------------------------------------- *)
(* With coprime exponents m for H1 and n for H2 the commutator of x in the   *)
(* kernel of f2 and y in the kernel of f1 has order dividing m and n, so the *)
(* two kernels commute elementwise.                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_KERNELS_COMMUTE = prove
 (`!(G:E group) (H1:A group) (H2:B group) f1 f2 m n x y.
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        (!a b. a IN group_carrier H1 /\ b IN group_carrier H2
               ==> ?x. x IN group_carrier G /\ f1 x = a /\ f2 x = b) /\
        group_kernel (G,H1) f1 INTER group_kernel (G,H2) f2 SUBSET
        group_centralizer G (group_carrier G) /\
        coprime(m,n) /\
        (!a. a IN group_carrier H1
             ==> group_pow H1 a m IN derived_subgroup H1) /\
        (!b. b IN group_carrier H2
             ==> group_pow H2 b n IN derived_subgroup H2) /\
        x IN group_kernel (G,H2) f2 /\ y IN group_kernel (G,H1) f1
        ==> group_mul G x y = group_mul G y x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:E) IN group_carrier G /\ (y:E) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:E) IN group_kernel (G,H2) (f2:E->B)`;
      `(y:E) IN group_kernel (G,H1) (f1:E->A)`] THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_COMMUTATOR_EQ_ID] THEN
  ABBREV_TAC `w = group_mul G (group_inv G x)
                    (group_mul G (group_inv G y) (group_mul G x (y:E)))` THEN
  SUBGOAL_THEN `(w:E) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (w:E) m = group_id G` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MATCH_MP_TAC(ISPECL
     [`G:E group`; `H1:A group`; `H2:B group`; `f1:E->A`; `f2:E->B`;
      `m:num`; `x:E`; `y:E`]
     GROUP_CENTRAL_EXTENSION_KERNELS_COMMUTATOR_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (w:E) n = group_id G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:E group`; `H2:B group`; `H1:A group`;
                   `f2:E->B`; `f1:E->A`; `n:num`; `y:E`; `x:E`]
      GROUP_CENTRAL_EXTENSION_KERNELS_COMMUTATOR_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[];
        ONCE_REWRITE_TAC[INTER_COMM] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:E group`; `x:E`; `y:E`] GROUP_COMMUTATOR_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_INV_EQ_ID; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:E group`; `w:E`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `m:num` th) THEN MP_TAC(SPEC `n:num` th)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_EQ_1] THEN
  ASM_MESON_TAC[coprime]);;

(* ------------------------------------------------------------------------- *)
(* So G is the image of the product of the two kernels under multiplication, *)
(* and every element of the derived subgroup of G is a product of elements   *)
(* of the derived subgroups of the two kernels.                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_KERNELS_DERIVED_SUBGROUP = prove
 (`!(G:E group) (H1:A group) (H2:B group) f1 f2 m n c.
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        (!a b. a IN group_carrier H1 /\ b IN group_carrier H2
               ==> ?x. x IN group_carrier G /\ f1 x = a /\ f2 x = b) /\
        group_kernel (G,H1) f1 INTER group_kernel (G,H2) f2 SUBSET
        group_centralizer G (group_carrier G) /\
        coprime(m,n) /\
        (!a. a IN group_carrier H1
             ==> group_pow H1 a m IN derived_subgroup H1) /\
        (!b. b IN group_carrier H2
             ==> group_pow H2 b n IN derived_subgroup H2) /\
        c IN derived_subgroup G
        ==> ?u v. u IN derived_subgroup
                        (subgroup_generated G (group_kernel (G,H2) f2)) /\
                  v IN derived_subgroup
                        (subgroup_generated G (group_kernel (G,H1) f1)) /\
                  c = group_mul G u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `h = group_kernel (G,H2) (f2:E->B)` THEN
  ABBREV_TAC `k = group_kernel (G,H1) (f1:E->A)` THEN
  SUBGOAL_THEN `(h:E->bool) subgroup_of G /\ (k:E->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "k"] THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_epimorphism
     (prod_group (subgroup_generated G h) (subgroup_generated G k),G)
     (\(x:E,y). group_mul G x y)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_EPIMORPHISM_GROUP_MUL_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SETMUL THEN
        ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
        REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN
        X_GEN_TAC `x:E` THEN DISCH_TAC THEN
        MAP_EVERY EXPAND_TAC ["h"; "k"] THEN
        MATCH_MP_TAC GROUP_CENTRAL_EXTENSION_KERNELS_DECOMPOSITION THEN
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:E`; `y:E`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`G:E group`; `H1:A group`; `H2:B group`; `f1:E->A`; `f2:E->B`;
        `m:num`; `n:num`; `x:E`; `y:E`]
       GROUP_CENTRAL_EXTENSION_KERNELS_COMMUTE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DERIVED_SUBGROUP_EPIMORPHIC_IMAGE) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `c:E`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:E` (X_CHOOSE_THEN `v:E` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`u:E`; `v:E`] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (h:E->bool)`; `subgroup_generated G (k:E->bool)`]
   DERIVED_SUBGROUP_PROD_GROUP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `(u:E,v:E)`) THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product theorem in the internal form. Let H1 and H2 be finite, with   *)
(* coprime exponents m and n as above, and suppose that for a prime p no     *)
(* central extension (on the type of G) of H1 or of H2 has an element of     *)
(* order p in its kernel and its derived subgroup. Then no element of order  *)
(* p lies in both kernels and in the derived subgroup of G: such an element  *)
(* is a product u v with u and v in the derived subgroups of the two         *)
(* kernels, both in the central intersection, of orders prime to p.          *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_KERNELS = prove
 (`!p (G:E group) (H1:A group) (H2:B group) f1 f2 m n c.
        prime p /\
        FINITE(group_carrier H1) /\ FINITE(group_carrier H2) /\
        group_homomorphism (G,H1) f1 /\ group_homomorphism (G,H2) f2 /\
        (!a b. a IN group_carrier H1 /\ b IN group_carrier H2
               ==> ?x. x IN group_carrier G /\ f1 x = a /\ f2 x = b) /\
        group_kernel (G,H1) f1 INTER group_kernel (G,H2) f2 SUBSET
        group_centralizer G (group_carrier G) /\
        coprime(m,n) /\
        (!a. a IN group_carrier H1
             ==> group_pow H1 a m IN derived_subgroup H1) /\
        (!b. b IN group_carrier H2
             ==> group_pow H2 b n IN derived_subgroup H2) /\
        (!(G':E group) f' c'.
             group_epimorphism (G',H1) f' /\
             group_kernel (G',H1) f' SUBSET
             group_centralizer G' (group_carrier G') /\
             c' IN group_kernel (G',H1) f' /\ c' IN derived_subgroup G' /\
             group_pow G' c' p = group_id G'
             ==> c' = group_id G') /\
        (!(G':E group) f' c'.
             group_epimorphism (G',H2) f' /\
             group_kernel (G',H2) f' SUBSET
             group_centralizer G' (group_carrier G') /\
             c' IN group_kernel (G',H2) f' /\ c' IN derived_subgroup G' /\
             group_pow G' c' p = group_id G'
             ==> c' = group_id G') /\
        c IN group_kernel (G,H1) f1 /\ c IN group_kernel (G,H2) f2 /\
        c IN derived_subgroup G /\ group_pow G c p = group_id G
        ==> c = group_id G`,
  let lemma = prove
   (`!p a b d. prime p /\ d divides p /\ d divides a * b /\
               ~(p divides a) /\ ~(p divides b)
               ==> d = 1`,
    SMT_TAC[prime; PRIME_DIVPROD]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "onto")
   (CONJUNCTS_THEN2 (LABEL_TAC "cen") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "exp1") (CONJUNCTS_THEN2 (LABEL_TAC "exp2")
   (CONJUNCTS_THEN2 (LABEL_TAC "tame1") (CONJUNCTS_THEN2 (LABEL_TAC "tame2")
    STRIP_ASSUME_TAC)))))))))))) THEN
  ABBREV_TAC `h = group_kernel (G,H2) (f2:E->B)` THEN
  ABBREV_TAC `k = group_kernel (G,H1) (f1:E->A)` THEN
  SUBGOAL_THEN `(h:E->bool) subgroup_of G /\ (k:E->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "k"] THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL];
    ALL_TAC] THEN
  (*** The two hypotheses on central extensions are used here, once, for
   *** the two kernels, and then removed: as assumptions they would be
   *** conditional rewrites with a variable on the left.
   ***)
  SUBGOAL_THEN
   `(!z:E. z IN h /\ z IN k /\
           z IN derived_subgroup (subgroup_generated G h)
           ==> ~(p divides group_element_order G z)) /\
    (!z:E. z IN h /\ z IN k /\
           z IN derived_subgroup (subgroup_generated G k)
           ==> ~(p divides group_element_order G z))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ord1") (LABEL_TAC "ord2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `z:E` THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`G:E group`; `H1:A group`; `H2:B group`;
                     `f1:E->A`; `f2:E->B`]
        GROUP_CENTRAL_EXTENSION_KERNEL_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ONCE_REWRITE_TAC[GSYM(ISPECL [`G:E group`; `h:E->bool`]
        GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED)] THEN
      MATCH_MP_TAC(ISPECL
       [`p:num`; `H1:A group`; `subgroup_generated G (h:E->bool)`;
        `f1:E->A`; `z:E`] GROUP_CENTRAL_EXTENSION_ELEMENT_ORDER) THEN
      ASM_REWRITE_TAC[IN_INTER] THEN
      X_GEN_TAC `a:E` THEN STRIP_TAC THEN
      USE_THEN "tame1" MATCH_MP_TAC THEN EXISTS_TAC `f1:E->A` THEN
      ASM_REWRITE_TAC[IN_INTER];
      MP_TAC(ISPECL [`G:E group`; `H2:B group`; `H1:A group`;
                     `f2:E->B`; `f1:E->A`]
        GROUP_CENTRAL_EXTENSION_KERNEL_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "onto" (fun th -> MESON_TAC[th]);
          ONCE_REWRITE_TAC[INTER_COMM] THEN ASM_REWRITE_TAC[]];
        STRIP_TAC] THEN
      ONCE_REWRITE_TAC[GSYM(ISPECL [`G:E group`; `k:E->bool`]
        GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED)] THEN
      MATCH_MP_TAC(ISPECL
       [`p:num`; `H2:B group`; `subgroup_generated G (k:E->bool)`;
        `f2:E->B`; `z:E`] GROUP_CENTRAL_EXTENSION_ELEMENT_ORDER) THEN
      ASM_REWRITE_TAC[IN_INTER] THEN
      X_GEN_TAC `a:E` THEN STRIP_TAC THEN
      USE_THEN "tame2" MATCH_MP_TAC THEN EXISTS_TAC `f2:E->B` THEN
      ASM_REWRITE_TAC[IN_INTER]];
    ALL_TAC] THEN
  REMOVE_THEN "tame1" (K ALL_TAC) THEN REMOVE_THEN "tame2" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`G:E group`; `H1:A group`; `H2:B group`; `f1:E->A`;
                 `f2:E->B`; `m:num`; `n:num`; `c:E`]
    GROUP_CENTRAL_EXTENSION_KERNELS_DERIVED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:E` (X_CHOOSE_THEN `v:E`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `(u:E) IN h /\ (v:E) IN k` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
       (ISPEC `subgroup_generated G (h:E->bool)`
              SUBGROUP_DERIVED_SUBGROUP));
      MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
       (ISPEC `subgroup_generated G (k:E->bool)`
              SUBGROUP_DERIVED_SUBGROUP))] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:E) IN group_carrier G /\ (v:E) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:E) IN k` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul G (group_mul G u v) (group_inv G (v:E)) IN k`
    MP_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:E) IN h` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul G (group_inv G u) (group_mul G u (v:E)) IN h`
    MP_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides group_element_order G (u:E))` ASSUME_TAC THENL
   [USE_THEN "ord1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides group_element_order G (v:E))` ASSUME_TAC THENL
   [USE_THEN "ord2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order G (group_mul G u (v:E)) divides
    group_element_order G u * group_element_order G v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ELEMENT_ORDER_MUL_DIVIDES_GEN THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "cen" (MP_TAC o SPEC `u:E` o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[IN_INTER; IN_GROUP_CENTRE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL];
      SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:E group`; `group_mul G u (v:E)`]
    GROUP_ELEMENT_ORDER_EQ_1) THEN
  MP_TAC(ISPECL [`G:E group`; `group_mul G u (v:E)`; `p:num`]
    GROUP_POW_EQ_ID) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `group_element_order G (u:E)`;
    `group_element_order G (v:E)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product theorem for prod_group, and the transport of the property     *)
(* "no element of order p in the kernel and the derived subgroup of a        *)
(* central extension" along an isomorphism of the base group.                *)
(* ------------------------------------------------------------------------- *)

let GROUP_CENTRAL_EXTENSION_PROD_GROUP = prove
 (`!p (H1:A group) (H2:B group) m n.
        prime p /\
        FINITE(group_carrier H1) /\ FINITE(group_carrier H2) /\
        coprime(m,n) /\
        (!a. a IN group_carrier H1
             ==> group_pow H1 a m IN derived_subgroup H1) /\
        (!b. b IN group_carrier H2
             ==> group_pow H2 b n IN derived_subgroup H2) /\
        (!(G:E group) f c.
             group_epimorphism (G,H1) f /\
             group_kernel (G,H1) f SUBSET
             group_centralizer G (group_carrier G) /\
             c IN group_kernel (G,H1) f /\ c IN derived_subgroup G /\
             group_pow G c p = group_id G
             ==> c = group_id G) /\
        (!(G:E group) f c.
             group_epimorphism (G,H2) f /\
             group_kernel (G,H2) f SUBSET
             group_centralizer G (group_carrier G) /\
             c IN group_kernel (G,H2) f /\ c IN derived_subgroup G /\
             group_pow G c p = group_id G
             ==> c = group_id G)
        ==> !(G:E group) f c.
             group_epimorphism (G,prod_group H1 H2) f /\
             group_kernel (G,prod_group H1 H2) f SUBSET
             group_centralizer G (group_carrier G) /\
             c IN group_kernel (G,prod_group H1 H2) f /\
             c IN derived_subgroup G /\
             group_pow G c p = group_id G
             ==> c = group_id G`,
  let lemma = prove
   (`!(q:A#B) a b. q = (a,b) <=> FST q = a /\ SND q = b`,
    REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "exp1") (CONJUNCTS_THEN2 (LABEL_TAC "exp2")
   (CONJUNCTS_THEN2 (LABEL_TAC "tame1") (LABEL_TAC "tame2")))))))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM_PAIRWISE]) THEN
  SUBGOAL_THEN
   `group_kernel (G,H1) (FST o (f:E->A#B)) INTER
    group_kernel (G,H2) (SND o f) =
    group_kernel (G,prod_group H1 H2) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; group_kernel; IN_ELIM_THM; o_THM;
                PROD_GROUP; lemma] THEN
    GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:E) IN group_kernel (G,H1) (FST o (f:E->A#B)) /\
    c IN group_kernel (G,H2) (SND o f)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_INTER] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier H1 /\ b IN group_carrier H2
          ==> ?x:E. x IN group_carrier G /\
                    (FST o (f:E->A#B)) x = a /\ (SND o f) x = b`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A,b:B) IN IMAGE (f:E->A#B) (group_carrier G)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; o_THM] THEN MESON_TAC[FST; SND];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`p:num`; `G:E group`; `H1:A group`; `H2:B group`;
    `FST o (f:E->A#B)`; `SND o (f:E->A#B)`; `m:num`; `n:num`; `c:E`]
   GROUP_CENTRAL_EXTENSION_KERNELS) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CENTRAL_EXTENSION_ISOMORPHIC = prove
 (`!p (H:A group) (H':B group).
        H isomorphic_group H' /\
        (!(G:E group) f c.
             group_epimorphism (G,H) f /\
             group_kernel (G,H) f SUBSET
             group_centralizer G (group_carrier G) /\
             c IN group_kernel (G,H) f /\ c IN derived_subgroup G /\
             group_pow G c p = group_id G
             ==> c = group_id G)
        ==> !(G:E group) f c.
             group_epimorphism (G,H') f /\
             group_kernel (G,H') f SUBSET
             group_centralizer G (group_carrier G) /\
             c IN group_kernel (G,H') f /\ c IN derived_subgroup G /\
             group_pow G c p = group_id G
             ==> c = group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "tame")) THEN
  GEN_REWRITE_TAC LAND_CONV [ISOMORPHIC_GROUP_SYM] THEN
  REWRITE_TAC[isomorphic_group] THEN
  DISCH_THEN(X_CHOOSE_TAC `i:B->A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "tame" MATCH_MP_TAC THEN
  EXISTS_TAC `(i:B->A) o (f:E->B)` THEN
  SUBGOAL_THEN
   `group_kernel (G,H) ((i:B->A) o (f:E->B)) = group_kernel (G,H') f`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    REWRITE_TAC[GROUP_MONOMORPHISM_ALT_EQ] THEN STRIP_TAC THEN
    REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `x:E` THEN
    ASM_CASES_TAC `(x:E) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[group_epimorphism; group_homomorphism; SUBSET;
                  FUN_IN_IMAGE];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `H':B group` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM]]);;

(* ------------------------------------------------------------------------- *)
(* SL_2(Z/q) is perfect for a prime q >= 5 (SPECIAL_LINEAR_GROUP_PERFECT of  *)
(* Library/matrix_groups.ml with the element 2, whose square is not 1).      *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PERFECT = prove
 (`!q. prime q /\ 5 <= q
       ==> derived_subgroup
            (special_linear_group(integer_mod_ring q):(int^2^2)group) =
           group_carrier
            (special_linear_group(integer_mod_ring q):(int^2^2)group)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[derived_subgroup] THEN
  MATCH_MP_TAC SPECIAL_LINEAR_GROUP_PERFECT THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; DIMINDEX_2; ARITH] THEN
  EXISTS_TAC `&2:int` THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SUBGOAL_THEN `4 < q /\ 1 < q /\ 2 < q` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= q` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_REM_LT; INT_POS; INT_OF_NUM_LT; INT_OF_NUM_EQ;
               ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms from SL_2(Z). SL_2(Z) is the normal closure of T = [1 1; 0  *)
(* 1]: a homomorphism that kills T kills S by (S T)^3 = S^2, hence it is     *)
(* trivial. So if an epimorphism f from SL_2(Z) onto H has f(T)^n = 1, then  *)
(* x^n lies in the derived subgroup of H for every x (apply this to the      *)
(* n-th power of f followed by the projection onto the abelianization). In   *)
(* particular x^n lies in the derived subgroup of SL_2(Z/n) for every x.     *)
(* ------------------------------------------------------------------------- *)

(* Library form of SL2_T_POW (FLT/cohparanorm.ml).                           *)
let GROUP_POW_SL2_T = prove
 (`!n. group_pow (special_linear_group integer_ring) sl2_t n =
       ring_mat2 (&1) (&n) (&0) (&1)`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; SPECIAL_LINEAR_GROUP_INTEGER_MAT2; sl2_t;
                  RING_MAT2_EQ; GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

let SL2_INTEGER_HOMOMORPHISM_TRIVIAL = prove
 (`!(H:A group) (f:int^2^2->A).
        group_homomorphism (special_linear_group integer_ring,H) f /\
        f sl2_t = group_id H
        ==> !x. x IN group_carrier(special_linear_group integer_ring)
                ==> f x = group_id H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC SL2_S_T THEN
  SUBGOAL_THEN `(f:int^2^2->A) sl2_s IN group_carrier H` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:int^2^2->A) sl2_s = group_id H` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring) sl2_s
       (group_mul (special_linear_group integer_ring) sl2_t
         (group_mul (special_linear_group integer_ring) sl2_s
           (group_mul (special_linear_group integer_ring) sl2_t
             (group_mul (special_linear_group integer_ring)
                        sl2_s sl2_t)))) =
      group_mul (special_linear_group integer_ring) sl2_s sl2_s`
    (MP_TAC o AP_TERM `f:int^2^2->A`) THENL
     [REWRITE_TAC[sl2_s; sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring) sl2_t
        (group_mul (special_linear_group integer_ring) sl2_s sl2_t) IN
      group_carrier (special_linear_group integer_ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID;
      GROUP_MUL_RID; GROUP_ID; MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
    DISCH_TAC THEN MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `group_mul H ((f:int^2^2->A) sl2_s) (f sl2_s)` THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `group_kernel (special_linear_group integer_ring,H) (f:int^2^2->A)`;
    `{sl2_s,sl2_t}`] SUBGROUP_GENERATED_MINIMAL) THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL; SL2_INTEGER_GENERATED_BY_S_T] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; group_kernel;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

let SL2_INTEGER_EPIMORPHIC_IMAGE_POW_IN_DERIVED_SUBGROUP = prove
 (`!(H:A group) (f:int^2^2->A) n.
        group_epimorphism (special_linear_group integer_ring,H) f /\
        group_pow H (f sl2_t) n = group_id H
        ==> !x. x IN group_carrier H
                ==> group_pow H x n IN derived_subgroup H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  STRIP_ASSUME_TAC SL2_S_T THEN
  ABBREV_TAC `q = right_coset (H:A group) (derived_subgroup H)` THEN
  SUBGOAL_THEN `group_homomorphism (H,abelianization H) (q:A->A->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[GROUP_EPIMORPHISM_ABELIANIZATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`abelianization (H:A group)`;
    `(\a. group_pow (abelianization H) a n) o (q:A->A->bool) o
     (f:int^2^2->A)`]
   SL2_INTEGER_HOMOMORPHISM_TRIVIAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `abelianization (H:A group)` THEN
      SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING;
               ABELIAN_ABELIANIZATION] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `H:A group` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`H:A group`; `abelianization (H:A group)`;
                     `q:A->A->bool`] GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(f:int^2^2->A) sl2_t`; `n:num`]) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?y. y IN group_carrier(special_linear_group integer_ring) /\
        (f:int^2^2->A) y = x`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(x:A) IN IMAGE (f:int^2^2->A)
                (group_carrier(special_linear_group integer_ring))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`H:A group`; `abelianization (H:A group)`;
                 `q:A->A->bool`] GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXPAND_TAC "q" THEN MATCH_MP_TAC EQ_IMP THEN
  MATCH_MP_TAC ABELIANIZATION_COSET_EQ_ID THEN ASM_SIMP_TAC[GROUP_POW]);;

let SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_POW_IN_DERIVED_SUBGROUP = prove
 (`!n x. x IN group_carrier
              (special_linear_group(integer_mod_ring n):(int^2^2)group)
         ==> group_pow (special_linear_group(integer_mod_ring n)) x n IN
             derived_subgroup(special_linear_group(integer_mod_ring n))`,
  GEN_TAC THEN
  MATCH_MP_TAC SL2_INTEGER_EPIMORPHIC_IMAGE_POW_IN_DERIVED_SUBGROUP THEN
  EXISTS_TAC
   `ring_matrix_map (ring_of_int (integer_mod_ring n)):int^2^2->int^2^2` THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD] THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW
   (MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM
     (SPEC `n:num` GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD))) THEN
  DISCH_THEN(MP_TAC o SPECL [`sl2_t`; `n:num`]) THEN
  REWRITE_TAC[SL2_S_T] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GROUP_POW_SL2_T; RING_MATRIX_MAP_MAT2; SPECIAL_LINEAR_GROUP;
              RING_MATRIX_1_MAT2; INTEGER_MOD_RING_CLAUSES; RING_MAT2_EQ;
              INT_REM_REFL; INT_REM_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* The quadratic extension r[X]/(X^2 - b X - c) of a ring r, as a ring on    *)
(* the pairs (x,y), which stand for x + y X. If r is a field and the         *)
(* polynomial X^2 - b X - c has no root in r, it is a field: the norm        *)
(* x^2 + b x y - c y^2 of a nonzero element is nonzero, and the inverse is   *)
(* the conjugate (x + b y, -y) divided by the norm.                          *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_EXTENSION_RING_EXISTS = prove
 (`!(r:A ring) b c.
        b IN ring_carrier r /\ c IN ring_carrier r
        ==> ?k:(A#A)ring.
              ring_carrier k = ring_carrier r CROSS ring_carrier r /\
              ring_0 k = (ring_0 r,ring_0 r) /\
              ring_1 k = (ring_1 r,ring_0 r) /\
              (!x y. ring_neg k (x,y) = (ring_neg r x,ring_neg r y)) /\
              (!x y x' y'. ring_add k (x,y) (x',y') =
                           (ring_add r x x',ring_add r y y')) /\
              (!x y x' y'.
                   ring_mul k (x,y) (x',y') =
                   (ring_add r (ring_mul r x x')
                               (ring_mul r c (ring_mul r y y')),
                    ring_add r (ring_add r (ring_mul r x y')
                                           (ring_mul r y x'))
                               (ring_mul r b (ring_mul r y y'))))`,
  let rtm =
   `ring((ring_carrier (r:A ring)) CROSS (ring_carrier r),
         (ring_0 r,ring_0 r),
         (ring_1 r,ring_0 r),
         (\(x,y). ring_neg r x,ring_neg r y),
         (\(x,y) (x',y'). ring_add r x x',ring_add r y y'),
         (\(x,y) (x',y').
              ring_add r (ring_mul r x x') (ring_mul r c (ring_mul r y y')),
              ring_add r (ring_add r (ring_mul r x y') (ring_mul r y x'))
                         (ring_mul r (b:A) (ring_mul r y y'))))` in
  REPEAT STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE(ISPEC (rand rtm) (CONJUNCT2 ring_tybij)))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC(mk_eq(`k:(A#A)ring`,rtm)) THEN
  DISCH_TAC THEN EXISTS_TAC `k:(A#A)ring` THEN
  ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add;
                  ring_mul] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

let QUADRATIC_EXTENSION_NORM_NONZERO = prove
 (`!(r:A ring) b c x y.
      field r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
      x IN ring_carrier r /\ y IN ring_carrier r /\
      (!u. u IN ring_carrier r
           ==> ~(ring_mul r u u = ring_add r (ring_mul r b u) c)) /\
      ~(x = ring_0 r /\ y = ring_0 r)
      ==> ~(ring_sub r (ring_add r (ring_mul r x x)
                                   (ring_mul r b (ring_mul r x y)))
                       (ring_mul r c (ring_mul r y y)) = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `y:A = ring_0 r` THENL
   [UNDISCH_TAC `~(x:A = ring_0 r /\ y = ring_0 r)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL;
                 RING_ADD_RZERO; RING_SUB_RZERO; RING_0; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?v:A. v IN ring_carrier r /\ ring_mul r y v = ring_1 r`
  (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_inv r (y:A)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul r (ring_neg r x) (v:A)`) THEN
  ASM_SIMP_TAC[RING_MUL; RING_NEG] THEN
  REWRITE_TAC[] THEN RING_TAC);;

let QUADRATIC_EXTENSION_FIELD_EXISTS = prove
 (`!(r:A ring) b c.
        field r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ~(ring_mul r x x = ring_add r (ring_mul r b x) c))
        ==> ?k:(A#A)ring.
              field k /\
              ring_carrier k = ring_carrier r CROSS ring_carrier r /\
              ring_0 k = (ring_0 r,ring_0 r) /\
              ring_1 k = (ring_1 r,ring_0 r) /\
              (!x y x' y'.
                   ring_mul k (x,y) (x',y') =
                   (ring_add r (ring_mul r x x')
                               (ring_mul r c (ring_mul r y y')),
                    ring_add r (ring_add r (ring_mul r x y')
                                           (ring_mul r y x'))
                               (ring_mul r b (ring_mul r y y'))))`,
  let lemma_inv = prove
   (`!(r:A ring) b c x y w.
        b IN ring_carrier r /\ c IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r
         (ring_sub r (ring_add r (ring_mul r x x)
                                 (ring_mul r b (ring_mul r x y)))
                     (ring_mul r c (ring_mul r y y))) w = ring_1 r
        ==> ring_add r
             (ring_mul r x (ring_mul r (ring_add r x (ring_mul r b y)) w))
             (ring_mul r c (ring_mul r y (ring_mul r (ring_neg r y) w))) =
            ring_1 r /\
            ring_add r
             (ring_add r
               (ring_mul r x (ring_mul r (ring_neg r y) w))
               (ring_mul r y (ring_mul r (ring_add r x (ring_mul r b y)) w)))
             (ring_mul r b (ring_mul r y (ring_mul r (ring_neg r y) w))) =
            ring_0 r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `b:A`; `c:A`]
    QUADRATIC_EXTENSION_RING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `k:(A#A)ring` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[field] THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `b:A`; `c:A`; `x:A`; `y:A`]
    QUADRATIC_EXTENSION_NORM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n = ring_sub r (ring_add r (ring_mul r x x)
                               (ring_mul r b (ring_mul r x y)))
                   (ring_mul r c (ring_mul r y (y:A)))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?w:A. w IN ring_carrier r /\ ring_mul r n w = ring_1 r`
  (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_inv r (n:A)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul r (ring_add r x (ring_mul r b y)) (w:A)`;
    `ring_mul r (ring_neg r y) (w:A)`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_NEG]; ALL_TAC] THEN
  MATCH_MP_TAC lemma_inv THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The regular representation of the quadratic extension: x + y X acts on    *)
(* the basis 1, X by the matrix [x, c y; y, x + b y], whose determinant is   *)
(* the norm. The map is multiplicative, and so is the norm.                  *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_EXTENSION_MATRIX_MUL = prove
 (`!(r:A ring) b c x y x' y'.
        b IN ring_carrier r /\ c IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        x' IN ring_carrier r /\ y' IN ring_carrier r
        ==> ring_mat2
             (ring_add r (ring_mul r x x') (ring_mul r c (ring_mul r y y')))
             (ring_mul r c
               (ring_add r (ring_add r (ring_mul r x y') (ring_mul r y x'))
                           (ring_mul r b (ring_mul r y y'))))
             (ring_add r (ring_add r (ring_mul r x y') (ring_mul r y x'))
                         (ring_mul r b (ring_mul r y y')))
             (ring_add r
               (ring_add r (ring_mul r x x')
                           (ring_mul r c (ring_mul r y y')))
               (ring_mul r b
                 (ring_add r (ring_add r (ring_mul r x y')
                                         (ring_mul r y x'))
                             (ring_mul r b (ring_mul r y y'))))) =
            ring_matrix_mul r
             (ring_mat2 x (ring_mul r c y) y
                        (ring_add r x (ring_mul r b y)))
             (ring_mat2 x' (ring_mul r c y') y'
                        (ring_add r x' (ring_mul r b y')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_ADD] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let QUADRATIC_EXTENSION_NORM_MUL = prove
 (`!(r:A ring) b c x y x' y'.
        b IN ring_carrier r /\ c IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        x' IN ring_carrier r /\ y' IN ring_carrier r
        ==> ring_sub r
             (ring_add r
               (ring_mul r
                 (ring_add r (ring_mul r x x')
                             (ring_mul r c (ring_mul r y y')))
                 (ring_add r (ring_mul r x x')
                             (ring_mul r c (ring_mul r y y'))))
               (ring_mul r b
                 (ring_mul r
                   (ring_add r (ring_mul r x x')
                               (ring_mul r c (ring_mul r y y')))
                   (ring_add r (ring_add r (ring_mul r x y')
                                           (ring_mul r y x'))
                               (ring_mul r b (ring_mul r y y'))))))
             (ring_mul r c
               (ring_mul r
                 (ring_add r (ring_add r (ring_mul r x y')
                                         (ring_mul r y x'))
                             (ring_mul r b (ring_mul r y y')))
                 (ring_add r (ring_add r (ring_mul r x y')
                                         (ring_mul r y x'))
                             (ring_mul r b (ring_mul r y y'))))) =
            ring_mul r
             (ring_sub r (ring_add r (ring_mul r x x)
                                     (ring_mul r b (ring_mul r x y)))
                         (ring_mul r c (ring_mul r y y)))
             (ring_sub r (ring_add r (ring_mul r x' x')
                                     (ring_mul r b (ring_mul r x' y')))
                         (ring_mul r c (ring_mul r y' y')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

let QUADRATIC_EXTENSION_NORM_DET = prove
 (`!(r:A ring) b c x y.
        b IN ring_carrier r /\ c IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r (ring_mul r x (ring_add r x (ring_mul r b y)))
                       (ring_mul r (ring_mul r c y) y) =
            ring_sub r (ring_add r (ring_mul r x x)
                                   (ring_mul r b (ring_mul r x y)))
                       (ring_mul r c (ring_mul r y y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

let QUADRATIC_EXTENSION_MATRIX_REPRESENTATION = prove
 (`!(r:A ring) b c (l:(A#A)ring).
        b IN ring_carrier r /\ c IN ring_carrier r /\
        ring_carrier l = ring_carrier r CROSS ring_carrier r /\
        ring_1 l = (ring_1 r,ring_0 r) /\
        (!x y x' y'.
             ring_mul l (x,y) (x',y') =
             (ring_add r (ring_mul r x x') (ring_mul r c (ring_mul r y y')),
              ring_add r (ring_add r (ring_mul r x y') (ring_mul r y x'))
                         (ring_mul r b (ring_mul r y y'))))
        ==> ?(p:A#A->A^2^2) (nm:A#A->A).
              (!x y. nm (x,y) =
                     ring_sub r (ring_add r (ring_mul r x x)
                                            (ring_mul r b (ring_mul r x y)))
                                (ring_mul r c (ring_mul r y y))) /\
              (!u. u IN ring_carrier l ==> nm u IN ring_carrier r) /\
              (!u n. u IN ring_carrier l
                     ==> nm (ring_pow l u n) = ring_pow r (nm u) n) /\
              (!u. u IN ring_carrier l /\ nm u = ring_1 r
                   ==> p u IN group_carrier(special_linear_group r) /\
                       !n. group_pow (special_linear_group r) (p u) n =
                           group_id (special_linear_group r) <=>
                           ring_pow l u n = ring_1 l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "one")
     (LABEL_TAC "mul"))))) THEN
  ABBREV_TAC
   `nm = \(x:A,y:A). ring_sub r (ring_add r (ring_mul r x x)
                                  (ring_mul r b (ring_mul r x y)))
                       (ring_mul r c (ring_mul r y y))` THEN
  ABBREV_TAC
   `p:A#A->A^2^2 = \(x,y). ring_mat2 x (ring_mul r c y) y
                             (ring_add r x (ring_mul r b y))` THEN
  MAP_EVERY EXISTS_TAC [`p:A#A->A^2^2`; `nm:A#A->A`] THEN
  SUBGOAL_THEN
   `!x y:A. (nm:A#A->A) (x,y) =
            ring_sub r (ring_add r (ring_mul r x x)
                                   (ring_mul r b (ring_mul r x y)))
                       (ring_mul r c (ring_mul r y y))`
  (LABEL_TAC "nmdef") THENL
   [EXPAND_TAC "nm" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. (p:A#A->A^2^2) (x,y) =
            ring_mat2 x (ring_mul r c y) y (ring_add r x (ring_mul r b y))`
  (LABEL_TAC "pdef") THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u w. u IN ring_carrier l /\ w IN ring_carrier l
          ==> (nm:A#A->A) (ring_mul l u w) = ring_mul r (nm u) (nm w)`
  (LABEL_TAC "nmmul") THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QUADRATIC_EXTENSION_NORM_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u w. u IN ring_carrier l /\ w IN ring_carrier l
          ==> (p:A#A->A^2^2) (ring_mul l u w) =
              ring_matrix_mul r (p u) (p w)`
  (LABEL_TAC "pmul") THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QUADRATIC_EXTENSION_MATRIX_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
    REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `u:A#A` THEN DISCH_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[ring_pow; RING_POW; RING_MUL_LID; RING_MUL_RZERO;
                 RING_ADD_RZERO; RING_SUB_RZERO; RING_0; RING_1];
    SUBGOAL_THEN
     `!u. u IN ring_carrier l /\ (nm:A#A->A) u = ring_1 r
          ==> (p:A#A->A^2^2) u IN group_carrier(special_linear_group r)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS;
                      IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN
      ASM_SIMP_TAC[QUADRATIC_EXTENSION_NORM_DET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u n. u IN ring_carrier l
            ==> group_pow (special_linear_group r) ((p:A#A->A^2^2) u) n =
                p (ring_pow l u n)`
    ASSUME_TAC THENL
     [REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
      X_GEN_TAC `u:A#A` THEN DISCH_TAC THEN INDUCT_TAC THEN
      ASM_SIMP_TAC[group_pow; ring_pow; SPECIAL_LINEAR_GROUP; RING_POW;
                   RING_MATRIX_1_MAT2; RING_MUL_RZERO; RING_ADD_RZERO;
                   RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN ring_carrier l
          ==> ((p:A#A->A^2^2) w = ring_matrix_1 r <=> w = ring_1 l)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; RING_MATRIX_1_MAT2;
                      RING_MAT2_EQ; PAIR_EQ] THEN
      REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1];
      ALL_TAC] THEN
    X_GEN_TAC `u:A#A` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Elements of order q + 1 and q - 1 in SL_2(k), k a finite field with q     *)
(* elements. The map x |-> x^2 - x on k is not injective, hence not onto, so *)
(* some polynomial X^2 - X - e has no root in k, and the quadratic extension *)
(* by it is a field l with q^2 elements. For a primitive root w of l the     *)
(* element w^(q-1) has order q + 1 and norm 1, so its matrix lies in SL_2(k) *)
(* and has order q + 1. A diagonal matrix [w, 0; 0, 1/w] with w a primitive  *)
(* root of k has order q - 1.                                                *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_QUADRATIC_NONROOT_EXISTS = prove
 (`!k:A ring.
        field k /\ FINITE(ring_carrier k)
        ==> ?e. e IN ring_carrier k /\
                !x. x IN ring_carrier k
                    ==> ~(ring_mul k x x =
                          ring_add k (ring_mul k (ring_1 k) x) e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_carrier(k:A ring)`;
                 `\x:A. ring_sub k (ring_mul k x x) x`]
        SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL [SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~q /\ (~p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`ring_0 k:A`; `ring_1 k:A`]) THEN
    SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID;
             RING_SUB_REFL] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[] THEN RING_TAC]);;

let SPECIAL_LINEAR_GROUP_2_ELEMENT_ORDER_CARD_ADD_1 = prove
 (`!k:A ring.
        field k /\ FINITE(ring_carrier k)
        ==> ?z:A^2^2.
              z IN group_carrier(special_linear_group k) /\
              group_element_order (special_linear_group k) z =
              CARD(ring_carrier k) + 1`,
  let lemma = prove
   (`!q n. 2 <= q
           ==> ((q * q - 1) divides ((q - 1) * n) <=> (q + 1) divides n)`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `(2 + d) * (2 + d) = (d + 1) * (d + 3) + 1`;
                ARITH_RULE `(2 + d) - 1 = d + 1 /\ (2 + d) + 1 = d + 3`;
                ADD_SUB] THEN
    MATCH_MP_TAC DIVIDES_LMUL2_EQ THEN ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPEC `k:A ring` FINITE_FIELD_CARD_GE_2) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` FINITE_FIELD_QUADRATIC_NONROOT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`; `e:A`]
    QUADRATIC_EXTENSION_FIELD_EXISTS) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#A)ring` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "zero")
   (CONJUNCTS_THEN2 (LABEL_TAC "one") (LABEL_TAC "mul")))))) THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(l:(A#A)ring)) /\ CARD(ring_carrier l) = q * q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`; `e:A`; `l:(A#A)ring`]
    QUADRATIC_EXTENSION_MATRIX_REPRESENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A#A->A^2^2` (X_CHOOSE_THEN `nm:A#A->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "nmdef") (CONJUNCTS_THEN2 (LABEL_TAC "nmin")
   (CONJUNCTS_THEN2 (LABEL_TAC "nmpow") (LABEL_TAC "rep")))))) THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier l /\ ~(u = ring_0 l)
        ==> ~((nm:A#A->A) u = ring_0 k)`
  (LABEL_TAC "nmnz") THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC QUADRATIC_EXTENSION_NORM_NONZERO THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
   ["car"; "zero"; "one"; "mul"; "nmdef"] THEN
  MP_TAC(ISPEC `l:(A#A)ring` FINITE_FIELD_PRIMITIVE_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A#A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(w:A#A = ring_0 l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:(A#A)ring`; `w:A#A`]
      FINITE_INTEGRAL_DOMAIN_POW_CARD_SUB_1) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW_EQ_1; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nm:A#A->A) (ring_pow l w (q - 1)) = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `(nm:A#A->A) w`]
      FINITE_INTEGRAL_DOMAIN_POW_CARD_SUB_1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "nmpow" (K ALL_TAC) THEN
  REMOVE_THEN "rep" (MP_TAC o SPEC `ring_pow l (w:A#A) (q - 1)`) THEN
  ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN
  EXISTS_TAC `(p:A#A->A^2^2) (ring_pow l w (q - 1))` THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN
  X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN ASM_SIMP_TAC[RING_POW_EQ_1] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]);;

let SPECIAL_LINEAR_GROUP_2_ELEMENT_ORDER_CARD_SUB_1 = prove
 (`!k:A ring.
        field k /\ FINITE(ring_carrier k)
        ==> ?z:A^2^2.
              z IN group_carrier(special_linear_group k) /\
              group_element_order (special_linear_group k) z =
              CARD(ring_carrier k) - 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` FINITE_FIELD_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(w:A = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w:A`]
      FINITE_INTEGRAL_DOMAIN_POW_CARD_SUB_1) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW_EQ_1; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (w:A) IN ring_carrier k /\
    ring_mul k w (ring_inv k w) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 w (ring_0 k) (ring_0 k) (ring_inv k (w:A))` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_1];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[special_linear_group; GROUP_POW_SUBGROUP_GENERATED;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[RING_MAT2_DIAGONAL_POW; GENERAL_LINEAR_GROUP;
               RING_MATRIX_1_MAT2; RING_MAT2_EQ; RING_POW_INV] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `n:num`] RING_POW_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THEN SIMP_TAC[RING_INV_1]);;

(* ------------------------------------------------------------------------- *)
(* Lifting orders: for m dividing n an element z of SL_2(Z/m) is the         *)
(* reduction of an element w of SL_2(Z/n) (both are images of one element of *)
(* SL_2(Z)), so the order of z divides the order of w.                       *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_ELEMENT_ORDER_LIFT = prove
 (`!m n z. m divides n /\
           z IN group_carrier
                 (special_linear_group(integer_mod_ring m):(int^2^2)group)
           ==> ?w. w IN group_carrier
                         (special_linear_group(integer_mod_ring n):
                          (int^2^2)group) /\
                   group_element_order
                     (special_linear_group(integer_mod_ring m)) z divides
                   group_element_order
                     (special_linear_group(integer_mod_ring n)) w`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  MP_TAC(SPEC `m:num` GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int^2^2`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  ABBREV_TAC
   `w = ring_matrix_map (ring_of_int (integer_mod_ring (m * d)))
                        (x:int^2^2)` THEN
  SUBGOAL_THEN
   `w IN group_carrier
          (special_linear_group(integer_mod_ring (m * d)):(int^2^2)group)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MP_TAC(SPEC `m * d:num`
      GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
    REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `w:int^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m)) (x:int^2^2) =
    ring_matrix_map (ring_of_int (integer_mod_ring m)) (w:int^2^2)`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2; RING_MAT2_EQ;
                INTEGER_MOD_RING_OF_INT; GSYM INT_OF_NUM_MUL;
                INT_REM_REM_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ELEMENT_ORDER_HOMOMORPHIC_IMAGE THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
              INTEGER_MOD_RING_CHAR] THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* SL_2(Z/l^a), l prime, at an odd prime p other than l. The order of the    *)
(* group is l^(3a-2) (l - 1) (l + 1), and p divides at most one of l - 1 and *)
(* l + 1. Lifting an element of SL_2(Z/l) of order l + 1 (if p divides       *)
(* l + 1) or l - 1 (otherwise) gives a cyclic subgroup of index prime to p.  *)
(* So no central extension of SL_2(Z/l^a) has an element of order p in its   *)
(* kernel and its derived subgroup.                                          *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PRIMEPOW_CYCLIC_SUBGROUP = prove
 (`!l a p. prime l /\ ~(a = 0) /\ prime p /\ ~(p = 2) /\ ~(p = l)
           ==> ?t. t subgroup_of
                   (special_linear_group(integer_mod_ring(l EXP a)):
                    (int^2^2)group) /\
                   cyclic_group
                    (subgroup_generated
                      (special_linear_group(integer_mod_ring(l EXP a)))
                      t) /\
                   ~(p divides
                     (CARD(group_carrier
                        (special_linear_group(integer_mod_ring(l EXP a)):
                         (int^2^2)group)) DIV CARD t))`,
  let lemma_sq = prove
   (`!l. 2 <= l
         ==> (l + 1) * (l - 1) = l EXP 2 - 1 /\
             (l - 1) * (l + 1) = l EXP 2 - 1 /\
             ~(l EXP 2 - 1 = 0)`,
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    REWRITE_TAC[EXP_2;
                ARITH_RULE `(2 + d) * (2 + d) = (d + 1) * (d + 3) + 1`;
                ARITH_RULE `(2 + d) - 1 = d + 1 /\ (2 + d) + 1 = d + 3`;
                ADD_SUB; MULT_EQ_0; ADD_EQ_0; ARITH] THEN
    REWRITE_TAC[MULT_AC])
  and lemma_ar = prove
   (`!p l k i m0 m1 j.
        prime p /\ prime l /\ ~(p = l) /\ ~(m0 = 0) /\
        i * (m0 * j) = l EXP k * (m0 * m1) /\ ~(p divides m1)
        ==> ~(p divides i)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `p divides (l EXP k * m1)` MP_TAC THENL
     [SUBGOAL_THEN `(p * m0) divides ((l EXP k * m1) * m0)` MP_TAC THENL
       [SUBGOAL_THEN `(l EXP k * m1) * m0 = i * (m0 * j)` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
        UNDISCH_TAC `p divides i` THEN CONV_TAC NUMBER_RULE;
        ASM_SIMP_TAC[DIVIDES_RMUL2_EQ]];
      ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP; DIVIDES_PRIME_PRIME]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `l:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `l:num` lemma_sq) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `G = special_linear_group(integer_mod_ring(l EXP a)):(int^2^2)group` THEN
  MP_TAC(SPECL [`l:num`; `a:num`]
    HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRIMEPOW) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?z m0 m1.
        z IN group_carrier
              (special_linear_group(integer_mod_ring l):(int^2^2)group) /\
        group_element_order (special_linear_group(integer_mod_ring l)) z =
        m0 /\
        m0 * m1 = l EXP 2 - 1 /\ ~(p divides m1)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `field(integer_mod_ring l) /\
      FINITE(ring_carrier(integer_mod_ring l)) /\
      CARD(ring_carrier(integer_mod_ring l)) = l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                   CARD_INTEGER_MOD_RING; PRIME_IMP_NZ];
      ALL_TAC] THEN
    ASM_CASES_TAC `p divides (l + 1)` THENL
     [MP_TAC(ISPEC `integer_mod_ring l`
        SPECIAL_LINEAR_GROUP_2_ELEMENT_ORDER_CARD_ADD_1) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `z:int^2^2` THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`l + 1`; `l - 1`] THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      MP_TAC(SPECL [`p:num`; `l + 1`; `l - 1`] DIVIDES_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(l + 1) - (l - 1) = 2` SUBST1_TAC THENL
       [UNDISCH_TAC `2 <= l` THEN ARITH_TAC;
        ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2]];
      MP_TAC(ISPEC `integer_mod_ring l`
        SPECIAL_LINEAR_GROUP_2_ELEMENT_ORDER_CARD_SUB_1) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `z:int^2^2` THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`l - 1`; `l + 1`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `l EXP a`; `z:int^2^2`]
    SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_ELEMENT_ORDER_LIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `r = group_element_order G (w:int^2^2)` THEN
  EXISTS_TAC `group_carrier(subgroup_generated G {w:int^2^2})` THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED;
              SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED;
              CYCLIC_GROUP_GENERATED] THEN
  SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G {w:int^2^2}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(G:(int^2^2)group)` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(int^2^2)group`; `w:int^2^2`]
    CARD_CYCLIC_SUBGROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:(int^2^2)group`; `w:int^2^2`]
    GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [DIVIDES_DIV_MULT] THEN
  ABBREV_TAC `i = (l EXP (3 * a - 2) * (l EXP 2 - 1)) DIV r` THEN
  DISCH_TAC THEN
  UNDISCH_TAC `m0 divides r` THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(m0 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma_ar THEN
  MAP_EVERY EXISTS_TAC
   [`l:num`; `3 * a - 2`; `m0:num`; `m1:num`; `j:num`] THEN
  ASM_REWRITE_TAC[]);;

let SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PRIMEPOW_TAME_COPRIME = prove
 (`!l a p (G:E group) f c.
        prime l /\ ~(a = 0) /\ prime p /\ ~(p = 2) /\ ~(p = l) /\
        group_epimorphism
         (G,(special_linear_group(integer_mod_ring (l EXP a)):
             (int^2^2)group)) f /\
        group_kernel
         (G,(special_linear_group(integer_mod_ring (l EXP a)):
             (int^2^2)group)) f SUBSET
        group_centralizer G (group_carrier G) /\
        c IN group_kernel
              (G,(special_linear_group(integer_mod_ring (l EXP a)):
                  (int^2^2)group)) f /\
        c IN derived_subgroup G /\ group_pow G c p = group_id G
        ==> c = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `a:num`; `p:num`]
    SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PRIMEPOW_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`p:num`;
    `special_linear_group(integer_mod_ring (l EXP a)):(int^2^2)group`;
    `t:int^2^2->bool`; `G:E group`; `f:E->int^2^2`; `c:E`]
   GROUP_CENTRAL_EXTENSION_CYCLIC_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`l:num`; `a:num`]
    HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRIMEPOW) THEN
  ASM_SIMP_TAC[HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* SL_2(Z/n) is finite for n nonzero, and trivial for n = 1.                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_SPECIAL_LINEAR_GROUP_2_INTEGER_MOD = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_carrier
                   (special_linear_group(integer_mod_ring n):
                    (int^2^2)group))`,
  SIMP_TAC[CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD]);;

let TRIVIAL_GROUP_SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_1 = prove
 (`trivial_group(special_linear_group(integer_mod_ring 1):(int^2^2)group)`,
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; FORALL_RING_MAT2; IN_SING;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2;
              CONJUNCT1(CONJUNCT2 SPECIAL_LINEAR_GROUP);
              RING_MATRIX_1_MAT2; RING_MAT2_EQ; INTEGER_MOD_RING_CLAUSES;
              IN_INTEGER_MOD_RING_CARRIER; INT_REM_1; INT_OF_NUM_EQ;
              ARITH_EQ] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT1 th) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
  INT_ARITH_TAC);;

the_interface := central_extensions_saved_interface;;
