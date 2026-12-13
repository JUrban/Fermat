(* ========================================================================= *)
(* Double cosets and places over a point through a Galois cover: a lower     *)
(* bound for the number of places.                                           *)
(*                                                                           *)
(* L is a finite Galois extension of k(t), k algebraically closed, with a    *)
(* homomorphism sg from a group G0 into its Galois group; gm and ks are      *)
(* subgroups of G0 and e is an intermediate field. If every element of G0    *)
(* that fixes e pointwise is a product of an element of gm and a central     *)
(* element of ks, and every element of the decomposition group of a place W  *)
(* of L over t = c is the image of an element of ks, then the double cosets  *)
(* gm b ks are at most as many as the places of e over t = c: the places     *)
(* of e that are the traces of the translates of W by sg b and sg b' are     *)
(* equal only if b and b' lie in one double coset. The opposite inequality   *)
(* (under the opposite hypotheses) is CURVE_PLACES_OVER_DOUBLE_COSETS.       *)
(*                                                                           *)
(*   GROUP_DOUBLE_COSET_EQ_OF_MEMBER   a double coset gm b ks is the double  *)
(*       coset of each of its members.                                       *)
(*   GROUP_DOUBLE_COSET_MEMBER_CENTRAL   if x a0^-1 y^-1 = a z with a in gm, *)
(*       a0 and z in ks and z central, then y lies in gm x ks.               *)
(*   GROUP_DOUBLE_COSET_AS_SETMUL   the same set as a product of a right     *)
(*       coset of gm and ks.                                                 *)
(*   CURVE_DOUBLE_COSETS_LE_PLACES_OVER   the bound.                         *)
(* ========================================================================= *)

let mg_ram_count_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvecovers.ml";;
type_invention_error := true;;

let mg_ram_count_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_num();;

(* The instance of a labelled assumption at the given terms, with its        *)
(* antecedent discharged from the assumptions.                               *)

let MGRC_USE_TAC lab tms =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Double cosets gm b ks, written as the sets of the products (x b) y, x in  *)
(* gm, y in ks.                                                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_DOUBLE_COSET_EQ_OF_MEMBER = prove
 (`!G (gm:A->bool) ks b c.
        gm subgroup_of G /\ ks subgroup_of G /\ b IN group_carrier G /\
        c IN {group_mul G (group_mul G x b) y | x,y | x IN gm /\ y IN ks}
        ==> {group_mul G (group_mul G x c) y | x,y | x IN gm /\ y IN ks} =
            {group_mul G (group_mul G x b) y | x,y | x IN gm /\ y IN ks}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))))) THEN
  SUBGOAL_THEN `(p:A) IN group_carrier G /\ (q:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `z:A` THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
  (SUBGOAL_THEN `(x:A) IN group_carrier G /\ (y:A) IN group_carrier G`
   STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC]) THENL
   [MAP_EVERY EXISTS_TAC [`group_mul G x (p:A)`; `group_mul G (q:A) y`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN GROUP_TAC;
    MAP_EVERY EXISTS_TAC
     [`group_mul G x (group_inv G (p:A))`;
      `group_mul G (group_inv G (q:A)) y`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV] THEN GROUP_TAC]);;

let GROUP_DOUBLE_COSET_MEMBER_CENTRAL = prove
 (`!G (gm:A->bool) ks x y a0 a z0.
        gm subgroup_of G /\ ks subgroup_of G /\
        x IN group_carrier G /\ y IN group_carrier G /\
        a0 IN ks /\ a IN gm /\ z0 IN ks /\
        (!d. d IN group_carrier G ==> group_mul G d z0 = group_mul G z0 d) /\
        group_mul G (group_mul G x (group_inv G a0)) (group_inv G y) =
        group_mul G a z0
        ==> y IN {group_mul G (group_mul G p x) q | p,q | p IN gm /\ q IN ks}`,
  let e1 = GROUP_RULE
   `!G x y a0 a z0:A.
        x IN group_carrier G /\ y IN group_carrier G /\
        a0 IN group_carrier G /\ a IN group_carrier G /\
        z0 IN group_carrier G
        ==> (group_mul G (group_mul G x (group_inv G a0)) (group_inv G y) =
             group_mul G a z0 <=>
             y = group_mul G (group_inv G z0)
                  (group_mul G (group_inv G a)
                               (group_mul G x (group_inv G a0))))`
  and e2 = GROUP_RULE
   `!G x a0 a z0:A.
        x IN group_carrier G /\ a0 IN group_carrier G /\
        a IN group_carrier G /\ z0 IN group_carrier G
        ==> (group_mul G (group_mul G (group_inv G a)
                                     (group_mul G x (group_inv G a0))) z0 =
             group_mul G z0 (group_mul G (group_inv G a)
                                         (group_mul G x (group_inv G a0))) <=>
             group_mul G (group_inv G z0)
                  (group_mul G (group_inv G a)
                               (group_mul G x (group_inv G a0))) =
             group_mul G (group_mul G (group_inv G a) x)
                         (group_mul G (group_inv G a0) (group_inv G z0)))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a0:A) IN group_carrier G /\ (a:A) IN group_carrier G /\
    (z0:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`group_inv G (a:A)`;
    `group_mul G (group_inv G (a0:A)) (group_inv G z0)`] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_MUL] THEN
  MP_TAC(SPEC_ALL e1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL e2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* The same double coset in the notation of the library. *)

let GROUP_DOUBLE_COSET_AS_SETMUL = prove
 (`!G (gm:A->bool) ks b.
        {group_mul G (group_mul G x b) y | x,y | x IN gm /\ y IN ks} =
        group_setmul G (right_coset G gm b) ks`,
  REWRITE_TAC[right_coset; group_setmul] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bound. The place of e attached to b is the trace on e of the          *)
(* translate of W by sg b, that is {z | z IN e /\ inverse (sg b) z IN W}:    *)
(* the restriction of W along the embedding inverse (sg b) of e into L.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_DOUBLE_COSETS_LE_PLACES_OVER = prove
 (`!k L (hL:A->B) t (G0:E group) sg gm ks e c W x.
        algebraically_closed_field k /\ field_extension (k,L) hL /\
        t IN ring_carrier L /\
        finite_extension
            (subfield_generated L (t INSERT IMAGE hL (ring_carrier k)),L) I /\
        galois_extension
            (subfield_generated L (t INSERT IMAGE hL (ring_carrier k)),L) I /\
        group_homomorphism
            (G0,galois_group
             (subfield_generated L (t INSERT IMAGE hL (ring_carrier k)),L) I)
                 sg /\
        gm subgroup_of G0 /\ ks subgroup_of G0 /\
        e subfield_of L /\
        ring_carrier(subfield_generated L
                     (t INSERT IMAGE hL (ring_carrier k))) SUBSET e /\
        (!b. b IN group_carrier G0 /\ (!y. y IN e ==> sg b y = y)
             ==> ?a z. a IN gm /\ z IN ks /\
                       (!d. d IN group_carrier G0
                            ==> group_mul G0 d z = group_mul G0 z d) /\
                       b = group_mul G0 a z) /\
        c IN ring_carrier k /\
        curve_place (k,L) hL W /\ &0 < curve_ord L W (ring_sub L t (hL c)) /\
        (!s. s IN group_carrier
                   (galois_group
                     (subfield_generated L
                       (t INSERT IMAGE hL (ring_carrier k)),L) I) /\
             IMAGE s W = W
             ==> ?a. a IN ks /\ sg a = s) /\
        x IN e /\ x = t /\
        FINITE {v | curve_place (k,subfield_generated L e) hL v /\
                    &0 < curve_ord (subfield_generated L e) v
                          (ring_sub (subfield_generated L e) x (hL c))}
        ==> FINITE {{group_mul G0 (group_mul G0 a b) a' | a,a' |
                     a IN gm /\ a' IN ks} |
                    b | b IN group_carrier G0} /\
            CARD {{group_mul G0 (group_mul G0 a b) a' | a,a' |
                   a IN gm /\ a' IN ks} |
                  b | b IN group_carrier G0} <=
            CARD {v | curve_place (k,subfield_generated L e) hL v /\
                      &0 < curve_ord (subfield_generated L e) v
                            (ring_sub (subfield_generated L e) x (hL c))}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "kac ext tL fin galx hom gm ks sub kte hE cin plW ordW hD xe \
             xt finT" THEN
  REMOVE_THEN "xt" SUBST_ALL_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(L:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `hL:A->B`; `t:B`; `c:A`;
                 `W:B->bool`] CURVE_SUBFIELD_ZERO_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `kt = subfield_generated L (t INSERT IMAGE (hL:A->B) (ring_carrier k))` THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `hL:A->B`; `t:B`; `kt:B ring`]
    CURVE_SUBFIELD_GENERATED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated L e) = (e:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (hL:A->B) (ring_carrier k) SUBSET e` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,subfield_generated L e) (hL:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (subfield_generated L e,L) (I:B->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_SUB_SUBFIELD_GENERATED]) THEN
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
  (* The elements of G0 act on L by automorphisms over kt. *)
  SUBGOAL_THEN
   `!b. b IN group_carrier G0
        ==> (sg:E->B->B) b permutes ring_carrier L /\
            ring_automorphism L (sg b) /\
            (!y. y IN ring_carrier kt ==> sg b y = y)`
  (LABEL_TAC "gal") THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GALOIS_GROUP; IN_ELIM_THM; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a b. a IN group_carrier G0 /\ b IN group_carrier G0
           ==> (sg:E->B->B) (group_mul G0 a b) = sg a o sg b) /\
    (!a. a IN group_carrier G0 ==> sg (group_inv G0 a) = inverse (sg a))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[GALOIS_GROUP];
    ALL_TAC] THEN
  (* The inverse of sg b is an embedding of e into L over k that keeps t. *)
  SUBGOAL_THEN
   `!b. b IN group_carrier G0
        ==> (!z. (sg:E->B->B) b (inverse (sg b) z) = z) /\
            (!z. inverse (sg b) (sg b z) = z) /\
            ring_homomorphism (subfield_generated L e,L) (inverse (sg b)) /\
            (!a. a IN ring_carrier k
                 ==> inverse (sg b) ((hL:A->B) a) = hL a) /\
            inverse (sg b) t = t`
  (LABEL_TAC "embi") THENL
   [X_GEN_TAC `b:E` THEN DISCH_TAC THEN
    MGRC_USE_TAC "gal" [`b:E`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES o CONJUNCT1) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MGRC_USE_TAC "gal" [`group_inv G0 (b:E)`] THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated L e:B ring`; `L:B ring`; `L:B ring`; `I:B->B`;
      `inverse ((sg:E->B->B) b)`] RING_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism]];
    ALL_TAC] THEN
  (* The restriction of W along it is a place of e over t = c. *)
  SUBGOAL_THEN
   `!b. b IN group_carrier G0
        ==> curve_place (k,subfield_generated L e) (hL:A->B)
              {z | z IN e /\ inverse ((sg:E->B->B) b) z IN W} /\
            &0 < curve_ord (subfield_generated L e)
                   {z | z IN e /\ inverse (sg b) z IN W}
                   (ring_sub L t (hL c))`
  (LABEL_TAC "vplace") THENL
   [X_GEN_TAC `b:E` THEN DISCH_TAC THEN
    MGRC_USE_TAC "embi" [`b:E`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `subfield_generated L e:B ring`; `L:B ring`; `hL:A->B`;
      `hL:A->B`; `t:B`; `t:B`; `c:A`; `inverse ((sg:E->B->B) b)`;
      `W:B->bool`] CURVE_GALOIS_EMBEDDING_PLACE) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "ordW" MP_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_POS_LT; INT_OF_NUM_LT] THEN
    REWRITE_TAC[CONJUNCT1 LT];
    ALL_TAC] THEN
  (* Two elements with the same place lie in one double coset. *)
  SUBGOAL_THEN
   `!x y. x IN group_carrier G0 /\ y IN group_carrier G0 /\
          {z:B | z IN e /\ inverse ((sg:E->B->B) x) z IN W} =
          {z | z IN e /\ inverse (sg y) z IN W}
          ==> {group_mul G0 (group_mul G0 a x) a' | a,a' |
               a IN gm /\ a' IN ks} =
              {group_mul G0 (group_mul G0 a y) a' | a,a' |
               a IN gm /\ a' IN ks}`
  (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC [`x:E`; `y:E`] THEN STRIP_TAC THEN
    MGRC_USE_TAC "embi" [`x:E`] THEN STRIP_TAC THEN
    MGRC_USE_TAC "embi" [`y:E`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `subfield_generated L e:B ring`; `L:B ring`; `hL:A->B`;
      `hL:A->B`; `t:B`; `t:B`; `inverse ((sg:E->B->B) x)`;
      `inverse ((sg:E->B->B) y)`; `W:B->bool`] CURVE_GALOIS_RESTRICT_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "hD" (MP_TAC o SPEC `s:B->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:E`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    SUBGOAL_THEN `(a0:E) IN group_carrier G0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G0:E group`; `ks:E->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MGRC_USE_TAC "embi" [`a0:E`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    SUBGOAL_THEN
     `!z. z IN e
          ==> (sg:E->B->B)
               (group_mul G0 (group_mul G0 x (group_inv G0 a0))
                             (group_inv G0 y)) z = z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; o_THM];
      ALL_TAC] THEN
    REMOVE_THEN "hE" (MP_TAC o SPEC
     `group_mul G0 (group_mul G0 x (group_inv G0 a0))
                   (group_inv G0 (y:E))`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:E` (X_CHOOSE_THEN `z0:E`
      STRIP_ASSUME_TAC)) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_DOUBLE_COSET_EQ_OF_MEMBER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_DOUBLE_COSET_MEMBER_CENTRAL THEN
    MAP_EVERY EXISTS_TAC [`a0:E`; `a:E`; `z0:E`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The count: the double cosets factor through the places. *)
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  MP_TAC(ISPECL
   [`\b:E. {group_mul G0 (group_mul G0 a b) a' | a,a' |
            a IN gm /\ a' IN ks}`;
    `\b:E. {z:B | z IN e /\ inverse ((sg:E->B->B) b) z IN W}`;
    `group_carrier (G0:E group)`] CARD_IMAGE_FACTOR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{v | curve_place (k,subfield_generated L e) (hL:A->B) v /\
             &0 < curve_ord (subfield_generated L e) v
                   (ring_sub L t (hL c))}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD (IMAGE (\b:E. {z:B | z IN e /\ inverse ((sg:E->B->B) b) z IN W})
                (group_carrier G0))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARD_SUBSET THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]);;

the_interface := mg_ram_count_saved_interface;;
type_invention_error := mg_ram_count_saved_tie;;
