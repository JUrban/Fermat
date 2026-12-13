(* ========================================================================= *)
(* A separating element from rank-one Kahler differentials (any base field), *)
(* pullbacks of single places and of pushforwards along maps with enough     *)
(* automorphisms, fixed places of an endomorphism in a Galois cover and the  *)
(* places over x = c bounded by double cosets.                               *)
(*                                                                           *)
(* A finitely generated field extension with trivial Kahler module is finite *)
(* separable (KAHLER_MODULE_TRIVIAL_IMP_SEPARABLE): over a transcendence     *)
(* basis T it is finite with trivial Kahler module, hence separable          *)
(* (SEPARABLE_EXTENSION_EQ_TRIVIAL_KAHLER_MODULE_ALT, a copy of              *)
(* FLT/smooth_defs.ml's theorem with its six lemmas, whose file is           *)
(* outside the needs closure), and a t in T would give a nonzero derivation. *)
(* With Omega = l dt, the Kahler module over k(t) is trivial, which gives    *)
(* the separating t.                                                         *)
(*                                                                           *)
(* Pullbacks: the fundamental identity lists the places of a fibre with      *)
(* their ramification indices (ITERATE_FRAG_LIST; for algebraic extensions   *)
(* with principal divisors, CURVE_DIVISOR_PULLBACK_PRINCIPAL); n = [l':l]    *)
(* distinct automorphisms over l make l' Galois over l and the Galois sum    *)
(* CURVE_DIVISOR_GALOIS_SUM applies. Fixed places: each W over a fixed place *)
(* has |Stab(W)| = e f translates s W equal to its pullback, and these add   *)
(* up to [m:l'] over the fibre (CURVE_GALOIS_FIBRE_STAB_SUM). Double cosets: *)
(* the restriction to E of IMAGE (sg b) W depends only on gm b ks            *)
(* (CURVE_DOUBLE_COSET_RESTRICT, CARD_IMAGE_FACTOR).                         *)
(*                                                                           *)
(* The fixed places of an endomorphism g are the places w with {y | y IN     *)
(* ring_carrier l' /\ g y IN w} = w. Some hypotheses are kept where the      *)
(* proofs do not need them.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 29 theorems of this file are kept.   *)

needs "FLT/curvekahler.ml";;
needs "FLT/curvegaloiscover.ml";;

(* ------------------------------------------------------------------------- *)
(* Images, group actions and double cosets                                   *)
(* ------------------------------------------------------------------------- *)

(* An image of a finite image along a factorization is finite and no larger  *)
let CARD_IMAGE_FACTOR = prove
 (`!(f:A->B) (d:A->C) s.
        FINITE (IMAGE d s) /\
        (!x y. x IN s /\ y IN s /\ d x = d y ==> f x = f y)
        ==> FINITE (IMAGE f s) /\ CARD (IMAGE f s) <= CARD (IMAGE d s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`\x:A. x IN s`; `f:A->B`; `d:A->C`]
    FUNCTION_FACTORS_LEFT_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `q:C->B`) THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s = IMAGE (q:C->B) (IMAGE (d:A->C) s)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE]]);;

(* Double cosets gm b ks only depend on the right coset gm b                 *)
let GROUP_DOUBLE_COSET_LMUL = prove
 (`!G (gm:A->bool) ks a b.
        gm subgroup_of G /\ ks subgroup_of G /\ a IN gm /\
        b IN group_carrier G
        ==> {group_mul G (group_mul G x (group_mul G a b)) y | x,y |
             x IN gm /\ y IN ks} =
            {group_mul G (group_mul G x b) y | x,y | x IN gm /\ y IN ks}`,
  REWRITE_TAC[subgroup_of] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `z:A` THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `(x:A) IN group_carrier G /\ (y:A) IN group_carrier G`
   STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THENL
   [MAP_EVERY EXISTS_TAC [`group_mul G x (a:A)`; `y:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC];
    MAP_EVERY EXISTS_TAC [`group_mul G x (group_inv G (a:A))`; `y:A`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G x (group_inv G a)) (group_mul G a b) =
      group_mul G x (b:A)`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]]);;

(* A permutation fixing e pointwise does not change the trace of a set on e  *)
let IMAGE_FIX_INTER_RESTRICT = prove
 (`!(s:B->B) u e X.
        s permutes u /\ (!y. y IN e ==> s y = y)
        ==> {y | y IN e /\ y IN IMAGE s X} = {y | y IN e /\ y IN X}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN e` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Places over x = c and double cosets                                       *)
(* ------------------------------------------------------------------------- *)

(* The restriction to e of sg(b) W only depends on the double coset gm b ks  *)
let CURVE_DOUBLE_COSET_RESTRICT = prove
 (`!(G0:E group) (kt:B ring) L sg gm ks e (W:B->bool) a b a'.
        group_homomorphism (G0,galois_group (kt,L) I) sg /\
        gm subgroup_of G0 /\ ks subgroup_of G0 /\
        (!a y. a IN gm /\ y IN e ==> sg a y = y) /\
        (!a. a IN ks ==> IMAGE (sg a) W = W) /\
        a IN gm /\ b IN group_carrier G0 /\ a' IN ks
        ==> {y | y IN e /\
                 y IN IMAGE (sg (group_mul G0 (group_mul G0 a b) a')) W} =
            {y | y IN e /\ y IN IMAGE (sg b) W}`,
  REWRITE_TAC[group_homomorphism; subgroup_of; GALOIS_GROUP] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:E) IN group_carrier G0 /\ (a':E) IN group_carrier G0`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; IMAGE_o] THEN
  MATCH_MP_TAC IMAGE_FIX_INTER_RESTRICT THEN
  EXISTS_TAC `ring_carrier(L:B ring)` THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC
   `IMAGE (sg:E->B->B) (group_carrier G0) SUBSET
    {f | f permutes ring_carrier L /\ ring_automorphism L f /\
         (!x. x IN ring_carrier kt ==> f (I x) = I x)}` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

let CURVE_PLACES_OVER_DOUBLE_COSETS = prove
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
        IMAGE sg (group_carrier G0) =
            group_carrier(galois_group
                          (subfield_generated L
                           (t INSERT IMAGE hL (ring_carrier k)),L) I) /\
        gm subgroup_of G0 /\ ks subgroup_of G0 /\
        FINITE {left_coset G0 a gm | a | a IN group_carrier G0} /\
        e subfield_of L /\
        ring_carrier(subfield_generated L
                     (t INSERT IMAGE hL (ring_carrier k))) SUBSET e /\
        (!a y. a IN gm /\ y IN e ==> sg a y = y) /\
        c IN ring_carrier k /\
        curve_place (k,L) hL W /\ &0 < curve_ord L W (ring_sub L t (hL c)) /\
        (!a. a IN ks ==> IMAGE (sg a) W = W) /\
        x IN e /\ x = t
        ==> CARD {v | curve_place (k,subfield_generated L e) hL v /\
                      &0 < curve_ord (subfield_generated L e) v
                            (ring_sub (subfield_generated L e) x (hL c))} <=
            CARD {{group_mul G0 (group_mul G0 a b) a' | a,a' |
                   a IN gm /\ a' IN ks} |
                  b | b IN group_carrier G0}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(L:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `hL:A->B`; `t:B`; `c:A`;
                 `W:B->bool`] CURVE_SUBFIELD_ZERO_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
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
  SUBGOAL_THEN `finite_extension (subfield_generated L e,L) (I:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `kt:B ring`; `L:B ring`; `e:B->bool`]
      FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub L t ((hL:A->B) c) IN e` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub (subfield_generated L e) t ((hL:A->B) c) IN
      ring_carrier (subfield_generated L e)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`IMAGE (hL:A->B) (ring_carrier k) SUBSET e`;
        `(c:A) IN ring_carrier k`] THEN
      SET_TAC[];
      ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_SUB_SUBFIELD_GENERATED]) THEN
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `FINITE (IMAGE (\b:E. {group_mul G0 (group_mul G0 a b) a' | a,a' |
                          a IN gm /\ a' IN ks}) (group_carrier G0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\b:E. {group_mul G0 (group_mul G0 a b) a' | a,a' |
              a IN gm /\ a' IN ks}`;
      `\b:E. left_coset G0 (group_inv G0 b) (gm:E->bool)`;
      `group_carrier (G0:E group)`] CARD_IMAGE_FACTOR) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{left_coset G0 a (gm:E->bool) | a | a IN group_carrier G0}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[GROUP_INV];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:E`; `y:E`] THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G0:E group`; `gm:E->bool`; `group_inv G0 (x:E)`;
                   `group_inv G0 (y:E)`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G0:E group`; `gm:E->bool`; `ks:E->bool`;
                   `group_mul G0 x (group_inv G0 (y:E))`; `y:E`]
      GROUP_DOUBLE_COSET_LMUL) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G0 /\ y IN group_carrier G0 /\
          {group_mul G0 (group_mul G0 a x) a' | a,a' |
           a IN gm /\ a' IN ks} =
          {group_mul G0 (group_mul G0 a y) a' | a,a' | a IN gm /\ a' IN ks}
          ==> {z:B | z IN e /\ z IN IMAGE ((sg:E->B->B) x) W} =
              {z | z IN e /\ z IN IMAGE (sg y) W}`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:E`; `y:E`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y:E) IN {group_mul G0 (group_mul G0 a x) a' | a,a' |
                a IN gm /\ a' IN ks}`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`group_id G0:E`; `group_id G0:E`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID] THEN
      ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:E` (X_CHOOSE_THEN `a':E`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CURVE_DOUBLE_COSET_RESTRICT THEN
    MAP_EVERY EXISTS_TAC
     [`kt:B ring`; `L:B ring`; `gm:E->bool`; `ks:E->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  MP_TAC(ISPECL
   [`\b:E. {z:B | z IN e /\ z IN IMAGE ((sg:E->B->B) b) W}`;
    `\b:E. {group_mul G0 (group_mul G0 a b) a' | a,a' |
            a IN gm /\ a' IN ks}`;
    `group_carrier (G0:E group)`] CARD_IMAGE_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD (IMAGE (\b:E. {z:B | z IN e /\ z IN IMAGE ((sg:E->B->B) b) W})
                (group_carrier G0))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [IN_IMAGE] THEN BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated L e:B ring`; `L:B ring`;
                 `hL:A->B`; `I:B->B`; `v:B->bool`]
    CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `W':B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) && rand(concl th) = `v:B->bool`)) THEN
  SUBGOAL_THEN `&0 < curve_ord L W' (ring_sub L t ((hL:A->B) c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subfield_generated L e:B ring`;
                   `L:B ring`; `hL:A->B`; `I:B->B`;
                   `{x:B | x IN e /\ x IN W'}`; `W':B->bool`;
                   `ring_sub L t ((hL:A->B) c)`] CURVE_ORD_RESTRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `subfield_generated L e:B ring`;
                   `L:B ring`; `hL:A->B`; `I:B->B`;
                   `{x:B | x IN e /\ x IN W'}`; `W':B->bool`]
      CURVE_RAMIFICATION_INDEX_POS) THEN
    ASM_SIMP_TAC[I_O_ID; I_THM; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `hL:A->B`; `t:B`; `c:A`;
                 `W':B->bool`] CURVE_SUBFIELD_ZERO_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `hL:A->B`; `t:B`; `c:A`;
                 `{y | y IN ring_carrier kt /\ I y IN (W:B->bool)}`;
                 `{y | y IN ring_carrier kt /\ I y IN (W':B->bool)}`]
    CURVE_SUBFIELD_ZERO_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `kt:B ring`; `L:B ring`; `hL:A->B`; `I:B->B`;
                 `W:B->bool`; `W':B->bool`] CURVE_PLACE_GALOIS_TRANSITIVE) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?b:E. b IN group_carrier G0 /\ r = (sg:E->B->B) b`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(r:B->B) IN group_carrier (galois_group (kt,L) I)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) &&
                rand(concl th) =
                `group_carrier (galois_group (kt,L) (I:B->B))`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `r:B->B`)) THEN
  EXISTS_TAC `b:E` THEN ASM_REWRITE_TAC[]);;
