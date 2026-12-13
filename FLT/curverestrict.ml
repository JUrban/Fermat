(* ========================================================================= *)
(* Restriction of places along a field map, the ramification index e and     *)
(* the inertia degree f.                                                     *)
(*                                                                           *)
(* For field maps h:k->l and j:l->l', the places of l' over k are taken via  *)
(* j o h. The restriction of a place w of l' is the comap {x | x IN          *)
(* ring_carrier l /\ j x IN w}, a place when l' is algebraic over l          *)
(* (CURVE_PLACE_RESTRICT); w lies over v when !x. x IN ring_carrier l ==>    *)
(* (j x IN w <=> x IN v). Every place of l has places of a finite extension  *)
(* over it, finitely many (CURVE_PLACE_RESTRICT_EXISTS, _FIBER_FINITE). With *)
(* M w the maximal ideal of w, e is ANT's ramification_index                 *)
(* (subring_generated l v,subring_generated l' w) j (M w) and f is           *)
(* residue_degree with the same arguments (the forms of                      *)
(* VALUATION_SUBRING_FUNDAMENTAL_IDENTITY): ord_w (j x) = e ord_v x          *)
(* (CURVE_ORD_RESTRICT), e is the least positive ord_w (j x)                 *)
(* (CURVE_RAMIFICATION_INDEX_ORD), deg v f = deg w                           *)
(* (CURVE_PLACE_DEGREE_RESTRICT), e f <= [l':l]                              *)
(* (CURVE_RAMIFICATION_INERTIA_LE), e and f multiply in towers and are       *)
(* invariant under automorphisms (CURVE_RAMIFICATION_INDEX_TRANS, _IMAGE,    *)
(* CURVE_INERTIA_DEGREE_TRANS, _IMAGE).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 31 theorems of this file are kept.  *)

needs "FLT/curvegalois.ml";;

(* ------------------------------------------------------------------------- *)
(* Restriction of places                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The restriction is a place                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_RESTRICT_NE = prove
 (`!k l k' l' (h:A->B) (h':D->C) (j:B->C) w.
        field_extension (k,l) h /\ ring_homomorphism (l,l') j /\
        curve_place (k',l') h' w /\
        (!c. c IN ring_carrier k ==> j(h c) IN w) /\
        ~({x | x IN ring_carrier l /\ j x IN w} = ring_carrier l)
        ==> curve_place (k,l) h {x | x IN ring_carrier l /\ j x IN w}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (STRIP_ASSUME_TAC o
    REWRITE_RULE[TAUT `~(p /\ q <=> p) <=> p /\ ~q`])) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k':D ring`; `l':C ring`; `h':D->C`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l') /\
    (!x:B. x IN ring_carrier l ==> (j x = ring_0 l' <=> x = ring_0 l)) /\
    (j:B->C)(ring_0 l) = ring_0 l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                  RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,l') ((j:B->C) o (h:A->B)) /\
    curve_place (k,l') (j o h) w`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[curve_place; o_THM; field_extension] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `\x:B. curve_ord (l':C ring) w ((j:B->C) x)`]
    CURVE_PLACE_ORDER_MAP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `z:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(j:B->C)(ring_mul l x z) = ring_mul l' (j x) (j z)` SUBST1_TAC
      THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k':D ring`; `l':C ring`; `h':D->C`; `w:C->bool`;
                     `(j:B->C) x`; `(j:B->C) z`] CURVE_ORD_MUL) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:B`; `z:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~((j:B->C)(ring_add l x z) = ring_0 l')` MP_TAC THENL
       [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(j:B->C)(ring_add l x z) = ring_add l' (j x) (j z)` SUBST1_TAC
      THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`k':D ring`; `l':C ring`; `h':D->C`; `w:C->bool`;
                     `(j:B->C) x`; `(j:B->C) z`] CURVE_ORD_ADD) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `c:A`] CURVE_ORD_CONST) THEN
      ASM_REWRITE_TAC[o_THM];
      SUBGOAL_THEN `~(y:B = ring_0 l)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_inv l y:B` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `(j:B->C) y IN ring_carrier l' /\ ~(j y = ring_0 l')`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k':D ring`; `l':C ring`; `h':D->C`; `w:C->bool`;
                     `(j:B->C) y`] CURVE_ORD_INV) THEN
      MP_TAC(ISPECL [`k':D ring`; `l':C ring`; `h':D->C`; `w:C->bool`;
                     `(j:B->C) y`] CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:B->bool` (X_CHOOSE_THEN `e:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = w0`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(w0:B->bool) SUBSET ring_carrier l` MP_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SIMP_TAC[] THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k':D ring`; `l':C ring`; `h':D->C`; `w:C->bool`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_SIMP_TAC[]);;

let CURVE_PLACE_RESTRICT = prove
 (`!k l l' (h:A->B) (j:B->C) w.
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        curve_place (k,l') (j o h) w
        ==> curve_place (k,l) h {x | x IN ring_carrier l /\ j x IN w}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l':C ring`; `h:A->B`;
                 `(j:B->C) o (h:A->B)`; `j:B->C`; `w:C->bool`]
    CURVE_PLACE_RESTRICT_NE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(w = ring_carrier(l':C ring))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `w:C->bool`]
    VALUATION_SUBRING_ALGEBRAIC_IN) THEN
  ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

let CURVE_PLACE_RESTRICT_EXISTS = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v
        ==> ?w. curve_place (k,l') (j o h) w /\
                {x | x IN ring_carrier l /\ j x IN w} = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    VALUATION_SUBRING_DVR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:C->bool` THEN
  SUBGOAL_THEN `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = v`
  (LABEL_TAC "eq") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
    ASM_REWRITE_TAC[curve_place; o_THM]] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[]];
    DISCH_TAC THEN UNDISCH_TAC `~(v = ring_carrier(l:B ring))` THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Finite fibres                                                             *)
(* ------------------------------------------------------------------------- *)

(* lying over: the maximal ideal of w contracts to the maximal ideal of v *)
let CURVE_PLACE_LIES_OVER_IDEAL = prove
 (`!l l' (j:B->C) v w x.
        field_extension (l,l') j /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        x IN ring_carrier l
        ==> ((j x IN w /\ (j x = ring_0 l' \/ ~(ring_inv l' (j x) IN w))) <=>
             (x IN v /\ (x = ring_0 l \/ ~(ring_inv l x IN v))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_inv l' ((j:B->C) x) = j(ring_inv l x)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_INV;
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0) th]));;

(* at most [l':l] places of l' lie over a place of l *)
let CURVE_PLACE_RESTRICT_FIBER_CARD_LE = prove
 (`!k l l' (h:A->B) (j:B->C) v t.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ FINITE t /\
        (!w. w IN t
             ==> curve_place (k,l') (j o h) w /\
                 !x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
        ==> CARD t <= extension_degree (l,l') j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `m = {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l v) (m:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN t
        ==> ?g. ring_homomorphism
                 (quotient_ring (subring_generated l v) m,
                  quotient_ring (subring_generated l' w)
                   {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
                 g /\
                !x. x IN v
                    ==> g(ring_coset (subring_generated l v) m x) =
                        ring_coset (subring_generated l' w)
                         {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                         ((j:B->C) x)`
  MP_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
      (!x. x IN ring_carrier l ==> ((j:B->C) x IN w <=> x IN v))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`] CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                   `subring_generated l' (w:C->bool)`; `j:B->C`;
                   `m:B->bool`;
          `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
      QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
    ANTS_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                     FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[SUBSET]];
      EXPAND_TAC "m" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `v:B->bool`;
                     `w:C->bool`; `x:B`] CURVE_PLACE_LIES_OVER_IDEAL) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:(C->bool)->(B->bool)->(C->bool)`)] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`; `m:B->bool`;
    `t:(C->bool)->bool`; `\w:C->bool. w`;
    `\w:C->bool. {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `g:(C->bool)->(B->bool)->(C->bool)`]
   VALUATION_SUBRINGS_RESIDUE_DEGREE_SUM_LE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
      (!x. x IN ring_carrier l ==> ((j:B->C) x IN w <=> x IN v))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`] CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(ARITH_RULE `(a:num) <= b ==> b <= c ==> a <= c`) THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN MATCH_MP_TAC NSUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`] THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FINITE_IMP_FIELD_EXTENSION]);;

let CURVE_PLACE_RESTRICT_FIBER_FINITE = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v
        ==> FINITE {w | curve_place (k,l') (j o h) w /\
                        !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`,
  REPEAT STRIP_TAC THEN REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(ISPECL [`extension_degree (l,l') (j:B->C) + 1`;
                 `{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                       !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`]
    CHOOSE_SUBSET_STRONG) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(C->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `t:(C->bool)->bool`]
                     CURVE_PLACE_RESTRICT_FIBER_CARD_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restriction along composites and automorphisms; evaluation                *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_RESTRICT_TRANS = prove
 (`!l l' (j:B->C) (j':C->D) w.
        ring_homomorphism (l,l') j
        ==> {x | x IN ring_carrier l /\
                 j x IN {y | y IN ring_carrier l' /\ j' y IN w}} =
            {x | x IN ring_carrier l /\ (j' o j) x IN w}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* Two maps a, b with a(t x) = s(b x)                                        *)
let CURVE_PLACE_RESTRICT_IMAGE2 = prove
 (`!l l' (a:B->C) (b:B->C) s t w.
        ring_homomorphism (l,l') a /\ ring_homomorphism (l,l') b /\
        ring_automorphism l' s /\ ring_automorphism l t /\
        (!x. x IN ring_carrier l ==> a(t x) = s(b x)) /\
        w SUBSET ring_carrier l'
        ==> {x | x IN ring_carrier l /\ a x IN IMAGE s w} =
            IMAGE t {x | x IN ring_carrier l /\ b x IN w}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u':C->C`) (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `u:B->B`) STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (l,l) (t:B->B,u)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (l',l') (s:C->C,u')`)) THEN
  SUBGOAL_THEN
   `(!x:B. x IN ring_carrier l ==> (a:B->C) x IN ring_carrier l') /\
    (!x:B. x IN ring_carrier l ==> (b:B->C) x IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier l'` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:B->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(u:B->B) x` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(s:C->C)((b:B->C)((u:B->B) x)) = s y` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(b:B->C)((u:B->B) x) = y` (fun th -> ASM_REWRITE_TAC[th])
    THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `(b:B->C) y` THEN ASM_SIMP_TAC[]]);;

let CURVE_EVAL_RESTRICT = prove
 (`!k l l' (h:A->B) (j:B->C) v w g.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
        curve_place_degree (k,l) h v = 1 /\ g IN v
        ==> curve_eval (k,l') (j o h) w (j g) = curve_eval (k,l) h v g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) v g` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
     `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`; `g:B`]
    CURVE_EVAL_IN_IDEAL) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC
  THENL [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ (g:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`;
     `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
     `(j:B->C) g`; `c:A`]
    CURVE_EVAL_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
  REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->C)((h:A->B) c)) (j g) = j(ring_sub l (h c) g)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `v:B->bool`;
                 `w:C->bool`; `ring_sub l ((h:A->B) c) g`]
    CURVE_PLACE_LIES_OVER_IDEAL) THEN
  ASM_SIMP_TAC[RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* The ramification index and the inertia degree                             *)
(* ------------------------------------------------------------------------- *)

(* j maps the valuation ring of v into that of w, and the maximal ideal of w *)
(* contracts to that of v                                                    *)
let CURVE_PLACE_RESTRICT_DATA = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> ring_monomorphism
             (subring_generated l v,subring_generated l' w) j /\
            {x | x IN ring_carrier(subring_generated l v) /\
                 j x IN {y | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))}} =
            {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_FROM_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN v` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_INV] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `x:B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let CURVE_ORD_RESTRICT = prove
 (`!k l l' (h:A->B) (j:B->C) v w x.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        x IN ring_carrier l
        ==> curve_ord l' w (j x) =
            &(ramification_index (subring_generated l v,subring_generated l' w)
                j {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
            curve_ord l v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l,l') (j:B->C)`)) THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0; INT_MUL_RZERO] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CURVE_ORD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((j:B->C) x = ring_0 l')` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[curve_ord] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN
  MP_TAC(ISPECL
   [`subring_generated l (v:B->bool)`; `subring_generated l' (w:C->bool)`;
    `l:B ring`; `l':C ring`; `j:B->C`; `I:B->B`; `I:C->C`; `j:B->C`;
    `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`; `x:B`]
   DEDEKIND_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_REWRITE_TAC[I_THM]);;

let CURVE_RAMIFICATION_INDEX_POS = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> 0 < ramification_index
                 (subring_generated l v,subring_generated l' w) j
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN REWRITE_TAC[LT_NZ] THEN
  MATCH_MP_TAC DEDEKIND_RAMIFICATION_INDEX_NONZERO THEN
  ASM_REWRITE_TAC[]);;

(* The least positive ord of an element of l                                 *)
let CURVE_RAMIFICATION_INDEX_ORD = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> (?t. t IN ring_carrier l /\ ~(t = ring_0 l) /\
                 curve_ord l' w (j t) =
                 &(ramification_index
                    (subring_generated l v,subring_generated l' w) j
                    {y | y IN w /\
                         (y = ring_0 l' \/ ~(ring_inv l' y IN w))})) /\
            (!x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
                 &0 < curve_ord l' w (j x)
                 ==> &(ramification_index
                        (subring_generated l v,subring_generated l' w) j
                        {y | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
                     <= curve_ord l' w (j x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e = ramification_index (subring_generated l v,subring_generated l' w)
          (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  THEN DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC o
      MATCH_MP CURVE_ORD_EQ_1 o
      check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
    EXISTS_TAC `t:B` THEN ASM_SIMP_TAC[INT_MUL_RID] THEN DISCH_TAC THEN
    UNDISCH_TAC `curve_ord l v (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `x:B` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `&0:int < &e` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord l v (x:B)` MP_TAC THENL
     [MP_TAC(ISPECL [`&0:int`; `curve_ord l v (x:B)`; `&e:int`]
        INT_LT_LMUL_EQ) THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`&1:int`; `curve_ord l v (x:B)`; `&e:int`]
      INT_LE_LMUL_EQ) THEN
    ASM_REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_INT_ARITH_TAC]);;

(* f as the degree of the residue field extension, with the induced map      *)
let CURVE_INERTIA_DEGREE_QUOTIENT = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> ?g. field_extension
                 (quotient_ring (subring_generated l v)
                   {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},
                  quotient_ring (subring_generated l' w)
                   {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
                 g /\
                (!y. y IN v
                     ==> g(ring_coset (subring_generated l v)
                            {y | y IN v /\
                                 (y = ring_0 l \/ ~(ring_inv l y IN v))} y) =
                         ring_coset (subring_generated l' w)
                          {y | y IN w /\
                               (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                          (j y)) /\
                residue_degree (subring_generated l v,subring_generated l' w) j
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
                extension_degree
                 (quotient_ring (subring_generated l v)
                   {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},
                  quotient_ring (subring_generated l' w)
                   {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
                 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  MP_TAC(ISPECL
   [`subring_generated l (v:B->bool)`; `subring_generated l' (w:C->bool)`;
    `j:B->C`; `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
   RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; MAXIMAL_IMP_RING_IDEAL;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(B->bool)->(C->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[field_extension] THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]);;

let CURVE_PLACE_DEGREE_RESTRICT = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> curve_place_degree (k,l) h v *
            residue_degree (subring_generated l v,subring_generated l' w) j
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
            curve_place_degree (k,l') (j o h) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(C->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `l':C ring`]
      FIELD_EXTENSION_TRANS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`;
                 `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`ring_coset (subring_generated l v)
      {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} o (h:A->B)`;
    `g:(B->bool)->(C->bool)`; `k:A ring`;
    `quotient_ring (subring_generated l v)
      {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
    `quotient_ring (subring_generated l' w)
      {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
  MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM]);;

(* the residue field extension is finite when l1 is finite over l            *)
let CURVE_INERTIA_DEGREE_FINITE = prove
 (`!k l l' (h:A->B) (j:B->C) v w g.
        finite_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        field_extension
         (quotient_ring (subring_generated l v)
           {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},
          quotient_ring (subring_generated l' w)
           {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) g /\
        (!y. y IN v
             ==> g(ring_coset (subring_generated l v)
                    {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} y) =
                 ring_coset (subring_generated l' w)
                  {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                  (j y))
        ==> finite_extension
             (quotient_ring (subring_generated l v)
               {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},
              quotient_ring (subring_generated l' w)
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN
  MP_TAC(ISPECL
   [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`;
    `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
    `{0:num}`; `\i:num. (w:C->bool)`;
    `\i:num. {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `\i:num. (g:(B->bool)->(C->bool))`]
   VALUATION_SUBRINGS_RESIDUE_DEGREE_SUM_LE) THEN
  ASM_SIMP_TAC[IN_SING; FINITE_SING; FORALL_UNWIND_THM2;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               FIELD_EXTENSION_IMP_MONOMORPHISM]);;

(* f > 0: the residue extension is finite                                    *)
let CURVE_INERTIA_DEGREE_POS = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> 0 < residue_degree
                 (subring_generated l v,subring_generated l' w) j
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(C->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `g:(B->bool)->(C->bool)`]
    CURVE_INERTIA_DEGREE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LT_NZ; EXTENSION_DEGREE_EQ_0]);;

(* The rationality of the restriction follows                                *)
let CURVE_INERTIA_DEGREE_RATIONAL = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        curve_place_degree (k,l') (j o h) w = 1
        ==> residue_degree (subring_generated l v,subring_generated l' w) j
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
  ASM_REWRITE_TAC[MULT_EQ_1] THEN SIMP_TAC[]);;

(* an independent family of n elements gives n <= the degree                 *)
let INDEPENDENT_FAMILY_LE_EXTENSION_DEGREE = prove
 (`!(h:A->B) k l n (b:num->B).
        finite_extension (k,l) h /\
        (!i. i < n ==> b i IN ring_carrier l) /\
        (!c. (!i. i < n ==> c i IN ring_carrier k) /\
             ring_sum l {i | i < n} (\i. ring_mul l (h(c i)) (b i)) = ring_0 l
             ==> !i. i < n ==> c i = ring_0 k)
        ==> n <= extension_degree (k,l) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_1 k) = ring_1 l /\ h(ring_0 k) = ring_0 l /\
    h(ring_neg k (ring_1 k)) = ring_neg l (ring_1 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
                  RING_HOMOMORPHISM_NEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i < n /\ j < n /\ (b:num->B) i = b j ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    REFUTE_THEN ASSUME_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\m:num. if m = i then ring_1 k
              else if m = j then ring_neg k (ring_1 k) else ring_0 k:A`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REPEAT COND_CASES_TAC THEN SIMP_TAC[RING_1; RING_NEG; RING_0];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l {m | m < n}
       (\m. ring_add l (if m = i then (b:num->B) i else ring_0 l)
                       (if m = j then ring_neg l (b j) else ring_0 l))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_CASES_TAC `m:num = i` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO];
        ALL_TAC] THEN
      ASM_CASES_TAC `m:num = j` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_ADD_LZERO; RING_1;
                     RING_NEG];
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN X_GEN_TAC `m:num` THEN
      DISCH_TAC THEN CONJ_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_NEG];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_NEG] THEN
    ASM_SIMP_TAC[RING_ADD_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_independent (k,l) (h:A->B) (IMAGE (b:num->B) {i | i < n})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `b:num->B`]
      FREE_BASIS_INDEPENDENT_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ind" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `IMAGE (b:num->B) {i | i < n}`]
    RING_INDEPENDENT_CARD_LE_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`b:num->B`; `{i:num | i < n}`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CARD_NUMSEG_LT] THEN
    SIMP_TAC[]]);;

(* a sum in a subring with all terms in it is the sum in the ring            *)
let RING_SUM_SUBRING_GENERATED_IN = prove
 (`!r s k (f:K->A).
        s subring_of r /\ (!x. x IN k ==> f x IN s)
        ==> ring_sum (subring_generated r s) k f = ring_sum r k f`,
  SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN REPEAT STRIP_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

(* e f is at most the degree for an extension of DVR valuation rings: the    *)
(* t^j u_i (t a uniformizer of w, u_i lifts of a residue basis) are          *)
(* independent, by the digits of DEDEKIND_EXTENSION_DIGITS                   *)
let DVR_RAMIFICATION_INERTIA_LE = prove
 (`!(j:B->C) l l' v w mv mw e f.
        finite_extension (l,l') j /\
        valuation_subring l v /\ DVR(subring_generated l v) /\
        valuation_subring l' w /\ DVR(subring_generated l' w) /\
        ring_monomorphism (subring_generated l v,subring_generated l' w) j /\
        maximal_ideal (subring_generated l v) mv /\
        maximal_ideal (subring_generated l' w) mw /\
        {x | x IN ring_carrier(subring_generated l v) /\ j x IN mw} = mv /\
        ramification_index (subring_generated l v,subring_generated l' w) j mw
        = e /\
        residue_degree (subring_generated l v,subring_generated l' w) j mw
        = f
        ==> e * f <= extension_degree (l,l') j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `f:num = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LE_0] THEN
  SUBGOAL_THEN
   `dedekind_domain (subring_generated l (v:B->bool)) /\
    dedekind_domain (subring_generated l' (w:C->bool)) /\
    ~(mv = {ring_0 (subring_generated l (v:B->bool))}) /\
    ~(mw = {ring_0 (subring_generated l' (w:C->bool))})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND] THEN CONJ_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAXIMAL_IDEAL_0]) THEN ASM_SMT_TAC[DVR];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l,l') (j:B->C)`)) THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `mv:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l':C ring`; `w:C->bool`; `mw:C->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated l v) = (v:B->bool) /\
    ring_carrier(subring_generated l' w) = (w:C->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> (j:B->C) x IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                   `subring_generated l' (w:C->bool)`; `j:B->C`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* uniformizers t of w and p of v, lifts u of a residue basis, digits *)
  MP_TAC(ISPECL [`subring_generated l' (w:C->bool)`; `mw:C->bool`]
    DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `mv:B->bool`]
    DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                 `subring_generated l' (w:C->bool)`; `j:B->C`; `mw:C->bool`;
                 `mv:B->bool`; `f:num`] RESIDUE_DEGREE_LIFTED_BASIS) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`subring_generated l (v:B->bool)`; `subring_generated l' (w:C->bool)`;
    `j:B->C`; `mw:C->bool`; `mv:B->bool`; `e:num`; `f:num`; `t:C`; `p:B`;
    `u:num->C`;
    `\a:num->num->B.
       ring_sum (subring_generated l' w) {jj | jj < e}
        (\jj. ring_mul (subring_generated l' w)
               (ring_pow (subring_generated l' w) (t:C) jj)
               (ring_sum (subring_generated l' w) {i | i < f}
                 (\i. ring_mul (subring_generated l' w)
                       ((j:B->C)(a i jj)) ((u:num->C) i))))`]
   DEDEKIND_EXTENSION_DIGITS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
    DISCH_THEN(MP_TAC o SPEC `1:num` o CONJUNCT2)] THEN
  ASM_SIMP_TAC[MULT_CLAUSES; IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_THEN(LABEL_TAC "dig") THEN
  SUBGOAL_THEN `(t:C) IN w` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!i jj. i < (f:num) /\ jj < e ==> i + f * jj < f * e`
  (LABEL_TAC "ar") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
    EXISTS_TAC `f * SUC jj` THEN CONJ_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < f * e
        ==> k MOD f < f /\ k DIV f < e /\ k MOD f + f * (k DIV f) = k`
  (LABEL_TAC "dm") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MOD_LT_EQ; RDIV_LT_EQ] THEN
    MESON_TAC[DIVISION_SIMP; ADD_SYM];
    ALL_TAC] THEN
  (* the digits sum, with the ring operations of the extension field *)
  SUBGOAL_THEN
   `!a:num->num->B.
      (!i jj. a i jj IN v)
      ==> ring_sum (subring_generated l' w) {jj | jj < e}
           (\jj. ring_mul (subring_generated l' w)
                  (ring_pow (subring_generated l' w) (t:C) jj)
                  (ring_sum (subring_generated l' w) {i | i < f}
                    (\i. ring_mul (subring_generated l' w)
                          ((j:B->C)(a i jj)) ((u:num->C) i)))) =
          ring_sum l' {jj | jj < e}
           (\jj. ring_mul l' (ring_pow l' t jj)
                  (ring_sum l' {i | i < f}
                    (\i. ring_mul l' (j(a i jj)) (u i))))`
  (LABEL_TAC "conv") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[RING_POW_SUBRING_GENERATED;
     CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBRING_GENERATED))))]
    THEN
    SUBGOAL_THEN
     `!jj. ring_sum (subring_generated l' w) {i | i < f}
            (\i. ring_mul l' ((j:B->C)((a:num->num->B) i jj))
                             ((u:num->C) i)) =
           ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i jj)) (u i))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_IN THEN
      ASM_SIMP_TAC[IN_ELIM_THM; IN_SUBRING_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_IN THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[IN_SUBRING_POW] THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IN_SUBRING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN v ==> x IN ring_carrier l) /\
    (!y:C. y IN w ==> y IN ring_carrier l') /\
    (!x:B. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l') /\
    (t:C) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  (* digits with coefficients in v of a vanishing sum lie in mv *)
  SUBGOAL_THEN
   `!d. (!k. k < f * e ==> (d:num->B) k IN v) /\
        ring_sum l' {k | k < f * e}
         (\k. ring_mul l' ((j:B->C)(d k))
               (ring_mul l' (ring_pow l' (t:C) (k DIV f))
                            ((u:num->C)(k MOD f)))) =
        ring_0 l'
        ==> !k. k < f * e ==> d k IN mv`
  (LABEL_TAC "dig1") THENL
   [X_GEN_TAC `d:num->B` THEN STRIP_TAC THEN
    ABBREV_TAC
     `a = \i jj. if i < f /\ jj < e then (d:num->B)(i + f * jj)
                 else ring_0 l` THEN
    SUBGOAL_THEN `!i jj. (a:num->num->B) i jj IN v` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN EXPAND_TAC "a" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          concl th = `!k. k < f * e ==> (d:num->B) k IN v`)) THEN
        USE_THEN "ar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_SUBRING_0]];
      ALL_TAC] THEN
    REMOVE_THEN "dig" (MP_TAC o SPEC `a:num->num->B`) THEN
    REMOVE_THEN "conv" (MP_TAC o SPEC `a:num->num->B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `ring_sum l' {jj | jj < e}
       (\jj. ring_mul l' (ring_pow l' (t:C) jj)
              (ring_sum l' {i | i < f}
                (\i. ring_mul l' ((j:B->C)((a:num->num->B) i jj))
                                  ((u:num->C) i)))) = ring_0 l'`
    (fun th -> REWRITE_TAC[th]) THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum l' {jj | jj < e}
         (\jj. ring_sum l' {i | i < f}
                (\i. ring_mul l' ((j:B->C)((a:num->num->B) i jj))
                      (ring_mul l' (ring_pow l' (t:C) jj)
                                   ((u:num->C) i))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `jj:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(BETA_RULE(ISPECL
         [`l':C ring`;
          `\i. ring_mul l' ((j:B->C)((a:num->num->B) i jj))
                           ((u:num->C) i)`;
          `ring_pow l' (t:C) jj`; `{i:num | i < f}`] RING_SUM_LMUL)) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_POW; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
          DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        MATCH_MP_TAC(RING_RULE
         `ring_mul (r:C ring) x (ring_mul r y z) =
          ring_mul r y (ring_mul r x z)`) THEN
        ASM_SIMP_TAC[RING_POW];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`l':C ring`; `f:num`; `e:num`;
        `\i jj. ring_mul l' ((j:B->C)((a:num->num->B) i jj))
                 (ring_mul l' (ring_pow l' (t:C) jj) ((u:num->C) i))`]
       RING_SUM_MOD_DIV)) THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW];
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
      FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) && rand(concl th) = `ring_0 l':C`))
      THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "dm" (MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXPAND_TAC "a" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_0 l' IN ideal_pow (subring_generated l' (w:C->bool)) mw e`
    (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(ISPECL [`subring_generated l' (w:C->bool)`;
                     `ideal_pow (subring_generated l' (w:C->bool)) mw e`]
        IN_RING_IDEAL_0) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW;
                  CONJUNCT1(CONJUNCT2 SUBRING_GENERATED)];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "am") THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "dm" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REMOVE_THEN "am" (MP_TAC o SPECL [`k MOD f`; `k DIV f`]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the e f elements t^j u_i are independent over l *)
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` (LABEL_TAC "jh") THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  MP_TAC(ISPECL
   [`j:B->C`; `l:B ring`; `l':C ring`; `f * e:num`;
    `\k. ring_mul l' (ring_pow l' (t:C) (k DIV f)) ((u:num->C) (k MOD f))`]
   INDEPENDENT_FAMILY_LE_EXTENSION_DEGREE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "dm" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->B` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`;
                 `IMAGE (c:num->B) {k | k < f * e /\ ~(c k = ring_0 l)}`]
    VALUATION_SUBRING_FINITE_MINIMUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{k:num | k < f * e}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `k0:num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:num`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `(c:num->B) k1 IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "dig1" (MP_TAC o SPEC `\k. ring_div l ((c:num->B) k) (c k1)`) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(c:num->B) k = ring_0 l` THENL
       [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV; IN_SUBRING_0];
        USE_THEN "min" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l' {k | k < f * e}
       (\k. ring_mul l' ((j:B->C)(ring_inv l ((c:num->B) k1)))
             (ring_mul l' (j(c k))
               (ring_mul l' (ring_pow l' (t:C) (k DIV f))
                            ((u:num->C) (k MOD f)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "dm" (MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[ring_div] THEN
      USE_THEN "jh" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_INV]) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:C ring) (ring_mul r x y) z =
        ring_mul r y (ring_mul r x z)`) THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL; RING_POW];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l':C ring`;
      `\k. ring_mul l' ((j:B->C)((c:num->B) k))
            (ring_mul l' (ring_pow l' (t:C) (k DIV f))
                         ((u:num->C) (k MOD f)))`;
      `(j:B->C)(ring_inv l ((c:num->B) k1))`; `{k:num | k < f * e}`]
     RING_SUM_LMUL)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "dm" (MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k1:num`) THEN ASM_REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV]);;

(* e f is at most the degree of a finite extension (for the fundamental      *)
(* inequality)                                                               *)
let CURVE_RAMIFICATION_INERTIA_LE = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> ramification_index
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
            residue_degree
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
            <= extension_degree (l,l') j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN
  MP_TAC(ISPECL
   [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`; `w:C->bool`;
    `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
    `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `ramification_index (subring_generated l v,subring_generated l' w)
      (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `residue_degree (subring_generated l v,subring_generated l' w)
      (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
   DVR_RAMIFICATION_INERTIA_LE) THEN
  ASM_REWRITE_TAC[]);;

(* the data of a tower for the composite map                                 *)
let CURVE_PLACE_LIES_OVER_TRANS = prove
 (`!k l l' l'' (h:A->B) (j:B->C) (j':C->D) v w w'.
        field_extension (l,l') j /\ field_extension (l',l'') j' /\
        curve_place (k,l'') (j' o j o h) w' /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        (!y. y IN ring_carrier l' ==> (j' y IN w' <=> y IN w))
        ==> field_extension (l,l'') (j' o j) /\
            curve_place (k,l'') ((j' o j) o h) w' /\
            (!y. y IN ring_carrier l ==> ((j' o j) y IN w' <=> y IN v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `j':C->D`; `l:B ring`; `l':C ring`;
                   `l'':D ring`] FIELD_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[GSYM o_ASSOC];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(j:B->C) y IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_CARRIER]; ASM_SIMP_TAC[]]]);;

let CURVE_RAMIFICATION_INDEX_TRANS = prove
 (`!k l l' l'' (h:A->B) (j:B->C) (j':C->D) v w w'.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        field_extension (l',l'') j' /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        curve_place (k,l'') (j' o j o h) w' /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        (!y. y IN ring_carrier l' ==> (j' y IN w' <=> y IN w))
        ==> ramification_index
             (subring_generated l v,subring_generated l'' w') (j' o j)
             {y | y IN w' /\ (y = ring_0 l'' \/ ~(ring_inv l'' y IN w'))} =
            ramification_index
             (subring_generated l' w,subring_generated l'' w') j'
             {y | y IN w' /\ (y = ring_0 l'' \/ ~(ring_inv l'' y IN w'))} *
            ramification_index
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `l'':D ring`;
                 `h:A->B`; `j:B->C`; `j':C->D`; `v:B->bool`; `w:C->bool`;
                 `w':D->bool`] CURVE_PLACE_LIES_OVER_TRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l'':D ring`; `h:A->B`;
                 `(j':C->D) o (j:B->C)`; `v:B->bool`; `w':D->bool`]
    CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `l'':D ring`;
                 `(j:B->C) o (h:A->B)`; `j':C->D`; `w:C->bool`; `w':D->bool`]
    CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA o
    check (fun th ->
      concl th = `curve_place (k,l'') ((j':C->D) o (j:B->C) o (h:A->B)) w'`))
  THEN
  MP_TAC(ISPECL
   [`subring_generated l (v:B->bool)`; `subring_generated l' (w:C->bool)`;
    `subring_generated l'' (w':D->bool)`; `j:B->C`; `j':C->D`;
    `{y:D | y IN w' /\ (y = ring_0 l'' \/ ~(ring_inv l'' y IN w'))}`]
   RAMIFICATION_INDEX_TOWER) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_INERTIA_DEGREE_TRANS = prove
 (`!k l l' l'' (h:A->B) (j:B->C) (j':C->D) v w w'.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        field_extension (l',l'') j' /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        curve_place (k,l'') (j' o j o h) w' /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        (!y. y IN ring_carrier l' ==> (j' y IN w' <=> y IN w))
        ==> residue_degree
             (subring_generated l v,subring_generated l'' w') (j' o j)
             {y | y IN w' /\ (y = ring_0 l'' \/ ~(ring_inv l'' y IN w'))} =
            residue_degree
             (subring_generated l' w,subring_generated l'' w') j'
             {y | y IN w' /\ (y = ring_0 l'' \/ ~(ring_inv l'' y IN w'))} *
            residue_degree
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `l'':D ring`;
                 `h:A->B`; `j:B->C`; `j':C->D`; `v:B->bool`; `w:C->bool`;
                 `w':D->bool`] CURVE_PLACE_LIES_OVER_TRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l'':D ring`; `h:A->B`;
                 `(j':C->D) o (j:B->C)`; `v:B->bool`; `w':D->bool`]
    CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g3:(B->bool)->(D->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `l'':D ring`;
                 `(j:B->C) o (h:A->B)`; `j':C->D`; `w:C->bool`; `w':D->bool`]
    CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:(C->bool)->(D->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:(B->bool)->(C->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  MP_TAC(ISPECL
   [`g1:(B->bool)->(C->bool)`; `g2:(C->bool)->(D->bool)`;
    `quotient_ring (subring_generated l v)
      {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
    `quotient_ring (subring_generated l' w)
      {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `quotient_ring (subring_generated l'' w')
      {y:D | y IN w' /\ (y = ring_0 l'' \/ ~(ring_inv l'' y IN w'))}`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN MATCH_MP_TAC IMAGE_EQ THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; MAXIMAL_IMP_RING_IDEAL;
               CARRIER_SUBRING_GENERATED_SUBRING; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(j:B->C) y IN w` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ASM_SIMP_TAC[o_THM]]);;

(* the images of v and w under a compatible pair are places, w over v        *)
let CURVE_PLACE_IMAGE_PAIR = prove
 (`!k l l' (h:A->B) (j:B->C) s t s' v w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j x) = j(s x)) /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> curve_place (k,l) h (IMAGE s v) /\
            curve_place (k,l') (j o h) (IMAGE s' w) /\
            (!y. y IN ring_carrier l
                 ==> (j y IN IMAGE s' w <=> y IN IMAGE s v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `field_extension (l,l') (j:B->C)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l') ((j:B->C) o (h:A->B)) w`))
  THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `s:B->B`; `s':C->C`;
                 `w:C->bool`] CURVE_PLACE_RESTRICT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = v`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* A pair (s,t) on l and s' on l' with s'(j x) = j(s x)                      *)
let CURVE_RAMIFICATION_INDEX_IMAGE = prove
 (`!k l l' (h:A->B) (j:B->C) s t s' v w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j x) = j(s x)) /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> ramification_index
             (subring_generated l (IMAGE s v),
              subring_generated l' (IMAGE s' w)) j
             {y | y IN IMAGE s' w /\
                  (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))} =
            ramification_index
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `s:B->B`; `t:A->A`; `s':C->C`; `v:B->bool`; `w:C->bool`]
    CURVE_PLACE_IMAGE_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ORD_EQ_1 o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  SUBGOAL_THEN `(s:B->B) x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `x:B`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `IMAGE (s:B->B) v`; `IMAGE (s':C->C) w`; `(s:B->B) x`]
    CURVE_ORD_RESTRICT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `v:B->bool`;
                 `x:B`] CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `j:B->C`; `s:B->B`; `s':C->C`; `w:C->bool`; `x:B`]
    CURVE_ORD_IMAGE_ALONG) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]);;

(* an automorphism induces an isomorphism of residue fields                  *)
let CURVE_PLACE_RESIDUE_IMAGE = prove
 (`!k l (h:A->B) s v.
        ring_automorphism l s /\ curve_place (k,l) h v /\
        curve_place (k,l) h (IMAGE s v)
        ==> ?g. ring_isomorphism
                 (quotient_ring (subring_generated l v)
                   {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},
                  quotient_ring (subring_generated l (IMAGE s v))
                   {y | y IN IMAGE s v /\
                        (y = ring_0 l \/ ~(ring_inv l y IN IMAGE s v))}) g /\
                !y. y IN v
                    ==> g(ring_coset (subring_generated l v)
                           {y | y IN v /\
                                (y = ring_0 l \/ ~(ring_inv l y IN v))} y) =
                        ring_coset (subring_generated l (IMAGE s v))
                         {y | y IN IMAGE s v /\
                              (y = ring_0 l \/ ~(ring_inv l y IN IMAGE s v))}
                         (s y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  SUBGOAL_THEN
   `IMAGE (s:B->B)
     {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} =
    {y | y IN IMAGE s v /\ (y = ring_0 l \/ ~(ring_inv l y IN IMAGE s v))}`
  (SUBST1_TAC o SYM) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `IMAGE (s:B->B) v`;
                   `IMAGE (s:B->B)
                     {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `v:B->bool`]
      VALUATION_SUBRING_ISOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated l (v:B->bool)`;
    `subring_generated l (IMAGE (s:B->B) v)`; `s:B->B`;
    `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`]
   RING_ISOMORPHISM_QUOTIENT_RING_IMAGE) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_ISOMORPHISM_BETWEEN_SUBRINGS THEN
  ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM]);;

let CURVE_INERTIA_DEGREE_IMAGE = prove
 (`!k l l' (h:A->B) (j:B->C) s t s' v w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j x) = j(s x)) /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> residue_degree
             (subring_generated l (IMAGE s v),
              subring_generated l' (IMAGE s' w)) j
             {y | y IN IMAGE s' w /\
                  (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))} =
            residue_degree
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `s:B->B`; `t:A->A`; `s':C->C`; `v:B->bool`; `w:C->bool`]
    CURVE_PLACE_IMAGE_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(C->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `IMAGE (s:B->B) v`; `IMAGE (s':C->C) w`]
    CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':(B->bool)->(C->bool)` (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `v:B->bool`]
    CURVE_PLACE_RESIDUE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:(B->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `s':C->C`;
                 `w:C->bool`] CURVE_PLACE_RESIDUE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg':(C->bool)->(C->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> aconv (concl th)
     `field_extension
       (quotient_ring (subring_generated l (IMAGE (s:B->B) v))
         {y | y IN IMAGE s v /\
              (y = ring_0 l \/ ~(ring_inv l y IN IMAGE s v))},
        quotient_ring (subring_generated l' (IMAGE (s':C->C) w))
         {y | y IN IMAGE s' w /\
              (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))})
       (g':(B->bool)->(C->bool))`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> aconv (concl th)
     `field_extension
       (quotient_ring (subring_generated l v)
         {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},
        quotient_ring (subring_generated l' w)
         {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
       (g:(B->bool)->(C->bool))`)) THEN
  MP_TAC(ISPECL
   [`sg:(B->bool)->(B->bool)`; `g':(B->bool)->(C->bool)`;
    `quotient_ring (subring_generated l v)
      {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
    `quotient_ring (subring_generated l (IMAGE (s:B->B) v))
      {y:B | y IN IMAGE s v /\
             (y = ring_0 l \/ ~(ring_inv l y IN IMAGE s v))}`;
    `quotient_ring (subring_generated l' (IMAGE (s':C->C) w))
      {y:C | y IN IMAGE s' w /\
             (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))}`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL
   [`g:(B->bool)->(C->bool)`; `sg':(C->bool)->(C->bool)`;
    `quotient_ring (subring_generated l v)
      {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
    `quotient_ring (subring_generated l' w)
      {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `quotient_ring (subring_generated l' (IMAGE (s':C->C) w))
      {y:C | y IN IMAGE s' w /\
             (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE s' w))}`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_SIMP_TAC[field_extension; RING_ISOMORPHISM_IMP_MONOMORPHISM;
               EXTENSION_DEGREE_ISOMORPHISM; MULT_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN MATCH_MP_TAC IMAGE_EQ THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; MAXIMAL_IMP_RING_IDEAL;
               CARRIER_SUBRING_GENERATED_SUBRING; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) y IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) y IN IMAGE s v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM]);;
