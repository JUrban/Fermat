(* ========================================================================= *)
(* A PERFECT PAIRING OF TWO FINITE ABELIAN GROUPS INTO THE ROOTS OF UNITY OF *)
(* 2-POWER ORDER, AND AN ELEMENT THAT ACTS THROUGH AN EXPONENT 3 MOD 4.      *)
(*                                                                           *)
(* Let G and G' be finite abelian groups and e : G x G' -> r a pairing into  *)
(* the 2^mm-th roots of unity of an integral domain r, multiplicative in     *)
(* each argument and nondegenerate on both sides. The file proves:           *)
(*  - PAIRING_SEMILINEAR_POW: if e (sg u) (sg' u') = tg (e u u'), tg raises  *)
(*    the N-th roots of unity to the power c, and sg u = u^c, sg' u' = u'^c, *)
(*    then z = e u u' has z^(c * c) = z^c.                                   *)
(*  - ROOT_OF_UNITY_TWO_POWER_SQUARE: a z with z^(2^mm) = 1 and z^(a + b) =  *)
(*    z^a, where 4 does not divide b, has z^2 = 1 (the order of z divides    *)
(*    2^mm and b).                                                           *)
(*  - PAIRING_ORTHOGONAL_CARD_LE: subgroups h of G and h' of G' with e = 1   *)
(*    on h x h' have CARD h * CARD h' <= CARD G (h' embeds into the          *)
(*    homomorphisms from G / h to the cyclic group of the roots of unity).   *)
(*  - PAIRING_SQUARE_TRIVIAL_CARD_LE: if e u u' has square 1 for u in h and  *)
(*    u' in h', then CARD h * CARD h' <= CARD G[2] * CARD G (the squares of  *)
(*    h are orthogonal to h', and h has at most CARD G[2] times as many      *)
(*    elements as squares).                                                  *)
(*  - WEIL_PAIRING_SEMILINEAR_TWO: for one semilinear pair (sg,sg') over tg  *)
(*    with exponent c = 3 mod 4 that acts by the power c on h and on h':     *)
(*    e u u' has square 1 on h x h', and the bound.                          *)
(*  - WEIL_PAIRING_INERTIA_TWO: the same for an algebraic closure k of Q, a  *)
(*    place of k over 2 and actions of its inertia group on G and G' under   *)
(*    which e is equivariant, when the inertia group acts on h and on h'     *)
(*    through the exponent of the 2^mm-th roots of unity                     *)
(*    (multiplicative_type_nat of FLT/modcurve_multtype.ml). An inertia      *)
(*    element with exponent 3 is taken from FLT/cycloinertia.ml.             *)
(* No curve and no Jacobian enters. The computation at the prime of the      *)
(* level, where c * (c - 1) is prime to the order, is in FLT/                *)
(* mg_weil_orth.ml.                                                          *)
(*                                                                           *)
(* The file needs FLT/cycloinertia.ml, FLT/finabelian.ml (read               *)
(* with num on top, then complex) and FLT/modcurve_multtype.ml; its          *)
(* text is read with num on top, then real, then int, and the interface and  *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

let mg_weil_inertia_two_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cycloinertia.ml";;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/finabelian.ml";;
type_invention_error := false;;
needs "FLT/modcurve_multtype.ml";;
type_invention_error := true;;

let mg_weil_inertia_two_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A multiplicative map between groups is a homomorphism; a pairing of       *)
(* two groups into the roots of unity of a ring, multiplicative in each      *)
(* argument, is a homomorphism into the group of units in each argument,     *)
(* and so commutes with powers.                                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_OF_MUL = prove
 (`!(G:A group) (U:B group) f.
        (!y. y IN group_carrier G ==> f y IN group_carrier U) /\
        (!y y'. y IN group_carrier G /\ y' IN group_carrier G
                ==> f(group_mul G y y') = group_mul U (f y) (f y'))
        ==> group_homomorphism (G,U) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_homomorphism] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN `f(group_id G:A) = group_id(U:B group)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`group_id G:A`; `group_id G:A`]) THEN
    REWRITE_TAC[GROUP_ID; GROUP_MUL_LID] THEN
    ASM_SMT_TAC[GROUP_MUL_LCANCEL; GROUP_MUL_RID; GROUP_ID];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:A`; `group_inv G y:A`]) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN
    ASM_MESON_TAC[GROUP_MUL_LCANCEL; GROUP_MUL_RINV; GROUP_INV]]);;

let PAIRING_UNIT_GROUP_HOMOMORPHISM = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N.
        ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y'))
        ==> (!y. y IN group_carrier G'
                 ==> group_homomorphism (G,unit_group r) (\x. e x y)) /\
            (!x. x IN group_carrier G
                 ==> group_homomorphism (G',unit_group r) (\y. e x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G'
          ==> ring_unit r ((e:A->B->K) x y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:K ring`; `(e:A->B->K) x y`; `N:num`]
      RING_UNIT_POW_EQ) THEN
    ASM_SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_MUL THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let PAIRING_POW = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N.
        ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y'))
        ==> !x y n. x IN group_carrier G /\ y IN group_carrier G'
                    ==> e (group_pow G x n) y = ring_pow r (e x y) n /\
                        e x (group_pow G' y n) = ring_pow r (e x y) n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PAIRING_UNIT_GROUP_HOMOMORPHISM) THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:B`);
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THENL
   [DISCH_THEN(MP_TAC o SPECL [`x:A`; `n:num`]);
    DISCH_THEN(MP_TAC o SPECL [`y:B`; `n:num`])] THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* An element x with x^(2^mm) = 1 and x^(a + b) = x^a, where 4 does not      *)
(* divide b, has square 1: its order divides 2^mm and b. For a group and for *)
(* the roots of unity of a ring.                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_TWO_POWER_SQUARE = prove
 (`!(G:A group) x mm a b.
        x IN group_carrier G /\ group_pow G x (2 EXP mm) = group_id G /\
        group_pow G x (a + b) = group_pow G x a /\ ~(4 divides b)
        ==> group_pow G x 2 = group_id G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_pow G (x:A) b = group_id G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `group_pow G (x:A) a`;
                   `group_pow G (x:A) b`; `group_id G:A`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       REWRITE_TAC[th]) THEN
  MP_TAC(SPEC `group_element_order G (x:A)`
    (MATCH_MP (INST [`mm:num`,`k:num`] DIVIDES_PRIMEPOW) PRIME_2)) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  DISJ_CASES_TAC(ARITH_RULE `j = 0 \/ j = 1 \/ 2 <= j`) THENL
   [ASM_REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [ASM_REWRITE_TAC[EXP_1; DIVIDES_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  SUBGOAL_THEN `4 divides b` (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `2 EXP (2 + i)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[divides] THEN MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

let ROOT_OF_UNITY_TWO_POWER_SQUARE = prove
 (`!(r:K ring) z mm a b.
        z IN ring_carrier r /\ ring_pow r z (2 EXP mm) = ring_1 r /\
        ring_pow r z (a + b) = ring_pow r z a /\ ~(4 divides b)
        ==> ring_pow r z 2 = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group(r:K ring)`; `z:K`; `mm:num`; `a:num`; `b:num`]
    GROUP_POW_TWO_POWER_SQUARE) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `z:K`; `2 EXP mm`] RING_UNIT_POW_EQ) THEN
  ASM_REWRITE_TAC[RING_UNIT_1; EXP_EQ_0; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The value of the pairing at a pair of points on which a semilinear pair   *)
(* acts by the exponent of the roots of unity.                               *)
(* ------------------------------------------------------------------------- *)

let PAIRING_SEMILINEAR_POW = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N sg sg' tg c u u'.
        ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y')) /\
        (!z. z IN ring_carrier r /\ ring_pow r z N = ring_1 r
             ==> tg z = ring_pow r z c) /\
        u IN group_carrier G /\ u' IN group_carrier G' /\
        e (sg u) (sg' u') = tg (e u u') /\
        sg u = group_pow G u c /\ sg' u' = group_pow G' u' c
        ==> ring_pow r (e u u') (c * c) = ring_pow r (e u u') c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                 `N:num`] PAIRING_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `(tg:K->K) ((e:A->B->K) u u')` THEN CONJ_TAC THENL
   [UNDISCH_THEN `(e:A->B->K) (sg u) (sg' u') = tg (e u u')`
      (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_POW; RING_POW_POW];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The n-th roots of unity of an integral domain lie in a finite cyclic      *)
(* group whose operations are those of the ring (as the local lemma of       *)
(* NONDEGENERATE_PAIRING_DOUBLE_ANNIHILATOR in FLT/finabelian.ml).           *)
(* ------------------------------------------------------------------------- *)

let ROOTS_OF_UNITY_CYCLIC_GROUP = prove
 (`!(r:K ring) n.
        integral_domain r /\ ~(n = 0)
        ==> ?U:K group. cyclic_group U /\ FINITE(group_carrier U) /\
                        group_mul U = ring_mul r /\ group_id U = ring_1 r /\
                        (!w. w IN ring_carrier r /\ ring_pow r w n = ring_1 r
                             ==> w IN group_carrier U)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:K ring`; `n:num`] INTEGRAL_DOMAIN_ROOTS_OF_UNITY_CYCLIC)
  THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LE_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(z:K) IN group_carrier(unit_group r)` ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`r:K ring`; `z:K`; `n:num`] RING_UNIT_POW_EQ) THEN
    ASM_REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  EXISTS_TAC `subgroup_generated (unit_group r) {z:K}` THEN
  REWRITE_TAC[CYCLIC_GROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED;
              UNIT_GROUP] THEN
  ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER; GROUP_ELEMENT_ORDER_EQ_0] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN ASM_MESON_TAC[];
    X_GEN_TAC `w:K` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[GSYM UNIT_GROUP_POW] THEN
    MP_TAC(ISPECL [`unit_group(r:K ring)`; `{z:K}`]
      GROUP_POW_SUBGROUP_GENERATED) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_POW THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING]]);;

(* ------------------------------------------------------------------------- *)
(* Orthogonal subgroups under a perfect pairing: CARD h * CARD h' <= CARD G. *)
(* Every y in h' gives a homomorphism from G / h to the cyclic group U of    *)
(* the roots of unity, and y is determined by it; G / h is killed by CARD U, *)
(* so it has as many homomorphisms to U as elements                          *)
(* (CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC).                                     *)
(* ------------------------------------------------------------------------- *)

let PAIRING_ORTHOGONAL_CARD_LE = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N h h'.
        abelian_group G /\ FINITE(group_carrier G) /\
        FINITE(group_carrier G') /\
        integral_domain r /\ ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y')) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G' ==> e x y = ring_1 r)
             ==> x = group_id G) /\
        (!y. y IN group_carrier G' /\
             (!x. x IN group_carrier G ==> e x y = ring_1 r)
             ==> y = group_id G') /\
        h subgroup_of G /\ h' subgroup_of G' /\
        (!x y. x IN h /\ y IN h' ==> e x y = ring_1 r)
        ==> CARD h * CARD h' <= CARD(group_carrier G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!x. x IN group_carrier G /\
        (!y. y IN group_carrier G' ==> (e:A->B->K) x y = ring_1 r)
        ==> x = group_id G` (LABEL_TAC "ndx" o EQT_INTRO) THEN
  UNDISCH_THEN
   `!y. y IN group_carrier G' /\
        (!x. x IN group_carrier G ==> (e:A->B->K) x y = ring_1 r)
        ==> y = group_id G'` (LABEL_TAC "ndy" o EQT_INTRO) THEN
  MP_TAC(ISPECL [`r:K ring`; `N:num`] ROOTS_OF_UNITY_CYCLIC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:K group` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!w k. group_pow U (w:K) k = ring_pow r w k` ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ring_pow];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                 `N:num`] PAIRING_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G'
          ==> (e:A->B->K) x y IN group_carrier U`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier G'
         ==> group_homomorphism (G,U) (\x. (e:A->B->K) x y)) /\
    (!x. x IN group_carrier G
         ==> group_homomorphism (G',U) (\y. (e:A->B->K) x y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = CARD(group_carrier(U:K group))` THEN
  SUBGOAL_THEN `!w:K. w IN group_carrier U ==> ring_pow r w d = ring_1 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`U:K group`; `w:K`; `d:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "d" THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> group_pow G x d = group_id G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "ndx" (MATCH_MP_TAC o EQT_ELIM) THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G /\
                (h':B->bool) SUBSET group_carrier G'`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_group G (h:A->bool)`; `U:K group`]
    CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC) THEN
  ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; FINITE_QUOTIENT_GROUP] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC; QUOTIENT_GROUP_POW;
                 RIGHT_COSET_ID];
    DISCH_THEN(LABEL_TAC "homs")] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  SUBGOAL_THEN
   `{right_coset G h x |x| x IN group_carrier G} =
    group_carrier(quotient_group G (h:A->bool))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[QUOTIENT_GROUP]; ALL_TAC] THEN
  REMOVE_THEN "homs" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!y. y IN h'
        ==> ?f. (group_homomorphism (quotient_group G h,U) f /\
                 EXTENSIONAL (group_carrier(quotient_group G h)) f) /\
                !x. x IN group_carrier G
                    ==> f(right_coset G h x) = (e:A->B->K) x y`
  MP_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G'` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `U:K group`; `h:A->bool`;
                   `\x:A. (e:A->B->K) x y`] QUOTIENT_GROUP_UNIVERSAL) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (group_carrier(quotient_group G (h:A->bool)))
                            (g:(A->bool)->K)` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `g:(A->bool)->K` THEN ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `right_coset G h (x:A) IN group_carrier(quotient_group G h)`
       (fun th -> ASM_SIMP_TAC[RESTRICTION; th]) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `fy:B->(A->bool)->K` THEN DISCH_THEN(LABEL_TAC "fy") THEN
  TRANS_TAC LE_TRANS `CARD(IMAGE (fy:B->(A->bool)->K) h')` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [ALL_TAC; ASM_MESON_TAC[FINITE_SUBSET]] THEN
    MAP_EVERY X_GEN_TAC [`y:B`; `y':B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G' /\ (y':B) IN group_carrier G'`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G':B group`; `y:B`; `y':B`] GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "ndy" (MATCH_MP_TAC o EQT_ELIM) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_homomorphism (G',U) (\y:B. (e:A->B->K) x y)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:B`; `y':B`] o
      MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(e:A->B->K) x y' = e x y` SUBST1_TAC THENL
     [REMOVE_THEN "fy" (fun th ->
        MP_TAC(SPEC `x:A` (CONJUNCT2(UNDISCH(SPEC `y:B` th)))) THEN
        MP_TAC(SPEC `x:A` (CONJUNCT2(UNDISCH(SPEC `y':B` th))))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ASM_SIMP_TAC[GROUP_DIV_REFL]];
    MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      USE_THEN "fy" (fun th -> SIMP_TAC[th]);
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{f | IMAGE f (group_carrier(quotient_group G (h:A->bool))) SUBSET
           group_carrier(U:K group) /\
           {x | ~(f x = (\x:A->bool. ARB:K) x)} SUBSET
           group_carrier(quotient_group G h)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICTED_FUNSPACE THEN
      ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP];
      SIMP_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `f:(A->bool)->K` THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM IN] THEN
      REWRITE_TAC[IN_EXTENSIONAL; group_homomorphism] THEN
      SIMP_TAC[SUBSET] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The squares of a subgroup h of an abelian group form a subgroup, and h    *)
(* has at most CARD G[2] times as many elements as squares.                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_SQUARES_SUBGROUP = prove
 (`!(G:A group) h.
        abelian_group G /\ h subgroup_of G
        ==> IMAGE (\x. group_pow G x 2) h subgroup_of G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_IMAGE; FORALL_IN_IMAGE_2] THEN
  REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_POW; SUBSET];
    EXISTS_TAC `group_id G:A` THEN ASM_REWRITE_TAC[GROUP_POW_ID];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `group_inv G x:A` THEN
    ASM_MESON_TAC[GROUP_INV_POW; SUBSET];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `group_mul G x y:A` THEN
    ASM_MESON_TAC[ABELIAN_GROUP_MUL_POW; SUBSET]]);;

let GROUP_SQUARES_CARD_LE = prove
 (`!(G:A group) h.
        abelian_group G /\ FINITE(group_carrier G) /\ h subgroup_of G
        ==> CARD h <=
            CARD(IMAGE (\x. group_pow G x 2) h) *
            CARD {x | x IN group_carrier G /\
                      group_pow G x 2 = group_id G}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(h:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `t2 = {x:A | x IN group_carrier G /\ group_pow G x 2 = group_id G}` THEN
  SUBGOAL_THEN `FINITE(t2:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t2" THEN ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  ABBREV_TAC `c = \w:A. @x:A. x IN h /\ group_pow G x 2 = w` THEN
  SUBGOAL_THEN
   `!x:A. x IN h
          ==> (c:A->A)(group_pow G x 2) IN h /\
              group_pow G (c(group_pow G x 2)) 2 = group_pow G x 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (\x:A. group_pow G x 2,
                      group_mul G x (group_inv G (c(group_pow G x 2)))) h)`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    SUBGOAL_THEN
     `(x:A) IN group_carrier G /\ (y:A) IN group_carrier G /\
      group_inv G ((c:A->A)(group_pow G y 2)) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM SET_TAC[]; ASM SET_TAC[];
        MATCH_MP_TAC GROUP_INV THEN ASM SET_TAC[]];
      ASM_SIMP_TAC[GROUP_MUL_RCANCEL]];
    ASM_SIMP_TAC[GSYM CARD_CROSS; FINITE_IMAGE] THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:A) IN group_carrier G /\
      (c:A->A)(group_pow G x 2) IN group_carrier G /\
      group_pow G (c(group_pow G x 2)) 2 = group_pow G x 2`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "t2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; ABELIAN_GROUP_MUL_POW] THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_MUL_RINV; GROUP_POW]]);;

(* ------------------------------------------------------------------------- *)
(* If the pairing has square 1 on h x h', then CARD h * CARD h' is at most   *)
(* CARD G[2] * CARD G: the squares of h are orthogonal to h'.                *)
(* ------------------------------------------------------------------------- *)

let PAIRING_SQUARE_TRIVIAL_CARD_LE = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N h h'.
        abelian_group G /\ FINITE(group_carrier G) /\
        FINITE(group_carrier G') /\
        integral_domain r /\ ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y')) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G' ==> e x y = ring_1 r)
             ==> x = group_id G) /\
        (!y. y IN group_carrier G' /\
             (!x. x IN group_carrier G ==> e x y = ring_1 r)
             ==> y = group_id G') /\
        h subgroup_of G /\ h' subgroup_of G' /\
        (!x y. x IN h /\ y IN h' ==> ring_pow r (e x y) 2 = ring_1 r)
        ==> CARD h * CARD h' <=
            CARD {x | x IN group_carrier G /\
                      group_pow G x 2 = group_id G} *
            CARD(group_carrier G)`,
  let lemma = prove
   (`!a b s t g:num. a <= s * t /\ s * b <= g ==> a * b <= t * g`,
    REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `(s * t) * b:num` THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(s * t) * b = t * (s * b):num`] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!x. x IN group_carrier G /\
        (!y. y IN group_carrier G' ==> (e:A->B->K) x y = ring_1 r)
        ==> x = group_id G` (LABEL_TAC "ndx" o EQT_INTRO) THEN
  UNDISCH_THEN
   `!y. y IN group_carrier G' /\
        (!x. x IN group_carrier G ==> (e:A->B->K) x y = ring_1 r)
        ==> y = group_id G'` (LABEL_TAC "ndy" o EQT_INTRO) THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                 `N:num`; `IMAGE (\x:A. group_pow G x 2) h`; `h':B->bool`]
    PAIRING_ORTHOGONAL_CARD_LE) THEN
  ASM_SIMP_TAC[GROUP_SQUARES_SUBGROUP] THEN ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                   `N:num`] PAIRING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:B`; `2`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`] GROUP_SQUARES_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC lemma THEN
  EXISTS_TAC `CARD(IMAGE (\x:A. group_pow G x 2) h)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LEMMA 2, inertia form: k an algebraic closure of Q with a place (v,m)     *)
(* over 2, the inertia group acting on G and G' with e equivariant, and      *)
(* acting on h and on h' through the exponent n of the 2^mm-th roots of      *)
(* unity. For mm >= 2 an inertia element t with t z = z^3 on these roots is  *)
(* used: z = e u u' has z^(n t) = z^3 and z^(n t * n t) = z^(n t), so z^9 =  *)
(* z^3 and z^2 = 1.                                                          *)
(* ------------------------------------------------------------------------- *)

let WEIL_PAIRING_INERTIA_TWO = prove
 (`!(k:K ring) v m (G:A group) (G':B group)
     (e:A->B->K) mm act act' n h h'.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_lies_over k (v,m) 2 /\
        abelian_group G /\ FINITE(group_carrier G) /\
        abelian_group G' /\ FINITE(group_carrier G') /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier k /\
                   ring_pow k (e x y) (2 EXP mm) = ring_1 k) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul k (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul k (e x y) (e x y')) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G' ==> e x y = ring_1 k)
             ==> x = group_id G) /\
        (!y. y IN group_carrier G' /\
             (!x. x IN group_carrier G ==> e x y = ring_1 k)
             ==> y = group_id G') /\
        (!t x y. t IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                 x IN group_carrier G /\ y IN group_carrier G'
                 ==> e (act t x) (act' t y) = t (e x y)) /\
        (!t z. t IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
               z IN ring_carrier k /\ ring_pow k z (2 EXP mm) = ring_1 k
               ==> t z = ring_pow k z (n t)) /\
        h subgroup_of G /\ h' subgroup_of G' /\
        multiplicative_type_nat G act
          (group_carrier
            (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) m)) n h /\
        multiplicative_type_nat G' act'
          (group_carrier
            (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) m)) n h'
        ==> (!u u'. u IN h /\ u' IN h'
                    ==> ring_pow k (e u u') 2 = ring_1 k) /\
            CARD h * CARD h' <=
            CARD {x | x IN group_carrier G /\
                      group_pow G x 2 = group_id G} *
            CARD(group_carrier G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[multiplicative_type_nat] THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!x. x IN group_carrier G /\
        (!y. y IN group_carrier G' ==> (e:A->B->K) x y = ring_1 k)
        ==> x = group_id G` (LABEL_TAC "ndx" o EQT_INTRO) THEN
  UNDISCH_THEN
   `!y. y IN group_carrier G' /\
        (!x. x IN group_carrier G ==> (e:A->B->K) x y = ring_1 k)
        ==> y = group_id G'` (LABEL_TAC "ndy" o EQT_INTRO) THEN
  SUBGOAL_THEN `integral_domain(k:K ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC PAIRING_SQUARE_TRIVIAL_CARD_LE THEN
    MAP_EVERY EXISTS_TAC
     [`G':B group`; `k:K ring`; `e:A->B->K`; `2 EXP mm`] THEN
    ASM_SIMP_TAC[EXP_EQ_0; ARITH_EQ]] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `u':B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN group_carrier G /\ (u':B) IN group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->K) u u' IN ring_carrier k /\
    ring_pow k (e u u') (2 EXP mm) = ring_1 k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `mm = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k ((e:A->B->K) u u') (2 EXP 0) = ring_1 k` THEN
    REWRITE_TAC[EXP] THEN
    MP_TAC(ISPECL [`k:K ring`; `(e:A->B->K) u u'`] RING_POW_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  ASM_CASES_TAC `mm = 1` THENL
   [UNDISCH_TAC `ring_pow k ((e:A->B->K) u u') (2 EXP mm) = ring_1 k` THEN
    ASM_REWRITE_TAC[EXP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= mm` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `m:K->bool`; `2`; `mm:num`;
                 `&3:int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN ANTS_TAC THENL
   [SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; EXP_EQ_0; ARITH_EQ; IN_IMAGE;
             IN_ELIM_THM] THEN
    EXISTS_TAC `3` THEN REWRITE_TAC[COPRIME_REXP] THEN
    CONV_TAC(ONCE_DEPTH_CONV COPRIME_CONV) THEN REWRITE_TAC[] THEN
    TRANS_TAC LTE_TRANS `2 EXP 2` THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:K->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "t3")))) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier k /\ ring_pow k z (2 EXP mm) = ring_1 k
        ==> (t:K->K) z = ring_pow k z (n t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k ((e:A->B->K) u u') (n (t:K->K)) = ring_pow k (e u u') 3`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(t:K->K) ((e:A->B->K) u u')` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k ((e:A->B->K) u u') (n (t:K->K) * n t) =
    ring_pow k (e u u') 9`
  (LABEL_TAC "A") THENL
   [ASM_SIMP_TAC[RING_POW_MUL] THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[RING_POW_MUL] THEN
    ASM_SIMP_TAC[RING_POW_POW; ARITH_RULE `3 * 3 = 9`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `G':B group`; `k:K ring`; `e:A->B->K`; `2 EXP mm`;
    `(act:(K->K)->A->A) t`; `(act':(K->K)->B->B) t`; `t:K->K`;
    `(n:(K->K)->num) t`; `u:A`; `u':B`] PAIRING_SEMILINEAR_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC ROOT_OF_UNITY_TWO_POWER_SQUARE THEN
  MAP_EVERY EXISTS_TAC [`mm:num`; `3`; `6`] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  ASM_REWRITE_TAC[ARITH_RULE `3 + 6 = 9`] THEN
  REMOVE_THEN "A" MP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

the_interface := mg_weil_inertia_two_saved_interface;;
type_invention_error := mg_weil_inertia_two_saved_tie;;
