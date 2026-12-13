(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE ACTION OF INERTIA ON    *)
(* THE PLACES OF THE ANNULI, AND THE MONODROMY IN TERMS OF NODE UNITS.       *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml: a function field l over a valued field k, two charts    *)
(* with one residue curve fb, m annuli adom e with parameters t1 e) and a    *)
(* semilinear automorphism (sg,tg) that keeps the absolute value, this file  *)
(* reads the specialization of the class of sg d - d off the values of the   *)
(* annulus parameters at the places of the divisor d.                        *)
(*                                                                           *)
(* THE DIRECTION OF THE QUOTIENT. By CURVE_COVER_EQUAL_DEPTH_NODE_UNIT of    *)
(* FLT/mg_cover_unit.ml the class of p1 - p0, for two places of the          *)
(* annulus e with parameter values ca at p0 and cb at p1 of the same         *)
(* absolute value, specializes to the node unit with the value s (ca / cb)   *)
(* at the node pair (xs e,xt e). Here p0 = P, p1 = sg P, ca = c and cb =     *)
(* tg c: the class of sg P - P has the node unit s (c / tg c), the INVERSE   *)
(* of the residue class of tg c / c.                                         *)
(*                                                                           *)
(*  1. ONE PLACE (CURVE_COVER_SEMILINEAR_PARAMETER_VALUE, CURVE_COVER_       *)
(*     SEMILINEAR_PLACE_NODE_UNIT, CURVE_COVER_INERTIAL_PLACE_NODE_UNIT,     *)
(*     CURVE_COVER_AUTOMORPHISM_PLACE_NODE_UNIT). If sg fixes the parameter  *)
(*     t1 e and maps a place P of the annulus e into that annulus, then      *)
(*     t1 e has the value tg c at sg P, c its value at P, the class of       *)
(*     sg P - P is good, and its specialization is the node unit with the    *)
(*     value s (c / tg c) at (xs e,xt e) and 1 at the other node pairs.      *)
(*     This holds for curve_cover_inertial of FLT/mg_cover_defs.ml and       *)
(*     for an automorphism of the covering (curve_cover_automorphism of      *)
(*     FLT/mg_cover_group_defs.ml) that keeps the annulus e and fixes        *)
(*     its parameter.                                                        *)
(*  2. EVERY DIVISOR (CURVE_COVER_DEPTH_MAP_NODE_UNIT, CURVE_COVER_INERT_    *)
(*     NODE_UNIT, CURVE_COVER_INERTIAL_NODE_UNIT, and the product forms      *)
(*     CURVE_COVER_DEPTH_MAP_NODE_UNIT_PRODUCT, CURVE_COVER_INERTIAL_NODE_   *)
(*     UNIT_PRODUCT). Write t_e(d) for the product, over the places P of d   *)
(*     in the annulus e, of the values of t1 e at P to the multiplicities    *)
(*     d(P), an element of k. For a map u of the places that keeps the two   *)
(*     chart domains with their place maps and every annulus with the        *)
(*     absolute value of its parameter, and for EVERY divisor d: the class   *)
(*     of u d - d is good and its specialization is a node unit, with the    *)
(*     value s (t_e(d) / t_e(u d)) at (xs e,xt e).                           *)
(*     For an inertial map (the identity on the residue curve and on the     *)
(*     crossings) u is the action of sg; when sg fixes the parameters,       *)
(*     t_e(sg d) = tg (t_e(d)): the node unit of sg d - d at the crossing e  *)
(*     is s (t_e(d) / tg (t_e(d))). The proof is an induction over the       *)
(*     divisor: a place of a chart contributes the trivial node unit, a      *)
(*     place of an annulus the node unit of 1 (equal depth), and both the    *)
(*     specialization and the node unit map are homomorphisms. THE PRODUCT   *)
(*     FORM: the same unit is the product, over the places P of d in the     *)
(*     annulus e, of s (c_P / tg c_P)^d(P), c_P the value of t1 e at P: the  *)
(*     product of the node units of the classes sg P - P of 1.               *)
(*  3. THE MONODROMY WITHOUT A HYPOTHESIS ON THE VALUE GROUP (CURVE_COVER_   *)
(*     INERTIAL_CLASS_NODE_UNIT, CURVE_COVER_KERNEL_DEPTH_MAP_SP_PAIR,       *)
(*     CURVE_COVER_KERNEL_INERT_SP_PAIR, CURVE_COVER_KERNEL_INERT_MONODROMY, *)
(*     CURVE_COVER_KERNEL_GROUP_MONODROMY, CURVE_COVER_KERNEL_GROUP_GOOD_    *)
(*     CLASS). For a class x of Pic0 with a divisor d and sg inertial, the   *)
(*     class sg x - x is good and specializes to the node unit of 2. Since   *)
(*     a node unit has the trivial pair of Pic0 classes, the theorems        *)
(*     CURVE_COVER_DEPTH_MAP_SP_PAIR, CURVE_COVER_INERT_SP_PAIR, CURVE_      *)
(*     COVER_INERT_MONODROMY, CURVE_COVER_GROUP_MONODROMY and CURVE_COVER_   *)
(*     GROUP_GOOD_CLASS of FLT/mg_cover_group.ml hold without their          *)
(*     hypothesis valuation_values_rational: they are proved again here      *)
(*     with the same conclusions.                                            *)
(*  4. THE TAME CHARACTER (REGULAR_PROLONGATION_INERTIAL_RESIDUE,            *)
(*     REGULAR_PROLONGATION_INERTIAL_RESIDUE_POW, _ZPOW, CURVE_COVER_        *)
(*     INERTIAL_PLACE_NODE_UNIT_POW, CURVE_COVER_INERTIAL_NODE_UNIT_ZPOW,    *)
(*     TAME_CHARACTER_INERTIAL_RESIDUE, TAME_CHARACTER_INERTIAL_UNIT_MUL_    *)
(*     POW, CURVE_COVER_INERTIAL_PLACE_NODE_UNIT_TAME). Let tg act as the    *)
(*     identity on the residue field. For c = u z^j, u a unit of v:          *)
(*     s (c / tg c) = s (z / tg z)^j. So a place P of the annulus e whose    *)
(*     parameter value is a unit times z^j (z = pv: P has the depth j) has   *)
(*     the node unit s (z / tg z)^j, and a divisor d whose logarithmic sum   *)
(*     on the annulus e is j_e log abv z has the node unit s (z / tg z)^j_e  *)
(*     at e, j_e an integer. In the notion tame_character of FLT/            *)
(*     qbar.ml (the class of tg z / z in the residue ring of v at its        *)
(*     maximal ideal mi): an element a of v represents tame_character        *)
(*     (k,v,mi) z tg if and only if s a = s (tg z / z); the tame character   *)
(*     of tg at u z^j is the j-th power of the one at z; and the node unit   *)
(*     of sg P - P is the inverse of the j-th power of s a, a any            *)
(*     representative of the tame character of tg at z. (The values of       *)
(*     tame_character are cosets, those of a node unit lie in the residue    *)
(*     curve: the residue map s carries the one to the other.)               *)
(*                                                                           *)
(* GENERAL LEMMAS (the first section): CURVE_GLUED_NODE_UNIT_HOMOMORPHISM,   *)
(* _DIV, CURVE_GLUED_NODE_UNIT_TO_PIC0_PAIR (in FLT/curvegluedpic0.ml        *)
(* the first and the third are local lemmas); FRAG_VALUE_SUPERSET, _0, _OF,  *)
(* _NONZERO, _ADD, _SUB, _LOG (products over the support of a frag with      *)
(* integer exponents); FIELD_HOMOMORPHISM_UNIT_GROUP_ZPOW;                   *)
(* ABSOLUTE_VALUE_UNIT_GROUP_ZPOW_LOG; REGULAR_PROLONGATION_RESIDUE_RATIOS,  *)
(* _RESIDUE_POW, _RESIDUE_ZPOW, REGULAR_PROLONGATION_INERTIAL_RESIDUE, _POW, *)
(* _ZPOW, REGULAR_PROLONGATION_RESIDUE_RATIO_MUL, _RATIO_ZPOW,               *)
(* _RATIO_PRODUCT.                                                           *)
(*                                                                           *)
(* The file needs FLT/mg_cover_unit.ml, FLT/mg_cover_keraut.ml               *)
(* and FLT/qbar.ml; its text is read with num on top, then real, then        *)
(* int, and the interface and type_invention_error are restored at the end.  *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 50 theorems of this file are kept.  *)

let mg_cover_inertia_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_unit.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_keraut.ml";;
type_invention_error := false;;
needs "FLT/qbar.ml";;
needs "Library/ringtheory_lemmas.ml";;
type_invention_error := true;;

let mg_cover_inertia_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The node unit map is a group homomorphism from the families of units at   *)
(* the node pairs to the glued Pic0 (in FLT/curvegluedpic0.ml it is a        *)
(* local lemma of CURVE_GLUED_KERNEL_TORSION_CARD and of three more          *)
(* theorems; the proof is the one given there). Pointwise: quotients.        *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_NODE_UNIT_HOMOMORPHISM = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_homomorphism
             (product_group gs (\s:(B->bool)#(B->bool). unit_group k),
              curve_glued_pic0 (k,l) h gs)
             (curve_glued_node_unit (k,l) h gs)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_glued_node_unit (k,l) (h:A->B) gs =
    right_coset
     (subgroup_generated (curve_gluing_group (k,l) h gs)
                         (curve_glued_admissible (k,l) h gs))
     (curve_glued_principal (k,l) h gs INTER
      curve_glued_admissible (k,l) h gs) o
    (\u. (frag_0:(B->bool)frag,frag_0:(B->bool)frag,u))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; curve_glued_node_unit;
                RIGHT_COSET_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[curve_glued_pic0] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `subgroup_generated (curve_gluing_group (k,l) (h:A->B) gs)
                       (curve_glued_admissible (k,l) h gs)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; cgp_admissible_subgroup]
     THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; cgp_gluing_ops;
                FRAG_MODULE `!x:C frag. frag_add frag_0 x = x`;
                curve_glued_admissible; IN_ELIM_THM;
                DEST_FRAG_0; CURVE_DIVISOR_DEGREE_0; FST; SND] THEN
    REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP;
                IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
    SIMP_TAC[PRODUCT_GROUP; UNIT_GROUP; IN_ELIM_THM];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
    MATCH_MP_TAC cgp_principal_admissible_subgroup THEN
    ASM_REWRITE_TAC[]]);;

let CURVE_GLUED_NODE_UNIT_DIV = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) u u'.
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
        u IN group_carrier
              (product_group gs (\s:(B->bool)#(B->bool). unit_group k)) /\
        u' IN group_carrier
               (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
        ==> curve_glued_node_unit (k,l) h gs
              (group_div
                (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
                u u') =
            group_div (curve_glued_pic0 (k,l) h gs)
              (curve_glued_node_unit (k,l) h gs u)
              (curve_glued_node_unit (k,l) h gs u')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
    CURVE_GLUED_NODE_UNIT_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A node unit is an element of the glued Pic0 with the trivial pair of      *)
(* Pic0 classes (in FLT/curvegluedpic0.ml it is a local lemma of             *)
(* CURVE_GLUED_TO_PIC0_PAIR_KERNEL; the proof is the one given there).       *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_NODE_UNIT_TO_PIC0_PAIR = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) (u:(B->bool)#(B->bool)->A).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
        u IN group_carrier
              (product_group gs (\s:(B->bool)#(B->bool). unit_group k))
        ==> curve_glued_node_unit (k,l) h gs u IN
            group_carrier (curve_glued_pic0 (k,l) h gs) /\
            curve_glued_to_pic0_pair (k,l) h gs
             (curve_glued_node_unit (k,l) h gs u) =
            (group_id (curve_pic0 (k,l) h),group_id (curve_pic0 (k,l) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((frag_0:(B->bool)frag),(frag_0:(B->bool)frag),u) IN
    curve_glued_admissible (k,l) (h:A->B) gs`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_glued_admissible; curve_gluing_group; IN_ELIM_THM;
      PROD_GROUP; IN_CROSS; FREE_ABELIAN_GROUP; FRAG_SUPPORT_0;
      EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0] THEN
    ASM_SIMP_TAC[DEST_FRAG_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[cgp_pic0_carrier] THEN
    REWRITE_TAC[IN_ELIM_THM; curve_glued_node_unit] THEN
    EXISTS_TAC `((frag_0:(B->bool)frag),(frag_0:(B->bool)frag),
                 (u:(B->bool)#(B->bool)->A))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_glued_node_unit] THEN ASM_SIMP_TAC[cgp_to_pair_mk] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PIC0_ID] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; CURVE_PIC0_SUBGROUP;
    FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of; FREE_ABELIAN_GROUP] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products over the support of a frag with integer exponents: for a         *)
(* function gw with values in a field k, the product, over the a in the      *)
(* support of d that lie in u, of gw(a)^d(a) (group_zpow in the unit group   *)
(* of k). It may be taken over any set that contains the support, it is      *)
(* multiplicative in d, and its logarithmic absolute value is the weighted   *)
(* sum of FLT/mg_cover_ker.ml.                                               *)
(* ------------------------------------------------------------------------- *)

let FRAG_VALUE_SUPERSET = prove
 (`!(k:B ring) (d:A frag) u (gw:A->B) t.
        frag_support d SUBSET t
        ==> ring_product k {a | a IN frag_support d /\ a IN u}
              (\a. group_zpow (unit_group k) (gw a) (dest_frag d a)) =
            ring_product k {a | a IN t /\ a IN u}
              (\a. group_zpow (unit_group k) (gw a) (dest_frag d a))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GROUP_ZPOW_0; UNIT_GROUP]);;

let FRAG_VALUE_OF = prove
 (`!(k:B ring) (u:A->bool) (gw:A->B) c.
        (c IN u ==> gw c IN ring_carrier k)
        ==> ring_product k {a | a IN frag_support (frag_of c) /\ a IN u}
              (\a. group_zpow (unit_group k) (gw a)
                     (dest_frag (frag_of c) a)) =
            if c IN u then gw c else ring_1 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `{a:A | a = c /\ a IN u} = {c}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RING_PRODUCT_SING; DEST_FRAG_OF; UNIT_GROUP_ZPOW_POW] THEN
    ASM_SIMP_TAC[RING_POW_1];
    SUBGOAL_THEN `{a:A | a = c /\ a IN u} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[RING_PRODUCT_CLAUSES]]]);;

let FRAG_VALUE_NONZERO = prove
 (`!(k:B ring) (u:A->bool) (gw:A->B) d.
        field k /\
        (!a. a IN u ==> gw a IN ring_carrier k /\ ~(gw a = ring_0 k))
        ==> ring_product k {a | a IN frag_support d /\ a IN u}
              (\a. group_zpow (unit_group k) (gw a) (dest_frag d a)) IN
            ring_carrier k /\
            ~(ring_product k {a | a IN frag_support d /\ a IN u}
                (\a. group_zpow (unit_group k) (gw a) (dest_frag d a)) =
              ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `gw:A->B`; `dest_frag (d:A frag)`;
    `{a:A | a IN frag_support d /\ a IN u}`] RING_PRODUCT_ZPOW_NONZERO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN REWRITE_TAC[FINITE_FRAG_SUPPORT];
    ASM_MESON_TAC[]]);;

let FRAG_VALUE_ADD = prove
 (`!(k:B ring) (u:A->bool) (gw:A->B) c1 c2.
        field k /\
        (!a. a IN u ==> gw a IN ring_carrier k /\ ~(gw a = ring_0 k))
        ==> ring_product k {a | a IN frag_support (frag_add c1 c2) /\ a IN u}
              (\a. group_zpow (unit_group k) (gw a)
                     (dest_frag (frag_add c1 c2) a)) =
            ring_mul k
             (ring_product k {a | a IN frag_support c1 /\ a IN u}
               (\a. group_zpow (unit_group k) (gw a) (dest_frag c1 a)))
             (ring_product k {a | a IN frag_support c2 /\ a IN u}
               (\a. group_zpow (unit_group k) (gw a) (dest_frag c2 a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `t = frag_support (c1:A frag) UNION frag_support c2` THEN
  SUBGOAL_THEN
   `frag_support (frag_add c1 c2) SUBSET (t:A->bool) /\
    frag_support (c1:A frag) SUBSET t /\ frag_support c2 SUBSET t /\
    FINITE {a:A | a IN t /\ a IN u}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[FRAG_SUPPORT_ADD] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[]; SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN
    REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  MAP_EVERY (fun d -> MP_TAC(ISPECL
    [`k:B ring`; d; `u:A->bool`; `gw:A->B`; `t:A->bool`]
    FRAG_VALUE_SUPERSET))
   [`c2:A frag`; `c1:A frag`; `frag_add c1 (c2:A frag)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC UNIT_GROUP_ZPOW_IN_CARRIER THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM; DEST_FRAG_ADD] THEN STRIP_TAC THEN
  MATCH_MP_TAC UNIT_GROUP_ZPOW_ADD THEN ASM_SIMP_TAC[]);;

let FRAG_VALUE_SUB = prove
 (`!(k:B ring) (u:A->bool) (gw:A->B) c1 c2.
        field k /\
        (!a. a IN u ==> gw a IN ring_carrier k /\ ~(gw a = ring_0 k))
        ==> ring_product k {a | a IN frag_support (frag_sub c1 c2) /\ a IN u}
              (\a. group_zpow (unit_group k) (gw a)
                     (dest_frag (frag_sub c1 c2) a)) =
            ring_div k
             (ring_product k {a | a IN frag_support c1 /\ a IN u}
               (\a. group_zpow (unit_group k) (gw a) (dest_frag c1 a)))
             (ring_product k {a | a IN frag_support c2 /\ a IN u}
               (\a. group_zpow (unit_group k) (gw a) (dest_frag c2 a)))`,
  let fld = prove
   (`!(k:B ring) x y.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        ~(y = ring_0 k)
        ==> ring_div k (ring_mul k x y) y = x`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `u:A->bool`; `gw:A->B`; `frag_sub c1 (c2:A frag)`;
    `c2:A frag`] FRAG_VALUE_ADD) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `u:A->bool`; `gw:A->B`; `frag_sub c1 (c2:A frag)`]
   FRAG_VALUE_NONZERO) THEN
  MP_TAC(ISPECL [`k:B ring`; `u:A->bool`; `gw:A->B`; `c2:A frag`]
   FRAG_VALUE_NONZERO) THEN
  ASM_REWRITE_TAC[FRAG_MODULE
   `frag_add (frag_sub c1 c2) c2 = (c1:A frag)`] THEN
  STRIP_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC fld THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue map s of the valuation ring v (through a regular              *)
(* prolongation, as in REGULAR_PROLONGATION_RATIO_UNITS of                   *)
(* FLT/mg_cover_unit.ml). For a, a' of one absolute value and b,             *)
(* b' of one absolute value: the residue of (a / b) / (a' / b') is that      *)
(* of a / a' divided by that of b / b', and a / b, a' / b' have one          *)
(* absolute value.                                                           *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RESIDUE_RATIOS = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r a a' b b'.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!c. c IN ring_carrier k ==> (c IN v <=> abv c <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        a IN ring_carrier k /\ a' IN ring_carrier k /\
        b IN ring_carrier k /\ b' IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(a' = ring_0 k) /\
        ~(b = ring_0 k) /\ ~(b' = ring_0 k) /\
        abv a = abv a' /\ abv b = abv b'
        ==> s(ring_div k (ring_div k a b) (ring_div k a' b')) =
            ring_mul fb (s(ring_div k a a'))
                        (ring_inv fb (s(ring_div k b b'))) /\
            abv(ring_div k a b) = abv(ring_div k a' b')`,
  let fld = prove
   (`!(k:A ring) a a' b b'.
        field k /\ a IN ring_carrier k /\ a' IN ring_carrier k /\
        b IN ring_carrier k /\ b' IN ring_carrier k /\
        ~(a' = ring_0 k) /\ ~(b = ring_0 k) /\ ~(b' = ring_0 k)
        ==> ring_div k (ring_div k a b) (ring_div k a' b') =
            ring_mul k (ring_div k a a') (ring_div k b' b)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `a:A`; `a':A`]
   REGULAR_PROLONGATION_RATIO_UNITS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `b:A`; `b':A`]
   REGULAR_PROLONGATION_RATIO_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_div k (a:A) a'`; `ring_div k (b':A) b`] o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `a':A`; `b:A`; `b':A`] fld) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. EVERY DIVISOR: THE NODE UNIT OF u d - d FOR A MAP u OF THE PLACES      *)
(* THAT KEEPS THE CHARTS WITH THEIR PLACE MAPS AND THE DEPTHS.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An admissible divisor whose two reductions are 0 specializes to the node  *)
(* unit of the family of units 1 (the identity of the glued Pic0).           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_TRIVIAL_REDUCTIONS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
     curve_chart_reduction (dom1,pm1) d = frag_0 /\
     curve_chart_reduction (dom2,pm2) d = frag_0
     ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
          (curve_cover_nodes m (xs,xt))
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0})
             d) =
         curve_glued_node_unit
          (subfield_generated fb (IMAGE s v),fb) I
          (curve_cover_nodes m (xs,xt))
           (RESTRICTION (curve_cover_nodes m (xs,xt)) (\p. ring_1 fb))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov adm r1 r2" THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
    REWRITE_TAC[MATCH_MP (MATCH_MP CURVE_COVER_SP th) a])) THEN
  ASM_REWRITE_TAC[curve_cover_glue; curve_glued_node_unit] THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Families of units at the node pairs: the family 1, and the family with    *)
(* the residue of an element a of v at one node pair and 1 at the others;    *)
(* their values.                                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NODE_UNIT_ONES = prove
 (`!(fb:C ring) (s:A->C) v m (xs:num->C->bool) (xt:num->C->bool).
        RESTRICTION (curve_cover_nodes m (xs,xt)) (\p. ring_1 fb) IN
        group_carrier
         (product_group (curve_cover_nodes m (xs,xt))
           (\p. unit_group
                 (subfield_generated fb (IMAGE s v)))) /\
        (!i. i < m
             ==> RESTRICTION (curve_cover_nodes m (xs,xt))
                   (\p. ring_1 fb) (xs i,xt i) =
                 ring_1 fb)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; UNIT_GROUP;
                IN_ELIM_THM] THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC `subfield_generated fb (IMAGE (s:A->C) v)` RING_UNIT_1) THEN
    REWRITE_TAC[el 2 (CONJUNCTS SUBFIELD_GENERATED)];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((xs:num->C->bool) i,(xt:num->C->bool) i) IN
      curve_cover_nodes m (xs,xt)`
    (fun th -> SIMP_TAC[RESTRICTION_DEFINED; th]) THEN
    REWRITE_TAC[IN_CURVE_COVER_NODES] THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[]]);;

let CURVE_COVER_NODE_UNIT_FAMILY = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt e a.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     e < m /\ a IN v /\ ~(s a = ring_0 fb)
     ==> RESTRICTION (curve_cover_nodes m (xs,xt))
           (\p. if p = (xs e,xt e) then s a else ring_1 fb) IN
         group_carrier
          (product_group (curve_cover_nodes m (xs,xt))
            (\p. unit_group
                  (subfield_generated fb (IMAGE s v)))) /\
         (!i. i < m
              ==> RESTRICTION (curve_cover_nodes m (xs,xt))
                    (\p. if p = (xs e,xt e) then s a else ring_1 fb)
                    (xs i,xt i) =
                  if i = e then s a else ring_1 fb)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov em av sz" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 8 ths; el 10 ths]) THEN
  SUBGOAL_THEN `field (subfield_generated fb (IMAGE (s:A->C) v))`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "xinj" (el 3 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th)))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT; UNIT_GROUP;
                IN_ELIM_THM; FORALL_IN_CURVE_COVER_NODES] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPEC `subfield_generated fb (IMAGE (s:A->C) v)`
        RING_UNIT_1) THEN
      REWRITE_TAC[el 2 (CONJUNCTS SUBFIELD_GENERATED)]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((xs:num->C->bool) i,(xt:num->C->bool) i) IN
      curve_cover_nodes m (xs,xt)`
    (fun th -> SIMP_TAC[RESTRICTION_DEFINED; th]) THENL
     [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[PAIR_EQ] THEN
    ASM_CASES_TAC `i:num = e` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REMOVE_THEN "xinj" (MP_TAC o SPECL [`i:num`; `e:num`]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of two families of units, at a node pair: the quotient of    *)
(* the two values in the residue curve (the constants of the residue curve   *)
(* are a subfield with the same inverses).                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NODE_UNITS_DIV = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt ua ub e.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ua IN group_carrier
            (product_group (curve_cover_nodes m (xs,xt))
              (\p. unit_group
                    (subfield_generated fb (IMAGE s v)))) /\
     ub IN group_carrier
            (product_group (curve_cover_nodes m (xs,xt))
              (\p. unit_group
                    (subfield_generated fb (IMAGE s v)))) /\
     e < m
     ==> group_div
          (product_group (curve_cover_nodes m (xs,xt))
            (\p. unit_group (subfield_generated fb (IMAGE s v))))
          ua ub (xs e,xt e) =
         ring_mul fb (ua (xs e,xt e)) (ring_inv fb (ub (xs e,xt e)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ua ub em" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 8 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  SUBGOAL_THEN `field (subfield_generated fb (IMAGE (s:A->C) v))`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((xs:num->C->bool) e,(xt:num->C->bool) e) IN curve_cover_nodes m (xs,xt)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN EXISTS_TAC `e:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_div; PRODUCT_GROUP] THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
  REWRITE_TAC[UNIT_GROUP; el 5 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ub" MP_TAC THEN
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; UNIT_GROUP;
              IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `((xs:num->C->bool) e,(xt:num->C->bool) e)` o
    CONJUNCT2) THEN
  ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)]);;

(* ------------------------------------------------------------------------- *)
(* The values of the parameter of an annulus at its places, and at their     *)
(* images under a map u that keeps the annulus, are not 0.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_VALUES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u e.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!e P. e < m /\ P IN adom e ==> u P IN adom e) /\
     e < m
     ==> (!P. P IN adom e
              ==> curve_eval (k,l) h P (t1 e) IN ring_carrier k /\
                  ~(curve_eval (k,l) h P (t1 e) = ring_0 k)) /\
         (!P. P IN adom e
              ==> curve_eval (k,l) h (u P) (t1 e) IN ring_carrier k /\
                  ~(curve_eval (k,l) h (u P) (t1 e) = ring_0 k))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ua em" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(CONJUNCT1(MATCH_MP
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th)
    (ASSUME `(e:num) < m`)))) THEN
  SUBGOAL_THEN
   `!P. P IN adom (e:num)
        ==> ~(curve_eval (k,l) (h:A->B) P (t1 e) = ring_0 k)`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
      `P:B->bool`] CURVE_ANNULUS_PLACE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN CONJ_TAC THENL
   [USE_THEN "nz" ACCEPT_TAC;
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "ua" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The step of the induction on the values: write t_e(d) for the product of  *)
(* the parameter values at the places of d in the annulus e, and t_e'(d)     *)
(* for the product of the values at their images under u. If t_e and t_e'    *)
(* have one absolute value at a and at b, then they have one at a - b, and   *)
(* the residue of t_e(a - b) / t_e'(a - b) is the quotient of those of       *)
(* t_e(a) / t_e'(a) and t_e(b) / t_e'(b).                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_VALUE_SUB = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u e a b.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!e P. e < m /\ P IN adom e ==> u P IN adom e) /\
     e < m /\
     abv(ring_product k
          {P | P IN frag_support a /\ P IN adom e}
          (\P. group_zpow (unit_group k)
               (curve_eval (k,l) h (u P) (t1 e))
               (dest_frag a P))) =
     abv(ring_product k
          {P | P IN frag_support a /\ P IN adom e}
          (\P. group_zpow (unit_group k)
               (curve_eval (k,l) h P (t1 e))
               (dest_frag a P))) /\
     abv(ring_product k
          {P | P IN frag_support b /\ P IN adom e}
          (\P. group_zpow (unit_group k)
               (curve_eval (k,l) h (u P) (t1 e))
               (dest_frag b P))) =
     abv(ring_product k
          {P | P IN frag_support b /\ P IN adom e}
          (\P. group_zpow (unit_group k)
               (curve_eval (k,l) h P (t1 e))
               (dest_frag b P)))
     ==> abv(ring_product k
              {P | P IN frag_support (frag_sub a b) /\ P IN adom e}
              (\P. group_zpow (unit_group k)
                   (curve_eval (k,l) h (u P) (t1 e))
                   (dest_frag (frag_sub a b) P))) =
         abv(ring_product k
              {P | P IN frag_support (frag_sub a b) /\ P IN adom e}
              (\P. group_zpow (unit_group k)
                   (curve_eval (k,l) h P (t1 e))
                   (dest_frag (frag_sub a b) P))) /\
         s(ring_div k
            (ring_product k
              {P | P IN frag_support (frag_sub a b) /\ P IN adom e}
              (\P. group_zpow (unit_group k)
                   (curve_eval (k,l) h P (t1 e))
                   (dest_frag (frag_sub a b) P)))
            (ring_product k
              {P | P IN frag_support (frag_sub a b) /\ P IN adom e}
              (\P. group_zpow (unit_group k)
                   (curve_eval (k,l) h (u P) (t1 e))
                   (dest_frag (frag_sub a b) P)))) =
         ring_mul fb
          (s(ring_div k
              (ring_product k
                {P | P IN frag_support a /\ P IN adom e}
                (\P. group_zpow (unit_group k)
                     (curve_eval (k,l) h P (t1 e))
                     (dest_frag a P)))
              (ring_product k
                {P | P IN frag_support a /\ P IN adom e}
                (\P. group_zpow (unit_group k)
                     (curve_eval (k,l) h (u P) (t1 e))
                     (dest_frag a P)))))
          (ring_inv fb
            (s(ring_div k
                (ring_product k
                  {P | P IN frag_support b /\ P IN adom e}
                  (\P. group_zpow (unit_group k)
                       (curve_eval (k,l) h P (t1 e))
                       (dest_frag b P)))
                (ring_product k
                  {P | P IN frag_support b /\ P IN adom e}
                  (\P. group_zpow (unit_group k)
                       (curve_eval (k,l) h (u P) (t1 e))
                       (dest_frag b P))))))`,
  let gw1 =
   `\P:B->bool. curve_eval (k:A ring,l:B ring) (h:A->B) P ((t1:num->B) e)`
  and gw2 =
   `\P:B->bool. curve_eval (k:A ring,l:B ring) (h:A->B)
                  ((u:(B->bool)->(B->bool)) P) ((t1:num->B) e)`
  and da = `a:(B->bool)frag` and db = `b:(B->bool)frag` in
  let inst th gw ds = BETA_RULE(ISPECL
   (`k:A ring` :: `(adom:num->(B->bool)->bool) e` :: gw :: ds) th) in
  let nz = map (fun (g,d) -> inst FRAG_VALUE_NONZERO g [d])
               [gw1,da; gw2,da; gw1,db; gw2,db]
  and sub1 = inst FRAG_VALUE_SUB gw1 [da; db]
  and sub2 = inst FRAG_VALUE_SUB gw2 [da; db] in
  REPEAT GEN_TAC THEN INTRO_TAC "cov ua em ha hb" THEN
  USE_THEN "cov" (fun th ->
    let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
    and f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 0 b; el 4 b; el 5 b; el 6 b; el 0 f; el 5 f]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `u:(B->bool)->(B->bool)`; `e:num`] CURVE_COVER_ANNULUS_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) nz THEN
  MP_TAC sub1 THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC sub2 THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o lhand o rand)
     (ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
        `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`]
       REGULAR_PROLONGATION_RESIDUE_RATIOS) o lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* THE INDUCTION OVER THE DIVISOR, ONE PLACE Q. If Q lies on a chart, u Q    *)
(* lies on the same chart over the same place of the residue curve: u Q - Q  *)
(* is admissible with both reductions 0 and specializes to the family of     *)
(* units 1. If Q lies on the annulus e0, so does u Q, at the same depth:     *)
(* the node unit is that of CURVE_COVER_EQUAL_DEPTH_NODE_UNIT. In both       *)
(* cases the values t_e(Q), t_e(u Q) are the parameter values at Q and u Q   *)
(* on the annulus of Q, and 1 on the other annuli.                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DEPTH_MAP_NODE_UNIT_OF = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u Q.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!P. P IN dom1 ==> u P IN dom1 /\ pm1 (u P) = pm1 P) /\
     (!P. P IN dom2 ==> u P IN dom2 /\ pm2 (u P) = pm2 P) /\
     (!e P. e < m /\ P IN adom e
            ==> u P IN adom e /\
                abv(curve_eval (k,l) h (u P) (t1 e)) =
                abv(curve_eval (k,l) h P (t1 e))) /\
     curve_place (k,l) h Q
     ==> (frag_of Q) IN
         group_carrier
          (free_abelian_group {P | curve_place (k,l) h P}) /\
         frag_extend (frag_of o u) (frag_of Q) IN
         group_carrier
          (free_abelian_group {P | curve_place (k,l) h P}) /\
         curve_divisor_degree (k,l) h
          (frag_extend (frag_of o u) (frag_of Q)) =
         curve_divisor_degree (k,l) h (frag_of Q) /\
         ?uu. uu IN
              group_carrier
               (product_group (curve_cover_nodes m (xs,xt))
                 (\p. unit_group
                       (subfield_generated fb (IMAGE s v)))) /\
              curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (curve_cover_nodes m (xs,xt))
               (right_coset
                 (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {c | curve_divisor_degree (k,l) h c = &0})
                 (frag_sub (frag_extend (frag_of o u) (frag_of Q))
                           (frag_of Q))) =
              curve_glued_node_unit
               (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt)) uu /\
              !e. e < m
                  ==> abv(ring_product k
                       {P | P IN frag_support (frag_of Q) /\ P IN adom e}
                       (\P. group_zpow (unit_group k)
                            (curve_eval (k,l) h (u P) (t1 e))
                            (dest_frag (frag_of Q) P))) =
                      abv(ring_product k
                       {P | P IN frag_support (frag_of Q) /\ P IN adom e}
                       (\P. group_zpow (unit_group k)
                            (curve_eval (k,l) h P (t1 e))
                            (dest_frag (frag_of Q) P))) /\
                      uu (xs e,xt e) =
                      s(ring_div k
                        (ring_product k
                         {P | P IN frag_support (frag_of Q) /\ P IN adom e}
                         (\P. group_zpow (unit_group k)
                              (curve_eval (k,l) h P (t1 e))
                              (dest_frag (frag_of Q) P)))
                        (ring_product k
                         {P | P IN frag_support (frag_of Q) /\ P IN adom e}
                         (\P. group_zpow (unit_group k)
                              (curve_eval (k,l) h (u P) (t1 e))
                              (dest_frag (frag_of Q) P))))`,
  let vo gw = REWRITE_RULE[CURVE_EVAL_IN_CARRIER] (BETA_RULE(ISPECL
   [`k:A ring`; `(adom:num->(B->bool)->bool) e`; gw; `Q:B->bool`]
   FRAG_VALUE_OF)) in
  let vo1 = vo
   `\P:B->bool. curve_eval (k:A ring,l:B ring) (h:A->B) P ((t1:num->B) e)`
  and vo2 = vo
   `\P:B->bool. curve_eval (k:A ring,l:B ring) (h:A->B)
                  ((u:(B->bool)->(B->bool)) P) ((t1:num->B) e)` in
  let uq_lemma = MESON[]
   `(!e':num. e' < m /\ (Q:B->bool) IN adom e' ==> e' = e0)
    ==> (!e'. e' < m /\ ~(e' = e0) ==> ~(Q IN adom e'))` in
  let head_tac =
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_OF;
                 SING_SUBSET; CURVE_DIVISOR_DEGREE_OF] in
  let chart_tac lab sel =
    let qd = if lab = "u1" then `(Q:B->bool) IN dom1`
             else `(Q:B->bool) IN dom2`
    and ud = if lab = "u1" then `(u:(B->bool)->(B->bool)) Q IN dom1`
             else `(u:(B->bool)->(B->bool)) Q IN dom2` in
    USE_THEN lab (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME qd)) THEN
    USE_THEN "dm" (fun th -> ASSUME_TAC(CONJUNCT1(MATCH_MP (sel th)
      (ASSUME ud)))) THEN
    head_tac THEN
    EXISTS_TAC
     `RESTRICTION (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
                  (\p. ring_1 (fb:C ring))` THEN
    REWRITE_TAC[CURVE_COVER_NODE_UNIT_ONES] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
        `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
        `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
        `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
        `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
        `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
        `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
        `xs:num->C->bool`; `xt:num->C->bool`;
        `frag_sub (frag_of ((u:(B->bool)->(B->bool)) Q)) (frag_of Q)`]
       CURVE_COVER_SP_TRIVIAL_REDUCTIONS) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      USE_THEN "cov" (MP_TAC o
        SPECL [`(u:(B->bool)->(B->bool)) Q`; `Q:B->bool`] o sel o
        MATCH_MP CURVE_COVER_ADMISSIBLE_PLACE_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC
       [th; FRAG_MODULE `frag_sub (x:(C->bool)frag) x = frag_0`]);
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "na" (ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      ASM_SIMP_TAC[CURVE_COVER_NODE_UNIT_ONES; ring_div; RING_INV_1;
                   RING_MUL_LID; RING_1]] in
  REPEAT GEN_TAC THEN INTRO_TAC "cov u1 u2 ua pq" THEN
  REWRITE_TAC[FRAG_EXTEND_OF; o_THM; vo1; vo2] THEN
  USE_THEN "cov" (fun th ->
    let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
    and f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 0 b; el 4 b; el 5 b; el 6 b; el 4 f; el 5 f; el 7 f] THEN
    LABEL_TAC "pl" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES th) THEN
    LABEL_TAC "dm" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_DOMAINS th) THEN
    LABEL_TAC "apl"
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  USE_THEN "pl" (MP_TAC o C MATCH_MP
   (ASSUME `curve_place (k,l) (h:A->B) Q`)) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "na")))
   (DISJ_CASES_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "na")))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `e0:num` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "uq" o MATCH_MP uq_lemma)))))))) THENL
   [chart_tac "u1" CONJUNCT1; chart_tac "u2" CONJUNCT2; ALL_TAC] THEN
  USE_THEN "ua" (STRIP_ASSUME_TAC o C MATCH_MP
   (CONJ (ASSUME `(e0:num) < m`) (ASSUME `(Q:B->bool) IN adom (e0:num)`)))
  THEN
  USE_THEN "apl" (fun th -> ASSUME_TAC(CONJUNCT1(MATCH_MP th
   (CONJ (ASSUME `(e0:num) < m`)
         (ASSUME `(u:(B->bool)->(B->bool)) Q IN adom (e0:num)`))))) THEN
  head_tac THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `u:(B->bool)->(B->bool)`; `e0:num`] CURVE_COVER_ANNULUS_VALUES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ua" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `Q:B->bool`) (MP_TAC o SPEC `Q:B->bool`)) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) Q (t1 (e0:num))` THEN
  ABBREV_TAC
   `c' = curve_eval (k,l) (h:A->B) ((u:(B->bool)->(B->bool)) Q)
                    (t1 (e0:num))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `c:A`; `c':A`]
   REGULAR_PROLONGATION_RATIO_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["c"; "c'"] THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~((s:A->C)(ring_div k c c') = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`fb:C ring`; `(s:A->C)(ring_div k c' c)`]
      RING_MUL_LZERO) THEN
    MP_TAC(ISPEC `fb:C ring` FIELD_NONTRIVIAL) THEN
    UNDISCH_TAC
     `ring_mul fb ((s:A->C)(ring_div k c c')) (s(ring_div k c' c)) =
      ring_1 fb` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `e0:num`; `ring_div k (c:A) c'`] CURVE_COVER_NODE_UNIT_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fv"))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `e0:num`; `Q:B->bool`; `(u:(B->bool)->(B->bool)) Q`]
   CURVE_COVER_EQUAL_DEPTH_NODE_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  EXISTS_TAC
   `RESTRICTION (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
                (\p. if p = (xs (e0:num),xt e0)
                     then (s:A->C)(ring_div k c c') else ring_1 fb)` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "fv" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)]) THEN
  ASM_CASES_TAC `e:num = e0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((Q:B->bool) IN adom (e:num))` ASSUME_TAC THENL
   [USE_THEN "uq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ring_div; RING_INV_1; RING_MUL_LID; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* THE INDUCTION OVER THE DIVISOR, THE STEP a - b. The class of              *)
(* u (a - b) - (a - b) is the quotient of the classes of u a - a and         *)
(* u b - b, both good by CURVE_COVER_KERNEL_DEPTH_MAP; the specialization    *)
(* and the node unit map are homomorphisms; the values by CURVE_COVER_       *)
(* ANNULUS_VALUE_SUB.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DEPTH_MAP_NODE_UNIT_SUB = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u a b.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!P. P IN dom1 ==> u P IN dom1 /\ pm1 (u P) = pm1 P) /\
     (!P. P IN dom2 ==> u P IN dom2 /\ pm2 (u P) = pm2 P) /\
     (!e P. e < m /\ P IN adom e
            ==> u P IN adom e /\
                abv(curve_eval (k,l) h (u P) (t1 e)) =
                abv(curve_eval (k,l) h P (t1 e))) /\
     (a IN
      group_carrier
       (free_abelian_group {P | curve_place (k,l) h P}) /\
      frag_extend (frag_of o u) a IN
      group_carrier
       (free_abelian_group {P | curve_place (k,l) h P}) /\
      curve_divisor_degree (k,l) h
       (frag_extend (frag_of o u) a) =
      curve_divisor_degree (k,l) h a /\
      ?uu. uu IN
           group_carrier
            (product_group (curve_cover_nodes m (xs,xt))
              (\p. unit_group
                    (subfield_generated fb (IMAGE s v)))) /\
           curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
            (right_coset
              (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0})
              (frag_sub (frag_extend (frag_of o u) a)
                        a)) =
           curve_glued_node_unit
            (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)) uu /\
           !e. e < m
               ==> abv(ring_product k
                    {P | P IN frag_support a /\ P IN adom e}
                    (\P. group_zpow (unit_group k)
                         (curve_eval (k,l) h (u P) (t1 e))
                         (dest_frag a P))) =
                   abv(ring_product k
                    {P | P IN frag_support a /\ P IN adom e}
                    (\P. group_zpow (unit_group k)
                         (curve_eval (k,l) h P (t1 e))
                         (dest_frag a P))) /\
                   uu (xs e,xt e) =
                   s(ring_div k
                     (ring_product k
                      {P | P IN frag_support a /\ P IN adom e}
                      (\P. group_zpow (unit_group k)
                           (curve_eval (k,l) h P (t1 e))
                           (dest_frag a P)))
                     (ring_product k
                      {P | P IN frag_support a /\ P IN adom e}
                      (\P. group_zpow (unit_group k)
                           (curve_eval (k,l) h (u P) (t1 e))
                           (dest_frag a P))))) /\
     (b IN
      group_carrier
       (free_abelian_group {P | curve_place (k,l) h P}) /\
      frag_extend (frag_of o u) b IN
      group_carrier
       (free_abelian_group {P | curve_place (k,l) h P}) /\
      curve_divisor_degree (k,l) h
       (frag_extend (frag_of o u) b) =
      curve_divisor_degree (k,l) h b /\
      ?uu. uu IN
           group_carrier
            (product_group (curve_cover_nodes m (xs,xt))
              (\p. unit_group
                    (subfield_generated fb (IMAGE s v)))) /\
           curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
            (right_coset
              (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0})
              (frag_sub (frag_extend (frag_of o u) b)
                        b)) =
           curve_glued_node_unit
            (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)) uu /\
           !e. e < m
               ==> abv(ring_product k
                    {P | P IN frag_support b /\ P IN adom e}
                    (\P. group_zpow (unit_group k)
                         (curve_eval (k,l) h (u P) (t1 e))
                         (dest_frag b P))) =
                   abv(ring_product k
                    {P | P IN frag_support b /\ P IN adom e}
                    (\P. group_zpow (unit_group k)
                         (curve_eval (k,l) h P (t1 e))
                         (dest_frag b P))) /\
                   uu (xs e,xt e) =
                   s(ring_div k
                     (ring_product k
                      {P | P IN frag_support b /\ P IN adom e}
                      (\P. group_zpow (unit_group k)
                           (curve_eval (k,l) h P (t1 e))
                           (dest_frag b P)))
                     (ring_product k
                      {P | P IN frag_support b /\ P IN adom e}
                      (\P. group_zpow (unit_group k)
                           (curve_eval (k,l) h (u P) (t1 e))
                           (dest_frag b P)))))
     ==> (frag_sub a b) IN
         group_carrier
          (free_abelian_group {P | curve_place (k,l) h P}) /\
         frag_extend (frag_of o u) (frag_sub a b) IN
         group_carrier
          (free_abelian_group {P | curve_place (k,l) h P}) /\
         curve_divisor_degree (k,l) h
          (frag_extend (frag_of o u) (frag_sub a b)) =
         curve_divisor_degree (k,l) h (frag_sub a b) /\
         ?uu. uu IN
              group_carrier
               (product_group (curve_cover_nodes m (xs,xt))
                 (\p. unit_group
                       (subfield_generated fb (IMAGE s v)))) /\
              curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (curve_cover_nodes m (xs,xt))
               (right_coset
                 (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {c | curve_divisor_degree (k,l) h c = &0})
                 (frag_sub (frag_extend (frag_of o u) (frag_sub a b))
                           (frag_sub a b))) =
              curve_glued_node_unit
               (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt)) uu /\
              !e. e < m
                  ==> abv(ring_product k
                       {P | P IN frag_support (frag_sub a b) /\ P IN adom e}
                       (\P. group_zpow (unit_group k)
                            (curve_eval (k,l) h (u P) (t1 e))
                            (dest_frag (frag_sub a b) P))) =
                      abv(ring_product k
                       {P | P IN frag_support (frag_sub a b) /\ P IN adom e}
                       (\P. group_zpow (unit_group k)
                            (curve_eval (k,l) h P (t1 e))
                            (dest_frag (frag_sub a b) P))) /\
                      uu (xs e,xt e) =
                      s(ring_div k
                        (ring_product k
                         {P | P IN frag_support (frag_sub a b) /\ P IN adom e}
                         (\P. group_zpow (unit_group k)
                              (curve_eval (k,l) h P (t1 e))
                              (dest_frag (frag_sub a b) P)))
                        (ring_product k
                         {P | P IN frag_support (frag_sub a b) /\ P IN adom e}
                         (\P. group_zpow (unit_group k)
                              (curve_eval (k,l) h (u P) (t1 e))
                              (dest_frag (frag_sub a b) P))))`,
  let dest lab th =
    let c = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 2 c] THEN
    X_CHOOSE_THEN (mk_var("u"^lab,`:(C->bool)#(C->bool)->C`))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (LABEL_TAC ("sp"^lab)) (LABEL_TAC ("v"^lab)))) (el 3 c) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") (CONJUNCTS_THEN2
   (LABEL_TAC "u1") (CONJUNCTS_THEN2 (LABEL_TAC "u2") (CONJUNCTS_THEN2
     (LABEL_TAC "ua") (CONJUNCTS_THEN2 (dest "a") (dest "b")))))) THEN
  USE_THEN "cov" (fun th ->
    let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 f; el 8 f] THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `u:(B->bool)->(B->bool)`] CURVE_COVER_KERNEL_DEPTH_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "u1" (fun th -> MESON_TAC[th]);
      USE_THEN "u2" (fun th -> MESON_TAC[th])];
    DISCH_THEN(LABEL_TAC "good")] THEN
  SUBGOAL_THEN
   `frag_sub (frag_extend (frag_of o (u:(B->bool)->(B->bool))) a) a IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_degree (k,l) h
      (frag_sub (frag_extend (frag_of o u) a) a) = &0 /\
    frag_sub (frag_extend (frag_of o u) b) b IN
    group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
    curve_divisor_degree (k,l) h
      (frag_sub (frag_extend (frag_of o u) b) b) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB;
                 INT_SUB_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_EXTEND_SUB] THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB] THEN
  EXISTS_TAC
   `group_div
     (product_group (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
       (\p. unit_group (subfield_generated fb (IMAGE (s:A->C) v))))
     ua ub` THEN
  CONJ_TAC THENL [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `frag_sub
       (frag_sub (frag_extend (frag_of o (u:(B->bool)->(B->bool))) a)
                 (frag_extend (frag_of o u) b))
       (frag_sub a b) =
      frag_sub (frag_sub (frag_extend (frag_of o u) a) a)
               (frag_sub (frag_extend (frag_of o u) b) b)`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `frag_sub (frag_extend (frag_of o (u:(B->bool)->(B->bool))) a) a`;
      `frag_sub (frag_extend (frag_of o (u:(B->bool)->(B->bool))) b) b`]
     CURVE_PIC0_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "cov" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
         (MATCH_MP CURVE_COVER_SP_DIV th) o lhand o snd)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "good" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "spa" SUBST1_TAC THEN USE_THEN "spb" SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_GLUED_NODE_UNIT_DIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "va" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  USE_THEN "vb" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `u:(B->bool)->(B->bool)`; `e:num`; `a:(B->bool)frag`;
    `b:(B->bool)frag`] CURVE_COVER_ANNULUS_VALUE_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ua" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `ua:(C->bool)#(C->bool)->C`; `ub:(C->bool)#(C->bool)->C`; `e:num`]
   CURVE_COVER_NODE_UNITS_DIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE NODE UNIT OF u d - d. Let u be a map of the places that carries each  *)
(* chart domain into itself over the same places of the residue curve, and   *)
(* each annulus into itself with the same absolute value of the parameter.   *)
(* For EVERY divisor d the class of u d - d is good, and its specialization  *)
(* is the node unit of a family uu of units whose value at the node pair     *)
(* (xs e,xt e) is the residue class of t_e(d) / t_e'(d): t_e(d) the product  *)
(* of the values of t1 e at the places P of d in the annulus e to the        *)
(* multiplicities, t_e'(d) the product of the values at the places u P.      *)
(* No hypothesis on the value group.                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DEPTH_MAP_NODE_UNIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!P. P IN dom1 ==> u P IN dom1 /\ pm1 (u P) = pm1 P) /\
     (!P. P IN dom2 ==> u P IN dom2 /\ pm2 (u P) = pm2 P) /\
     (!e P. e < m /\ P IN adom e
            ==> u P IN adom e /\
                abv(curve_eval (k,l) h (u P) (t1 e)) =
                abv(curve_eval (k,l) h P (t1 e)))
     ==> !d. d IN
             group_carrier
              (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                  (right_coset
                    (free_abelian_group {w | curve_place (k,l) h w})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (frag_sub (frag_extend (frag_of o u) d) d)) /\
                 ?uu.
                   uu IN
                   group_carrier
                    (product_group (curve_cover_nodes m (xs,xt))
                      (\p. unit_group
                            (subfield_generated fb (IMAGE s v)))) /\
                   curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt))
                    (right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (frag_sub (frag_extend (frag_of o u) d) d)) =
                   curve_glued_node_unit
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)) uu /\
                   !e. e < m
                       ==> uu (xs e,xt e) =
                           s(ring_div k
                             (ring_product k
                               {P | P IN frag_support d /\ P IN adom e}
                               (\P. group_zpow (unit_group k)
                                    (curve_eval (k,l) h P (t1 e))
                                    (dest_frag d P)))
                             (ring_product k
                               {P | P IN frag_support d /\ P IN adom e}
                               (\P. group_zpow (unit_group k)
                                    (curve_eval (k,l) h (u P) (t1 e))
                                    (dest_frag d P))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov u1 u2 ua" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`;
      `u:(B->bool)->(B->bool)`] CURVE_COVER_KERNEL_DEPTH_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "u1" (fun th -> MESON_TAC[th]);
        USE_THEN "u2" (fun th -> MESON_TAC[th])];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. frag_support d SUBSET {P | curve_place (k,l) (h:A->B) P}
        ==> d IN
            group_carrier
             (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
            frag_extend (frag_of o u) d IN
            group_carrier
             (free_abelian_group {P | curve_place (k,l) h P}) /\
            curve_divisor_degree (k,l) h
             (frag_extend (frag_of o u) d) =
            curve_divisor_degree (k,l) h d /\
            ?uu. uu IN
                 group_carrier
                  (product_group (curve_cover_nodes m (xs,xt))
                    (\p. unit_group
                          (subfield_generated fb (IMAGE (s:A->C) v)))) /\
                 curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                  (curve_cover_nodes m (xs,xt))
                  (right_coset
                    (free_abelian_group {w | curve_place (k,l) h w})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (frag_sub (frag_extend (frag_of o u) d)
                              d)) =
                 curve_glued_node_unit
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)) uu /\
                 !e. e < m
                     ==> (abv:A->real)(ring_product k
                          {P | P IN frag_support d /\ P IN adom e}
                          (\P. group_zpow (unit_group k)
                               (curve_eval (k,l) h (u P) (t1 e))
                               (dest_frag d P))) =
                         abv(ring_product k
                          {P | P IN frag_support d /\ P IN adom e}
                          (\P. group_zpow (unit_group k)
                               (curve_eval (k,l) h P (t1 e))
                               (dest_frag d P))) /\
                         uu (xs e,xt e) =
                         s(ring_div k
                           (ring_product k
                            {P | P IN frag_support d /\ P IN adom e}
                            (\P. group_zpow (unit_group k)
                                 (curve_eval (k,l) h P (t1 e))
                                 (dest_frag d P)))
                           (ring_product k
                            {P | P IN frag_support d /\ P IN adom e}
                            (\P. group_zpow (unit_group k)
                                 (curve_eval (k,l) h (u P) (t1 e))
                                 (dest_frag d P))))`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `d IN group_carrier
              (free_abelian_group {P | curve_place (k,l) (h:A->B) P})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `uu:(C->bool)#(C->bool)->C` STRIP_ASSUME_TAC o
      el 3 o CONJUNCTS) THEN
    EXISTS_TAC `uu:(C->bool)#(C->bool)->C` THEN ASM_SIMP_TAC[]] THEN
  USE_THEN "cov" (fun th ->
    let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
    and f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 b; el 4 b; el 5 f]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN CONJ_TAC THENL
   [REWRITE_TAC[FRAG_EXTEND_0; FRAG_SUPPORT_0; NOT_IN_EMPTY; EMPTY_GSPEC;
                RING_PRODUCT_CLAUSES; FREE_ABELIAN_GROUP; IN_ELIM_THM;
                EMPTY_SUBSET; FRAG_MODULE
                 `frag_sub frag_0 frag_0 = (frag_0:(B->bool)frag)`] THEN
    EXISTS_TAC
     `RESTRICTION (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
                  (\p. ring_1 (fb:C ring))` THEN
    REWRITE_TAC[CURVE_COVER_NODE_UNIT_ONES] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
        `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
        `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
        `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
        `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
        `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
        `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
        `xs:num->C->bool`; `xt:num->C->bool`;
        `frag_0:(B->bool)frag`] CURVE_COVER_SP_TRIVIAL_REDUCTIONS) THEN
      ASM_REWRITE_TAC[CURVE_COVER_ADMISSIBLE_0; CURVE_CHART_REDUCTION_0];
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CURVE_COVER_NODE_UNIT_ONES; ring_div; RING_INV_1;
                   RING_MUL_LID; RING_1]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`;
      `u:(B->bool)->(B->bool)`; `Q:B->bool`]
     CURVE_COVER_DEPTH_MAP_NODE_UNIT_OF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`a:(B->bool)frag`; `b:(B->bool)frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`;
      `u:(B->bool)->(B->bool)`; `a:(B->bool)frag`; `b:(B->bool)frag`]
     CURVE_COVER_DEPTH_MAP_NODE_UNIT_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The specialization of the class of u d - d, and of sg d - d for an        *)
(* inertial map, has the trivial pair of Pic0 classes of the residue curve   *)
(* (a node unit has it): CURVE_COVER_DEPTH_MAP_SP_PAIR and CURVE_COVER_      *)
(* INERT_SP_PAIR of FLT/mg_cover_group.ml without their hypothesis           *)
(* valuation_values_rational.                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL_DEPTH_MAP_SP_PAIR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (u:(B->bool)->(B->bool)).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!P. P IN dom1 ==> u P IN dom1) /\
     (!P. P IN dom2 ==> u P IN dom2) /\
     (!e P. e < m /\ P IN adom e
            ==> u P IN adom e /\
                abv(curve_eval (k,l) h (u P) (t1 e)) =
                abv(curve_eval (k,l) h P (t1 e))) /\
     (!Q. Q IN dom1 ==> pm1 (u Q) = pm1 Q) /\
     (!Q. Q IN dom2 ==> pm2 (u Q) = pm2 Q)
     ==> !d. d IN
             group_carrier
              (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_glued_to_pic0_pair
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))
                  (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt))
                    (right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (frag_sub (frag_extend (frag_of o u) d) d))) =
                 (group_id
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
                  group_id
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov k1 k2 ka p1 p2" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `u:(B->bool)->(B->bool)`] CURVE_COVER_DEPTH_MAP_NODE_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "k1" (fun a -> USE_THEN "p1" (fun b -> MESON_TAC[a; b]));
      USE_THEN "k2" (fun a -> USE_THEN "p2" (fun b -> MESON_TAC[a; b]))];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:(C->bool)#(C->bool)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) o
   CONJUNCT2) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 8 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th))) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool)`;
    `uu:(C->bool)#(C->bool)->C`] CURVE_GLUED_NODE_UNIT_TO_PIC0_PAIR) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CURVE_COVER_KERNEL_INERT_SP_PAIR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg)
     ==> !d. d IN
             group_carrier
              (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_glued_to_pic0_pair
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))
                  (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt))
                    (right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (frag_sub (frag_extend (frag_of o IMAGE sg) d) d))) =
                 (group_id
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
                  group_id
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `IMAGE (sg:B->B)`] CURVE_COVER_KERNEL_DEPTH_MAP_SP_PAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`;
      `sg:B->B`; `tg:A->A`] CURVE_COVER_INERT_KEEPS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE MONODROMY ON TORSION: for an inertial sg and a class x killed by n,   *)
(* n not 0 in the residue field, the class sg x - x is good, killed by n,    *)
(* has a specialization with the trivial pair of classes of the residue      *)
(* curve, and is fixed by every inertial map. This is CURVE_COVER_INERT_     *)
(* MONODROMY of FLT/mg_cover_group.ml without its hypothesis                 *)
(* valuation_values_rational (the proof given there, with the kernel         *)
(* theorem CURVE_COVER_KERNEL_INERT of FLT/mg_cover_keraut.ml and the        *)
(* theorem before this one in the place of the two steps that needed it).    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL_INERT_MONODROMY = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg n x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     x IN group_carrier(curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
     ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (group_div (curve_pic0 (k,l) h)
             (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x) /\
         group_pow (curve_pic0 (k,l) h)
           (group_div (curve_pic0 (k,l) h)
             (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x) n =
         group_id(curve_pic0 (k,l) h) /\
         curve_glued_to_pic0_pair
          (subfield_generated fb (IMAGE s v),fb) I
          (curve_cover_nodes m (xs,xt))
          (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt))
            (group_div (curve_pic0 (k,l) h)
              (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x)) =
         (group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
          group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)) /\
         (!sg' tg'.
            curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1)
              (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
              F (I,I,I) (sg',tg')
            ==> IMAGE (frag_extend (frag_of o IMAGE sg'))
                  (group_div (curve_pic0 (k,l) h)
                    (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x) =
                group_div (curve_pic0 (k,l) h)
                  (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 2 c]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 c]) THEN
  UNDISCH_TAC `x IN group_carrier(curve_pic0 (k,l) (h:A->B))` THEN
  ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE (sg:B->B)) d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_extend (frag_of o IMAGE sg) d) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `tg:A->A` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`;
        `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`;
    `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_extend (frag_of o IMAGE (sg:B->B)) (d:(B->bool)frag)`;
    `d:(B->bool)frag`] CURVE_PIC0_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `sg:B->B`; `tg:A->A`]
   CURVE_COVER_KERNEL_INERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `sg:B->B`; `tg:A->A`]
   CURVE_COVER_KERNEL_INERT_SP_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `frag_sub (frag_extend (frag_of o IMAGE (sg:B->B)) d) d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h
      (frag_sub (frag_extend (frag_of o IMAGE sg) d) d) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
        `frag_extend (frag_of o IMAGE (sg:B->B)) (d:(B->bool)frag)`;
        `d:(B->bool)frag`] GROUP_DIV) THEN
      ASM_REWRITE_TAC[group_div; CONJUNCT2 FREE_ABELIAN_GROUP; FRAG_MODULE
       `frag_add x (frag_neg y):(B->bool)frag = frag_sub x y`];
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (d:(B->bool)frag) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_TORSION_DIVISOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_cmul (&n)
      (frag_sub (frag_extend (frag_of o IMAGE (sg:B->B)) d)
                (d:(B->bool)frag)) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `frag_cmul (&n)
        (frag_sub (frag_extend (frag_of o IMAGE (sg:B->B)) d)
                  (d:(B->bool)frag)) =
      frag_sub (frag_extend (frag_of o IMAGE sg) (frag_cmul (&n) d))
               (frag_cmul (&n) d)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FRAG_EXTEND_CMUL] THEN CONV_TAC FRAG_MODULE;
      MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_IMAGE THEN
      EXISTS_TAC `tg:A->A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_sub (frag_extend (frag_of o IMAGE (sg:B->B)) d)
              (d:(B->bool)frag)`; `n:num`] CURVE_PIC0_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`sg':B->B`; `tg':A->A`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `sg':B->B`; `tg':A->A`; `n:num`]
   CURVE_COVER_INERT_TORSION_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_inertia_saved_interface;;
type_invention_error := mg_cover_inertia_saved_tie;;
