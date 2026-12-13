(* ========================================================================= *)
(* Framed and local deformation conditions (deformation theory               *)
(* foundations): the forgetful map from framed deformations (framed.ml) to   *)
(* deformations, local deformation conditions given by ideals of the framed  *)
(* hull of a local group, and global deformation conditions obtained from    *)
(* them by restriction along homomorphisms of local groups into G, as for    *)
(* decomposition groups.                                                     *)
(*                                                                           *)
(* The forgetful map framed_forget is smooth (Schlessinger, Def. 2.2): along *)
(* a small extension, a framed class over the quotient and a deformation     *)
(* over the extension with the same image in D have a common lift            *)
(* (FRAMED_FORGET_SMOOTH_SMALL), and, given a framed hull, the same holds    *)
(* along every surjection (FRAMED_FORGET_SMOOTH; small extensions suffice by *)
(* his Remark 2.3, schlessinger.ml's                                         *)
(* PROCOUPLE_SMOOTH_SMALL_IMP_EPIMORPHISM). The framed hull read in D is a   *)
(* pro-couple for D that is smooth along every surjection                    *)
(* (FRAMED_PROCOUPLE_FORGET_SMOOTH). The same holds for a kernel family,     *)
(* such as the open subgroups for continuous deformations: given a framed    *)
(* hull of the framed D_F, D^box_F -> D_F is smooth                          *)
(* (FRAMED_FORGET_SMOOTH_KERNELS). If the endomorphisms of a lift are        *)
(* scalars, two of its conjugates are framed-equal only when the conjugating *)
(* automorphisms differ by a scalar (FRAMED_CONJUGATES_EQ_IMP), so the       *)
(* fibres are automorphisms congruent to 1 modulo scalars; on tangent spaces *)
(* they are cosets of B^1, which has dimension n^2 - 1                       *)
(* (PRINCIPAL_CROSSED_HOMOMORPHISMS_DIMENSION_SCALAR).                       *)
(*                                                                           *)
(* A local condition is an ideal idl of the power series ring of a framed    *)
(* hull (J, xi) of a local group (framed_kernel_hull): a lift satisfies      *)
(* framed_ideal_condition when its kernel lies in the kernel family and some *)
(* classifying map of its framed class kills idl. When idl lies in the       *)
(* maximal ideal, this condition satisfies the pushforward, joint and        *)
(* residue-field axioms of defcondbase.ml                                    *)
(* (FRAMED_IDEAL_CONDITION_PUSHFORWARD, _JOINT and _RESIDUE_FIELD);          *)
(* invariance under strict equivalence is the stability of the condition     *)
(* under conjugation by automorphisms congruent to 1. The zero ideal gives   *)
(* the kernel condition of the hull's family (FRAMED_IDEAL_CONDITION_ZERO),  *)
(* for instance the unramified condition. For homomorphisms iv v from local  *)
(* groups Gv v into G, the condition that rho o iv v satisfies the condition *)
(* at v for all v in S (restriction_condition, family_condition) satisfies   *)
(* the four axioms (LOCAL_CONDITIONS_STRICT, _PUSHFORWARD, _JOINT and        *)
(* _RESIDUE_FIELD).                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 45 theorems of this file are kept.   *)

needs "FLT/schlessinger.ml";;
needs "FLT/defcondition.ml";;

(* ------------------------------------------------------------------------- *)
(* The forgetful map. framed_forget sends a framed class to the deformation  *)
(* class of its lifts (FRAMED_FORGET_CLASS) and commutes with pushforward    *)
(* (FRAMED_FORGET_MAP). Along a small extension f: b -> a, a lift over b     *)
(* whose pushforward is strictly equivalent to a lift rho over a can be      *)
(* conjugated so that its pushforward is rho itself                          *)
(* (STRICTLY_EQUIVALENT_LIFT_FRAMING_SMALL: the conjugating automorphism     *)
(* lifts by SMALL_EXTENSION_LIFT_ISOMORPHISM). This gives the smoothness of  *)
(* the forgetful map along small extensions (FRAMED_FORGET_SMOOTH_SMALL) and *)
(* of the framed hull read in D, which is a pro-couple for D                 *)
(* (FRAMED_PROCOUPLE_FORGET, FRAMED_PROCOUPLE_FORGET_SMOOTH_SMALL).          *)
(* Factoring a surjection into small extensions                              *)
(* (SMALL_EXTENSION_FACTORIZATION) extends the smoothness of a pro-couple    *)
(* from small extensions to all surjections (schlessinger.ml's               *)
(* PROCOUPLE_SMOOTH_SMALL_IMP_EPIMORPHISM; Schlessinger, Remark 2.3). So for *)
(* a framed hull, such as that of DEFORMATION_FUNCTOR_HULL_FRAMED, the hull  *)
(* read in D is smooth along every surjection                                *)
(* (FRAMED_PROCOUPLE_FORGET_SMOOTH), and so is the forgetful map             *)
(* (FRAMED_FORGET_SMOOTH: Schlessinger's Def. 2.2 for D^box -> D). For a     *)
(* kernel family, such as the open subgroups of a profinite group, the same  *)
(* holds for D_F and the framed D_F: a framed class lies in the framed D_F   *)
(* exactly when its image in D lies in D_F                                   *)
(* (FRAMED_FORGET_KERNEL_DEFORMATIONS), so the forgetful map is smooth along *)
(* small extensions (FRAMED_FORGET_SMOOTH_SMALL_KERNELS), the framed hull    *)
(* read in D is smooth for D_F along small extensions                        *)
(* (FRAMED_PROCOUPLE_FORGET_SMOOTH_SMALL_KERNELS) and, for a                 *)
(* framed_kernel_hull, along every surjection                                *)
(* (FRAMED_PROCOUPLE_FORGET_SMOOTH_KERNELS, by schlessinger.ml's             *)
(* PROCOUPLE_SMOOTH_SMALL_IMP_EPIMORPHISM_KERNELS), and D^box_F -> D_F is    *)
(* smooth (FRAMED_FORGET_SMOOTH_KERNELS); these two follow the definition of *)
(* framed_kernel_hull below. The fibres: conjugates of a lift whose          *)
(* endomorphisms are scalars are framed-equal exactly when the conjugating   *)
(* automorphisms differ by a unit scalar (FRAMED_CONJUGATES_EQ_IMP,          *)
(* FRAMED_CONJUGATES_SCALAR); on tangent spaces the map is Z^1 -> H^1, with  *)
(* fibres the cosets of B^1 (FRAMED_FORGET_TANGENT).                         *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_VECTOR_SURJECTIVE = prove
 (`!n (b:B ring) (a:A ring) f y.
        ring_epimorphism(b,a) f /\
        y IN group_carrier(FST(free_module a {i:num | i < n}))
        ==> ?x. x IN group_carrier(FST(free_module b {i | i < n})) /\
                residue_vector n f x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i:num. ?z. i < n ==> z IN ring_carrier b /\ (f:B->A) z = y i`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:num->A) i IN IMAGE (f:B->A) (ring_carrier b)` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(y:num->A) IN group_carrier(FST(free_module a {i:num | i < n}))` THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `z:num->B`)] THEN
  EXISTS_TAC `RESTRICTION {i:num | i < n} (z:num->B)` THEN CONJ_TAC THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    UNDISCH_TAC
     `(y:num->A) IN group_carrier(FST(free_module a {i:num | i < n}))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[residue_vector; FUN_EQ_THM; RESTRICTION; o_THM;
                               IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i:num < n` THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Global conditions from local ones. restriction_condition i Q is the       *)
(* condition Q on rho o i; along a group homomorphism i the four axioms pass *)
(* from Q to it (RESTRICTION_CONDITION_STRICT, _PUSHFORWARD, _JOINT and      *)
(* _RESIDUE_FIELD), since lifts, strict equivalence and pushforward restrict *)
(* (DEFORMATION_LIFT_RESTRICT, STRICTLY_EQUIVALENT_LIFTS_RESTRICT,           *)
(* PUSHFORWARD_LIFT_RESTRICT). Along an epimorphism pr : G -> G0, inflation  *)
(* is injective on deformation classes (DEFORMATION_CLASS_INFLATION_EQ), the *)
(* level maps of a pro-couple over G0 commute with it                        *)
(* (PROCOUPLE_LEVEL_INFLATION_MAP), and a pro-couple over G0 inflates to one *)
(* over G on the same filtration when every lift for the new condition       *)
(* agrees with an inflated one (PROCOUPLE_INFLATION). family_condition S Q   *)
(* is the conjunction of the conditions Q v for v in S, with the axioms      *)
(* pointwise. Together these give the axioms for the global condition        *)
(* attached to local ideal conditions at the places in S.                    *)
(* ------------------------------------------------------------------------- *)

let DEFORMATION_LIFT_RESTRICT = prove
 (`!G (Gv:E group) n (k:K ring) rb (a:A ring) p (rho:H->(num->A)->num->A)
    (i:E->H).
        group_homomorphism(Gv,G) i /\ deformation_lift G n k rb a p rho
        ==> deformation_lift Gv n k (\g. rb (i g)) a p (\g. rho (i g))`,
  REWRITE_TAC[deformation_lift] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_PULLBACK THEN EXISTS_TAC `G:H group` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]]);;

let STRICTLY_EQUIVALENT_LIFTS_RESTRICT = prove
 (`!G (Gv:E group) n (a:A ring) (p:A->K) (rho:H->(num->A)->num->A) rho'
    (i:E->H).
        group_homomorphism(Gv,G) i /\ strictly_equivalent_lifts G n a p rho rho'
        ==> strictly_equivalent_lifts Gv n a p (\g. rho (i g))
                                      (\g. rho' (i g))`,
  REWRITE_TAC[strictly_equivalent_lifts] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `f:(num->A)->num->A` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]);;

let restriction_condition = new_definition
 `restriction_condition (i:E->H)
    (Q:A ring#(L->A)#(A->K)->(E->(num->A)->num->A)->bool)
    (x:A ring#(L->A)#(A->K)) (rho:H->(num->A)->num->A) <=>
        Q x (\g. rho (i g))`;;

let RESTRICTION_CONDITION_STRICT = prove
 (`!G (Gv:E group) n (k:K ring) rb l (pl:L->K) (i:E->H)
    (Q:A ring#(L->A)#(A->K)->(E->(num->A)->num->A)->bool).
        group_homomorphism(Gv,G) i /\
        lift_condition_strict Gv n k (\g. rb (i g)) (l,pl) Q
        ==> lift_condition_strict G n k rb (l,pl) (restriction_condition i Q)`,
  REWRITE_TAC[lift_condition_strict; restriction_condition] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `\g. (rho:H->(num->A)->num->A) ((i:E->H) g)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[DEFORMATION_LIFT_RESTRICT;
    STRICTLY_EQUIVALENT_LIFTS_RESTRICT]);;

let family_condition = new_definition
 `family_condition (S:W->bool)
    (Q:W->A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
    (x:A ring#(L->A)#(A->K)) (rho:H->(num->A)->num->A) <=>
        !v. v IN S ==> Q v x rho`;;

let FAMILY_CONDITION_STRICT = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) (S:W->bool)
    (Q:W->A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool).
        (!v. v IN S ==> lift_condition_strict G n k rb (l,pl) (Q v))
        ==> lift_condition_strict G n k rb (l,pl) (family_condition S Q)`,
  REWRITE_TAC[lift_condition_strict; family_condition] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "artinian_local_algebra")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `rho:H->(num->A)->num->A` THEN ASM_SIMP_TAC[]);;
