(* ========================================================================= *)
(* Tangent spaces of deformation rings with local conditions: Selmer groups  *)
(* (deformation theory foundations, with the continuous cohomology). For     *)
(* homomorphisms iv v from local groups Gv v into G and local conditions at  *)
(* the places v in S, the global condition of framedlocal.ml asks that the   *)
(* restriction of a lift along each iv v satisfies the condition at v, and   *)
(* that its kernel lies in the kernel family of G. On tangent spaces, the    *)
(* restriction of the tangent lift of a crossed homomorphism c is the        *)
(* tangent lift of the restricted crossed homomorphism                       *)
(* (TANGENT_LIFT_PULLBACK, CROSSED_HOMOMORPHISMS_PULLBACK), so a crossed     *)
(* homomorphism satisfies the global condition iff its restrictions lie in   *)
(* the local tangent subspaces Lt v, the condition_cocycles of the local     *)
(* conditions (LOCAL_CONDITIONS_COCYCLES).                                   *)
(* For the local conditions of framedlocal.ml, given by ideals of framed     *)
(* hulls, each Lt v is a submodule containing the principal crossed          *)
(* homomorphisms (FRAMED_IDEAL_CONDITION_TANGENT), and the tangent space of  *)
(* the global condition consists of the classes of the tangent lifts of      *)
(* these Selmer cocycles (LOCAL_CONDITIONS_TANGENT).                         *)
(*                                                                           *)
(* For profinite groups, continuous homomorphisms iv v and, at each place v, *)
(* a kernel family kersv v of open subgroups of Gv v containing the kernel   *)
(* of rb o iv v (the open subgroups themselves, or for an unramified         *)
(* condition those containing an inertia group), the Selmer cocycles are the *)
(* continuous crossed homomorphisms whose restrictions lie in the Lt v       *)
(* (LIFT_KERNEL_TANGENT_LIFT_OPEN). In continuous cohomology, with the       *)
(* restriction maps along the iv v                                           *)
(* (group_continuous_compatible_cohomology_map) and the local subspaces L_v  *)
(* of H^1_cont(Gv v, ad rb) given by the classes of the Lt v, a class lies   *)
(* in the Selmer group H^1_L = {x IN H^1_cont(G, ad rb) | res_v x IN L_v for *)
(* all v in S} iff its crossed homomorphism is a Selmer cocycle              *)
(* (LOCAL_CONDITIONS_SELMER_COCYCLES_KERNELS, by                             *)
(* GROUP_CONTINUOUS_RESTRICTION_1_SUBGROUP), and H^1_L is in bijection with  *)
(* the tangent space D_Q(k[eps]) of the deformations with these local        *)
(* conditions, by the class of the tangent lift                              *)
(* (LOCAL_CONDITIONS_SELMER_KERNELS; LOCAL_CONDITIONS_SELMER for the open    *)
(* subgroups). The L_v and the Selmer group are k-submodules                 *)
(* (LOCAL_CONDITIONS_SELMER_SUBMODULE_KERNELS).                              *)
(*                                                                           *)
(* The Selmer theorems hold for any local conditions given by their tangent  *)
(* cocycles, not only for ideals of framed hulls. A strict condition with    *)
(* continuous tangent cocycles has its tangent space in bijection with the   *)
(* classes of these cocycles in H^1_cont                                     *)
(* (CONDITION_COCYCLES_CONTINUOUS_COHOMOLOGY), the Selmer cocycles are       *)
(* characterized for any local subgroups between the principal and the       *)
(* continuous crossed homomorphisms (LOCAL_CONDITIONS_SELMER_COCYCLES_GEN),  *)
(* and the Selmer group is in bijection with the tangent space for any       *)
(* strict local conditions with such tangent cocycles                        *)
(* (LOCAL_CONDITIONS_SELMER_GEN). This applies to every condition with the   *)
(* axioms of defcondition.ml together with continuity                        *)
(* (CONDITION_COCYCLES_CONTINUOUS_SUBGROUP), and the framed forms are its    *)
(* corollaries (FRAMED_IDEAL_CONDITION_CONTINUOUS_TANGENT). For a            *)
(* finite-dimensional local condition Lt between the principal and the       *)
(* continuous crossed homomorphisms, the classes L satisfy dim Lt = dim B^1  *)
(* + dim L, which gives the Greenberg-Wiles local term &dim L - &h^0 = &dim  *)
(* Lt - &dim M (MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0;    *)
(* MODULE_DIMENSION_LOCAL_CONDITION_ADJOINT for M = ad rb).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 28 theorems of this file are kept.  *)

needs "FLT/contmazur.ml";;
needs "FLT/framedlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* Restriction along a homomorphism iv: Gv -> G. A discrete G-module is a    *)
(* discrete Gv-module through a continuous homomorphism                      *)
(* (DISCRETE_GROUP_MODULE_PULLBACK). A crossed homomorphism c of G restricts *)
(* to the crossed homomorphism RESTRICTION (group_carrier Gv) (c o iv) of Gv *)
(* (CROSSED_HOMOMORPHISMS_PULLBACK); crossed homomorphisms depend only on    *)
(* the action on the carrier (CROSSED_HOMOMORPHISMS_ACTION_EQ), and the      *)
(* adjoint action of rb o iv is that of rb along iv                          *)
(* (HOM_MODULE_ACTION_PULLBACK). On the carrier of Gv, the restriction of    *)
(* the tangent lift of c is the tangent lift of the restriction of c         *)
(* (TANGENT_LIFT_PULLBACK), so a condition that is invariant under strict    *)
(* equivalence holds for the restriction of the tangent lift iff it holds    *)
(* for the tangent lift of the restricted crossed homomorphism               *)
(* (RESTRICTION_CONDITION_TANGENT_LIFT).                                     *)
(* ------------------------------------------------------------------------- *)

let TANGENT_LIFT_PULLBACK = prove
 (`!n (k:K ring) (rb:H->(num->K)->num->K) c (Gv:E group) (iv:E->H) g.
        g IN group_carrier Gv
        ==> tangent_lift n k (\g. rb (iv g))
              (RESTRICTION (group_carrier Gv) (\g. c (iv g))) g =
            tangent_lift n k rb c (iv g)`,
  SIMP_TAC[tangent_lift; RESTRICTION]);;

let RESTRICTION_CONDITION_TANGENT_LIFT = prove
 (`!G (Gv:E group) n (k:K ring) rb l (pl:L->K) (iv:E->H)
    (Q:(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool) c.
        residue_map (l,k) pl /\ group_homomorphism(Gv,G) iv /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        lift_condition_strict Gv n k (\g. rb (iv g)) (l,pl) Q /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb)
        ==> RESTRICTION (group_carrier Gv) (\g. c (iv g)) IN
            crossed_homomorphisms Gv
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action Gv (free_module k {i | i < n})
                 (\g. rb (iv g)) (\g. rb (iv g))) /\
            (restriction_condition iv Q
               (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
               (tangent_lift n k rb c) <=>
             Q (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
               (tangent_lift n k (\g. rb (iv g))
                  (RESTRICTION (group_carrier Gv) (\g. c (iv g)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier Gv) (\g. (c:H->(num->K)->num->K) ((iv:E->H) g))
    IN crossed_homomorphisms Gv
         (hom_module k (free_module (k:K ring) {i:num | i < n},
                        free_module k {i | i < n}))
         (hom_module_action Gv (free_module k {i | i < n})
            (\g. (rb:H->(num->K)->num->K) (iv g)) (\g. rb (iv g)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`Gv:E group`;
      `hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n})`;
      `hom_module_action Gv (free_module (k:K ring) {i:num | i < n})
         (\g. (rb:H->(num->K)->num->K) ((iv:E->H) g)) (\g. rb (iv g))`;
      `\g. hom_module_action G (free_module (k:K ring) {i:num | i < n})
             (rb:H->(num->K)->num->K) rb ((iv:E->H) g)`]
      CROSSED_HOMOMORPHISMS_ACTION_EQ) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISMS_PULLBACK THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[restriction_condition] THEN
  MP_TAC(ISPECL [`Gv:E group`; `n:num`; `k:K ring`;
                 `\g. (rb:H->(num->K)->num->K) ((iv:E->H) g)`;
                 `l:L ring`; `pl:L->K`;
                 `Q:(K#K)ring#(L->K#K)#(K#K->K)->
                    (E->(num->K#K)->num->K#K)->bool`;
                 `\g. tangent_lift n (k:K ring) (rb:H->(num->K)->num->K)
                        (c:H->(num->K)->num->K) ((iv:E->H) g)`;
                 `RESTRICTION (group_carrier Gv)
                    (\g. (c:H->(num->K)->num->K) ((iv:E->H) g))`]
    TANGENT_LIFT_CONDITION_AGREE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_PULLBACK THEN EXISTS_TAC `G:H group` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC DEFORMATION_LIFT_RESTRICT THEN EXISTS_TAC `G:H group` THEN
    ASM_SIMP_TAC[TANGENT_LIFT_DEFORMATION_LIFT];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TANGENT_LIFT_PULLBACK]]);;

(* ------------------------------------------------------------------------- *)
(* Selmer cocycles. For local conditions Qv v invariant under strict         *)
(* equivalence, a crossed homomorphism c of G lies in the condition_cocycles *)
(* of the global condition of framedlocal.ml (local conditions at the places *)
(* in S, and kernels in the family kers) iff the kernel of its tangent lift  *)
(* is in kers and its restrictions lie in the condition_cocycles Lt v of the *)
(* local conditions (LOCAL_CONDITIONS_COCYCLES). For the local conditions    *)
(* given by ideals of framed hulls, each Lt v is a submodule containing the  *)
(* principal crossed homomorphisms (FRAMED_IDEAL_CONDITION_TANGENT, from     *)
(* defcondition.ml's DEFORMATION_CONDITION_TANGENT), and so is the set of    *)
(* Selmer cocycles, whose tangent lifts give exactly the tangent space       *)
(* D_Q(k[eps]) of the deformations with local conditions                     *)
(* (LOCAL_CONDITIONS_TANGENT).                                               *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CONDITIONS_COCYCLES = prove
 (`!(G:H group) (Gv:W->E group) (iv:W->E->H) n kers (k:K ring) rb l
    (pl:L->K)
    (Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool)
    (S:W->bool).
        residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        (!v. v IN S
             ==> group_homomorphism(Gv v,G) (iv v) /\
                 lift_condition_strict (Gv v) n k (\g. rb (iv v g)) (l,pl)
                   (Qv v))
        ==> condition_cocycles G n k rb pl
              (\x rho. family_condition S
                         (\v. restriction_condition (iv v) (Qv v)) x rho /\
                       kernel_condition G n kers x rho) =
            {c | c IN crossed_homomorphisms G
                        (hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                        (hom_module_action G (free_module k {i | i < n})
                           rb rb) /\
                 lift_kernel G n (dual_numbers_ring k) (tangent_lift n k rb c)
                 IN kers /\
                 !v. v IN S
                     ==> RESTRICTION (group_carrier(Gv v)) (\g. c (iv v g)) IN
                         condition_cocycles (Gv v) n k (\g. rb (iv v g)) pl
                           (Qv v)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[condition_cocycles; family_condition; kernel_condition;
              EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `c:H->(num->K)->num->K` THEN
  ASM_CASES_TAC
   `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
      (hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n}))
      (hom_module_action G (free_module k {i | i < n})
         (rb:H->(num->K)->num->K) rb)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> (p /\ r <=> r /\ q)`) THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(v:W) IN S` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:H group`; `(Gv:W->E group) v`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
                 `(iv:W->E->H) v`;
                 `(Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->
                      (E->(num->K#K)->num->K#K)->bool) v`;
                 `c:H->(num->K)->num->K`]
    RESTRICTION_CONDITION_TANGENT_LIFT) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Continuous cohomology in degree 1. For a topological group and rb         *)
(* continuous, the tangent lift of a crossed homomorphism has an open kernel *)
(* iff the crossed homomorphism is continuous                                *)
(* (LIFT_KERNEL_TANGENT_LIFT_OPEN, by CONTINUOUS_TANGENT_LIFT), and through  *)
(* a continuous homomorphism iv into G the open subgroups of Gv form a       *)
(* kernel family containing the kernel of rb o iv                            *)
(* (KERNEL_FILTER_OPEN_SUBGROUPS_PULLBACK). A continuous crossed             *)
(* homomorphism c gives the continuous 1-cocycle t |-> c(t 0), whose crossed *)
(* homomorphism (its values at the constant tuples \i. g) is c again         *)
(* (CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1), and two continuous           *)
(* 1-cocycles have the same class in H^1_cont iff their crossed              *)
(* homomorphisms differ by a principal one                                   *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ). The restriction map along a     *)
(* continuous homomorphism iv (group_continuous_compatible_cohomology_map    *)
(* with the identity on the module) sends the class of z to the class of the *)
(* cocycle whose crossed homomorphism is the restriction of that of z        *)
(* (GROUP_CONTINUOUS_RESTRICTION_1_CROSSED). Hence for a subgroup Lt of      *)
(* crossed homomorphisms of Gv between the principal and the continuous      *)
(* ones, the restriction of the class of z lies in the classes of Lt iff the *)
(* restricted crossed homomorphism lies in Lt                                *)
(* (GROUP_CONTINUOUS_RESTRICTION_1_SUBGROUP). The crossed homomorphism of a  *)
(* 1-cochain depends k-linearly on it (the Library's                         *)
(* MODULE_HOMOMORPHISM_GROUP_COCHAINS_1), a continuous 1-cocycle is the      *)
(* cocycle of its crossed homomorphism (GROUP_CONTINUOUS_COCYCLE_1_CROSSED), *)
(* so the classes of a set Lt of continuous crossed homomorphisms are the    *)
(* images of the cocycles whose crossed homomorphisms lie in Lt              *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_IMAGE), and for a submodule Lt     *)
(* they form a submodule of H^1_cont                                         *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_SUBMODULE). The cocycles whose crossed     *)
(* homomorphisms lie in a submodule Lt of continuous crossed homomorphisms   *)
(* form a module isomorphic to Lt                                            *)
(* (ISOMORPHIC_GROUP_CONTINUOUS_COCYCLES_1_CROSSED). So if Lt is             *)
(* finite-dimensional and lies between the principal and the continuous      *)
(* crossed homomorphisms, rank-nullity for the quotient map gives dim Lt =   *)
(* dim B^1 + dim L, where L is the module of classes of Lt                   *)
(* (MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES). With the        *)
(* Library's PRINCIPAL_CROSSED_HOMOMORPHISMS_DIMENSION and                   *)
(* GROUP_CONTINUOUS_COHOMOLOGY_0 this is the Greenberg-Wiles local term &dim *)
(* L - &h^0 = &dim Lt - &dim M                                               *)
(* (MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0). For M = ad rb *)
(* it is &dim Lt - &(n * n) (MODULE_DIMENSION_LOCAL_CONDITION_ADJOINT), the  *)
(* term for a framed-hull condition whose Lt is the framed tangent space of  *)
(* R_v^box/idl_v.                                                            *)
(*                                                                           *)
(* Hence the tangent cocycles of local conditions together with continuity   *)
(* are the continuous crossed homomorphisms whose restrictions lie in the    *)
(* local tangent cocycles (LOCAL_CONDITIONS_CONTINUOUS_COCYCLES). For a      *)
(* condition Q with the axioms of defcondition.ml, the tangent cocycles of Q *)
(* together with continuity form a subgroup between the principal and the    *)
(* continuous crossed homomorphisms (CONDITION_COCYCLES_CONTINUOUS_SUBGROUP, *)
(* by DEFORMATION_CONDITION_TANGENT), and so do those of a condition given   *)
(* by an ideal of a framed hull for a kernel family of open subgroups        *)
(* (FRAMED_IDEAL_CONDITION_CONTINUOUS_TANGENT).                              *)
(* ------------------------------------------------------------------------- *)

let LIFT_KERNEL_TANGENT_LIFT_OPEN = prove
 (`!G (top:H topology) n (k:K ring) rb c.
        topological_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb)
        ==> (lift_kernel G n (dual_numbers_ring k) (tangent_lift n k rb c) IN
             {h | h subgroup_of G /\ open_in top h} <=>
             c IN continuous_crossed_homomorphisms G top
                    (hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n}))
                    (hom_module_action G (free_module k {i | i < n}) rb rb))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`; `c:H->(num->K)->num->K`]
    TANGENT_LIFT_DEFORMATION_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`; `dual_numbers_ring(k:K ring)`;
                 `FST:K#K->K`;
                 `tangent_lift n (k:K ring) (rb:H->(num->K)->num->K)
                    (c:H->(num->K)->num->K)`]
    CONTINUOUS_DEFORMATION_LIFT_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`; `c:H->(num->K)->num->K`]
    CONTINUOUS_TANGENT_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN
  MATCH_MP_TAC LIFT_KERNEL_SUBGROUP THEN ASM_SMT_TAC[deformation_lift]);;


let LOCAL_CONDITIONS_CONTINUOUS_COCYCLES = prove
 (`!G (top:H topology) n (k:K ring) rb l (pl:L->K) (Gv:W->E group)
    (iv:W->E->H)
    (Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool)
    (S:W->bool).
        topological_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        residue_map (l,k) pl /\
        (!v. v IN S
             ==> group_homomorphism(Gv v,G) (iv v) /\
                 lift_condition_strict (Gv v) n k (\g. rb (iv v g)) (l,pl)
                   (Qv v))
        ==> condition_cocycles G n k rb pl
              (\x rho. family_condition S
                         (\v. restriction_condition (iv v) (Qv v)) x rho /\
                       kernel_condition G n
                         {h | h subgroup_of G /\ open_in top h} x rho) =
            {c | c IN continuous_crossed_homomorphisms G top
                        (hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                        (hom_module_action G (free_module k {i | i < n})
                           rb rb) /\
                 !v. v IN S
                     ==> RESTRICTION (group_carrier(Gv v)) (\g. c (iv v g)) IN
                         condition_cocycles (Gv v) n k (\g. rb (iv v g)) pl
                           (Qv v)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `Gv:W->E group`; `iv:W->E->H`; `n:num`;
                 `{h | h subgroup_of G /\ open_in (top:H topology) h}`;
                 `k:K ring`; `rb:H->(num->K)->num->K`; `l:L ring`;
                 `pl:L->K`;
                 `Qv:W->(K#K)ring#(L->K#K)#(K#K->K)->
                     (E->(num->K#K)->num->K#K)->bool`;
                 `S:W->bool`] LOCAL_CONDITIONS_COCYCLES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[discrete_group_module];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `c:H->(num->K)->num->K` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `c:H->(num->K)->num->K`]
      LIFT_KERNEL_TANGENT_LIFT_OPEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    SUBGOAL_THEN
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module k {i:num | i < n},
                       free_module k {i | i < n}))
        (hom_module_action G (free_module k {i | i < n})
           (rb:H->(num->K)->num->K) rb)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `c:H->(num->K)->num->K`]
      LIFT_KERNEL_TANGENT_LIFT_OPEN) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let CONDITION_COCYCLES_CONTINUOUS_SUBGROUP = prove
 (`!G (top:H topology) n (k:K ring) rb l (pl:L->K) Q
    (Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
        (H->(num->K#(num->K))->num->K#(num->K))->bool).
        topological_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        residue_map (l,k) pl /\
        lift_condition_strict G n k rb (l,pl) Q /\
        lift_condition_residue_field G n k rb (l,pl) Q' /\
        lift_condition_joint G n k rb (l,pl) Q' Q Q /\
        lift_condition_pushforward G n k rb (l,pl) Q' Q
        ==> condition_cocycles G n k rb pl
              (\x rho. Q x rho /\
                       kernel_condition G n
                         {h | h subgroup_of G /\ open_in top h} x rho)
            subgroup_of
            FST(product_module (group_carrier G)
                  (\g. hom_module k (free_module k {i | i < n},
                                     free_module k {i | i < n}))) /\
            principal_crossed_homomorphisms G
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb)
            SUBSET
            condition_cocycles G n k rb pl
              (\x rho. Q x rho /\
                       kernel_condition G n
                         {h | h subgroup_of G /\ open_in top h} x rho) /\
            condition_cocycles G n k rb pl
              (\x rho. Q x rho /\
                       kernel_condition G n
                         {h | h subgroup_of G /\ open_in top h} x rho)
            SUBSET
            continuous_crossed_homomorphisms G top
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  SUBGOAL_THEN
   `kernel_filter G {h | h subgroup_of G /\ open_in (top:H topology) h} /\
    lift_kernel G n (k:K ring) (rb:H->(num->K)->num->K) IN
    {h | h subgroup_of G /\ open_in top h}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[KERNEL_FILTER_OPEN_SUBGROUPS] THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `{}:num->bool`;
                   `(\v g. ARB):num->H->(num->K)->num->K`]
      CONTINUOUS_DEFORMATIONS_HULL_HYPOTHESES) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
    `l:L ring`; `pl:L->K`;
    `\x rho. (Q:(K#K)ring#(L->K#K)#(K#K->K)->
                (H->(num->K#K)->num->K#K)->bool) x rho /\
             kernel_condition (G:H group) n
               {h | h subgroup_of G /\ open_in (top:H topology) h} x rho`;
    `\x rho. (Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
                 (H->(num->K#(num->K))->num->K#(num->K))->bool) x rho /\
             kernel_condition (G:H group) n
               {h | h subgroup_of G /\ open_in (top:H topology) h} x rho`]
    DEFORMATION_CONDITION_TANGENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    (FIRST [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ;
            MATCH_MP_TAC LIFT_CONDITION_JOINT_CONJ;
            MATCH_MP_TAC LIFT_CONDITION_RESIDUE_FIELD_CONJ;
            MATCH_MP_TAC LIFT_CONDITION_PUSHFORWARD_CONJ] THEN
     REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
     FIRST [MATCH_ACCEPT_TAC KERNEL_CONDITION_STRICT;
            MATCH_MP_TAC KERNEL_CONDITION_JOINT;
            MATCH_MP_TAC KERNEL_CONDITION_RESIDUE_FIELD;
            MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD] THEN
     ASM_REWRITE_TAC[]);
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
      ONCE_REWRITE_RULE[GSYM PAIR] o check (fun th ->
        is_comb(concl th) &&
        is_const(fst(strip_comb(concl th))) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "submodule")) THEN
    REWRITE_TAC[PAIR];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `c:H->(num->K)->num->K` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module k {i:num | i < n},
                       free_module k {i | i < n}))
        (hom_module_action G (free_module k {i | i < n})
           (rb:H->(num->K)->num->K) rb)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `c:H->(num->K)->num->K`]
      LIFT_KERNEL_TANGENT_LIFT_OPEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `(c:H->(num->K)->num->K) IN condition_cocycles G n k rb (pl:L->K)
        (\x rho. Q x rho /\
                 kernel_condition G n
                   {h | h subgroup_of G /\ open_in (top:H topology) h}
                   x rho)` THEN
    SIMP_TAC[condition_cocycles; IN_ELIM_THM; kernel_condition]]);;

(* A local condition Lt for M, between the principal and the continuous      *)
(* crossed homomorphisms, cuts out one for a G-submodule s: its members with *)
(* values in s (LOCAL_CONDITION_SUBGROUP_GENERATED).                         *)
let LOCAL_CONDITION_SUBGROUP_GENERATED = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) s Lt.
        topological_group G top /\ group_module r G M act /\
        group_submodule r G M act s /\
        principal_crossed_homomorphisms G M act SUBSET Lt /\
        Lt SUBSET continuous_crossed_homomorphisms G top M act
        ==> principal_crossed_homomorphisms G
              (subgroup_generated (FST M) s,SND M) act SUBSET
            {c | c IN Lt /\ !g. g IN group_carrier G ==> c g IN s} /\
            {c | c IN Lt /\ !g. g IN group_carrier G ==> c g IN s} SUBSET
            continuous_crossed_homomorphisms G top
              (subgroup_generated (FST M) s,SND M) act /\
            (Lt subgroup_of FST(product_module (group_carrier G) (\g. M))
             ==> {c | c IN Lt /\ !g. g IN group_carrier G ==> c g IN s}
                 subgroup_of
                 FST(product_module (group_carrier G)
                       (\g. subgroup_generated (FST M) s,SND M))) /\
            (submodule r (product_module (group_carrier G) (\g. M)) Lt
             ==> submodule r
                   (product_module (group_carrier G)
                      (\g. subgroup_generated (FST M) s,SND M))
                   {c | c IN Lt /\ !g. g IN group_carrier G ==> c g IN s})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `submodule r (M:B group#(A->B->B)) s` ASSUME_TAC THENL
   [ASM_MESON_TAC[group_submodule]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of FST(M:B group#(A->B->B))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN s
          ==> SND(M:B group#(A->B->B)) a x IN s`
  ASSUME_TAC THENL
   [UNDISCH_TAC `submodule r (M:B group#(A->B->B)) s` THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[submodule; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `group_module (r:A ring) G (subgroup_generated (FST M) s,SND M)
      (act:K->B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Lt subgroup_of FST(product_module (group_carrier G) (\g:K. M))
    ==> {c | c IN Lt /\ !g. g IN group_carrier G ==> c g IN s}
        subgroup_of FST(product_module (group_carrier G)
                          (\g. M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; product_module; PRODUCT_GROUP; FST; SUBSET;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_PRODUCT_MODULE_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `c:K->B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET;
       PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED];
      MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                     `(subgroup_generated (FST M) s,SND M):B group#(A->B->B)`;
                     `act:K->B->B`] PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET)
                       THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `c:K->B`) THEN
      ASM_SIMP_TAC[CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CONTINUOUS_CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED] THEN
    ASM_SMT_TAC[SUBSET];
    MESON_TAC[];
    REWRITE_TAC[product_module; submodule] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[product_module] o
        check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[product_module];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION]]]);;
let ISOMORPHIC_GROUP_CONTINUOUS_COCYCLES_1_CROSSED = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) Lt.
        profinite_group G top /\ discrete_group_module r G top M act /\
        submodule r (product_module (group_carrier G) (\g:K. M)) Lt /\
        Lt SUBSET continuous_crossed_homomorphisms G top M act
        ==> submodule r (group_cochains G M 1)
              {z | z IN group_continuous_cocycles G top M act 1 /\
                   RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt} /\
            isomorphic_module r
             ((subgroup_generated (FST(group_cochains G M 1))
                 {z | z IN group_continuous_cocycles G top M act 1 /\
                      RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt},
               SND(group_cochains G M 1)),
              (subgroup_generated
                 (FST(product_module (group_carrier G) (\g:K. M))) Lt,
               SND(product_module (group_carrier G) (\g:K. M))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(fun th -> if is_binary "SUBSET" (concl th)
                        then ASSUME_TAC(REWRITE_RULE[SUBSET] th)
                        else NO_TAC) THEN
  SUBGOAL_THEN
   `{z | z IN group_continuous_cocycles G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) 1 /\
         RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt} =
    {z | z IN group_carrier(FST(group_cochains G M 1)) /\
         RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:(num->K)->B` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`]
      GROUP_CONTINUOUS_COCYCLES_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `(Lt:(K->B)->bool) SUBSET
      continuous_crossed_homomorphisms G (top:K topology)
        (M:B group#(A->B->B)) (act:K->B->B)` THEN
    REWRITE_TAC[SUBSET] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(group_cochains G (M:B group#(A->B->B)) 1)) /\
        RESTRICTION (group_carrier G) (\g:K. z(\i:num. g)) IN Lt
        ==> z IN group_continuous_cocycles G (top:K topology) M
                   (act:K->B->B) 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(num->K)->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`]
      GROUP_CONTINUOUS_COCYCLES_1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`]
    MODULE_HOMOMORPHISM_GROUP_COCHAINS_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `submodule r (group_cochains (G:K group) (M:B group#(A->B->B)) 1)
      {z | z IN group_carrier(FST(group_cochains G M 1)) /\
           RESTRICTION (group_carrier G) (\g:K. z(\i:num. g)) IN Lt}`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`;
      `SND(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`;
      `FST(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`;
      `SND(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`;
      `\z:(num->K)->B. RESTRICTION (group_carrier G) (\g:K. z(\i:num. g))`;
      `Lt:(K->B)->bool`] SUBMODULE_HOMOMORPHIC_PREIMAGE)) THEN
    ASM_SIMP_TAC[GROUP_COCHAINS; MODULE_PRODUCT_MODULE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    ONCE_REWRITE_RULE[GSYM PAIR] o check (fun th ->
      rator(concl th) = `submodule (r:A ring)
        (group_cochains (G:K group) (M:B group#(A->B->B)) 1)`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIR]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  EXISTS_TAC
   `\z:(num->K)->B. RESTRICTION (group_carrier G) (\g:K. z(\i:num. g))` THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated
        (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
        {z | z IN group_carrier(FST(group_cochains G M 1)) /\
             RESTRICTION (group_carrier G) (\g:K. z(\i:num. g)) IN Lt},
      SND(group_cochains G M 1))`;
    `product_module (group_carrier G) (\g:K. (M:B group#(A->B->B)))`;
    `\z:(num->K)->B. RESTRICTION (group_carrier G) (\g:K. z(\i:num. g))`]
    MODULE_ISOMORPHISM_ONTO_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`z:(num->K)->B`; `z':(num->K)->B`] THEN
      REWRITE_TAC[IMP_CONJ] THEN
      DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `z IN group_continuous_cocycles G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) 1 /\
        z' IN group_continuous_cocycles G top M act 1`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`]
        GROUP_CONTINUOUS_COCYCLE_1_CROSSED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M:B group#(A->B->B)`; `act:K->B->B`; `z':(num->K)->B`]
        GROUP_CONTINUOUS_COCYCLE_1_CROSSED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
      DISCH_THEN(MP_TAC o AP_TERM
       `\c:K->B. RESTRICTION (group_tuples G 1) (\t:num->K. c(t 0))`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[group_image; FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `c:K->B` THEN EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
    CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))`]
    GROUP_CONTINUOUS_COCYCLES_1) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) Lt.
        field r /\ profinite_group G top /\
        discrete_group_module r G top M act /\
        submodule r (product_module (group_carrier G) (\g:K. M)) Lt /\
        principal_crossed_homomorphisms G M act SUBSET Lt /\
        Lt SUBSET continuous_crossed_homomorphisms G top M act /\
        finitely_generated_module r
          (subgroup_generated
             (FST(product_module (group_carrier G) (\g:K. M))) Lt,
           SND(product_module (group_carrier G) (\g:K. M)))
        ==> finitely_generated_module r
              (subgroup_generated
                 (FST(group_continuous_cohomology G top M act 1))
                 {right_coset
                   (subgroup_generated (FST(group_cochains G M 1))
                      (group_continuous_cocycles G top M act 1))
                   (group_continuous_coboundaries G top M act 1)
                   (RESTRICTION (group_tuples G 1) (\t. c(t 0))) |c|
                  c IN Lt},
               SND(group_continuous_cohomology G top M act 1)) /\
            module_dimension r
              (subgroup_generated
                 (FST(product_module (group_carrier G) (\g:K. M))) Lt,
               SND(product_module (group_carrier G) (\g:K. M))) =
            module_dimension r
              (subgroup_generated
                 (FST(product_module (group_carrier G) (\g:K. M)))
                 (principal_crossed_homomorphisms G M act),
               SND(product_module (group_carrier G) (\g:K. M))) +
            module_dimension r
              (subgroup_generated
                 (FST(group_continuous_cohomology G top M act 1))
                 {right_coset
                   (subgroup_generated (FST(group_cochains G M 1))
                      (group_continuous_cocycles G top M act 1))
                   (group_continuous_coboundaries G top M act 1)
                   (RESTRICTION (group_tuples G 1) (\t. c(t 0))) |c|
                  c IN Lt},
               SND(group_continuous_cohomology G top M act 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    GROUP_CONTINUOUS_COBOUNDARIES_SUBSET_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `Lt:(K->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `Lt:(K->B)->bool`]
    ISOMORPHIC_GROUP_CONTINUOUS_COCYCLES_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{z | z IN group_continuous_cocycles G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) 1 /\
         RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN
         principal_crossed_homomorphisms G M act} =
    group_continuous_coboundaries G top M act 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
      GROUP_CONTINUOUS_COBOUNDARIES_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:(num->K)->B` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `z:(num->K)->B`] GROUP_COBOUNDARIES_1) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`]
      GROUP_CONTINUOUS_COCYCLES_1) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
      PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
    ASM_REWRITE_TAC[SUBSET] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (group_cochains (G:K group) (M:B group#(A->B->B)) 1) /\
    module r (product_module (group_carrier G) (\g:K. M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `1`]
        GROUP_COCHAINS) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `principal_crossed_homomorphisms (G:K group)
                    (M:B group#(A->B->B)) (act:K->B->B)`]
    ISOMORPHIC_GROUP_CONTINUOUS_COCYCLES_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_continuous_coboundaries G (top:K topology) (M:B group#(A->B->B))
      (act:K->B->B) 1 SUBSET
    {z | z IN group_continuous_cocycles G top M act 1 /\
         RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th] THEN
                            ASSUME_TAC th) THEN
    UNDISCH_TAC
     `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
      SUBSET Lt` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r
      (subgroup_generated
         (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
         {z | z IN group_continuous_cocycles G (top:K topology) M
                     (act:K->B->B) 1 /\
              RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt},
       SND(group_cochains G M 1)) /\
    module r
      (subgroup_generated (FST(product_module (group_carrier G) (\g:K. M)))
         Lt,
       SND(product_module (group_carrier G) (\g:K. M))) /\
    module r
      (subgroup_generated (FST(group_cochains G M 1))
         (group_continuous_coboundaries G top M act 1),
       SND(group_cochains G M 1)) /\
    module r
      (subgroup_generated (FST(product_module (group_carrier G) (\g:K. M)))
         (principal_crossed_homomorphisms G M act),
       SND(product_module (group_carrier G) (\g:K. M)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`;
        `SND(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`]
       MODULE_SUBMODULE));
      MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`;
        `FST(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`;
        `SND(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`]
       MODULE_SUBMODULE))] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated
        (FST(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B)))))
        Lt,
      SND(product_module (group_carrier G) (\g:K. M)))`;
    `(subgroup_generated
        (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
        {z | z IN group_continuous_cocycles G (top:K topology) M
                    (act:K->B->B) 1 /\
             RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt},
      SND(group_cochains G M 1))`]
   MODULE_DIMENSION_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated
       (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
       {z | z IN group_continuous_cocycles G (top:K topology) M
                   (act:K->B->B) 1 /\
            RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}`;
    `SND(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`;
    `FST(group_continuous_cohomology G (top:K topology)
           (M:B group#(A->B->B)) (act:K->B->B) 1)`;
    `SND(group_continuous_cohomology G (top:K topology)
           (M:B group#(A->B->B)) (act:K->B->B) 1)`;
    `right_coset
       (subgroup_generated
          (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
          (group_continuous_cocycles G (top:K topology) M (act:K->B->B) 1))
       (group_continuous_coboundaries G top M act 1)`]
    MODULE_DIMENSION_KERNEL_IMAGE) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `subgroup_generated
        (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
        {z | z IN group_continuous_cocycles G (top:K topology) M
                    (act:K->B->B) 1 /\
             RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt} =
      subgroup_generated
        (subgroup_generated (FST(group_cochains G M 1))
           (group_continuous_cocycles G top M act 1))
        {z | z IN group_continuous_cocycles G top M act 1 /\
             RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
     [`r:A ring`;
      `(subgroup_generated
          (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
          (group_continuous_cocycles G (top:K topology) M (act:K->B->B) 1),
        SND(group_cochains G M 1))`]
     MODULE_HOMOMORPHISM_FROM_SUBMODULE)) THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `subgroup_generated
         (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
         (group_continuous_cocycles G (top:K topology) M (act:K->B->B) 1)`;
      `SND(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`;
      `group_continuous_coboundaries G (top:K topology)
         (M:B group#(A->B->B)) (act:K->B->B) 1`]
     MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[GSYM group_continuous_cohomology] THEN
    SIMP_TAC[MODULE_EPIMORPHISM_GEN];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN group_continuous_cocycles G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) 1 /\
         RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}
    subgroup_of FST(group_cochains G M 1) /\
    group_continuous_cocycles G top M act 1 subgroup_of
    FST(group_cochains G M 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `submodule r (group_cochains (G:K group) (M:B group#(A->B->B)) 1)
          {z | z IN group_continuous_cocycles G (top:K topology) M
                      (act:K->B->B) 1 /\
               RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}`;
      UNDISCH_TAC
       `submodule r (group_cochains (G:K group) (M:B group#(A->B->B)) 1)
          (group_continuous_cocycles G (top:K topology) M (act:K->B->B) 1)`]
    THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
      ONCE_REWRITE_RULE[GSYM PAIR]) THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel
      (subgroup_generated
         (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
         {z | z IN group_continuous_cocycles G (top:K topology) M
                     (act:K->B->B) 1 /\
              RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt},
       FST(group_continuous_cohomology G top M act 1))
      (right_coset
         (subgroup_generated (FST(group_cochains G M 1))
            (group_continuous_cocycles G top M act 1))
         (group_continuous_coboundaries G top M act 1)) =
    group_continuous_coboundaries G top M act 1 /\
    group_image
      (subgroup_generated (FST(group_cochains G M 1))
         {z | z IN group_continuous_cocycles G top M act 1 /\
              RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt},
       FST(group_continuous_cohomology G top M act 1))
      (right_coset
         (subgroup_generated (FST(group_cochains G M 1))
            (group_continuous_cocycles G top M act 1))
         (group_continuous_coboundaries G top M act 1)) =
    IMAGE
      (right_coset
         (subgroup_generated (FST(group_cochains G M 1))
            (group_continuous_cocycles G top M act 1))
         (group_continuous_coboundaries G top M act 1))
      {z | z IN group_continuous_cocycles G top M act 1 /\
           RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[group_kernel; group_image;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[group_continuous_cohomology; quotient_module] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:(num->K)->B` THEN
    ASM_CASES_TAC
     `(z:(num->K)->B) IN
      group_continuous_cocycles G (top:K topology) (M:B group#(A->B->B))
        (act:K->B->B) 1` THENL
     [ALL_TAC;
      MP_TAC(ASSUME
       `group_continuous_coboundaries G (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) 1 SUBSET
        group_continuous_cocycles G top M act 1`) THEN
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `z:(num->K)->B`) THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `group_continuous_coboundaries G (top:K topology) (M:B group#(A->B->B))
        (act:K->B->B) 1 subgroup_of
      subgroup_generated (FST(group_cochains G M 1))
        (group_continuous_cocycles G top M act 1)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_continuous_coboundaries G (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) 1 normal_subgroup_of
        subgroup_generated (FST(group_cochains G M 1))
          (group_continuous_cocycles G top M act 1)` THEN
      SIMP_TAC[normal_subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated
         (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
         (group_continuous_cocycles G (top:K topology) M (act:K->B->B) 1)`;
      `group_continuous_coboundaries G (top:K topology)
         (M:B group#(A->B->B)) (act:K->B->B) 1`;
      `z:(num->K)->B`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ASSUME
     `group_continuous_coboundaries G (top:K topology) (M:B group#(A->B->B))
        (act:K->B->B) 1 SUBSET
      {z | z IN group_continuous_cocycles G top M act 1 /\
           RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP SUBGROUP_GENERATED_IDEMPOT (ASSUME
   `group_continuous_coboundaries G (top:K topology) (M:B group#(A->B->B))
      (act:K->B->B) 1 SUBSET
    {z | z IN group_continuous_cocycles G top M act 1 /\
         RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN Lt}`)]) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated
        (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
        (group_continuous_coboundaries G (top:K topology) M (act:K->B->B) 1),
      SND(group_cochains G M 1))`;
    `(subgroup_generated
        (FST(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B)))))
        (principal_crossed_homomorphisms G M (act:K->B->B)),
      SND(product_module (group_carrier G) (\g:K. M)))`]
   MODULE_DIMENSION_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) Lt.
        field r /\ profinite_group G top /\
        discrete_group_module r G top M act /\
        finitely_generated_module r M /\
        submodule r (product_module (group_carrier G) (\g:K. M)) Lt /\
        principal_crossed_homomorphisms G M act SUBSET Lt /\
        Lt SUBSET continuous_crossed_homomorphisms G top M act /\
        finitely_generated_module r
          (subgroup_generated
             (FST(product_module (group_carrier G) (\g:K. M))) Lt,
           SND(product_module (group_carrier G) (\g:K. M)))
        ==> finitely_generated_module r
              (subgroup_generated
                 (FST(group_continuous_cohomology G top M act 1))
                 {right_coset
                   (subgroup_generated (FST(group_cochains G M 1))
                      (group_continuous_cocycles G top M act 1))
                   (group_continuous_coboundaries G top M act 1)
                   (RESTRICTION (group_tuples G 1) (\t. c(t 0))) |c|
                  c IN Lt},
               SND(group_continuous_cohomology G top M act 1)) /\
            &(module_dimension r
               (subgroup_generated
                  (FST(group_continuous_cohomology G top M act 1))
                  {right_coset
                    (subgroup_generated (FST(group_cochains G M 1))
                       (group_continuous_cocycles G top M act 1))
                    (group_continuous_coboundaries G top M act 1)
                    (RESTRICTION (group_tuples G 1) (\t. c(t 0))) |c|
                   c IN Lt},
                SND(group_continuous_cohomology G top M act 1))) -
            &(module_dimension r
               (group_continuous_cohomology G top M act 0)):int =
            &(module_dimension r
               (subgroup_generated
                  (FST(product_module (group_carrier G) (\g:K. M))) Lt,
                SND(product_module (group_carrier G) (\g:K. M)))) -
            &(module_dimension r M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `Lt:(K->B)->bool`]
    MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] PRINCIPAL_CROSSED_HOMOMORPHISMS_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_GROUP_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `0`]
    MODULE_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module r (subgroup_generated (FST(M:B group#(A->B->B)))
                (group_invariants (G:K group) M (act:K->B->B)),SND M) /\
    finitely_generated_module r
      (subgroup_generated (FST M) (group_invariants G M act),SND M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
       MODULE_SUBMODULE)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
        `group_invariants (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`]
       FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE THEN
      ASM_SIMP_TAC[FIELD_IMP_NOETHERIAN_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (G:K group) M (act:K->B->B)),SND M)`;
    `group_continuous_cohomology G (top:K topology) (M:B group#(A->B->B))
       (act:K->B->B) 0`]
   MODULE_DIMENSION_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `a - b:int = c - d <=> a + d = c + b`] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Selmer group. For a strict condition Q whose tangent cocycles are     *)
(* continuous, the classes in H^1_cont(G,ad rb) of the continuous cocycles   *)
(* whose crossed homomorphisms lie in condition_cocycles Q are in bijection  *)
(* with D_Q(k[eps]), the class of z going to the class of the tangent lift   *)
(* of its crossed homomorphism (CONDITION_COCYCLES_CONTINUOUS_COHOMOLOGY;    *)
(* BIJ_CLASSES and CLASS_MAP_BIJ are the set theory). For profinite groups   *)
(* and continuous iv v, take at each place v in S a subgroup Lt v of crossed *)
(* homomorphisms of Gv v between the principal and the continuous ones, and  *)
(* let L_v be the classes of Lt v in H^1_cont(Gv v,ad rb). A class in        *)
(* H^1_cont(G,ad rb) restricts into L_v at every v in S iff its crossed      *)
(* homomorphism restricts into every Lt v                                    *)
(* (LOCAL_CONDITIONS_SELMER_COCYCLES_GEN). So for strict local conditions Qv *)
(* v whose tangent cocycles Lt v are of this kind, the Selmer group H^1_L =  *)
(* {x IN H^1_cont(G,ad rb) | res_v x IN L_v for all v in S} is in bijection  *)
(* with the tangent space D_Q(k[eps]) of the continuous deformations with    *)
(* these local conditions (LOCAL_CONDITIONS_SELMER_GEN).                     *)
(*                                                                           *)
(* This holds for every local condition with the axioms of defcondition.ml   *)
(* taken together with continuity (CONDITION_COCYCLES_CONTINUOUS_SUBGROUP),  *)
(* such as unipotent.ml's, and for the local conditions given by ideals of   *)
(* framed hulls for kernel families kersv v of open subgroups containing the *)
(* kernel of rb o iv v (FRAMED_IDEAL_CONDITION_CONTINUOUS_TANGENT):          *)
(* LOCAL_CONDITIONS_SELMER_COCYCLES_KERNELS and                              *)
(* LOCAL_CONDITIONS_SELMER_KERNELS, and the forms without _KERNELS for the   *)
(* open subgroups. If each Lt v is a k-submodule, each L_v is a k-submodule  *)
(* of H^1_cont(Gv v,ad rb), and the Selmer group is a k-submodule of         *)
(* H^1_cont(G,ad rb), an intersection of preimages under the k-linear        *)
(* restriction maps (LOCAL_CONDITIONS_SELMER_SUBMODULE_GEN;                  *)
(* LOCAL_CONDITIONS_SELMER_SUBMODULE_KERNELS for the framed conditions). By  *)
(* MAZUR_LOCAL_CONDITIONS_KERNELS of framedlocal.ml, D_Q(k[eps]) is the      *)
(* tangent space of the universal ring with local conditions, so that        *)
(* tangent space is the Selmer group.                                        *)
(* ------------------------------------------------------------------------- *)


let CLASS_MAP_BIJ = prove
 (`!(cl:A->B) (g:A->C) Z P D.
        (!z z'. z IN Z /\ z' IN Z ==> (cl z = cl z' <=> g z = g z')) /\
        (!d. d IN D <=> ?z. z IN Z /\ P z /\ d = g z)
        ==> ?f. BIJ f {cl z | z | z IN Z /\ P z} D /\
                !z. z IN Z ==> f(cl z) = g z`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x. (g:A->C)(@z. z IN Z /\ (cl:A->B) z = x)` THEN
  SUBGOAL_THEN
   `!z. z IN Z ==> (g:A->C)(@z'. z' IN Z /\ (cl:A->B) z' = cl z) = g z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(@z'. z' IN Z /\ (cl:A->B) z' = cl z) IN Z /\
      cl(@z'. z' IN Z /\ (cl:A->B) z' = cl z) = cl z`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[BIJ; INJ; SURJ; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

(* The set-level comparison of two Selmer groups: classes for one            *)
(* coefficient module that match classes for another, with matching local    *)
(* conditions (SELMER_CLASSES_BIJ).                                          *)
let SELMER_CLASSES_BIJ = prove
 (`!(cl0:A->C) (cl:A->B) Z1 Z10 tr0 H0 (S:W->bool) (res0:W->C->E)
    (res:W->B->D) L0 L.
        (!z. z IN Z10 <=> z IN Z1 /\ tr0 z) /\
        (!z z'. z IN Z10 /\ z' IN Z10 ==> (cl0 z = cl0 z' <=> cl z = cl z')) /\
        (!y. y IN H0 <=> ?z. z IN Z10 /\ y = cl0 z) /\
        (!z v. z IN Z10 /\ v IN S
               ==> (res0 v (cl0 z) IN L0 v <=> res v (cl z) IN L v))
        ==> ?f. BIJ f {y | y IN H0 /\ !v. v IN S ==> res0 v y IN L0 v}
                      {x | (?z. z IN Z1 /\ tr0 z /\ x = cl z) /\
                           !v. v IN S ==> res v x IN L v} /\
                !z. z IN Z10 ==> f(cl0 z) = cl z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`cl0:A->C`; `cl:A->B`; `Z10:A->bool`;
                 `\z. !v. v IN S ==> (res0:W->C->E) v ((cl0:A->C) z) IN L0 v`;
                 `{x | (?z. z IN Z1 /\ tr0 z /\ x = (cl:A->B) z) /\
                       !v. v IN S ==> (res:W->B->D) v x IN L v}`]
    CLASS_MAP_BIJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:C->B` THEN
  STRIP_TAC THEN CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN H0 /\ !v. v IN S ==> (res0:W->C->E) v y IN L0 v} =
    {cl0 z | z | z IN Z10 /\
                 (\z. !v. v IN S ==> res0 v ((cl0:A->C) z) IN L0 v) z}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let CONDITION_COCYCLES_CONTINUOUS_COHOMOLOGY = prove
 (`!G (top:H topology) n (k:K ring) rb l (pl:L->K)
    (Q:(K#K)ring#(L->K#K)#(K#K->K)->(H->(num->K#K)->num->K#K)->bool).
        profinite_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        residue_map (l,k) pl /\
        lift_condition_strict G n k rb (l,pl) Q /\
        condition_cocycles G n k rb pl Q SUBSET
        continuous_crossed_homomorphisms G top
          (hom_module k (free_module k {i | i < n},
                         free_module k {i | i < n}))
          (hom_module_action G (free_module k {i | i < n}) rb rb)
        ==> ?f. BIJ f
                 {right_coset
                   (subgroup_generated
                     (FST(group_cochains G
                        (hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n})) 1))
                     (group_continuous_cocycles G top
                        (hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                        (hom_module_action G
                           (free_module k {i | i < n}) rb rb) 1))
                   (group_continuous_coboundaries G top
                      (hom_module k (free_module k {i | i < n},
                                     free_module k {i | i < n}))
                      (hom_module_action G
                         (free_module k {i | i < n}) rb rb) 1) z |z|
                  z IN group_continuous_cocycles G top
                         (hom_module k (free_module k {i | i < n},
                                        free_module k {i | i < n}))
                         (hom_module_action G
                            (free_module k {i | i < n}) rb rb) 1 /\
                  RESTRICTION (group_carrier G) (\g. z(\i. g)) IN
                  condition_cocycles G n k rb pl Q}
                 (deformations_cond G n k rb
                    (dual_numbers_ring k,(\x. pl x,ring_0 k),FST) Q) /\
                !z. z IN group_continuous_cocycles G top
                           (hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))
                           (hom_module_action G (free_module k {i | i < n})
                              rb rb) 1
                    ==> f (right_coset
                            (subgroup_generated
                              (FST(group_cochains G
                                 (hom_module k (free_module k {i | i < n},
                                                free_module k {i | i < n}))
                                 1))
                              (group_continuous_cocycles G top
                                 (hom_module k (free_module k {i | i < n},
                                                free_module k {i | i < n}))
                                 (hom_module_action G
                                    (free_module k {i | i < n}) rb rb) 1))
                            (group_continuous_coboundaries G top
                               (hom_module k (free_module k {i | i < n},
                                              free_module k {i | i < n}))
                               (hom_module_action G
                                  (free_module k {i | i < n}) rb rb) 1) z) =
                        deformation_class G n k rb (dual_numbers_ring k) FST
                          (tangent_lift n k rb
                             (RESTRICTION (group_carrier G)
                                (\g. z(\i. g))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group] o
    check (fun th -> can (find_term ((=) `top:H topology`)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module] o
    check (fun th -> can (find_term ((=) `rb:H->(num->K)->num->K`))
      (concl th))) THEN
  SUBGOAL_THEN
   `discrete_group_module k G (top:H topology)
      (hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n}))
      (hom_module_action G (free_module k {i | i < n})
         (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT_FREE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "hom_module_action")) (concl th))) THEN
  SUBGOAL_THEN
   `!z. z IN group_continuous_cocycles G (top:H topology)
               (hom_module k (free_module (k:K ring) {i:num | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n})
                  (rb:H->(num->K)->num->K) rb) 1
        ==> RESTRICTION (group_carrier G) (\g. z(\i:num. g)) IN
            crossed_homomorphisms G
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(num->H)->(num->K)->num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `G:H group`; `top:H topology`;
      `hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n})`;
      `hom_module_action G (free_module (k:K ring) {i:num | i < n})
         (rb:H->(num->K)->num->K) rb`;
      `z:(num->H)->(num->K)->num->K`] GROUP_CONTINUOUS_COCYCLES_1) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CLASS_MAP_BIJ THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:(num->H)->(num->K)->num->K`;
                         `z':(num->H)->(num->K)->num->K`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `G:H group`; `top:H topology`;
      `hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n})`;
      `hom_module_action G (free_module (k:K ring) {i:num | i < n})
         (rb:H->(num->K)->num->K) rb`;
      `z:(num->H)->(num->K)->num->K`; `z':(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`]
      DEFORMATIONS_DUAL_NUMBERS_CROSSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    X_GEN_TAC `d:(H->(num->K#K)->num->K#K)->bool` THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
                   `Q:(K#K)ring#(L->K#K)#(K#K->K)->
                      (H->(num->K#K)->num->K#K)->bool`]
      DEFORMATIONS_COND_DUAL_NUMBERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `c:H->(num->K)->num->K` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`k:K ring`; `G:H group`; `top:H topology`;
        `hom_module k (free_module (k:K ring) {i:num | i < n},
                       free_module k {i | i < n})`;
        `hom_module_action G (free_module (k:K ring) {i:num | i < n})
           (rb:H->(num->K)->num->K) rb`;
        `c:H->(num->K)->num->K`] CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC `RESTRICTION (group_tuples G 1)
                    (\t:num->H. (c:H->(num->K)->num->K) (t 0))` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:(num->H)->(num->K)->num->K`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `RESTRICTION (group_carrier G)
                    (\g. (z:(num->H)->(num->K)->num->K) (\i:num. g))` THEN
      ASM_REWRITE_TAC[]]]);;

let LOCAL_CONDITIONS_SELMER_COCYCLES_GEN = prove
 (`!G (top:H topology) n (k:K ring) rb (Gv:W->E group) topv (iv:W->E->H)
    Lt (S:W->bool) z.
        profinite_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        (!v. v IN S
             ==> profinite_group (Gv v) (topv v) /\
                 group_homomorphism(Gv v,G) (iv v) /\
                 continuous_map (topv v,top) (iv v) /\
                 Lt v subgroup_of
                 FST(product_module (group_carrier(Gv v))
                       (\g. hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))) /\
                 principal_crossed_homomorphisms (Gv v)
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (Gv v) (free_module k {i | i < n})
                      (\g. rb (iv v g)) (\g. rb (iv v g)))
                 SUBSET Lt v /\
                 Lt v SUBSET
                 continuous_crossed_homomorphisms (Gv v) (topv v)
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action (Gv v) (free_module k {i | i < n})
                      (\g. rb (iv v g)) (\g. rb (iv v g)))) /\
        z IN group_continuous_cocycles G top
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb) 1
        ==> ((!v. v IN S
                  ==> group_continuous_compatible_cohomology_map
                        (Gv v) (topv v)
                        (hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                        (hom_module_action (Gv v)
                           (free_module k {i | i < n})
                           (\g. rb (iv v g)) (\g. rb (iv v g)))
                        1 (iv v) (\x. x)
                        (right_coset
                          (subgroup_generated
                            (FST(group_cochains G
                               (hom_module k (free_module k {i | i < n},
                                              free_module k {i | i < n})) 1))
                            (group_continuous_cocycles G top
                               (hom_module k (free_module k {i | i < n},
                                              free_module k {i | i < n}))
                               (hom_module_action G
                                  (free_module k {i | i < n}) rb rb) 1))
                          (group_continuous_coboundaries G top
                             (hom_module k (free_module k {i | i < n},
                                            free_module k {i | i < n}))
                             (hom_module_action G
                                (free_module k {i | i < n}) rb rb) 1)
                          z) IN
                      {right_coset
                        (subgroup_generated
                          (FST(group_cochains (Gv v)
                             (hom_module k (free_module k {i | i < n},
                                            free_module k {i | i < n})) 1))
                          (group_continuous_cocycles (Gv v) (topv v)
                             (hom_module k (free_module k {i | i < n},
                                            free_module k {i | i < n}))
                             (hom_module_action (Gv v)
                                (free_module k {i | i < n})
                                (\g. rb (iv v g)) (\g. rb (iv v g))) 1))
                        (group_continuous_coboundaries (Gv v) (topv v)
                           (hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))
                           (hom_module_action (Gv v)
                              (free_module k {i | i < n})
                              (\g. rb (iv v g)) (\g. rb (iv v g))) 1)
                        (RESTRICTION (group_tuples (Gv v) 1)
                           (\t. c(t 0))) |c|
                       c IN Lt v}) <=>
             !v. v IN S
                 ==> RESTRICTION (group_carrier(Gv v))
                       (\g. RESTRICTION (group_carrier G) (\g. z(\i. g))
                              (iv v g)) IN
                     Lt v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group] o
    check (fun th -> can (find_term ((=) `top:H topology`)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module] o
    check (fun th -> can (find_term ((=) `rb:H->(num->K)->num->K`))
      (concl th))) THEN
  SUBGOAL_THEN
   `discrete_group_module k G (top:H topology)
      (hom_module k (free_module (k:K ring) {i:num | i < n},
                     free_module k {i | i < n}))
      (hom_module_action G (free_module k {i | i < n})
         (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT_FREE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN S
        ==> topological_group ((Gv:W->E group) v) (topv v) /\
            discrete_group_module k (Gv v) (topv v)
              (free_module (k:K ring) {i:num | i < n})
              (\g. (rb:H->(num->K)->num->K) ((iv:W->E->H) v g)) /\
            discrete_group_module k (Gv v) (topv v)
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action (Gv v) (free_module k {i | i < n})
                 (\g. rb (iv v g)) (\g. rb (iv v g))) /\
            (!g x. g IN group_carrier(Gv v) /\
                   x IN group_carrier(FST(hom_module k
                          (free_module k {i | i < n},
                           free_module k {i | i < n})))
                   ==> hom_module_action G (free_module k {i | i < n}) rb rb
                         (iv v g) x =
                       hom_module_action (Gv v) (free_module k {i | i < n})
                         (\g. rb (iv v g)) (\g. rb (iv v g)) g x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "principal_crossed_homomorphisms"))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [profinite_group]) THEN
    SUBGOAL_THEN
     `discrete_group_module k ((Gv:W->E group) v) (topv v)
        (free_module (k:K ring) {i:num | i < n})
        (\g. (rb:H->(num->K)->num->K) ((iv:W->E->H) v g))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT_FREE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(v:W) IN S` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_1_SUBGROUP THEN
  EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[]);;
