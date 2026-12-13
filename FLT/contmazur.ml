(* ========================================================================= *)
(* Continuous deformations: Schlessinger's theorem (with                     *)
(* contdeformation.ml). For a topological group G with topology top, the     *)
(* continuous deformations of rb (continuous_deformations: classes of lifts  *)
(* that make the free module a discrete G-module) are the deformations       *)
(* whose lifts have open kernels (CONTINUOUS_DEFORMATION_LIFT_KERNEL, by     *)
(* OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL and                             *)
(* OPEN_IN_SUBGROUP_NEIGHBOURHOOD), so D_cont is the subfunctor D_F of       *)
(* defcondbase.ml (kernel_deformations) for the family of open subgroups     *)
(* (CONTINUOUS_DEFORMATIONS_KERNELS), which is closed under intersections    *)
(* and enlargement to subgroups (KERNEL_FILTER_OPEN_SUBGROUPS).              *)
(*                                                                           *)
(* For G profinite and rb continuous, an isomorphism H^1_cont(G,ad rb) = k^d *)
(* gives continuous crossed homomorphisms whose tangent lifts form a basis   *)
(* of D_cont(k[eps]) (CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_BASIS, from       *)
(* GROUP_CONTINUOUS_COHOMOLOGY_1_BASIS and                                   *)
(* CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_CROSSED, as                          *)
(* DEFORMATIONS_DUAL_NUMBERS_BASIS for D), with open kernels like that of rb *)
(* (CONTINUOUS_DEFORMATIONS_HULL_HYPOTHESES, by CONTINUOUS_TANGENT_LIFT). So *)
(* TANGENT_BASIS_HULL_KERNELS gives a hull of D_cont over                    *)
(* l[[x_0,...,x_(d-1)]] (CONTINUOUS_DEFORMATION_FUNCTOR_HULL;                *)
(* Gouvea, Park City lectures, Lecture 3, Theorem 3.3 and Lemmas 3.4-3.9,    *)
(* pp. 273-275).                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 8 theorems of this file are kept.    *)

needs "FLT/contdeformation.ml";;
needs "FLT/schlessinger.ml";;
needs "Library/representations.ml";;
needs "FLT/defcondition.ml";;

(* ------------------------------------------------------------------------- *)
(* Continuous deformations as deformations with open kernels. In a           *)
(* topological group the open subgroups are closed under intersections, and  *)
(* a subgroup that contains an open subgroup is open                         *)
(* (OPEN_IN_SUBGROUP_NEIGHBOURHOOD), so they form a kernel family            *)
(* (KERNEL_FILTER_OPEN_SUBGROUPS), and so do those containing a fixed set N, *)
(* such as an inertia group (KERNEL_FILTER_OPEN_SUPERGROUPS). A deformation  *)
(* lift is continuous, its free module a discrete G-module, exactly when its *)
(* kernel is open (CONTINUOUS_DEFORMATION_LIFT_KERNEL): the kernel is the    *)
(* intersection of the stabilizers of the n basis vectors                    *)
(* (OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL), and each stabilizer is a     *)
(* subgroup containing the kernel. Hence D_cont = D_F for the open subgroups *)
(* (CONTINUOUS_DEFORMATIONS_KERNELS). Restricting a lift along a continuous  *)
(* group homomorphism keeps its kernel open (LIFT_KERNEL_RESTRICTION_OPEN),  *)
(* so the open kernel of a global lift gives the local kernel condition at a *)
(* decomposition group.                                                      *)
(* ------------------------------------------------------------------------- *)

let KERNEL_FILTER_OPEN_SUBGROUPS = prove
 (`!G (top:H topology).
        topological_group G top
        ==> kernel_filter G {h | h subgroup_of G /\ open_in top h}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[kernel_filter; IN_ELIM_THM] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`s:H->bool`; `t:H->bool`] THEN
  STRIP_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; OPEN_IN_INTER];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    MAP_EVERY EXISTS_TAC [`G:H group`; `s:H->bool`] THEN
    ASM_SMT_TAC[subgroup_of]]);;

let CONTINUOUS_DEFORMATION_LIFT_KERNEL = prove
 (`!G (top:H topology) n (k:K ring) rb (a:A ring) p rho.
        topological_group G top /\ deformation_lift G n k rb a p rho
        ==> (continuous_deformation_lift G top n k rb a p rho <=>
             open_in top (lift_kernel G n a rho))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[continuous_deformation_lift] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[lift_kernel] THEN
    MATCH_MP_TAC OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [deformation_lift]) THEN
  ASM_REWRITE_TAC[discrete_group_module] THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`G:H group`;
    `lift_kernel (G:H group) n (a:A ring) (rho:H->(num->A)->num->A)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC
     `group_carrier(FST(free_module (a:A ring) {i:num | i < n}))` THEN
    ASM_SMT_TAC[group_module];
    MP_TAC(ISPECL [`G:H group`; `n:num`; `a:A ring`;
                   `rho:H->(num->A)->num->A`] LIFT_KERNEL_SUBGROUP) THEN
    ASM_SIMP_TAC[subgroup_of];
    REWRITE_TAC[SUBSET; lift_kernel; group_stabilizer; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[]]);;

let LIFT_KERNEL_RESTRICTION_OPEN = prove
 (`!(G:H group) top (Gv:E group) topv (i:E->H) n (a:A ring) rho.
        group_homomorphism(Gv,G) i /\ continuous_map(topv,top) i /\
        topspace topv = group_carrier Gv /\
        lift_kernel G n a rho subgroup_of G /\
        open_in top (lift_kernel G n a rho)
        ==> lift_kernel Gv n a (\g. rho(i g)) subgroup_of Gv /\
            open_in topv (lift_kernel Gv n a (\g. rho(i g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lift_kernel Gv n (a:A ring)
      (\g. (rho:H->(num->A)->num->A) ((i:E->H) g)) =
    {x | x IN group_carrier Gv /\ i x IN lift_kernel G n a rho}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
                GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[lift_kernel; EXTENSION; IN_ELIM_THM; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && can (find_term ((=) "topspace" o name_of))
                             (lhs(concl th)))) THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:H topology` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A basis of the continuous tangent space (Gouvea, Park City lectures,      *)
(* Lecture 3, Lemma 3.7 for (H3), and Lecture 4, p. 283, for the tangent     *)
(* space as H^1). If H^1_cont(G,ad rb) is isomorphic to k^d for G profinite  *)
(* and rb continuous, the continuous crossed homomorphisms c_0,...,c_(d-1)   *)
(* of GROUP_CONTINUOUS_COHOMOLOGY_1_BASIS give a basis of D_cont(k[eps]):    *)
(* every continuous class is the class of the tangent lift of a unique       *)
(* combination (CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_BASIS, by               *)
(* CONTINUOUS_DEFORMATIONS_DUAL_NUMBERS_CROSSED and                          *)
(* DEFORMATIONS_DUAL_NUMBERS_CROSSED, as in                                  *)
(* DEFORMATIONS_DUAL_NUMBERS_BASIS). The kernel of rb and those of the       *)
(* tangent lifts of continuous crossed homomorphisms are open subgroups      *)
(* (CONTINUOUS_DEFORMATIONS_HULL_HYPOTHESES, by CONTINUOUS_TANGENT_LIFT).    *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_DEFORMATIONS_HULL_HYPOTHESES = prove
 (`!G (top:H topology) n (k:K ring) rb (s:V->bool) c.
        topological_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        (!v. v IN s
             ==> c v IN continuous_crossed_homomorphisms G top
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action G (free_module k {i | i < n}) rb rb))
        ==> group_module k G (free_module k {i | i < n}) rb /\
            (!v. v IN s
                 ==> c v IN crossed_homomorphisms G
                       (hom_module k (free_module k {i | i < n},
                                      free_module k {i | i < n}))
                       (hom_module_action G (free_module k {i | i < n})
                          rb rb)) /\
            lift_kernel G n k rb IN {h | h subgroup_of G /\ open_in top h} /\
            (!v. v IN s
                 ==> lift_kernel G n (dual_numbers_ring k)
                       (tangent_lift n k rb (c v)) IN
                     {h | h subgroup_of G /\ open_in top h})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> (c:V->H->(num->K)->num->K) v IN crossed_homomorphisms G
              (hom_module k (free_module k {i:num | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n})
                 (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:V`) THEN
    ASM_SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LIFT_KERNEL_SUBGROUP] THEN REWRITE_TAC[lift_kernel] THEN
    MATCH_MP_TAC OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `(c:V->H->(num->K)->num->K) v`]
      TANGENT_LIFT_DEFORMATION_LIFT) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIFT_KERNEL_SUBGROUP THEN ASM_SMT_TAC[deformation_lift];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `dual_numbers_ring(k:K ring)`;
                   `FST:K#K->K`;
                   `tangent_lift n (k:K ring) (rb:H->(num->K)->num->K)
                      ((c:V->H->(num->K)->num->K) v)`]
      CONTINUOUS_DEFORMATION_LIFT_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `(c:V->H->(num->K)->num->K) v`]
      CONTINUOUS_TANGENT_LIFT) THEN
    ASM_SIMP_TAC[]]);;
