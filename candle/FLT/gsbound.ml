(* ========================================================================= *)
(* The formula of Greenberg and Wiles as an inequality, without the          *)
(* sequence of Poitou and Tate.                                              *)
(*                                                                           *)
(* For G = G_(Q,S), p odd, a finite k[G]-module M over a finite field k of   *)
(* characteristic p, Ms its dual with the cyclotomic twist, and local        *)
(* conditions L v in H^1(Gv v,M) with dual conditions Lsd v in H^1(Gv v,Ms), *)
(* the formula of Greenberg and Wiles (Washington in Cornell-Silverman-      *)
(* Stevens, Theorem 2, p. 111) reads                                         *)
(*                                                                           *)
(*   dim H^1_L(G,M) - dim H^1_Lsd(G,Ms) =                                    *)
(*     h^0(G,M) - h^0(G,Ms) + sum over v of (dim L v - h^0(Gv v,M)).         *)
(*                                                                           *)
(* The predicate greenberg_wiles_bound_q states it with "<=" for "=" (and    *)
(* the finiteness of the cohomology in degrees 0, 1 and 2): this is what a   *)
(* count of generators reads. The textbook predicate poitou_tate_gw_q of     *)
(* FLT/greenbergwiles.ml implies it (POITOU_TATE_GW_Q_IMP_BOUND).            *)
(*                                                                           *)
(* The inequality needs much less than the equality. For every family L of   *)
(* local conditions the annihilators Lsd v of the L v under local duality    *)
(* satisfy                                                                   *)
(*                                                                           *)
(*   dim H^1_L(G,M) - dim H^1_Lsd(G,Ms) <=                                   *)
(*     h^0(G,M) - h^0(G,Ms) + sum over v of (dim L v - h^0(Gv v,M))          *)
(*     + dim Sha^1(G,M),                                                     *)
(*                                                                           *)
(* Sha^1 the classes that are trivial at every place of the set              *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_BOUND). The proof uses Tate's     *)
(* global Euler characteristic and the surjection of H^2(G,Ms) onto the      *)
(* local sum up to H^0(G,M)^dual (the end of the sequence), local duality in *)
(* degrees 0, 1 and 2, and the reciprocity law in the form "the images of    *)
(* H^1(G,M) and H^1(G,Ms) in the local sums are orthogonal"; it does not use *)
(* the duality of the two Sha groups. The linear algebra is                  *)
(* PAIRING_SELMER_DIMENSION_LE: for local pairings X v x Y v -> k and global *)
(* spaces Hm, Hd with orthogonal images,                                     *)
(*                                                                           *)
(*   dim Sel_L(Hm) + dim Hd <= dim Sel_Lsd(Hd) + sum dim L v + dim ker,      *)
(*                                                                           *)
(* ker the kernel of the localization of Hm. It needs no perfectness: Hd     *)
(* maps to the dual of the product of the L v with kernel Sel_Lsd(Hd), and   *)
(* its image kills the image of Sel_L(Hm)                                    *)
(* (MODULE_DIMENSION_PREIMAGE_PAIRING_LE). Then dim Hd = h^1(G,Ms) is        *)
(* bounded below by the Euler characteristic of Ms, h^2(G,Ms) >= the sum of  *)
(* the local h^2(Ms) - h^0(G,M), local duality h^2_v(Ms) = h^0_v(M), and the *)
(* real place, where h^0(M) + h^0(Ms) = dim M.                               *)
(*                                                                           *)
(* The local cohomology is finite in degrees 0, 1 and 2 at every place       *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_COHOMOLOGY_FINITE, by              *)
(* QBAR_DECOMPOSITION_GROUP_COHOMOLOGY_FINITE): the local Euler              *)
(* characteristic is not used. The real place:                               *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_REAL_PLACE_DIMENSION (the cyclotomic      *)
(* character is -1 at complex conjugation). The finiteness clause of the     *)
(* predicate in the same setting:                                            *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COHOMOLOGY_FINITE.                        *)
(*                                                                           *)
(* POITOU_TATE_GW_Q_GLOBAL_PACKAGE (finiteness of H^i(G,M) and H^i(G,Ms),    *)
(* i <= 2, and Tate's Euler characteristic) is restated from                 *)
(* FLT/gsm4.ml with its proof, so that this file needs                       *)
(* FLT/gsselmer.ml only.                                                     *)
(*                                                                           *)
(* The definition theorem of greenberg_wiles_bound_q binds its variables in  *)
(* an order of its own: unfold it by rewriting, not by specialization.       *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

let gsbound_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/gsselmer.ml";;
type_invention_error := gsbound_saved_tie;;

let gsbound_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The predicate: the arguments of poitou_tate_gw_q, its finiteness clause,  *)
(* and the formula of Greenberg and Wiles as an inequality.                  *)
(* ------------------------------------------------------------------------- *)

let greenberg_wiles_bound_q = new_definition
 `greenberg_wiles_bound_q (k:K ring) (G:H group,top:H topology)
                 (Gv:W->E group,topv:W->E topology,iv:W->E->H)
                 (Sv:W->bool,vp:W,vinf:W)
                 (M:X group#(K->X->X),act:H->X->X)
                 (Ms:Y group#(K->Y->Y),acts:H->Y->Y)
                 (L:W->(((num->E)->X)->bool)->bool)
                 (Lsd:W->(((num->E)->Y)->bool)->bool) <=>
        (!i. i <= 2
             ==> FINITE(group_carrier(FST(group_continuous_cohomology
                          G top M act i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top Ms acts i))) /\
                 !v. v IN Sv
                     ==> FINITE(group_carrier(FST(group_continuous_cohomology
                                  (Gv v) (topv v) M (\g. act(iv v g)) i)))) /\
        &(module_dimension k
            (subgroup_generated
               (FST(group_continuous_cohomology G top M act 1))
               {x | x IN group_carrier(FST(group_continuous_cohomology
                                             G top M act 1)) /\
                    !v. v IN Sv
                        ==> group_continuous_compatible_cohomology_map
                              (Gv v) (topv v) M (\g. act(iv v g)) 1
                              (iv v) (\x. x) x IN L v},
             SND(group_continuous_cohomology G top M act 1))) -
        &(module_dimension k
            (subgroup_generated
               (FST(group_continuous_cohomology G top Ms acts 1))
               {y | y IN group_carrier(FST(group_continuous_cohomology
                                             G top Ms acts 1)) /\
                    !v. v IN Sv
                        ==> group_continuous_compatible_cohomology_map
                              (Gv v) (topv v) Ms (\g. acts(iv v g)) 1
                              (iv v) (\x. x) y IN Lsd v},
             SND(group_continuous_cohomology G top Ms acts 1))):int <=
        &(module_dimension k (group_continuous_cohomology G top M act 0)) -
        &(module_dimension k (group_continuous_cohomology G top Ms acts 0)) +
        isum Sv
          (\v. &(module_dimension k
                  (subgroup_generated
                     (FST(group_continuous_cohomology (Gv v) (topv v) M
                            (\g. act(iv v g)) 1)) (L v),
                   SND(group_continuous_cohomology (Gv v) (topv v) M
                         (\g. act(iv v g)) 1))) -
               &(module_dimension k
                  (group_continuous_cohomology (Gv v) (topv v) M
                     (\g. act(iv v g)) 0)))`;;

(* ------------------------------------------------------------------------- *)
(* The functionals that vanish on a set form a submodule of the dual         *)
(* (SUBMODULE_DUAL_ANNIHILATOR). For f : M -> N, a submodule t of N and a    *)
(* family ph y (y in D) of functionals on N with ph y (f x) = 0 whenever     *)
(* f x is in t: dim f^-1(t) + dim D <= dim {y | ph y = 0 on t} + dim t +     *)
(* dim ker f (MODULE_DIMENSION_PREIMAGE_PAIRING_LE): D maps to the dual of   *)
(* t with kernel {y | ph y = 0 on t}, and its image lies in the annihilator  *)
(* of the image of f in t, of dimension dim t - dim(im f meet t).            *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_DUAL_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) u.
        module r M /\ u SUBSET group_carrier(FST M)
        ==> submodule r (dual_module r M)
              {f | f IN group_carrier(FST(dual_module r M)) /\
                   !x. x IN u ==> f x = ring_0 r}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (M:B group#(A->B->B))`;
    `\x:B. ring_module(r:A ring)`; `\(x:B) (f:B->A). f x`;
    `\x:B. {ring_0(r:A ring)}`; `u:B->bool`] SUBMODULE_SELMER_SET) THEN
  REWRITE_TAC[IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_RING_MODULE] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    REWRITE_TAC[ring_module] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group(r:A ring)`;
                   `ring_mul(r:A ring)`] SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; GSYM ring_module;
                MODULE_RING_MODULE]]);;

let MODULE_DIMENSION_PREIMAGE_PAIRING_LE = prove
 (`!k (M:B group#(K->B->B)) (N:C group#(K->C->C)) (D:E group#(K->E->E))
    f t ph.
     field k /\ module k M /\ module k N /\ module k D /\
     finitely_generated_module k M /\ finitely_generated_module k N /\
     finitely_generated_module k D /\
     module_homomorphism k (M,N) f /\ submodule k N t /\
     module_homomorphism k (D,dual_module k N) ph /\
     (!x y. x IN group_carrier(FST M) /\ f x IN t /\
            y IN group_carrier(FST D)
            ==> ph y (f x) = ring_0 k)
     ==> module_dimension k
           (subgroup_generated (FST M)
              {x | x IN group_carrier(FST M) /\ f x IN t},SND M) +
         module_dimension k D <=
         module_dimension k
           (subgroup_generated (FST D)
              {y | y IN group_carrier(FST D) /\
                   !x. x IN t ==> ph y x = ring_0 k},SND D) +
         module_dimension k (subgroup_generated (FST N) t,SND N) +
         module_dimension k
           (subgroup_generated (FST M) (group_kernel (FST M,FST N) f),
            SND M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `M:B group#(K->B->B)`; `N:C group#(K->C->C)`;
                 `f:B->C`; `t:C->bool`] MODULE_DIMENSION_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `u = group_image (FST(M:B group#(K->B->B)),FST(N:C group#(K->C->C))) f
        INTER t` THEN
  SUBGOAL_THEN `(t:C->bool) subgroup_of FST(N:C group#(K->C->C))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(N:C group#(K->C->C))`;
                   `SND(N:C group#(K->C->C))`; `t:C->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (N:C group#(K->C->C)) u /\ (u:C->bool) SUBSET t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC SUBMODULE_INTER THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(M:B group#(K->B->B))`;
                   `SND(M:B group#(K->B->B))`; `FST(N:C group#(K->C->C))`;
                   `SND(N:C group#(K->C->C))`; `f:B->C`]
      SUBMODULE_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ABBREV_TAC
   `Nt = (subgroup_generated (FST(N:C group#(K->C->C))) t,SND N)` THEN
  SUBGOAL_THEN
   `module k (Nt:C group#(K->C->C)) /\ finitely_generated_module k Nt /\
    group_carrier(FST Nt) = t /\
    module_homomorphism k (Nt,N:C group#(K->C->C)) (\x. x) /\
    submodule k Nt (u:C->bool) /\
    module_dimension k (subgroup_generated (FST Nt) u,SND Nt) =
    module_dimension k (subgroup_generated (FST N) u,SND N)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Nt" THEN REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `FST(N:C group#(K->C->C))`;
                     `SND(N:C group#(K->C->C))`; `t:C->bool`]
        MODULE_SUBMODULE) THEN
      ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`k:K ring`; `N:C group#(K->C->C)`; `t:C->bool`;
                     `t:C->bool`] MODULE_DIMENSION_SUBMODULE_MONO) THEN
      ASM_SIMP_TAC[SUBSET_REFL; LE_REFL];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      MP_TAC(ISPECL [`k:K ring`; `FST(N:C group#(K->C->C))`;
                     `SND(N:C group#(K->C->C))`; `t:C->bool`; `u:C->bool`]
        SUBMODULE_OF_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[PAIR];
      ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT]];
    ALL_TAC] THEN
  ABBREV_TAC `ps = \y:E. RESTRICTION t (\x:C. (ph:E->C->K) y x)` THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (D:E group#(K->E->E),dual_module k (Nt:C group#(K->C->C))) ps`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `Nt:C group#(K->C->C)`; `N:C group#(K->C->C)`;
                   `\x:C. x`] MODULE_HOMOMORPHISM_DUAL_MODULE_TRANSPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ps:E->C->K) = (\w:C->K. RESTRICTION t (\x. w x)) o ph`
    SUBST1_TAC THENL
     [EXPAND_TAC "ps" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `dual_module k (N:C group#(K->C->C))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (FST(D:E group#(K->E->E)),
                  FST(dual_module k (Nt:C group#(K->C->C)))) ps =
    {y | y IN group_carrier(FST D) /\
         !x. x IN t ==> (ph:E->C->K) y x = ring_0 k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel] THEN
    MP_TAC(ISPECL [`k:K ring`; `Nt:C group#(K->C->C)`] DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "ps" THEN REWRITE_TAC[RESTRICTION_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `FST(D:E group#(K->E->E))`; `SND(D:E group#(K->E->E))`;
    `FST(dual_module k (Nt:C group#(K->C->C)))`;
    `SND(dual_module k (Nt:C group#(K->C->C)))`; `ps:E->C->K`]
   MODULE_DIMENSION_KERNEL_IMAGE) THEN
  ASM_SIMP_TAC[PAIR; MODULE_DUAL_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:K ring`; `Nt:C group#(K->C->C)`; `u:C->bool`]
    MODULE_DIMENSION_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `dual_module k (Nt:C group#(K->C->C))`;
    `group_image (FST(D:E group#(K->E->E)),
                  FST(dual_module k (Nt:C group#(K->C->C)))) (ps:E->C->K)`;
    `{w | w IN group_carrier(FST(dual_module k (Nt:C group#(K->C->C)))) /\
          !x. x IN u ==> w x = ring_0 k}`]
   MODULE_DIMENSION_SUBMODULE_MONO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_DIMENSION_DUAL_MODULE] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`; `FST(D:E group#(K->E->E))`; `SND(D:E group#(K->E->E))`;
        `FST(dual_module k (Nt:C group#(K->C->C)))`;
        `SND(dual_module k (Nt:C group#(K->C->C)))`; `ps:E->C->K`]
       SUBMODULE_GROUP_IMAGE) THEN
      ASM_SIMP_TAC[PAIR; MODULE_DUAL_MODULE];
      MATCH_MP_TAC SUBMODULE_DUAL_ANNIHILATOR THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[group_image; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `y:E` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`k:K ring`; `D:E group#(K->E->E)`;
          `dual_module k (Nt:C group#(K->C->C))`; `ps:E->C->K`]
         MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[];
        EXPAND_TAC "u" THEN
        REWRITE_TAC[group_image; IN_INTER; IMP_CONJ; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `z:B` THEN REPEAT DISCH_TAC THEN EXPAND_TAC "ps" THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* PERFECT_PAIRING_SELMER_COUNT of FLT/poitoutate.ml with a part of its      *)
(* hypotheses: no perfectness.                                               *)
(* Local spaces Xv v, Yv v with pairings pa v : Xv v -> (Yv v)^dual, the     *)
(* pairing th of the products, th y x = sum over v of pa v (x v) (y v),      *)
(* global spaces Hm, Hd with local maps al v, be v whose images pair to 0,   *)
(* submodules L v and their annihilators Lsd v. Then                         *)
(*   dim {x | al v x in L v} + dim Hd <=                                     *)
(*   dim {y | be v y in Lsd v} + sum of the dim L v + dim {x | al v x = 0}.  *)
(* ------------------------------------------------------------------------- *)

let PAIRING_SELMER_DIMENSION_LE = prove
 (`!k Sv (Xv:W->B group#(K->B->B)) (Yv:W->C group#(K->C->C)) pa th
    (Hm:D group#(K->D->D)) (Hd:E group#(K->E->E)) al be L Lsd.
     field k /\ FINITE Sv /\
     module k Hm /\ module k Hd /\
     finitely_generated_module k Hm /\ finitely_generated_module k Hd /\
     (!v. v IN Sv
          ==> module k (Xv v) /\ module k (Yv v) /\
              finitely_generated_module k (Xv v) /\
              module_homomorphism k (Xv v,dual_module k (Yv v)) (pa v) /\
              module_homomorphism k (Hm,Xv v) (al v) /\
              module_homomorphism k (Hd,Yv v) (be v) /\
              submodule k (Xv v) (L v) /\
              Lsd v = {y | y IN group_carrier(FST(Yv v)) /\
                           !x. x IN L v ==> pa v x y = ring_0 k}) /\
     module_homomorphism k
       (product_module Sv Yv,dual_module k (product_module Sv Xv)) th /\
     (!x y. x IN group_carrier(FST(product_module Sv Xv)) /\
            y IN group_carrier(FST(product_module Sv Yv))
            ==> th y x = ring_sum k Sv (\v. pa v (x v) (y v))) /\
     (!x y. x IN group_carrier(FST Hm) /\ y IN group_carrier(FST Hd)
            ==> ring_sum k Sv (\v. pa v (al v x) (be v y)) = ring_0 k)
     ==> module_dimension k
           (subgroup_generated (FST Hm)
              {x | x IN group_carrier(FST Hm) /\
                   !v. v IN Sv ==> al v x IN L v},
            SND Hm) +
         module_dimension k Hd <=
         module_dimension k
           (subgroup_generated (FST Hd)
              {y | y IN group_carrier(FST Hd) /\
                   !v. v IN Sv ==> be v y IN Lsd v},
            SND Hd) +
         nsum Sv (\v. module_dimension k
                       (subgroup_generated (FST(Xv v)) (L v),SND(Xv v))) +
         module_dimension k
           (subgroup_generated (FST Hm)
              {x | x IN group_carrier(FST Hm) /\
                   !v. v IN Sv ==> al v x = group_id(FST(Xv v))},
            SND Hm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module k (product_module Sv (Xv:W->B group#(K->B->B))) /\
    module k (product_module Sv (Yv:W->C group#(K->C->C))) /\
    finitely_generated_module k (product_module Sv Xv)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_DIMENSION_PRODUCT_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k
     (Hm:D group#(K->D->D),product_module Sv (Xv:W->B group#(K->B->B)))
     (\x. RESTRICTION Sv (\v. (al:W->D->B) v x)) /\
    module_homomorphism k
     (Hd:E group#(K->E->E),product_module Sv (Yv:W->C group#(K->C->C)))
     (\y. RESTRICTION Sv (\v. (be:W->E->C) v y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(Hm:D group#(K->D->D)))
         ==> RESTRICTION Sv (\v. (al:W->D->B) v x) IN
             group_carrier(FST(product_module Sv
                                (Xv:W->B group#(K->B->B))))) /\
    (!y. y IN group_carrier(FST(Hd:E group#(K->E->E)))
         ==> RESTRICTION Sv (\v. (be:W->E->C) v y) IN
             group_carrier(FST(product_module Sv
                                (Yv:W->C group#(K->C->C)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`; `Hm:D group#(K->D->D)`;
        `product_module Sv (Xv:W->B group#(K->B->B))`;
        `\x:D. RESTRICTION Sv (\v:W. (al:W->D->B) v x)`]
       MODULE_HOMOMORPHISM_IN_CARRIER);
      MP_TAC(ISPECL
       [`k:K ring`; `Hd:E group#(K->E->E)`;
        `product_module Sv (Yv:W->C group#(K->C->C))`;
        `\y:E. RESTRICTION Sv (\v:W. (be:W->E->C) v y)`]
       MODULE_HOMOMORPHISM_IN_CARRIER)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (product_module Sv (Xv:W->B group#(K->B->B)))
                (cartesian_product Sv L)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_CARTESIAN_PRODUCT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cartesian_product Sv (L:W->B->bool) SUBSET
    group_carrier(FST(product_module Sv (Xv:W->B group#(K->B->B))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `FST(product_module Sv (Xv:W->B group#(K->B->B)))`;
      `SND(product_module Sv (Xv:W->B group#(K->B->B)))`;
      `cartesian_product Sv (L:W->B->bool)`] SUBMODULE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN Sv
        ==> (L:W->B->bool) v subgroup_of
            FST((Xv:W->B group#(K->B->B)) v) /\
            group_id(FST(Xv v)) IN L v /\
            (!x y. x IN L v /\
                   y IN group_carrier(FST((Yv:W->C group#(K->C->C)) v))
                   ==> (pa:W->B->C->K) v x y IN ring_carrier k) /\
            (!y. y IN group_carrier(FST(Yv v))
                 ==> pa v (group_id(FST(Xv v))) y = ring_0 k)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module k ((Yv:W->C group#(K->C->C)) v) /\
      module_homomorphism k
        ((Xv:W->B group#(K->B->B)) v,dual_module k (Yv v))
        ((pa:W->B->C->K) v) /\
      submodule k (Xv v) ((L:W->B->bool) v)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(L:W->B->bool) v subgroup_of FST((Xv:W->B group#(K->B->B)) v)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`; `FST((Xv:W->B group#(K->B->B)) v)`;
        `SND((Xv:W->B group#(K->B->B)) v)`; `(L:W->B->bool) v`]
       SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `(Xv:W->B group#(K->B->B)) v`;
      `dual_module k ((Yv:W->C group#(K->C->C)) v)`; `(pa:W->B->C->K) v`]
     MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `(Xv:W->B group#(K->B->B)) v`;
      `dual_module k ((Yv:W->C group#(K->C->C)) v)`; `(pa:W->B->C->K) v`]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    MP_TAC(ISPECL [`k:K ring`; `(Yv:W->C group#(K->C->C)) v`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y:C` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT2) THEN
      ASM_REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP];
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `Hm:D group#(K->D->D)`;
    `product_module Sv (Xv:W->B group#(K->B->B))`; `Hd:E group#(K->E->E)`;
    `\x:D. RESTRICTION Sv (\v:W. (al:W->D->B) v x)`;
    `cartesian_product Sv (L:W->B->bool)`;
    `(th:(W->C)->(W->B)->K) o
     (\y:E. RESTRICTION Sv (\v:W. (be:W->E->C) v y))`]
   MODULE_DIMENSION_PREIMAGE_PAIRING_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `product_module Sv (Yv:W->C group#(K->C->C))` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:D`; `y:E`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k Sv
         (\v. (pa:W->B->C->K) v ((al:W->D->B) v x) ((be:W->E->C) v y))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  SUBGOAL_THEN
   `group_kernel
     (FST(Hm:D group#(K->D->D)),
      FST(product_module Sv (Xv:W->B group#(K->B->B))))
     (\x. RESTRICTION Sv (\v. (al:W->D->B) v x)) =
    {x | x IN group_carrier(FST Hm) /\
         !v. v IN Sv ==> al v x = group_id(FST(Xv v))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; product_module; PRODUCT_GROUP; FST; EXTENSION;
                IN_ELIM_THM; RESTRICTION_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k
      (subgroup_generated (FST(product_module Sv (Xv:W->B group#(K->B->B))))
         (cartesian_product Sv L),SND(product_module Sv Xv)) =
    nsum Sv (\v. module_dimension k
                   (subgroup_generated (FST(Xv v)) (L v),SND(Xv v)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `Sv:W->bool`;
      `\v:W. (subgroup_generated (FST((Xv:W->B group#(K->B->B)) v)) (L v),
              SND(Xv v))`] MODULE_DIMENSION_PRODUCT_MODULE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:W` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `module k ((Xv:W->B group#(K->B->B)) v) /\
        finitely_generated_module k (Xv v) /\ submodule k (Xv v) (L v)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:K ring`; `FST((Xv:W->B group#(K->B->B)) v)`;
                       `SND((Xv:W->B group#(K->B->B)) v)`;
                       `(L:W->B->bool) v`] MODULE_SUBMODULE) THEN
        ASM_REWRITE_TAC[PAIR];
        MP_TAC(ISPECL [`k:K ring`; `(Xv:W->B group#(K->B->B)) v`;
                       `(L:W->B->bool) v`] MODULE_DIMENSION_QUOTIENT) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[product_module; FST; SND; PAIR_EQ] THEN
    MP_TAC(ISPECL
     [`Sv:W->bool`; `\v:W. FST((Xv:W->B group#(K->B->B)) v)`;
      `L:W->B->bool`] PRODUCT_GROUP_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "loc" (MP_TAC o SPEC `i:W`) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier(FST(Hd:E group#(K->E->E))) /\
         !x. x IN cartesian_product Sv (L:W->B->bool)
             ==> ((th:(W->C)->(W->B)->K) o
                  (\y. RESTRICTION Sv (\v. (be:W->E->C) v y))) y x =
                 ring_0 k} =
    {y | y IN group_carrier(FST Hd) /\ !v. v IN Sv ==> be v y IN Lsd v}`
  SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:E` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  ASM_CASES_TAC `(y:E) IN group_carrier(FST(Hd:E group#(K->E->E)))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!v. v IN Sv
        ==> (be:W->E->C) v y IN
            group_carrier(FST((Yv:W->C group#(K->C->C)) v))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `Hd:E group#(K->E->E)`; `(Yv:W->C group#(K->C->C)) v`;
      `(be:W->E->C) v`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN cartesian_product Sv (L:W->B->bool)
        ==> (th:(W->C)->(W->B)->K)
              (RESTRICTION Sv (\v. (be:W->E->C) v y)) x =
            ring_sum k Sv (\v. (pa:W->B->C->K) v (x v) (be v y))`
  (fun th -> SIMP_TAC[th]) THENL
   [X_GEN_TAC `x:W->B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k Sv
       (\v. (pa:W->B->C->K) v ((x:W->B) v)
              (RESTRICTION Sv (\v. (be:W->E->C) v y) v))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `v:W` THEN DISCH_TAC THEN X_GEN_TAC `x0:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `RESTRICTION Sv
        (\w:W. if w = v then (x0:B)
               else group_id(FST((Xv:W->B group#(K->B->B)) w)))`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `w:W` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "loc" (MP_TAC o SPEC `w:W`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum k Sv
       (\w. (pa:W->B->C->K) w
              (RESTRICTION Sv
                (\w:W. if w = v then (x0:B)
                       else group_id(FST((Xv:W->B group#(K->B->B)) w))) w)
              ((be:W->E->C) w y)) =
      pa v x0 (be v y)`
    (fun th -> REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k Sv
       (\w:W. if w = v then (pa:W->B->C->K) v x0 ((be:W->E->C) v y)
              else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:W` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "loc" (MP_TAC o SPEC `w:W`) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      SUBGOAL_THEN
       `(pa:W->B->C->K) v x0 ((be:W->E->C) v y) IN ring_carrier k`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      USE_THEN "loc" (MP_TAC o SPEC `v:W`) THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `x:W->B` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `v:W` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness and the Euler characteristic of G_S: H^i(G_S,M) and            *)
(* H^i(G_S,Ms) are finite for i <= 2, and Tate's global Euler                *)
(* characteristic holds. Statement and proof as in FLT/gsm4.ml,              *)
(* restated here so that this file does not need it.                         *)
(* ------------------------------------------------------------------------- *)

let POITOU_TATE_GW_Q_GLOBAL_PACKAGE = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
   (k:K ring) (M:X group#(K->X->X)) act (iota0:A->complex).
     prime p /\ ~(p = 2) /\
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
     (!P. P IN SI <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated
                    (ring_of_integers(subfield_generated qb {}))
                    {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0)
          ==> valuation_lies_over qb (V q,Mv q) q /\
              Gv q = decomposition_group
                       (subfield_generated qb {},qb) I
                       (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology
                        (krull_topology
                          (subfield_generated qb {},qb) I)
                        (group_carrier(Gv q))) /\
     (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                  (subfield_generated qb {},qb)
                                  I SI
                        then f x else x)) /\
     0 IN W /\
     ccj IN group_carrier(galois_group(subfield_generated qb {},qb)
                           I) /\
     group_mul (galois_group(subfield_generated qb {},qb) I) ccj ccj =
     group_id (galois_group(subfield_generated qb {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated qb {},qb) I)) /\
     Gv 0 = subgroup_generated
             (galois_group(subfield_generated qb {},qb) I) {ccj} /\
     topv 0 = discrete_topology(group_carrier(Gv 0)) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     discrete_group_module k
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act /\
     FINITE(group_carrier(FST M)) /\
     ring_monomorphism (qb,complex_ring) iota0 /\
     (!x. x IN ring_carrier qb ==> iota0 (ccj x) = cnj (iota0 x))
     ==> (!i. i <= 2
              ==> FINITE(group_carrier(FST(group_continuous_cohomology
                  (galois_group(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (krull_topology(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (M) (act) i))) /\
                  FINITE(group_carrier(FST(group_continuous_cohomology
                      (galois_group(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (krull_topology(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (dual_module k M) (hom_module_action (galois_group(subfield_generated qb
         {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g)) a))
         i)))) /\
         &(module_dimension k (group_continuous_cohomology
                               (galois_group(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (krull_topology(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (M) (act) 0)) -
         &(module_dimension k (group_continuous_cohomology
                               (galois_group(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (krull_topology(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (M) (act) 1)) +
         &(module_dimension k (group_continuous_cohomology
                               (galois_group(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (krull_topology(subfield_generated qb {},
      subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
     (M) (act) 2)):int =
         &(module_dimension k (group_continuous_cohomology (Gv 0) (topv 0) M
                               (\g. act(iv 0 g)) 0)) - &(module_dimension k
                                   M)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated
    (ring_of_integers(subfield_generated (qb:A ring) {}))
                    {ring_of_num qb p} IN SI`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if (try lhand(snd(dest_forall(concl th))) =
        `(P:A->bool) IN SI` with Failure _ -> false)
      then REWRITE_TAC[th] else NO_TAC) THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SMT_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(SI:(A->bool)->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `SI = IMAGE (\q. ideal_generated
                       (ring_of_integers(subfield_generated (qb:A ring)
                                         {}))
                       {ring_of_num qb q}) {q | q IN W /\ ~(q = 0)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      FIRST_ASSUM(fun th -> if (try lhand(snd(dest_forall(concl th))) =
          `(P:A->bool) IN SI` with Failure _ -> false)
        then REWRITE_TAC[th] else NO_TAC) THEN
      MESON_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN SI
        ==> prime_ideal
             (ring_of_integers(subfield_generated (qb:A ring) {})) s /\
            ~(s = {ring_0 qb})`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN
    FIRST_ASSUM(fun th -> if (try lhand(snd(dest_forall(concl th))) =
        `(P:A->bool) IN SI` with Failure _ -> false)
      then REWRITE_TAC[th] else NO_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`qb:A ring`; `s:A->bool`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
                    SUBST1_TAC] THEN
    EXISTS_TAC `q:num` THEN CONJ_TAC THENL
     [UNDISCH_TAC `~(q:num = 0)` THEN
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `(q:num) IN W`))) THEN
      CONV_TAC TAUT;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `module (k:K ring) (M:X group#(K->X->X))` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
      CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "discrete_group_module" &&
                           rand(concl th) = `act:(A->A)->X->X`
                       with Failure _ -> false));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module (k:K ring) (M:X group#(K->X->X)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DUAL_MODULE_FIELD THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `dual_module (k:K ring) (M:X group#(K->X->X))`;
                 `hom_module_action
                   (galois_group(subfield_generated (qb:A ring) {},
                      subfield_generated qb (maximal_unramified_outside
                        (subfield_generated qb {},qb) I SI)) I)
                   (M:X group#(K->X->X)) (act:(A->A)->X->X)
                   (\g a. ring_mul (k:K ring)
                           (ring_of_int k (cyclotomic_character qb p g)) a)`]
    FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i = 0 \/ i = 1 \/ i = 2`
      (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
     [UNDISCH_TAC `i <= 2` THEN ARITH_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
                 `iota0:A->complex`; `ccj:A->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_CHARACTERISTIC) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
     (try fst(dest_var(rator(lhs(snd(dest_forall(concl th)))))) = "iv"
      with Failure _ -> false) then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if (try lhs(concl th) = `(topv:num->(A->A)topology) 0`
     with Failure _ -> false) then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if (try lhs(concl th) = `(Gv:num->(A->A)group) 0`
     with Failure _ -> false) then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The subgroup generated by an involution c is {1,c}.                       *)
(* ------------------------------------------------------------------------- *)

let CARRIER_SUBGROUP_GENERATED_INVOLUTION = prove
 (`!G (c:A). c IN group_carrier G /\ group_mul G c c = group_id G
             ==> group_carrier(subgroup_generated G {c}) = {group_id G,c}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_inv G (c:A) = c` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_LINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    REWRITE_TAC[subgroup_of; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
                NOT_IN_EMPTY; INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_SIMP_TAC[IN_INSERT; GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID;
                 GROUP_MUL_RID];
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `subgroup_generated G {c:A}` GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)];
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SING; NOT_IN_EMPTY]]]);;

(* ------------------------------------------------------------------------- *)
(* Local finiteness without the local Euler characteristic, with the proof   *)
(* of QBAR_DECOMPOSITION_GROUP_EULER_CHARACTERISTIC of FLT/gslocal.ml:       *)
(* the cohomology of a decomposition group with values in a finite module    *)
(* over a finite field is finite in degrees 0, 1 and 2, for every residue    *)
(* characteristic (PADIC_GALOIS_COHOMOLOGY_FINITE of                         *)
(* FLT/localfield_eulerp.ml through the local Galois group). Then, in        *)
(* the setting of FLT/gsselmer.ml, the local cohomology of M and of Ms       *)
(* at every place of W is finite in these degrees; at the real place the     *)
(* group has two elements.                                                   *)
(* ------------------------------------------------------------------------- *)

let QBAR_DECOMPOSITION_GROUP_COHOMOLOGY_FINITE = prove
 (`!(qb:Q ring) q v m (Gq:(Q->Q)group) (topq:(Q->Q)topology)
    (G:H group) (top:H topology) (iv:(Q->Q)->H)
    (k:A ring) (M:D group#(A->D->D)) (act:H->D->D).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime q /\ valuation_lies_over qb (v,m) q /\
        Gq = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topq = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gq) /\
        topological_group G top /\ discrete_group_module k G top M act /\
        group_homomorphism(Gq,G) iv /\ continuous_map(topq,top) iv /\
        field k /\ FINITE(ring_carrier k) /\ FINITE(group_carrier(FST M))
        ==> !i. i <= 2
                ==> FINITE(group_carrier(FST(group_continuous_cohomology
                             Gq topq M (\g. act(iv g)) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "topq")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "Gq")) THEN
  MP_TAC(ISPECL [`qb:Q ring`; `q:num`; `v:Q->bool`; `m:Q->bool`;
    `decomposition_group(subfield_generated qb {},qb) I
       (m INTER ring_carrier(ring_of_integers (qb:Q ring)))`;
    `subtopology (krull_topology(subfield_generated qb {},qb) I)
      (group_carrier(decomposition_group(subfield_generated qb {},qb) I
         (m INTER ring_carrier(ring_of_integers (qb:Q ring)))))`;
    `G:H group`; `top:H topology`; `iv:(Q->Q)->H`; `k:A ring`;
    `M:D group#(A->D->D)`; `act:H->D->D`]
    QBAR_DECOMPOSITION_GROUP_COHOMOLOGY_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Dq = decomposition_group(subfield_generated qb {},qb) I
          (m INTER ring_carrier(ring_of_integers (qb:Q ring)))` THEN
  ABBREV_TAC
   `topd = subtopology (krull_topology(subfield_generated qb {},qb) I)
             (group_carrier(Dq:(Q->Q)group))` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[SKOLEM_THM]) THEN
  MP_TAC(ISPECL
   [`q:num`; `padic_number_field q`;
    `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `k:A ring`; `M:D group#(A->D->D)`;
    `\t. (act:H->D->D)((iv:(Q->Q)->H)
       ((l:((((num->int->bool)#(num->int->bool)->bool)#num)->
            (((num->int->bool)#(num->int->bool)->bool)#num))->Q->Q) t))`]
   PADIC_GALOIS_COHOMOLOGY_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. module (k:A ring)
          (group_continuous_cohomology (Dq:(Q->Q)group) (topd:(Q->Q)topology)
             (M:D group#(A->D->D)) (\g. (act:H->D->D)((iv:(Q->Q)->H) g)) n) /\
        module k
          (group_continuous_cohomology
             (galois_group(padic_number_field q,
                c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
                (h:((num->int->bool)#(num->int->bool)->bool)->
                   ((num->int->bool)#(num->int->bool)->bool)#num))
             (krull_topology(padic_number_field q,c) h) M
             (\t. act(iv((l:((((num->int->bool)#(num->int->bool)->bool)#num)->
                (((num->int->bool)#(num->int->bool)->bool)#num))->Q->Q) t)))
                  n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i <= 2
        ==> FINITE(group_carrier(FST(group_continuous_cohomology
              (Dq:(Q->Q)group) (topd:(Q->Q)topology) (M:D group#(A->D->D))
              (\g. (act:H->D->D)((iv:(Q->Q)->H) g)) i))) /\
            module_dimension (k:A ring) (group_continuous_cohomology
              Dq topd M (\g. act(iv g)) i) =
            module_dimension k (group_continuous_cohomology
             (galois_group(padic_number_field q,
                c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
                (h:((num->int->bool)#(num->int->bool)->bool)->
                   ((num->int->bool)#(num->int->bool)->bool)#num))
             (krull_topology(padic_number_field q,c) h) M
             (\t. act(iv((l:((((num->int->bool)#(num->int->bool)->bool)#num)->
                (((num->int->bool)#(num->int->bool)->bool)#num))->Q->Q) t)))
                  i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_FINITE_DIMENSION THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_COHOMOLOGY_FINITE =
  let lemma = prove
 (`!p (qb:A ring) (W:num->bool) SI (Vp:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
   (k:K ring) (M:X group#(K->X->X)) act.
     prime p /\ ~(p = 2) /\
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
     (!P. P IN SI <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated
                    (ring_of_integers(subfield_generated qb {}))
                    {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0)
          ==> valuation_lies_over qb (Vp q,Mv q) q /\
              Gv q = decomposition_group
                       (subfield_generated qb {},qb) I
                       (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology
                        (krull_topology
                          (subfield_generated qb {},qb) I)
                        (group_carrier(Gv q))) /\
     (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                  (subfield_generated qb {},qb)
                                  I SI
                        then f x else x)) /\
     0 IN W /\
     ccj IN group_carrier(galois_group(subfield_generated qb {},qb)
                           I) /\
     group_mul (galois_group(subfield_generated qb {},qb) I) ccj ccj =
     group_id (galois_group(subfield_generated qb {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated qb {},qb) I)) /\
     Gv 0 = subgroup_generated
             (galois_group(subfield_generated qb {},qb) I) {ccj} /\
     topv 0 = discrete_topology(group_carrier(Gv 0)) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     discrete_group_module k
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act /\
     FINITE(group_carrier(FST M))
     ==> !v i. v IN W /\ i <= 2
               ==>
               FINITE
                 (group_carrier
                   (FST
                     (group_continuous_cohomology (Gv v) (topv v) M
                       (\g. act(iv v g))
                       i)))`,
  let gs = `galois_group(subfield_generated (qb:A ring) {},
              subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I
                (SI:(A->bool)->bool))) (I:A->A)`
  and ts = `krull_topology(subfield_generated (qb:A ring) {},
              subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I
                (SI:(A->bool)->bool))) (I:A->A)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
                 `Vp:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`;
                 `Gv:num->(A->A)group`; `topv:num->(A->A)topology`;
                 `iv:num->(A->A)->A->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "L1")] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let v,b = dest_forall(concl th) in is_eq b &&
     is_comb(lhs b) && rand(lhs b) = v &&
     is_var(rator(lhs b)) && fst(dest_var(rator(lhs b))) = "iv"))) THEN
  SUBGOAL_THEN
   `group_module (k:K ring)
      (galois_group(subfield_generated qb {},
         subfield_generated qb (maximal_unramified_outside
           (subfield_generated qb {},qb) I SI)) I)
      (M:X group#(K->X->X)) (act:(A->A)->X->X)`
  ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier((Gv:num->(A->A)group) 0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(Gv:num->(A->A)group) 0`)) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_INVOLUTION; FINITE_INSERT;
                 FINITE_EMPTY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `(Gv:num->(A->A)group) 0`)) THEN
  SUBGOAL_THEN
   `group_module (k:K ring) ((Gv:num->(A->A)group) 0) (M:X group#(K->X->X))
      (\g. (act:(A->A)->X->X)((iv:num->(A->A)->A->A) 0 g))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; gs; `(Gv:num->(A->A)group) 0`;
                   `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
                   `(iv:num->(A->A)->A->A) 0`] GROUP_MODULE_PULLBACK) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "L1" (fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2
      (MP (SPEC `0` th) (ASSUME `0 IN (W:num->bool)`)))));
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:num`; `i:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `v = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(topv:num->(A->A)topology) 0`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `(Gv:num->(A->A)group) 0`;
                   `M:X group#(K->X->X)`;
                   `\g. (act:(A->A)->X->X)((iv:num->(A->A)->A->A) 0 g)`;
                   `i:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC FINITE_GROUP_COHOMOLOGY THEN EXISTS_TAC `k:K ring` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `prime v` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "L1" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP
      (CONJ (ASSUME `(v:num) IN W`) (ASSUME `~(v = 0)`)) o SPEC `v:num` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "valuation_lies_over")) (concl th))) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `v:num`; `(Vp:num->A->bool) v`; `(Mv:num->A->bool) v`;
      `(Gv:num->(A->A)group) v`; `(topv:num->(A->A)topology) v`;
      gs; ts; `(iv:num->(A->A)->A->A) v`; `k:K ring`;
      `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
     QBAR_DECOMPOSITION_GROUP_COHOMOLOGY_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]) in
  prove
 (`!p (qb:A ring) (W:num->bool) SI (Vp:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
   (k:K ring) (M:X group#(K->X->X)) act.
     prime p /\ ~(p = 2) /\
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
     (!P. P IN SI <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated
                    (ring_of_integers(subfield_generated qb {}))
                    {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0)
          ==> valuation_lies_over qb (Vp q,Mv q) q /\
              Gv q = decomposition_group
                       (subfield_generated qb {},qb) I
                       (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology
                        (krull_topology
                          (subfield_generated qb {},qb) I)
                        (group_carrier(Gv q))) /\
     (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                  (subfield_generated qb {},qb)
                                  I SI
                        then f x else x)) /\
     0 IN W /\
     ccj IN group_carrier(galois_group(subfield_generated qb {},qb)
                           I) /\
     group_mul (galois_group(subfield_generated qb {},qb) I) ccj ccj =
     group_id (galois_group(subfield_generated qb {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated qb {},qb) I)) /\
     Gv 0 = subgroup_generated
             (galois_group(subfield_generated qb {},qb) I) {ccj} /\
     topv 0 = discrete_topology(group_carrier(Gv 0)) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     discrete_group_module k
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act /\
     FINITE(group_carrier(FST M))
     ==> !v i. v IN W /\ i <= 2
               ==>
               FINITE
                 (group_carrier
                   (FST
                     (group_continuous_cohomology (Gv v) (topv v) M
                       (\g. act(iv v g))
                       i))) /\
               FINITE
                 (group_carrier
                   (FST
                     (group_continuous_cohomology (Gv v) (topv v)
                       (dual_module k M)
                       (\g. hom_module_action
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                              M
                              act
                              (\g a. ring_mul k
                                       (ring_of_int k
                                         (cyclotomic_character qb p g))
                                       a)
                              (iv v g))
                       i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP lemma) THEN
  SUBGOAL_THEN
   `discrete_group_module (k:K ring)
     (galois_group(subfield_generated qb {},
        subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I)
     (krull_topology(subfield_generated qb {},
        subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I)
     (dual_module k (M:X group#(K->X->X)))
     (hom_module_action
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       M (act:(A->A)->X->X)
       (\g a. ring_mul k (ring_of_int k (cyclotomic_character (qb:A ring) p g))
               a)) /\
    FINITE(group_carrier(FST(dual_module k M)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      MATCH_MP_TAC FINITE_DUAL_MODULE_FIELD THEN
      ASM_SMT_TAC[discrete_group_module; GROUP_MODULE_ACTION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `Vp:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`;
    `Gv:num->(A->A)group`; `topv:num->(A->A)topology`;
    `iv:num->(A->A)->A->A`; `k:K ring`;
    `dual_module (k:K ring) (M:X group#(K->X->X))`;
    `hom_module_action
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (M:X group#(K->X->X)) (act:(A->A)->X->X)
       (\g a. ring_mul (k:K ring)
                (ring_of_int k (cyclotomic_character (qb:A ring) p g)) a)`]
    lemma) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_conj o concl)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The real place. In the setting of FLT/gsselmer.ml (W a finite set of      *)
(* places with 0 and p, SI the primes of W, Gv 0 = <ccj> for an involution   *)
(* ccj of the algebraic closure qb, M a finite discrete k[G_S]-module, Ms    *)
(* its dual with the cyclotomic twist): the invariants of <ccj> on M and on  *)
(* Ms have dimensions that add up to dim M, since the cyclotomic character   *)
(* is -1 at ccj and p is odd.                                                *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_REAL_PLACE_DIMENSION = prove
 (`!p (qb:A ring) (W:num->bool) SI (Vp:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
   (k:K ring) (M:X group#(K->X->X)) act.
     prime p /\ ~(p = 2) /\
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
     (!P. P IN SI <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated
                    (ring_of_integers(subfield_generated qb {}))
                    {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0)
          ==> valuation_lies_over qb (Vp q,Mv q) q /\
              Gv q = decomposition_group
                       (subfield_generated qb {},qb) I
                       (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology
                        (krull_topology
                          (subfield_generated qb {},qb) I)
                        (group_carrier(Gv q))) /\
     (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                  (subfield_generated qb {},qb)
                                  I SI
                        then f x else x)) /\
     0 IN W /\
     ccj IN group_carrier(galois_group(subfield_generated qb {},qb)
                           I) /\
     group_mul (galois_group(subfield_generated qb {},qb) I) ccj ccj =
     group_id (galois_group(subfield_generated qb {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated qb {},qb) I)) /\
     Gv 0 = subgroup_generated
             (galois_group(subfield_generated qb {},qb) I) {ccj} /\
     topv 0 = discrete_topology(group_carrier(Gv 0)) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     discrete_group_module k
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act /\
     FINITE(group_carrier(FST M))
     ==> module_dimension k
           (group_continuous_cohomology (Gv 0) (topv 0) M
              (\g. act(iv 0 g)) 0) +
         module_dimension k
           (group_continuous_cohomology (Gv 0) (topv 0) (dual_module k M)
              (\g. hom_module_action
                    (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I)
                    M act
                    (\g a. ring_mul k
                            (ring_of_int k (cyclotomic_character qb p g)) a)
                    (iv 0 g)) 0) =
         module_dimension k M`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ideal_generated
    (ring_of_integers(subfield_generated (qb:A ring) {}))
                    {ring_of_num qb p} IN SI`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if (try lhand(snd(dest_forall(concl th))) =
        `(P:A->bool) IN SI` with Failure _ -> false)
      then REWRITE_TAC[th] else NO_TAC) THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SMT_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `k:K ring`;
                 `ccj:A->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COMPLEX_CONJUGATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "cc" o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `k:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "chi" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
                 `Vp:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`;
                 `Gv:num->(A->A)group`; `topv:num->(A->A)topology`;
                 `iv:num->(A->A)->A->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(MP_TAC o SPEC `0`)] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "pl0" o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `galois_group(subfield_generated (qb:A ring) {},
       subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I SI)) I`;
    `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
    `\h:A->A. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p h)`;
    `(Gv:num->(A->A)group) 0`; `(topv:num->(A->A)topology) 0`;
    `(iv:num->(A->A)->A->A) 0`; `ccj:A->A`]
   GROUP_CONTINUOUS_COHOMOLOGY_0_DUAL_TWIST_INVOLUTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [discrete_group_module]);
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [group_module] o CONJUNCT1 o
          GEN_REWRITE_RULE I [discrete_group_module]);
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "chi" ACCEPT_TAC;
      USE_THEN "pl0" ACCEPT_TAC;
      FIRST_ASSUM(fun th ->
        if (try lhs(concl th) = `(Gv:num->(A->A)group) 0`
            with Failure _ -> false)
        then REWRITE_TAC[th] else NO_TAC) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_INVOLUTION THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th ->
        if (try lhs(concl th) = `(Gv:num->(A->A)group) 0`
            with Failure _ -> false)
        then REWRITE_TAC[th] else NO_TAC) THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         (try fst(dest_var(rator(lhs(snd(dest_forall(concl th)))))) = "iv"
          with Failure _ -> false) then REWRITE_TAC[th] else NO_TAC) THEN
      USE_THEN "cc" ACCEPT_TAC];
    PURE_REWRITE_TAC[ETA_AX] THEN DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Tools for the arithmetic at the end of the proofs. ALPHA_NORM_CONV        *)
(* renames the bound variables of a term canonically, so that terms equal up *)
(* to the names of bound variables become identical (the linear arithmetic   *)
(* procedures compare their atoms literally); INT_POS_TAC adds &0 <= &n for  *)
(* every natural number n that occurs under & in the goal; the sum of        *)
(* natural numbers as an integer sum (ISUM_OF_NUM_NSUM).                     *)
(* ------------------------------------------------------------------------- *)

let ALPHA_NORM_CONV =
  let rec norm d tm =
    match tm with
      Abs(v,b) ->
        let v' = mk_var("_bv" ^ Stdlib.string_of_int d,type_of v) in
        mk_abs(v',norm (d + 1) (vsubst [v',v] b))
    | Comb(f,x) -> mk_comb(norm d f,norm d x)
    | _ -> tm in
  fun tm -> ALPHA tm (norm 0 tm);;

let (INT_POS_TAC:tactic) =
  fun (asl,w) ->
    let is_num t =
      is_comb t && is_const(rator t) &&
      fst(dest_const(rator t)) = "int_of_num" in
    MAP_EVERY (fun t -> MP_TAC(SPEC (rand t) INT_POS))
              (setify Term.(<=) (find_terms is_num w)) (asl,w);;

let ISUM_OF_NUM_NSUM = prove
 (`!(f:A->num) s. FINITE s ==> isum s (\x. &(f x)) = &(nsum s f)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; GSYM INT_OF_NUM_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The bound. In the setting of FLT/gsselmer.ml, for every family L of       *)
(* submodules of the local H^1(Gv v,M), v in W, the annihilators Lsd v of    *)
(* the L v under local duality are submodules of the local H^1(Gv v,Ms),     *)
(* trivial where L v is everything and everything where L v is trivial, and  *)
(*   dim H^1_L(G_S,M) - dim H^1_Lsd(G_S,Ms) <=                               *)
(*   h^0(G_S,M) - h^0(G_S,Ms) + sum over W of (dim L v - h^0(Gv v,M)) +      *)
(*   dim {x in H^1(G_S,M) | x is trivial at every v in W}.                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_BOUND = prove
 (`!p (qb:A ring) (W:num->bool) SI (Vp:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
   (k:K ring) (M:X group#(K->X->X)) act (iota0:A->complex)
   (L:num->(((num->A->A)->X)->bool)->bool).
     prime p /\ ~(p = 2) /\
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
     (!P. P IN SI <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated
                    (ring_of_integers(subfield_generated qb {}))
                    {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0)
          ==> valuation_lies_over qb (Vp q,Mv q) q /\
              Gv q = decomposition_group
                       (subfield_generated qb {},qb) I
                       (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology
                        (krull_topology
                          (subfield_generated qb {},qb) I)
                        (group_carrier(Gv q))) /\
     (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                  (subfield_generated qb {},qb)
                                  I SI
                        then f x else x)) /\
     0 IN W /\
     ccj IN group_carrier(galois_group(subfield_generated qb {},qb)
                           I) /\
     group_mul (galois_group(subfield_generated qb {},qb) I) ccj ccj =
     group_id (galois_group(subfield_generated qb {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated qb {},qb) I)) /\
     Gv 0 = subgroup_generated
             (galois_group(subfield_generated qb {},qb) I) {ccj} /\
     topv 0 = discrete_topology(group_carrier(Gv 0)) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     discrete_group_module k
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act /\
     FINITE(group_carrier(FST M)) /\
     ring_monomorphism (qb,complex_ring) iota0 /\
     (!x. x IN ring_carrier qb ==> iota0 (ccj x) = cnj (iota0 x)) /\
     (!v. v IN W ==>
          submodule k
            (group_continuous_cohomology (Gv v) (topv v) M (\g. act(iv v g)) 1)
            (L v))
     ==> ?Lsd:num->(((num->A->A)->(X->K))->bool)->bool.
           (!v. v IN W ==>
                submodule k
                  (group_continuous_cohomology (Gv v) (topv v)
                    (dual_module k M)
                    (\g. hom_module_action
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                           M
                           act
                           (\g a. ring_mul k
                                    (ring_of_int k
                                      (cyclotomic_character qb p g))
                                    a)
                           (iv v g))
                    1)
                  (Lsd v)) /\
           (!v. (v IN W /\
                 L v =
                 (group_carrier
                   (FST
                     (group_continuous_cohomology (Gv v) (topv v) M
                       (\g. act(iv v g))
                       1)))) ==>
                Lsd v =
                {group_id
                   (FST
                     (group_continuous_cohomology (Gv v) (topv v)
                       (dual_module k M)
                       (\g. hom_module_action
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                              M
                              act
                              (\g a. ring_mul k
                                       (ring_of_int k
                                         (cyclotomic_character qb p g))
                                       a)
                              (iv v g))
                       1))}) /\
           (!v. (v IN W /\
                 L v =
                 {group_id
                    (FST
                      (group_continuous_cohomology (Gv v) (topv v) M
                        (\g. act(iv v g))
                        1))}) ==>
                Lsd v =
                (group_carrier
                  (FST
                    (group_continuous_cohomology (Gv v) (topv v)
                      (dual_module k M)
                      (\g. hom_module_action
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                             M
                             act
                             (\g a. ring_mul k
                                      (ring_of_int k
                                        (cyclotomic_character qb p g))
                                      a)
                             (iv v g))
                      1)))) /\
           &(module_dimension k
               (subgroup_generated
                  (FST
                    (group_continuous_cohomology
                      (galois_group(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                           (subfield_generated qb {},qb) I SI)) I)
                      (krull_topology(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                           (subfield_generated qb {},qb) I SI)) I)
                      M
                      act
                      1))
                  {x | (x IN
                        (group_carrier
                          (FST
                            (group_continuous_cohomology
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                           (krull_topology(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                              M
                              act
                              1)))) /\
                       (!v. v IN W ==>
                            (group_continuous_compatible_cohomology_map (Gv v)
                              (topv v)
                              M
                              (\g. act(iv v g))
                              1
                              (iv v)
                              (\x. x)
                              x) IN
                            L v)},
                SND
                  (group_continuous_cohomology
                    (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I)
                    (krull_topology(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I)
                    M
                    act
                    1))) -
           &(module_dimension k
               (subgroup_generated
                  (FST
                    (group_continuous_cohomology
                      (galois_group(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                           (subfield_generated qb {},qb) I SI)) I)
                      (krull_topology(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                           (subfield_generated qb {},qb) I SI)) I)
                      (dual_module k M)
                      (hom_module_action
                        (galois_group(subfield_generated qb {},
                           subfield_generated qb (maximal_unramified_outside
                             (subfield_generated qb {},qb) I SI)) I)
                        M
                        act
                        (\g a. ring_mul k
                                 (ring_of_int k (cyclotomic_character qb p g))
                                 a))
                      1))
                  {y | (y IN
                        (group_carrier
                          (FST
                            (group_continuous_cohomology
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                           (krull_topology(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                              (dual_module k M)
                              (hom_module_action
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                                M
                                act
                                (\g a. ring_mul k
                                         (ring_of_int k
                                           (cyclotomic_character qb p g))
                                         a))
                              1)))) /\
                       (!v. v IN W ==>
                            (group_continuous_compatible_cohomology_map (Gv v)
                              (topv v)
                              (dual_module k M)
                              (\g. hom_module_action
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                                     M
                                     act
                                     (\g a. ring_mul k
                                              (ring_of_int k
                                                (cyclotomic_character qb p g))
                                              a)
                                     (iv v g))
                              1
                              (iv v)
                              (\x. x)
                              y) IN
                            Lsd v)},
                SND
                  (group_continuous_cohomology
                    (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I)
                    (krull_topology(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I)
                    (dual_module k M)
                    (hom_module_action
                      (galois_group(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                           (subfield_generated qb {},qb) I SI)) I)
                      M
                      act
                      (\g a. ring_mul k
                               (ring_of_int k (cyclotomic_character qb p g))
                               a))
                    1))):int <=
           &(module_dimension k
               (group_continuous_cohomology
                 (galois_group(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                      (subfield_generated qb {},qb) I SI)) I)
                 (krull_topology(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                      (subfield_generated qb {},qb) I SI)) I)
                 M
                 act
                 0)) -
           &(module_dimension k
               (group_continuous_cohomology
                 (galois_group(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                      (subfield_generated qb {},qb) I SI)) I)
                 (krull_topology(subfield_generated qb {},
                    subfield_generated qb (maximal_unramified_outside
                      (subfield_generated qb {},qb) I SI)) I)
                 (dual_module k M)
                 (hom_module_action
                   (galois_group(subfield_generated qb {},
                      subfield_generated qb (maximal_unramified_outside
                        (subfield_generated qb {},qb) I SI)) I)
                   M
                   act
                   (\g a. ring_mul k
                            (ring_of_int k (cyclotomic_character qb p g))
                            a))
                 0)) +
           isum W
             (\v. &(module_dimension k
                      (subgroup_generated
                         (FST
                           (group_continuous_cohomology (Gv v) (topv v) M
                             (\g. act(iv v g))
                             1))
                         (L v),
                       SND
                         (group_continuous_cohomology (Gv v) (topv v) M
                           (\g. act(iv v g))
                           1))) -
                  &(module_dimension k
                      (group_continuous_cohomology (Gv v) (topv v) M
                        (\g. act(iv v g))
                        0))) +
           &(module_dimension k
               (subgroup_generated
                  (FST
                    (group_continuous_cohomology
                      (galois_group(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                           (subfield_generated qb {},qb) I SI)) I)
                      (krull_topology(subfield_generated qb {},
                         subfield_generated qb (maximal_unramified_outside
                           (subfield_generated qb {},qb) I SI)) I)
                      M
                      act
                      1))
                  {x | (x IN
                        (group_carrier
                          (FST
                            (group_continuous_cohomology
                           (galois_group(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                           (krull_topology(subfield_generated qb {},
                              subfield_generated qb (maximal_unramified_outside
                                (subfield_generated qb {},qb) I SI)) I)
                              M
                              act
                              1)))) /\
                       (!v. v IN W ==>
                            (group_continuous_compatible_cohomology_map (Gv v)
                              (topv v)
                              M
                              (\g. act(iv v g))
                              1
                              (iv v)
                              (\x. x)
                              x) =
                            (group_id
                              (FST
                                (group_continuous_cohomology (Gv v) (topv v) M
                                  (\g. act(iv v g))
                                  1))))},
                SND
                  (group_continuous_cohomology
                    (galois_group(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I)
                    (krull_topology(subfield_generated qb {},
                       subfield_generated qb (maximal_unramified_outside
                         (subfield_generated qb {},qb) I SI)) I)
                    M
                    act
                    1)))`,
  let args13 =
   [`p:num`; `qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `Vp:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`;
    `Gv:num->(A->A)group`; `topv:num->(A->A)topology`;
    `iv:num->(A->A)->A->A`; `k:K ring`; `M:X group#(K->X->X)`;
    `act:(A->A)->X->X`] in
  let is_SIdef th =
    (try lhand(snd(dest_forall(concl th))) = `(P:A->bool) IN SI`
     with Failure _ -> false)
  and is_ivdef th =
    (try let v,b = dest_forall(concl th) in
         is_eq b && lhs b = mk_comb(`iv:num->(A->A)->A->A`,v)
     with Failure _ -> false)
  and has_head c th =
    try fst(dest_const(fst(strip_comb(concl th)))) = c
    with Failure _ -> false in
  let SETTING_TAC =
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "SIdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM]);
           USE_THEN "ivdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM])] in
  let pav = `pa:num->(((num->A->A)->X)->bool)->
                ((((num->A->A)->(X->K))->bool)->K)`
  and thv = `th:(num->(((num->A->A)->(X->K))->bool))->
                (num->(((num->A->A)->X)->bool))->K`
  and ytv = `y:((num->A->A)->(X->K))->bool`
  and xtv = `x:((num->A->A)->X)->bool`
  and ltv = `L:num->(((num->A->A)->X)->bool)->bool`
  and y0v = `Y0:(((num->A->A)->(X->K))->bool)group#
               (K->(((num->A->A)->(X->K))->bool)->
                   (((num->A->A)->(X->K))->bool))` in
  let ytm =
    `{y | y IN group_carrier
              (FST(Y0:(((num->A->A)->(X->K))->bool)group#
                      (K->(((num->A->A)->(X->K))->bool)->
                          (((num->A->A)->(X->K))->bool)))) /\
          !x. x IN (L:num->(((num->A->A)->X)->bool)->bool) v
              ==> (pa:num->(((num->A->A)->X)->bool)->
                      ((((num->A->A)->(X->K))->bool)->K)) v x y =
                  ring_0 k}` in
  let pv_terms pv =
    let v,b = dest_forall(concl pv) in
    let cs = conjuncts(rand b) in
    let xv = rand(el 0 cs) and yv = rand(el 1 cs) in
    let hal = snd(strip_comb(el 5 cs)) and hbe = snd(strip_comb(el 6 cs)) in
    let hx,_ = dest_pair(el 1 hal) and hy,_ = dest_pair(el 1 hbe) in
    v,xv,yv,hx,hy,el 2 hal,el 2 hbe in
  let lsd_of pv =
    let v,_,yv,_,_,_,_ = pv_terms pv in mk_abs(v,subst [yv,y0v] ytm) in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "Lsub" o check (fun th ->
    can (find_term ((=) ltv)) (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "ivdef" o GEN_REWRITE_RULE I [GSYM I_THM] o
    check is_ivdef) THEN
  FIRST_X_ASSUM(LABEL_TAC "SIdef" o GEN_REWRITE_RULE I [GSYM I_THM] o
    check is_SIdef) THEN
  SUBGOAL_THEN `module (k:K ring) (M:X group#(K->X->X))` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
      CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated
    (ring_of_integers(subfield_generated (qb:A ring) {}))
                    {ring_of_num qb p} IN SI`
  ASSUME_TAC THENL
   [USE_THEN "SIdef" (fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [I_THM] th]) THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module (k:K ring) (M:X group#(K->X->X)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DUAL_MODULE_FIELD THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL args13
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_COHOMOLOGY_FINITE) THEN
  ANTS_TAC THENL [SETTING_TAC; DISCH_THEN(LABEL_TAC "lfin")] THEN
  MP_TAC(SPECL args13
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL_DIMENSION_DUAL) THEN
  ANTS_TAC THENL [SETTING_TAC; DISCH_THEN(LABEL_TAC "tail" o CONJUNCT2)] THEN
  MP_TAC(SPECL args13
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_DIMENSION) THEN
  ANTS_TAC THENL [SETTING_TAC; DISCH_THEN(LABEL_TAC "ld")] THEN
  MP_TAC(SPECL args13
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_REAL_PLACE_DIMENSION) THEN
  ANTS_TAC THENL [SETTING_TAC; DISCH_THEN(LABEL_TAC "rp")] THEN
  MP_TAC(ISPECL
   [`p:num`; `qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `Vp:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`;
    `Gv:num->(A->A)group`; `topv:num->(A->A)topology`;
    `iv:num->(A->A)->A->A`; `k:K ring`;
    `dual_module (k:K ring) (M:X group#(K->X->X))`;
    `hom_module_action
       (galois_group(subfield_generated (qb:A ring) {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (M:X group#(K->X->X)) (act:(A->A)->X->X)
       (\g a. ring_mul (k:K ring)
               (ring_of_int k (cyclotomic_character qb p g)) a)`;
    `iota0:A->complex`]
   POITOU_TATE_GW_Q_GLOBAL_PACKAGE) THEN
  ANTS_TAC THENL [SETTING_TAC; DISCH_THEN(LABEL_TAC "eud" o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:K ring`; `M:X group#(K->X->X)`]
    MODULE_DIMENSION_DUAL_MODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "dd" o CONJUNCT2)] THEN
  MP_TAC(SPECL args13 GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_PAIRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST
         [FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "SIdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM]);
          USE_THEN "ivdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM])]) THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "lfin" (MP_TAC o SPECL [`v:num`; `1`]) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN pav (X_CHOOSE_THEN thv
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "pv") STRIP_ASSUME_TAC))))))) THEN
  USE_THEN "pv" (fun pv -> EXISTS_TAC(lsd_of pv)) THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    USE_THEN "pv" (fun pv ->
      let v,_,yv,_,_,_,_ = pv_terms pv in
      MP_TAC(ISPECL [`k:K ring`; yv; mk_comb(pav,v); mk_comb(ltv,v)]
        SUBMODULE_ANNIHILATOR_SET)) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC xtv THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    USE_THEN "Lsub" (MP_TAC o REWRITE_RULE[SUBMODULE_GEN] o
      C MP (ASSUME `(v:num) IN W`) o SPEC `v:num`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `v:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    FIRST_ASSUM(fun iso -> if has_head "module_isomorphism" iso then
      let a = snd(strip_comb(concl iso)) in
      let xv,dyv = dest_pair(el 1 a) and pv = el 2 a in
      let yv = rand dyv in
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC ytv THEN EQ_TAC THENL
       [STRIP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; xv; yv; pv; ytv]
          MODULE_ISOMORPHISM_DUAL_RIGHT_KERNEL) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
         [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
        X_GEN_TAC xtv THEN DISCH_TAC THEN
        MP_TAC(MP (SPEC xtv (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
          (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM iso)))
          (ASSUME (list_mk_icomb "IN" [xtv; list_mk_icomb "group_carrier"
                    [list_mk_icomb "FST" [xv]]]))) THEN
        MP_TAC(ISPECL [`k:K ring`; yv] DUAL_MODULE) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
          MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
        REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP]]
    else NO_TAC);
    X_GEN_TAC `v:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    FIRST_ASSUM(fun iso -> if has_head "module_isomorphism" iso then
      let a = snd(strip_comb(concl iso)) in
      let yv = rand(snd(dest_pair(el 1 a))) in
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2] THEN
      X_GEN_TAC ytv THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID
        (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
          (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM iso))) THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; yv] DUAL_MODULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[RESTRICTION]
    else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(W:num->bool)`
   (fun th -> SIMP_TAC[ISUM_SUB; ISUM_OF_NUM_NSUM; th]) THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "pv" (fun pv ->
    let v,xv,yv,hx,hy,al,be = pv_terms pv in
    MP_TAC(BETA_RULE(ISPECL
     [`k:K ring`; `W:num->bool`; mk_abs(v,xv); mk_abs(v,yv); pav; thv;
      hx; hy; mk_abs(v,al); mk_abs(v,be); ltv; lsd_of pv]
     PAIRING_SELMER_DIMENSION_LE))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    USE_THEN "Lsub" (ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  USE_THEN "ld" (fun ld ->
    let v,b = dest_forall(concl ld) in
    let e = lhand(rand b) in
    let f0 = mk_abs(v,lhs e) and f2 = mk_abs(v,rhs e) in
    MP_TAC(BETA_RULE(ISPECL [f2; f0; `(W:num->bool) DELETE 0`] NSUM_EQ)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `w:num` ld) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1);
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [f0; `W:num->bool`; `0`] NSUM_DELETE)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [f2; `W:num->bool`; `0`] NSUM_DELETE)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  USE_THEN "tail" MP_TAC THEN USE_THEN "rp" MP_TAC THEN
  USE_THEN "dd" MP_TAC THEN USE_THEN "eud" MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_EQ;
              GSYM INT_OF_NUM_LE] THEN
  CONV_TAC ALPHA_NORM_CONV THEN INT_POS_TAC THEN INT_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The finiteness clause of greenberg_wiles_bound_q in the same setting: the *)
(* cohomology of G_S with values in M and in Ms and the local cohomology of  *)
(* M at the places of W are finite in degrees 0, 1 and 2.                    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COHOMOLOGY_FINITE = prove
 (`!p (qb:A ring) (W:num->bool) SI (Vp:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
   (k:K ring) (M:X group#(K->X->X)) act (iota0:A->complex).
     prime p /\ ~(p = 2) /\
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE W /\ p IN W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
     (!P. P IN SI <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated
                    (ring_of_integers(subfield_generated qb {}))
                    {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0)
          ==> valuation_lies_over qb (Vp q,Mv q) q /\
              Gv q = decomposition_group
                       (subfield_generated qb {},qb) I
                       (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology
                        (krull_topology
                          (subfield_generated qb {},qb) I)
                        (group_carrier(Gv q))) /\
     (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                  (subfield_generated qb {},qb)
                                  I SI
                        then f x else x)) /\
     0 IN W /\
     ccj IN group_carrier(galois_group(subfield_generated qb {},qb)
                           I) /\
     group_mul (galois_group(subfield_generated qb {},qb) I) ccj ccj =
     group_id (galois_group(subfield_generated qb {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated qb {},qb) I)) /\
     Gv 0 = subgroup_generated
             (galois_group(subfield_generated qb {},qb) I) {ccj} /\
     topv 0 = discrete_topology(group_carrier(Gv 0)) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     discrete_group_module k
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act /\
     FINITE(group_carrier(FST M)) /\
     ring_monomorphism (qb,complex_ring) iota0 /\
     (!x. x IN ring_carrier qb ==> iota0 (ccj x) = cnj (iota0 x))
     ==> !i. i <= 2
             ==>
             FINITE
               (group_carrier
                 (FST
                   (group_continuous_cohomology
                     (galois_group(subfield_generated qb {},
                        subfield_generated qb (maximal_unramified_outside
                          (subfield_generated qb {},qb) I SI)) I)
                     (krull_topology(subfield_generated qb {},
                        subfield_generated qb (maximal_unramified_outside
                          (subfield_generated qb {},qb) I SI)) I)
                     M
                     act
                     i))) /\
             FINITE
               (group_carrier
                 (FST
                   (group_continuous_cohomology
                     (galois_group(subfield_generated qb {},
                        subfield_generated qb (maximal_unramified_outside
                          (subfield_generated qb {},qb) I SI)) I)
                     (krull_topology(subfield_generated qb {},
                        subfield_generated qb (maximal_unramified_outside
                          (subfield_generated qb {},qb) I SI)) I)
                     (dual_module k M)
                     (hom_module_action
                       (galois_group(subfield_generated qb {},
                          subfield_generated qb (maximal_unramified_outside
                            (subfield_generated qb {},qb) I SI)) I)
                       M
                       act
                       (\g a. ring_mul k
                                (ring_of_int k (cyclotomic_character qb p g))
                                a))
                     i))) /\
             (!v. v IN W ==>
                  FINITE
                    (group_carrier
                      (FST
                        (group_continuous_cohomology (Gv v) (topv v) M
                          (\g. act(iv v g))
                          i))))`,
  let args13 =
   [`p:num`; `qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `Vp:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`;
    `Gv:num->(A->A)group`; `topv:num->(A->A)topology`;
    `iv:num->(A->A)->A->A`; `k:K ring`; `M:X group#(K->X->X)`;
    `act:(A->A)->X->X`] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL (args13 @ [`iota0:A->complex`])
    POITOU_TATE_GW_Q_GLOBAL_PACKAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "gfin" o CONJUNCT1)] THEN
  MP_TAC(SPECL args13
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_COHOMOLOGY_FINITE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "lfin")] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "gfin" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  USE_THEN "lfin" (MP_TAC o SPECL [`v:num`; `i:num`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

the_interface := gsbound_saved_interface;;
type_invention_error := gsbound_saved_tie;;
