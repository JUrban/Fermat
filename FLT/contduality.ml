(* ========================================================================= *)
(* Continuous duality tools: generic lemmas behind local Tate duality over a *)
(* profinite group G acting on discrete modules, used by                     *)
(* FLT/localfield_duality.ml and by the global duality.                      *)
(* Section 1 swaps a coefficient map from one side of a cup cochain to the   *)
(* other. Section 2 is the continuous cup product: naturality in the three   *)
(* coefficient modules, restriction to an open subgroup, cup products with   *)
(* H^0 classes, the swap on classes, and the sign of a connecting map        *)
(* against compatible pairings of a short exact sequence and its dual.       *)
(* Section 3 is linear algebra over a field: maps into the dual, the size of *)
(* the dual, extension of a functional from a submodule, functionals         *)
(* vanishing on a kernel, the transposed pairing, the perfect-pairing        *)
(* criterion, two ladder lemmas and the exactness of the dual of a short     *)
(* exact sequence. Section 4 starts with twisted duals (the transpose of a   *)
(* G-map is a G-map, and the twisted dual, its discreteness and double       *)
(* dual), then builds the duality map theta_i, x |-> RESTRICTION H^q(N) (\y. *)
(* invf(x u y)) into the dual of H^q(N), and section 5 proves devissage: for *)
(* compatible pairings on 0 -> M1 -> M2 -> M3 -> 0 and on 0 -> D3 -> D2 ->   *)
(* D1 -> 0 into N, theta_i is bijective for M2 (i <= 2) once it is for M1    *)
(* and M3 and the two H^2 maps are onto. Section 6 is the restriction step:  *)
(* by the projection formula for the corestriction, theta_i is bijective     *)
(* over G once it is over an open subgroup whose index is a unit in r.       *)
(* Section 7 computes the cohomology of a finite product of copies of a      *)
(* module in every degree, with facts on cohomology maps (isomorphisms,      *)
(* scalars, the zero module). Section 8 is the duality criterion: fixed      *)
(* vectors for p-groups, Sylow levels, trivial twists, the induction over    *)
(* lines for G acting through a p-group, and the reduction of duality for    *)
(* finite modules to four facts at the open subgroups trivial on r(1).       *)
(* Section 9 is H^2 right exactness through a cyclic tower of open normal    *)
(* subgroups, by the cyclic shift on coinduced modules and its trace, then   *)
(* along a directed family of levels with one generator modulo all of them,  *)
(* once every class of H^2(W,r(1)) dies on a level (Sylow levels and the     *)
(* lines of section 8 carry this to all finite modules).                     *)
(* ========================================================================= *)
(* Pruned for this repository: 83 of the 86 theorems of this file are kept.  *)

needs "Library/vectorspaces.ml";;
needs "Library/tensor.ml";;
needs "FLT/contcohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Cochains. If b2 (u m) d = b1 m (u' d), then the cup cochain of u o a with *)
(* h for b2 is the cup cochain of a with u' o h for b1                       *)
(* (GROUP_CUP_COCHAIN_MAP_SWAP_LEFT), and symmetrically for a map on the     *)
(* right coefficient (GROUP_CUP_COCHAIN_MAP_SWAP_RIGHT).                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_CUP_COCHAIN_MAP_SWAP_LEFT = prove
 (`!r G (M1:B group#(A->B->B)) (D1:E group#(A->E->E))
    (D2:F group#(A->F->F)) (N:L group#(A->L->L)) (act1:K->B->B)
    (actd1:K->E->E) (actd2:K->F->F) (actn:K->L->L) u u' b1 b2 p q a h.
        group_module_pairing r G (M1,D1,N) (act1,actd1,actn) b1 /\
        group_module r G D2 actd2 /\
        group_module_homomorphism r G (D2,D1) (actd2,actd1) u' /\
        (!m d. m IN group_carrier(FST M1) /\ d IN group_carrier(FST D2)
               ==> b2 (u m) d = b1 m (u' d)) /\
        a IN group_carrier(FST(group_cochains G M1 p)) /\
        h IN group_carrier(FST(group_cochains G D2 q))
        ==> group_cup_cochain G actd2 (b2:C->F->L) p q
              (group_cochain_map G p (u:B->C) a) h =
            group_cup_cochain G actd1 b1 p q a (group_cochain_map G q u' h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `actd2:K->F->F`)) THEN
  SUBGOAL_THEN `module (r:A ring) (M1:B group#(A->B->B)) /\
                module r (D2:F group#(A->F->F))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  REWRITE_TAC[group_cup_cochain; group_cochain_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `group_tuple_product G p (t:num->K) IN group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN EXISTS_TAC `p + q:num` THEN
    ASM_REWRITE_TAC[LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:(num->K)->B) t IN group_carrier(FST(M1:B group#(A->B->B))) /\
                (h:(num->K)->F) (\i. t(p + i)) IN
                group_carrier(FST(D2:F group#(A->F->F)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_GROUP_COCHAINS]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GROUP_CUP_COCHAIN_MAP_SWAP_RIGHT = prove
 (`!r G (M2:C group#(A->C->C)) (M3:D group#(A->D->D)) (D2:F group#(A->F->F))
    (D3:H group#(A->H->H)) (N:L group#(A->L->L)) (act3:K->D->D)
    (actd2:K->F->F) (actd3:K->H->H) (actn:K->L->L) v v' b2 b3 p q c a.
        group_module_pairing r G (M3,D3,N) (act3,actd3,actn) b3 /\
        module r M2 /\
        group_module_homomorphism r G (D3,D2) (actd3,actd2) v' /\
        (!m d. m IN group_carrier(FST M2) /\ d IN group_carrier(FST D3)
               ==> b2 m (v' d) = b3 (v m) d) /\
        c IN group_carrier(FST(group_cochains G M2 p)) /\
        a IN group_carrier(FST(group_cochains G D3 q))
        ==> group_cup_cochain G actd2 (b2:C->F->L) p q c
              (group_cochain_map G q v' a) =
            group_cup_cochain G actd3 b3 p q (group_cochain_map G p (v:C->D) c)
              a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `actd3:K->H->H`)) THEN
  SUBGOAL_THEN `module (r:A ring) (D3:H group#(A->H->H))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  REWRITE_TAC[group_cup_cochain; group_cochain_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_TUPLES_ADD) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `group_tuple_product G p (t:num->K) IN group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_TUPLE_PRODUCT_LE THEN EXISTS_TAC `p + q:num` THEN
    ASM_REWRITE_TAC[LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:(num->K)->C) t IN group_carrier(FST(M2:C group#(A->C->C))) /\
                (a:(num->K)->H) (\i. t(p + i)) IN
                group_carrier(FST(D3:H group#(A->H->H)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_GROUP_COCHAINS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_tuple_product G p (t:num->K)`;
    `(a:(num->K)->H) (\i. t(p + i))`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Continuous cup products. Coefficient maps u, v, w with w(b x y) = b' (u   *)
(* x) (v y) commute with cup products                                        *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_MAP_CUP_PRODUCT), and so does restriction to *)
(* an open subgroup (GROUP_CONTINUOUS_CUP_PRODUCT_RESTRICTION). A cup        *)
(* product with an H^0 class is the coefficient map of the pairing on either *)
(* side (GROUP_CONTINUOUS_CUP_PRODUCT_0). Section 1 lifts to classes         *)
(* (GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_LEFT, _RIGHT). For 0 -> M1 -> M2   *)
(* -> M3 -> 0 and 0 -> D3 -> D2 -> D1 -> 0 with compatible pairings into N,  *)
(* the connecting maps satisfy delta(x) u y = (if EVEN i then inverse else   *)
(* identity) (x u delta'(y)) in H^(SUC(i+j))(N)                              *)
(* (GROUP_CONTINUOUS_CONNECTING_MAP_CUP_PRODUCT_DUAL), by continuous lifts   *)
(* and the Leibniz rule GROUP_COBOUNDARY_CUP_COCHAIN.                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COHOMOLOGY_MAP_CUP_PRODUCT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (M':E group#(A->E->E)) (N':F group#(A->F->F))
    (P':H group#(A->H->H)) (act1:K->B->B) act2 act3 (act1':K->E->E) act2'
    act3' b b' u v w p q x y.
        profinite_group G top /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        group_module_pairing r G (M',N',P') (act1',act2',act3') b' /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        discrete_group_module r G top M' act1' /\
        discrete_group_module r G top N' act2' /\
        discrete_group_module r G top P' act3' /\
        group_module_homomorphism r G (M,M') (act1,act1') u /\
        group_module_homomorphism r G (N,N') (act2,act2') v /\
        group_module_homomorphism r G (P,P') (act3,act3') w /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> w(b x y) = b' (u x) (v y)) /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act1 p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top N act2 q))
        ==> group_continuous_cohomology_map G top P' act3' (p + q) w
             (group_continuous_cup_product G top P act3 act2 b p q x y) =
            group_continuous_cup_product G top P' act3' act2' b' p q
             (group_continuous_cohomology_map G top M' act1' p u x)
             (group_continuous_cohomology_map G top N' act2' q v y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b:B->C->D`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b':E->F->H`)) THEN
  UNDISCH_TAC
   `(x:((num->K)->B)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (M:B group#(A->B->B)) act1 p))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act1:K->B->B`; `p:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->C)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (N:C group#(A->C->C)) act2 q))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `N:C group#(A->C->C)`; `act2:K->C->C`; `q:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(num->K)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cup_cochain G (act2:K->C->C) (b:B->C->D) p q f h IN
    group_continuous_cocycles G (top:K topology) (P:D group#(A->D->D))
      (act3:K->D->D) (p + q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_CUP_COCHAIN_CONTINUOUS_COCYCLES THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `act1:K->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_cochain_map (G:K group) p (u:B->E) (f:(num->K)->B) IN
    group_continuous_cocycles G (top:K topology) (M':E group#(A->E->E))
      (act1':K->E->E) p /\
    group_cochain_map G q (v:C->F) (h:(num->K)->C) IN
    group_continuous_cocycles G top (N':F group#(A->F->F)) (act2':K->F->F) q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_CONTINUOUS_COCHAIN_MAP_COCYCLES THENL
     [MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M:B group#(A->B->B)`; `act1:K->B->B`];
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `N:C group#(A->C->C)`; `act2:K->C->C`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
    `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M':E group#(A->E->E)`;
    `N':F group#(A->F->F)`; `P':H group#(A->H->H)`; `act1':K->E->E`;
    `act2':K->F->F`; `act3':K->H->H`; `b':E->F->H`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `act1:K->B->B`; `M':E group#(A->E->E)`; `act1':K->E->E`; `u:B->E`;
    `p:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `N:C group#(A->C->C)`;
    `act2:K->C->C`; `N':F group#(A->F->F)`; `act2':K->F->F`; `v:C->F`;
    `q:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `P:D group#(A->D->D)`;
    `act3:K->D->D`; `P':H group#(A->H->H)`; `act3':K->H->H`; `w:D->H`;
    `p + q:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_COCHAIN_MAP_CUP_COCHAIN THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `M':E group#(A->E->E)`; `N':F group#(A->F->F)`;
    `P':H group#(A->H->H)`; `act1:K->B->B`; `act3:K->D->D`;
    `act1':K->E->E`; `act3':K->H->H`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_continuous_cocycles; IN_INTER;
    group_cocycles; group_kernel; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_CUP_PRODUCT_0 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) act1 act2 act3 b.
        profinite_group G top /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3
        ==> (!q m h.
               m IN group_invariants G M act1 /\
               h IN group_continuous_cocycles G top N act2 q
               ==> group_continuous_cup_product G top P act3 act2 b 0 q
                    (right_coset
                      (subgroup_generated (FST(group_cochains G M 0))
                         (group_continuous_cocycles G top M act1 0))
                      (group_continuous_coboundaries G top M act1 0) (\t. m))
                    (right_coset
                      (subgroup_generated (FST(group_cochains G N q))
                         (group_continuous_cocycles G top N act2 q))
                      (group_continuous_coboundaries G top N act2 q) h) =
                   right_coset
                    (subgroup_generated (FST(group_cochains G P q))
                       (group_continuous_cocycles G top P act3 q))
                    (group_continuous_coboundaries G top P act3 q)
                    (RESTRICTION (group_tuples G q) (\t. b m (h t)))) /\
            (!p f n.
               f IN group_continuous_cocycles G top M act1 p /\
               n IN group_invariants G N act2
               ==> group_continuous_cup_product G top P act3 act2 b p 0
                    (right_coset
                      (subgroup_generated (FST(group_cochains G M p))
                         (group_continuous_cocycles G top M act1 p))
                      (group_continuous_coboundaries G top M act1 p) f)
                    (right_coset
                      (subgroup_generated (FST(group_cochains G N 0))
                         (group_continuous_cocycles G top N act2 0))
                      (group_continuous_coboundaries G top N act2 0) (\t. n)) =
                   right_coset
                    (subgroup_generated (FST(group_cochains G P p))
                       (group_continuous_cocycles G top P act3 p))
                    (group_continuous_coboundaries G top P act3 p)
                    (RESTRICTION (group_tuples G p) (\t. b (f t) n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN
   `(!m. m IN group_invariants G M act1
         ==> (\t:num->K. m) IN
             group_continuous_cocycles G (top:K topology)
               (M:B group#(A->B->B)) (act1:K->B->B) 0) /\
    (!n. n IN group_invariants G N act2
         ==> (\t:num->K. n) IN
             group_continuous_cocycles G top
               (N:C group#(A->C->C)) (act2:K->C->C) 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M:B group#(A->B->B)`; `act1:K->B->B`]
        GROUP_CONTINUOUS_COCYCLES_0) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[group_module]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act1:K->B->B`; `\t:num->K. (z:B)`] GROUP_COCYCLES_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `N:C group#(A->C->C)`; `act2:K->C->C`]
        GROUP_CONTINUOUS_COCYCLES_0) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[group_module]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                     `act2:K->C->C`; `\t:num->K. (z:C)`] GROUP_COCYCLES_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `z:C` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `m:B`; `h:(num->K)->C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `0`; `n:num`]
     GROUP_CONTINUOUS_CUP_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`\t:num->K. (m:B)`; `h:(num->K)->C`] o
               CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[ADD_CLAUSES] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC GROUP_CUP_COCHAIN_0_LEFT THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `N:C group#(A->C->C)`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(h:(num->K)->C) IN
      group_continuous_cocycles G (top:K topology) (N:C group#(A->C->C))
        (act2:K->C->C) n` THEN
    SIMP_TAC[group_continuous_cocycles; IN_INTER; group_cocycles;
             group_kernel; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`n:num`; `f:(num->K)->B`; `z:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
      `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `n:num`; `0`]
     GROUP_CONTINUOUS_CUP_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:(num->K)->B`; `\t:num->K. (z:C)`] o
               CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[ADD_CLAUSES] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC GROUP_CUP_COCHAIN_0_RIGHT THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[]]);;

let GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_LEFT = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (D1:E group#(A->E->E)) (D2:F group#(A->F->F)) (N:L group#(A->L->L))
    (act1:K->B->B) (act2:K->C->C) (actd1:K->E->E) (actd2:K->F->F)
    (actn:K->L->L) u u' b1 b2 p q x y.
        profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top D1 actd1 /\
        discrete_group_module r G top D2 actd2 /\
        discrete_group_module r G top N actn /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (D2,D1) (actd2,actd1) u' /\
        group_module_pairing r G (M1,D1,N) (act1,actd1,actn) b1 /\
        group_module_pairing r G (M2,D2,N) (act2,actd2,actn) b2 /\
        (!m d. m IN group_carrier(FST M1) /\ d IN group_carrier(FST D2)
               ==> b2 (u m) d = b1 m (u' d)) /\
        x IN group_carrier(FST(group_continuous_cohomology G top M1 act1 p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top D2 actd2 q))
        ==> group_continuous_cup_product G top N actn actd2 b2 p q
              (group_continuous_cohomology_map G top M2 act2 p u x) y =
            group_continuous_cup_product G top N actn actd1 b1 p q x
              (group_continuous_cohomology_map G top D1 actd1 q u' y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b1:B->E->L`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b2:C->F->L`)) THEN
  UNDISCH_TAC
   `(x:((num->K)->B)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (M1:B group#(A->B->B)) act1 p))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`; `p:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->F)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (D2:F group#(A->F->F)) actd2 q))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D2:F group#(A->F->F)`; `actd2:K->F->F`; `q:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(num->K)->F`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cochain_map (G:K group) p (u:B->C) (f:(num->K)->B) IN
    group_continuous_cocycles G (top:K topology) (M2:C group#(A->C->C))
      (act2:K->C->C) p /\
    group_cochain_map G q (u':F->E) (h:(num->K)->F) IN
    group_continuous_cocycles G top (D1:E group#(A->E->E)) (actd1:K->E->E) q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M1:B group#(A->B->B)`; `act1:K->B->B`;
                     `M2:C group#(A->C->C)`; `act2:K->C->C`; `u:B->C`; `p:num`;
                     `f:(num->K)->B`] GROUP_CONTINUOUS_COCHAIN_MAP_COCYCLES);
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                     `D1:E group#(A->E->E)`; `actd1:K->E->E`; `u':F->E`;
                     `q:num`; `h:(num->K)->F`]
                    GROUP_CONTINUOUS_COCHAIN_MAP_COCYCLES)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M1:B group#(A->B->B)`;
    `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`; `u:B->C`;
    `p:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `D2:F group#(A->F->F)`;
    `actd2:K->F->F`; `D1:E group#(A->E->E)`; `actd1:K->E->E`; `u':F->E`;
    `q:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M2:C group#(A->C->C)`;
    `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`; `act2:K->C->C`;
    `actd2:K->F->F`; `actn:K->L->L`; `b2:C->F->L`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M1:B group#(A->B->B)`;
    `D1:E group#(A->E->E)`; `N:L group#(A->L->L)`; `act1:K->B->B`;
    `actd1:K->E->E`; `actn:K->L->L`; `b1:B->E->L`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_CUP_COCHAIN_MAP_SWAP_LEFT THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `M1:B group#(A->B->B)`;
    `D1:E group#(A->E->E)`; `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`;
    `act1:K->B->B`; `actn:K->L->L`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_continuous_cocycles; IN_INTER;
    group_cocycles; group_kernel; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_RIGHT = prove
 (`!r G (top:K topology) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    (D2:F group#(A->F->F)) (D3:H group#(A->H->H)) (N:L group#(A->L->L))
    (act2:K->C->C) (act3:K->D->D) (actd2:K->F->F) (actd3:K->H->H)
    (actn:K->L->L) v v' b2 b3 p q x y.
        profinite_group G top /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        discrete_group_module r G top D2 actd2 /\
        discrete_group_module r G top D3 actd3 /\
        discrete_group_module r G top N actn /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        group_module_homomorphism r G (D3,D2) (actd3,actd2) v' /\
        group_module_pairing r G (M2,D2,N) (act2,actd2,actn) b2 /\
        group_module_pairing r G (M3,D3,N) (act3,actd3,actn) b3 /\
        (!m d. m IN group_carrier(FST M2) /\ d IN group_carrier(FST D3)
               ==> b2 m (v' d) = b3 (v m) d) /\
        x IN group_carrier(FST(group_continuous_cohomology G top M2 act2 p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top D3 actd3 q))
        ==> group_continuous_cup_product G top N actn actd2 b2 p q x
              (group_continuous_cohomology_map G top D2 actd2 q v' y) =
            group_continuous_cup_product G top N actn actd3 b3 p q
              (group_continuous_cohomology_map G top M3 act3 p v x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b2:C->F->L`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = `b3:D->H->L`)) THEN
  UNDISCH_TAC
   `(x:((num->K)->C)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (M2:C group#(A->C->C)) act2 p))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`; `p:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->H)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (D3:H group#(A->H->H)) actd3 q))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D3:H group#(A->H->H)`; `actd3:K->H->H`; `q:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(num->K)->H`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cochain_map (G:K group) p (v:C->D) (f:(num->K)->C) IN
    group_continuous_cocycles G (top:K topology) (M3:D group#(A->D->D))
      (act3:K->D->D) p /\
    group_cochain_map G q (v':H->F) (h:(num->K)->H) IN
    group_continuous_cocycles G top (D2:F group#(A->F->F)) (actd2:K->F->F) q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M2:C group#(A->C->C)`; `act2:K->C->C`;
                     `M3:D group#(A->D->D)`; `act3:K->D->D`; `v:C->D`; `p:num`;
                     `f:(num->K)->C`] GROUP_CONTINUOUS_COCHAIN_MAP_COCYCLES);
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                     `D2:F group#(A->F->F)`; `actd2:K->F->F`; `v':H->F`;
                     `q:num`; `h:(num->K)->H`]
                    GROUP_CONTINUOUS_COCHAIN_MAP_COCYCLES)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M2:C group#(A->C->C)`;
    `act2:K->C->C`; `M3:D group#(A->D->D)`; `act3:K->D->D`; `v:C->D`;
    `p:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `D3:H group#(A->H->H)`;
    `actd3:K->H->H`; `D2:F group#(A->F->F)`; `actd2:K->F->F`; `v':H->F`;
    `q:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M2:C group#(A->C->C)`;
    `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`; `act2:K->C->C`;
    `actd2:K->F->F`; `actn:K->L->L`; `b2:C->F->L`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M3:D group#(A->D->D)`;
    `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`; `act3:K->D->D`;
    `actd3:K->H->H`; `actn:K->L->L`; `b3:D->H->L`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
    `D2:F group#(A->F->F)`; `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`;
    `act3:K->D->D`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
    `v:C->D`; `v':H->F`; `b2:C->F->L`; `b3:D->H->L`; `p:num`; `q:num`;
    `f:(num->K)->C`; `h:(num->K)->H`] GROUP_CUP_COCHAIN_MAP_SWAP_RIGHT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_continuous_cocycles; IN_INTER;
    group_cocycles; group_kernel; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_CONNECTING_MAP_CUP_PRODUCT_DUAL = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (D1:E group#(A->E->E)) (D2:F group#(A->F->F))
    (D3:H group#(A->H->H)) (N:L group#(A->L->L))
    (act1:K->B->B) act2 act3 (actd1:K->E->E) actd2 actd3 (actn:K->L->L)
    u v u' v' b1 b2 b3 i j x y.
        profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        discrete_group_module r G top D1 actd1 /\
        discrete_group_module r G top D2 actd2 /\
        discrete_group_module r G top D3 actd3 /\
        discrete_group_module r G top N actn /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        group_module_homomorphism r G (D3,D2) (actd3,actd2) v' /\
        group_module_homomorphism r G (D2,D1) (actd2,actd1) u' /\
        short_exact_module_sequence r (D3,D2,D1) (v',u') /\
        group_module_pairing r G (M1,D1,N) (act1,actd1,actn) b1 /\
        group_module_pairing r G (M2,D2,N) (act2,actd2,actn) b2 /\
        group_module_pairing r G (M3,D3,N) (act3,actd3,actn) b3 /\
        (!m d. m IN group_carrier(FST M1) /\ d IN group_carrier(FST D2)
               ==> b2 (u m) d = b1 m (u' d)) /\
        (!m d. m IN group_carrier(FST M2) /\ d IN group_carrier(FST D3)
               ==> b2 m (v' d) = b3 (v m) d) /\
        x IN group_carrier(FST(group_continuous_cohomology G top M3 act3 i)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top D1 actd1 j))
        ==> group_continuous_cup_product G top N actn actd1 b1 (SUC i) j
              (group_continuous_connecting_map G top (M1,M2) (act1,act2) (u,v)
                 i x) y =
            (if EVEN i
             then group_inv (FST(group_continuous_cohomology G top N actn
                                   (SUC(i + j))))
             else I)
            (group_continuous_cup_product G top N actn actd3 b3 i (SUC j) x
              (group_continuous_connecting_map G top (D3,D2) (actd3,actd2)
                 (v',u') j y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t ->
             FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING o
    check (fun th -> rand(concl th) = t)))
      [`b1:B->E->L`; `b2:C->F->L`; `b3:D->H->L`] THEN
  UNDISCH_TAC
   `(x:((num->K)->D)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (M3:D group#(A->D->D)) act3 i))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `i:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(num->K)->D`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->E)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (D1:E group#(A->E->E)) actd1 j))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D1:E group#(A->E->E)`; `actd1:K->E->E`; `j:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->K)->E`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`;
                 `i:num`; `z:(num->K)->D`]
                   GROUP_CONTINUOUS_CONNECTING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->K)->B`
    (X_CHOOSE_THEN `c:(num->K)->C` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                 `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                 `D1:E group#(A->E->E)`; `actd1:K->E->E`; `v':H->F`;
                 `u':F->E`; `j:num`; `w:(num->K)->E`]
                GROUP_CONTINUOUS_CONNECTING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':(num->K)->H`
    (X_CHOOSE_THEN `e:(num->K)->F` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`;
                 `i:num`; `z:(num->K)->D`; `a:(num->K)->B`; `c:(num->K)->C`]
                GROUP_CONTINUOUS_CONNECTING_MAP_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                 `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                 `D1:E group#(A->E->E)`; `actd1:K->E->E`; `v':H->F`;
                 `u':F->E`; `j:num`; `w:(num->K)->E`; `a':(num->K)->H`;
                 `e:(num->K)->F`] GROUP_CONTINUOUS_CONNECTING_MAP_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(a:(num->K)->B) IN group_continuous_cocycles G (top:K topology)
      (M1:B group#(A->B->B)) act1 (SUC i) /\
    (a':(num->K)->H) IN group_continuous_cocycles G top
      (D3:H group#(A->H->H)) actd3 (SUC j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M1:B group#(A->B->B)`; `act1:K->B->B`;
                     `M2:C group#(A->C->C)`; `act2:K->C->C`;
                     `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`;
                     `v:C->D`; `i:num`; `a:(num->K)->B`; `c:(num->K)->C`]
        GROUP_CONTINUOUS_CONNECTING_LIFT_COCYCLE);
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                     `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                     `D1:E group#(A->E->E)`; `actd1:K->E->E`; `v':H->F`;
                     `u':F->E`; `j:num`; `a':(num->K)->H`; `e:(num->K)->F`]
        GROUP_CONTINUOUS_CONNECTING_LIFT_COCYCLE)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M1:B group#(A->B->B)`;
    `D1:E group#(A->E->E)`; `N:L group#(A->L->L)`; `act1:K->B->B`;
    `actd1:K->E->E`; `actn:K->L->L`; `b1:B->E->L`; `SUC i`; `j:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M3:D group#(A->D->D)`;
    `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`; `act3:K->D->D`;
    `actd3:K->H->H`; `actn:K->L->L`; `b3:D->H->L`; `i:num`; `SUC j`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  SUBGOAL_THEN
   `group_cup_cochain G (actd1:K->E->E) (b1:B->E->L) (SUC i) j a w IN
    group_continuous_cocycles G (top:K topology) (N:L group#(A->L->L)) actn
      (SUC(i + j)) /\
    group_cup_cochain G (actd3:K->H->H) (b3:D->H->L) i (SUC j) z a' IN
    group_continuous_cocycles G top N actn (SUC(i + j))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `SUC(i + j) = SUC i + j`] THEN CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[ARITH_RULE `SUC i + j = i + SUC j`]] THEN
    MATCH_MP_TAC GROUP_CUP_COCHAIN_CONTINUOUS_COCYCLES THENL
     [MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M1:B group#(A->B->B)`; `D1:E group#(A->E->E)`;
        `act1:K->B->B`];
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M3:D group#(A->D->D)`; `D3:H group#(A->H->H)`;
        `act3:K->D->D`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  SUBGOAL_THEN
   `group_coboundary G (N:L group#(A->L->L)) actn (i + j)
      (group_cup_cochain G (actd2:K->F->F) (b2:C->F->L) i j c e) =
    group_mul (FST(group_cochains G N (SUC(i + j))))
     (group_cup_cochain G (actd1:K->E->E) (b1:B->E->L) (SUC i) j a w)
     (if EVEN i
      then group_cup_cochain G (actd3:K->H->H) (b3:D->H->L) i (SUC j) z a'
      else group_inv (FST(group_cochains G N (SUC(i + j))))
            (group_cup_cochain G actd3 b3 i (SUC j) z a'))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`; `D2:F group#(A->F->F)`;
      `N:L group#(A->L->L)`; `act2:K->C->C`; `actd2:K->F->F`;
      `actn:K->L->L`; `b2:C->F->L`; `i:num`; `j:num`; `c:(num->K)->C`;
      `e:(num->K)->F`] GROUP_COBOUNDARY_CUP_COCHAIN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_CONTINUOUS_COCHAINS_SUBSET; SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `group_coboundary (G:K group) (M2:C group#(A->C->C)) act2 i c =
      group_cochain_map G (SUC i) (u:B->C) a /\
      group_coboundary G (D2:F group#(A->F->F)) actd2 j e =
      group_cochain_map G (SUC j) (v':H->F) a'`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
SUBGOAL_THEN
   `group_cup_cochain G (actd2:K->F->F) (b2:C->F->L) (SUC i) j
      (group_cochain_map G (SUC i) (u:B->C) a) e =
    group_cup_cochain G (actd1:K->E->E) (b1:B->E->L) (SUC i) j a w /\
    group_cup_cochain G actd2 b2 i (SUC j) c
      (group_cochain_map G (SUC j) (v':H->F) a') =
    group_cup_cochain G (actd3:K->H->H) (b3:D->H->L) i (SUC j) z a'`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ALL_TAC; REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
      `D1:E group#(A->E->E)`; `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`;
      `act1:K->B->B`; `actd1:K->E->E`; `actd2:K->F->F`; `actn:K->L->L`;
      `u:B->C`; `u':F->E`; `b1:B->E->L`; `b2:C->F->L`; `SUC i`; `j:num`;
      `a:(num->K)->B`; `e:(num->K)->F`] GROUP_CUP_COCHAIN_MAP_SWAP_LEFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_CONTINUOUS_COCHAINS_SUBSET; SUBSET];
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
      `D2:F group#(A->F->F)`; `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`;
      `act3:K->D->D`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
      `v:C->D`; `v':H->F`; `b2:C->F->L`; `b3:D->H->L`; `i:num`; `SUC j`;
      `c:(num->K)->C`; `a':(num->K)->H`] GROUP_CUP_COCHAIN_MAP_SWAP_RIGHT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_CONTINUOUS_COCHAINS_SUBSET; SUBSET; group_module];
      ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_coboundary G (N:L group#(A->L->L)) actn (i + j)
      (group_cup_cochain G (actd2:K->F->F) (b2:C->F->L) i j c e) IN
    group_continuous_coboundaries G (top:K topology) N actn (SUC(i + j))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_continuous_coboundaries] THEN MATCH_MP_TAC
    FUN_IN_IMAGE THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `top:K topology`; `M2:C group#(A->C->C)`;
      `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`; `act2:K->C->C`;
      `actd2:K->F->F`; `actn:K->L->L`; `b2:C->F->L`; `i:num`; `j:num`;
      `c:(num->K)->C`; `e:(num->K)->F`] GROUP_CUP_COCHAIN_CONTINUOUS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `N:L group#(A->L->L)`; `actn:K->L->L`; `SUC(i + j)`]
                GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `N:L group#(A->L->L)`; `actn:K->L->L`; `SUC(i + j)`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `N:L group#(A->L->L)`; `actn:K->L->L`; `SUC(i + j)`]
                SUBGROUP_GROUP_CONTINUOUS_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN
  POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
  [(CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `group_cup_cochain G (actd1:K->E->E) (b1:B->E->L)
                (SUC i) j a w` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `group_cup_cochain G (actd3:K->H->H) (b3:D->H->L) i
                (SUC j) z a'` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_MUL]) THEN
   (UNDISCH_TAC
   `group_coboundary G (N:L group#(A->L->L)) actn (i + j)
      (group_cup_cochain G (actd2:K->F->F) (b2:C->F->L) i j c e) IN
    group_continuous_coboundaries G (top:K topology) N actn (SUC(i + j))` THEN
  ASM_REWRITE_TAC[]);
   REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC
   `group_coboundary G (N:L group#(A->L->L)) actn (i + j)
      (group_cup_cochain G (actd2:K->F->F) (b2:C->F->L) i j c e) IN
    group_continuous_coboundaries G (top:K topology) N actn (SUC(i + j))` THEN
  ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra. A map bilinear into r curries to a homomorphism into the  *)
(* dual (MODULE_HOMOMORPHISM_INTO_DUAL_MODULE), and the dual of a finite     *)
(* module over a finite field has as many elements as the module             *)
(* (CARD_DUAL_MODULE). Over a field, a functional on a submodule of a        *)
(* finitely generated module extends                                         *)
(* (MODULE_HOMOMORPHISM_EXTEND_FROM_SUBMODULE: a basis of the submodule      *)
(* extended to one of the whole module), so a functional vanishing on the    *)
(* kernel of f factors through f (MODULE_HOMOMORPHISM_FACTOR_THROUGH) and a  *)
(* nonzero vector has a functional equal to 1 on it                          *)
(* (MODULE_FUNCTIONAL_NONZERO). If x |-> P(x,.) is an isomorphism onto the   *)
(* dual of Y, then so is y |-> P(.,y) onto the dual of X                     *)
(* (MODULE_PAIRING_RIGHT_ISOMORPHISM), and for finite modules a pairing with *)
(* zero left and right kernels is perfect (MODULE_PAIRING_PERFECT); for      *)
(* finite X and Y of the same size over a finite field, a zero right kernel  *)
(* already makes x |-> P(x,.) an isomorphism onto the dual of Y              *)
(* (MODULE_PAIRING_PERFECT_CARD, from MODULE_PAIRING_RIGHT_ISOMORPHISM and   *)
(* CARD_DUAL_MODULE). A pairing isomorphic to an evaluation pairing is       *)
(* perfect (MODULE_ISOMORPHISM_DUAL_PAIRING). The ladders                    *)
(* MODULE_PAIRING_LADDER_LEFT_ONTO and MODULE_PAIRING_LADDER_LEFT carry left *)
(* nondegeneracy along an exact row against its dual row, which is the       *)
(* abstract step of devissage. If M2 is finitely generated, the transposes   *)
(* (dual_module_map of Library/tensor.ml) of a short exact sequence 0 -> M1  *)
(* -> M2 -> M3 -> 0 make 0 -> M3* -> M2* -> M1* -> 0 short exact             *)
(* (DUAL_MODULE_SHORT_EXACT). Also: a |-> (b |-> a b) is an isomorphism from *)
(* r onto its dual (MODULE_ISOMORPHISM_RING_MODULE_DUAL).                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_INTO_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (f:B->C->A).
        module r M /\ module r N /\
        (!x. x IN group_carrier(FST M)
             ==> module_homomorphism r (N,ring_module r) (f x)) /\
        (!y. y IN group_carrier(FST N)
             ==> module_homomorphism r (M,ring_module r) (\x. f x y))
        ==> module_homomorphism r (M,dual_module r N)
              (\x. RESTRICTION (group_carrier(FST N)) (f x))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                       `e':A->C->C`; `f:B->C->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,e':A->C->C)`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                  FST; SND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
    SUBSET; FORALL_IN_IMAGE; ring_module; RING_ADDITIVE_GROUP; FST; SND]) THEN
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL o check (fun th ->
      concl th = `module r (H:C group,e':A->C->C)`)) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `z:C` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `z:C` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let CARD_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        field r /\ FINITE(ring_carrier r) /\ module r M /\
        FINITE(group_carrier(FST M))
        ==> FINITE(group_carrier(FST(dual_module r M))) /\
            CARD(group_carrier(FST(dual_module r M))) =
            CARD(group_carrier(FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `finitely_generated_module r (M:B group#(A->B->B))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
         MODULE_DIMENSION_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
    CARD_MODULE_DIMENSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] CARD_MODULE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE]);;

let MODULE_ISOMORPHISM_RING_MODULE_DUAL = prove
 (`!r:A ring.
        module_isomorphism r (ring_module r,dual_module r (ring_module r))
          (\a. RESTRICTION (ring_carrier r) (\b. ring_mul r a b)) /\
        !f. f IN group_carrier(FST(dual_module r (ring_module r)))
            ==> f(ring_1 r) IN ring_carrier r /\
                RESTRICTION (ring_carrier r)
                  (\b. ring_mul r (f(ring_1 r)) b) = f`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(dual_module r (ring_module r)))
        ==> f(ring_1 r) IN ring_carrier r /\
            RESTRICTION (ring_carrier r) (\b. ring_mul r (f(ring_1 r)) b) =
            (f:A->A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`; `f:A->A`]
      IN_DUAL_MODULE) THEN
    REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_1] THEN
    UNDISCH_TAC `(f:A->A) IN EXTENSIONAL (ring_carrier r)` THEN
    REWRITE_TAC[IN_EXTENSIONAL; FUN_EQ_THM; RESTRICTION] THEN
    DISCH_TAC THEN X_GEN_TAC `b:A` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:A`; `ring_1 r:A`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `ring_mul (r:A ring)`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`;
                 `dual_module r (ring_module(r:A ring))`;
                 `\a. RESTRICTION (ring_carrier r) (\b. ring_mul r a (b:A))`;
                 `\f:A->A. f(ring_1 r)`] MODULE_ISOMORPHISM_FROM_INVERSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_RING_MODULE] THEN
    CONJ_TAC THENL [SIMP_TAC[DUAL_MODULE; MODULE_RING_MODULE]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`;
                     `ring_module(r:A ring)`; `ring_mul(r:A ring)`]
        MODULE_HOMOMORPHISM_INTO_DUAL_MODULE) THEN
      REWRITE_TAC[MODULE_RING_MODULE] THEN
      REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`; `a:A`]
          MODULE_HOMOMORPHISM_SCALAR_GEN) THEN
        ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
        REWRITE_TAC[ring_module; SND; ETA_AX];
        MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`; `a:A`]
          MODULE_HOMOMORPHISM_SCALAR_GEN) THEN
        ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
        REWRITE_TAC[ring_module; SND] THEN
        DISCH_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
        EXISTS_TAC `ring_mul r (a:A)` THEN
        ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
        REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ASM_MESON_TAC[RING_MUL_SYM]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:A->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:A->A`) THEN
      ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; ETA_AX];
      X_GEN_TAC `a:A` THEN
      REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_1; RING_MUL_RID]];
    SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_FACTOR_THROUGH = prove
 (`!r (V:B group#(A->B->B)) (W:C group#(A->C->C)) f (l:B->A).
     field r /\ module r V /\ module r W /\ finitely_generated_module r W /\
     module_homomorphism r (V,W) f /\
     module_homomorphism r (V,ring_module r) l /\
     (!x. x IN group_carrier(FST V) /\ f x = group_id(FST W)
          ==> l x = ring_0 r)
     ==> ?m. module_homomorphism r (W,ring_module r) m /\
             !x. x IN group_carrier(FST V) ==> l x = m(f x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                       `e':A->C->C`; `f:B->C`; `l:B->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (G,H) (f:B->C) /\
    group_homomorphism (G,ring_additive_group r) (l:B->A)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; FST; SND;
                                ring_module]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G /\ (f:B->C) x = f y
          ==> (l:B->A) x = l y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_div G (x:B) y` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
    MP_TAC(ISPECL [`G:B group`; `H:C group`; `f:B->C`]
           GROUP_HOMOMORPHISM_DIV) THEN
    MP_TAC(ISPECL [`G:B group`; `ring_additive_group(r:A ring)`; `l:B->A`]
      GROUP_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(l:B->A) x IN ring_carrier r /\ l y IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; IN_IMAGE; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_div H ((f:B->C) y) (f y) = group_id H` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_DIV_REFL THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; IN_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(lhand(concl th)))))) = "group_div"
     with _ -> false))) THEN
  ASM_REWRITE_TAC[group_div; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[GSYM ring_sub; RING_SUB_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `m0 = \y:C. (l:B->A)
              (@x. x IN group_carrier G /\ (f:B->C) x = y)` THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (m0:C->A)
                ((f:B->C) x) = (l:B->A) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "m0" THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      (try let v,b = dest_forall(concl th) in is_forall b with _ ->
       false))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (H:C group,e':A->C->C) (group_image (G,H) (f:B->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN
    EXISTS_TAC `e:A->B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated H (group_image (G,H) (f:B->C))) =
    group_image (G,H) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,e':A->C->C)`;
                 `group_image (G,H) (f:B->C)`; `m0:C->A`]
    MODULE_HOMOMORPHISM_EXTEND_FROM_SUBMODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [(ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; FST; SND;
                  ring_module; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[group_image; SUBSET; FORALL_IN_IMAGE; FORALL_IN_IMAGE_2]) THEN
    (SUBGOAL_THEN
   `group_id H = (f:B->C) (group_id G) /\
    (!x. x IN group_carrier G ==> group_inv H (f x) = f(group_inv G x)) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> group_mul H (f x) (f y) = f(group_mul G x y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier G
           ==> (e':A->C->C) a (f x) = f((e:A->B->B) a x)) /\
    (!x. x IN group_carrier G ==> (l:B->A) x IN ring_carrier r) /\
    (l:B->A) (group_id G) = ring_0 r /\
    (!x. x IN group_carrier G ==> l(group_inv G x) = ring_neg r (l x)) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> l(group_mul G x y) = ring_add r (l x) (l y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier G
           ==> l(e a x) = ring_mul r a (l x))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; group_homomorphism;
      FST; SND; ring_module; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[MODULE_SMUL]) THEN
    (SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SMUL]; ASM_SIMP_TAC[]]);
    DISCH_THEN(X_CHOOSE_THEN `m:C->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:C->A` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `(f:B->C) x` o check
                (fun th -> is_forall(concl th) &&
        (try fst(dest_var(fst(strip_comb(lhs(rand(snd(dest_forall(concl
                                                                  th)))))))) =
         "m" with _ -> false))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[group_image; IN_IMAGE] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[]]]);;

let MODULE_FUNCTIONAL_NONZERO = prove
 (`!r (W:B group#(A->B->B)) y.
     field r /\ module r W /\ finitely_generated_module r W /\
     y IN group_carrier(FST W) /\ ~(y = group_id(FST W))
     ==> ?m. module_homomorphism r (W,ring_module r) m /\ m y = ring_1 r`,
  
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `y:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) (ring_1 r) y = y` ASSUME_TAC THENL
   [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`; `(G:B group,e:A->B->B)`;
                 `\a:A. (e:A->B->B) a y`; `\a:A. a`]
    MODULE_HOMOMORPHISM_FACTOR_THROUGH) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID; FST; SND] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [(REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ring_module; FST; SND] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
      ASM_SIMP_TAC[]);
      (REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN
      ASM_CASES_TAC `a = ring_0(r:A ring)` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(y:B = group_id G)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul r (ring_inv r a) a = ring_1(r:A ring) /\
                    ring_inv r a IN ring_carrier r`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_MUL_LINV; RING_INV]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r (ring_inv r a) a) y` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`ring_inv r (a:A)`; `a:A`; `y:B`]
        (MATCH_MP MODULE_MUL_SMUL
         (ASSUME `module r (G:B group,e:A->B->B)`))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_ID) THEN
      ASM_SIMP_TAC[])];
    (DISCH_THEN(X_CHOOSE_THEN `m:B->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:B->A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A`) THEN
    ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; RING_1] THEN
    MESON_TAC[])]);;

let MODULE_PAIRING_RIGHT_ISOMORPHISM = prove
 (`!r (X:B group#(A->B->B)) (Y:C group#(A->C->C)) (P:B->C->A).
     field r /\ FINITE(ring_carrier r) /\ module r X /\ module r Y /\
     FINITE(group_carrier(FST X)) /\ FINITE(group_carrier(FST Y)) /\
     (!y. y IN group_carrier(FST Y)
          ==> module_homomorphism r (X,ring_module r) (\x. P x y)) /\
     (!x. x IN group_carrier(FST X)
          ==> module_homomorphism r (Y,ring_module r) (P x)) /\
     module_isomorphism r (X,dual_module r Y)
       (\x. RESTRICTION (group_carrier(FST Y)) (P x))
     ==> module_isomorphism r (Y,dual_module r X)
           (\y. RESTRICTION (group_carrier(FST X)) (\x. P x y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
    (Y:C group#(A->C->C),dual_module r (X:B group#(A->B->B)))
      (\y. RESTRICTION (group_carrier(FST X)) (\x. (P:B->C->A) x y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`; `X:B group#(A->B->B)`;
                   `\(y:C) (x:B). (P:B->C->A) x y`]
      MODULE_HOMOMORPHISM_INTO_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(Y:C group#(A->C->C))) /\
        (!x. x IN group_carrier(FST(X:B group#(A->B->B)))
             ==> (P:B->C->A) x y = ring_0 r)
        ==> y = group_id(FST Y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`; `y:C`]
      MODULE_FUNCTIONAL_NONZERO) THEN
    ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:C->A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
                [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
             "module_isomorphism" with _ -> false)) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
               `RESTRICTION (group_carrier(FST(Y:C group#(A->C->C))))
                (m:C->A)`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> F) ==> (q <=> p) ==> F`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`;
                     `RESTRICTION (group_carrier(FST(Y:C group#(A->C->C))))
                      (m:C->A)`]
        IN_DUAL_MODULE) THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN DISCH_THEN
        SUBST1_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; group_homomorphism;
        SUBSET; FORALL_IN_IMAGE; ring_module; RING_ADDITIVE_GROUP]) THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      ASM_SMT_TAC[MODULE_SMUL_GEN];
      DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
      DISCH_THEN(MP_TAC o C AP_THM `y:C`) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism
    (FST(Y:C group#(A->C->C)),FST(dual_module r (X:B group#(A->B->B))))
      (\y. RESTRICTION (group_carrier(FST X)) (\x. (P:B->C->A) x y))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (fun th -> is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION" with
       _ -> false))) THEN
    MP_TAC(ISPECL [`r:A ring`; `X:B group#(A->B->B)`] DUAL_MODULE) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o GEN_REWRITE_RULE I
              [group_monomorphism] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
           "group_monomorphism" with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `X:B group#(A->B->B)`] CARD_DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`] CARD_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check
                (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                 "module_isomorphism" with _ -> false)) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. RESTRICTION (group_carrier(FST(X:B group#(A->B->B))))
                        (\x. (P:B->C->A) x y)`;
                 `group_carrier(FST(Y:C group#(A->C->C)))`] CARD_IMAGE_INJ) THEN
  MP_TAC(ISPECL [`\x. RESTRICTION (group_carrier(FST(Y:C group#(A->C->C))))
                        ((P:B->C->A) x)`;
                 `group_carrier(FST(X:B group#(A->B->B)))`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let MODULE_PAIRING_PERFECT = prove
 (`!r (X:B group#(A->B->B)) (Y:C group#(A->C->C)) (P:B->C->A).
     field r /\ FINITE(ring_carrier r) /\ module r X /\ module r Y /\
     FINITE(group_carrier(FST X)) /\ FINITE(group_carrier(FST Y)) /\
     (!y. y IN group_carrier(FST Y)
          ==> module_homomorphism r (X,ring_module r) (\x. P x y)) /\
     (!x. x IN group_carrier(FST X)
          ==> module_homomorphism r (Y,ring_module r) (P x)) /\
     (!x. x IN group_carrier(FST X) /\
          (!y. y IN group_carrier(FST Y) ==> P x y = ring_0 r)
          ==> x = group_id(FST X)) /\
     (!y. y IN group_carrier(FST Y) /\
          (!x. x IN group_carrier(FST X) ==> P x y = ring_0 r)
          ==> y = group_id(FST Y))
     ==> module_isomorphism r (X,dual_module r Y)
           (\x. RESTRICTION (group_carrier(FST Y)) (P x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
    (X:B group#(A->B->B),dual_module r (Y:C group#(A->C->C)))
      (\x. RESTRICTION (group_carrier(FST Y)) ((P:B->C->A) x)) /\
    module_homomorphism r (Y,dual_module r X)
      (\y. RESTRICTION (group_carrier(FST X)) (\x. P x y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `X:B group#(A->B->B)`; `Y:C group#(A->C->C)`;
                     `P:B->C->A`] MODULE_HOMOMORPHISM_INTO_DUAL_MODULE) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`; `X:B group#(A->B->B)`;
                     `\(y:C) (x:B). (P:B->C->A) x y`]
        MODULE_HOMOMORPHISM_INTO_DUAL_MODULE) THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism
    (FST(X:B group#(A->B->B)),FST(dual_module r (Y:C group#(A->C->C))))
      (\x. RESTRICTION (group_carrier(FST Y)) ((P:B->C->A) x)) /\
    group_monomorphism (FST Y,FST(dual_module r X))
      (\y. RESTRICTION (group_carrier(FST X)) (\x. P x y))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`] DUAL_MODULE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `y:C` o check
                    (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION"
         with _ -> false))) THEN
      ASM_SIMP_TAC[RESTRICTION];
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
      X_GEN_TAC `y:C` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `X:B group#(A->B->B)`] DUAL_MODULE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check
                    (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION"
         with _ -> false))) THEN
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o GEN_REWRITE_RULE I
                       [group_monomorphism] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
           "group_monomorphism" with _ -> false))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `X:B group#(A->B->B)`] CARD_DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`] CARD_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\x. RESTRICTION (group_carrier(FST(Y:C group#(A->C->C))))
           ((P:B->C->A) x))
          (group_carrier(FST(X:B group#(A->B->B)))) SUBSET
    group_carrier(FST(dual_module r Y)) /\
    IMAGE (\y. RESTRICTION (group_carrier(FST X)) (\x. P x y))
          (group_carrier(FST Y)) SUBSET
    group_carrier(FST(dual_module r X))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN;
                  GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. RESTRICTION (group_carrier(FST(X:B group#(A->B->B))))
                        (\x. (P:B->C->A) x y)`;
                 `group_carrier(FST(Y:C group#(A->C->C)))`] CARD_IMAGE_INJ) THEN
  MP_TAC(ISPECL [`\x. RESTRICTION (group_carrier(FST(Y:C group#(A->C->C))))
                        ((P:B->C->A) x)`;
                 `group_carrier(FST(X:B group#(A->B->B)))`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`IMAGE
                  (\x. RESTRICTION (group_carrier(FST(Y:C group#(A->C->C))))
                        ((P:B->C->A) x))
                          (group_carrier(FST(X:B group#(A->B->B))))`;
                 `group_carrier(FST(dual_module r (Y:C group#(A->C->C))))`]
                   CARD_SUBSET) THEN
  MP_TAC(ISPECL [`IMAGE
                  (\y. RESTRICTION (group_carrier(FST(X:B group#(A->B->B))))
                        (\x. (P:B->C->A) x y))
                          (group_carrier(FST(Y:C group#(A->C->C))))`;
                 `group_carrier(FST(dual_module r (X:B group#(A->B->B))))`]
                   CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let MODULE_PAIRING_PERFECT_CARD = prove
 (`!r (X:B group#(A->B->B)) (Y:C group#(A->C->C)) (P:B->C->A).
     field r /\ FINITE(ring_carrier r) /\ module r X /\ module r Y /\
     FINITE(group_carrier(FST X)) /\ FINITE(group_carrier(FST Y)) /\
     CARD(group_carrier(FST X)) = CARD(group_carrier(FST Y)) /\
     (!y. y IN group_carrier(FST Y)
          ==> module_homomorphism r (X,ring_module r) (\x. P x y)) /\
     (!x. x IN group_carrier(FST X)
          ==> module_homomorphism r (Y,ring_module r) (P x)) /\
     (!y. y IN group_carrier(FST Y) /\
          (!x. x IN group_carrier(FST X) ==> P x y = ring_0 r)
          ==> y = group_id(FST Y))
     ==> module_isomorphism r (X,dual_module r Y)
           (\x. RESTRICTION (group_carrier(FST Y)) (P x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`; `X:B group#(A->B->B)`;
                 `\(y:C) (x:B). (P:B->C->A) x y`]
    MODULE_PAIRING_RIGHT_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r (Y,dual_module r X)
      (\y:C. RESTRICTION (group_carrier(FST(X:B group#(A->B->B))))
                         (\x. (P:B->C->A) x y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`; `X:B group#(A->B->B)`;
                   `\(y:C) (x:B). (P:B->C->A) x y`]
      MODULE_HOMOMORPHISM_INTO_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `X:B group#(A->B->B)`] CARD_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_monomorphism (FST(Y:C group#(A->C->C)),FST(dual_module r X))
      (\y:C. RESTRICTION (group_carrier(FST(X:B group#(A->B->B))))
                         (\x. (P:B->C->A) x y))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> try ACCEPT_TAC(MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)
        with Failure _ -> NO_TAC);
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try fst(dest_var(fst(dest_forall(concl th)))) = "y" &&
          is_eq(snd(dest_imp(snd(dest_forall(concl th)))))
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B`) THEN
    ASM_SIMP_TAC[DUAL_MODULE; RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GSYM
                  GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  REWRITE_TAC[group_epimorphism] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> try ACCEPT_TAC(MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)
      with Failure _ -> NO_TAC);
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o check (fun th ->
        is_comb(concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) =
             "module_homomorphism" with Failure _ -> false) &&
        rand(rand(rator(concl th))) = `dual_module r (X:B group#(A->B->B))`))
    THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_monomorphism] o
    check (fun th -> is_comb(concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) =
           "group_monomorphism" with Failure _ -> false))) THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]);;

let MODULE_ISOMORPHISM_DUAL_PAIRING = prove
 (`!r (X:B group#(A->B->B)) (Y:C group#(A->C->C)) (P:B->C->A).
     module r X /\ module r Y /\
     module_isomorphism r (X,dual_module r Y)
       (\x. RESTRICTION (group_carrier(FST Y)) (P x))
     ==> (!x. x IN group_carrier(FST X) /\
              (!y. y IN group_carrier(FST Y) ==> P x y = ring_0 r)
              ==> x = group_id(FST X)) /\
         (!m. module_homomorphism r (Y,ring_module r) m
              ==> ?x. x IN group_carrier(FST X) /\
                      !y. y IN group_carrier(FST Y) ==> P x y = m y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Y:C group#(A->C->C)`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let v,b = dest_forall(concl th) in type_of v = `:B` &&
        (let w,c = dest_forall b in type_of w = `:B`) with _ -> false)) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
      (ASSUME `module_homomorphism r
               (X:B group#(A->B->B),dual_module r (Y:C group#(A->C->C)))
                 (\x. RESTRICTION (group_carrier(FST Y))
                  ((P:B->C->A) x))`)) THEN
    REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `m:C->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier(FST(Y:C group#(A->C->C)))) (m:C->A) IN
      group_carrier(FST(dual_module r Y))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN EXISTS_TAC `m:C->A` THEN
      ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
                  check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE" with _ ->
         false))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `y:C` o check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION"
         with _ -> false))) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN MESON_TAC[]]);;

let MODULE_PAIRING_LADDER_LEFT_ONTO = prove
 (`!r (X1:B1 group#(A->B1->B1)) (X2:B2 group#(A->B2->B2))
    (X3:B3 group#(A->B3->B3)) (Y1:C1 group#(A->C1->C1))
    (Y2:C2 group#(A->C2->C2)) (Y3:C3 group#(A->C3->C3))
    u v u' v' (P1:B1->C1->A) (P2:B2->C2->A) (P3:B3->C3->A).
        module_homomorphism r (X1,X2) u /\ module_homomorphism r (X2,X3) v /\
        module_homomorphism r (Y3,Y2) v' /\ module_homomorphism r (Y2,Y1) u' /\
        (!x. x IN group_carrier(FST X2) /\ v x = group_id(FST X3)
             ==> ?x1. x1 IN group_carrier(FST X1) /\ u x1 = x) /\
        (!y. y IN group_carrier(FST Y1)
             ==> ?y2. y2 IN group_carrier(FST Y2) /\ u' y2 = y) /\
        (!x1 y2. x1 IN group_carrier(FST X1) /\ y2 IN group_carrier(FST Y2)
                 ==> P2 (u x1) y2 = P1 x1 (u' y2)) /\
        (!x2 y3. x2 IN group_carrier(FST X2) /\ y3 IN group_carrier(FST Y3)
                 ==> P2 x2 (v' y3) = P3 (v x2) y3) /\
        (!x3. x3 IN group_carrier(FST X3) /\
              (!y3. y3 IN group_carrier(FST Y3) ==> P3 x3 y3 = ring_0 r)
              ==> x3 = group_id(FST X3)) /\
        (!x1. x1 IN group_carrier(FST X1) /\
              (!y1. y1 IN group_carrier(FST Y1) ==> P1 x1 y1 = ring_0 r)
              ==> x1 = group_id(FST X1))
        ==> !x2. x2 IN group_carrier(FST X2) /\
                 (!y2. y2 IN group_carrier(FST Y2) ==> P2 x2 y2 = ring_0 r)
                 ==> x2 = group_id(FST X2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x2:B2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B2->B3) x2 = group_id(FST(X3:B3 group#(A->B3->B3)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let v,b = dest_forall(concl th) in type_of v = `:B3` with _ ->
        false)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
       (ASSUME `module_homomorphism r
                (X2:B2 group#(A->B2->B2),X3:B3 group#(A->B3->B3))
                (v:B2->B3)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y3:C3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `(x2:B2) IN group_carrier(FST(X2:B2 group#(A->B2->B2)))`)
            (ASSUME `(y3:C3) IN
                     group_carrier(FST(Y3:C3 group#(A->C3->C3)))`)))]) o
      check (fun th -> try let v,b = dest_forall(concl th) in type_of
             v = `:B2` &&
        (let w,c = dest_forall b in type_of w = `:C3`) with _ -> false)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
       (ASSUME `module_homomorphism r
                (Y3:C3 group#(A->C3->C3),Y2:C2 group#(A->C2->C2))
                (v':C3->C2)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x2:B2` o check (fun th ->
    try let v,b = dest_forall(concl th) in type_of v = `:B2` && is_imp b &&
      is_exists(rand b) with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x1:B1` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `x1 = group_id(FST(X1:B1 group#(A->B1->B1)))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let v,b = dest_forall(concl th) in type_of v = `:B1` with _ ->
        false)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y1:C1` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y1:C1` o check (fun th ->
      try let v,b = dest_forall(concl th) in type_of v = `:C1` && is_imp b &&
        is_exists(rand b) with _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y2:C2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `(x1:B1) IN group_carrier(FST(X1:B1 group#(A->B1->B1)))`)
            (ASSUME `(y2:C2) IN
                     group_carrier(FST(Y2:C2 group#(A->C2->C2)))`)))]) o
      check (fun th -> try let v,b = dest_forall(concl th) in type_of
             v = `:B1` &&
        (let w,c = dest_forall b in type_of w = `:C2`) with _ -> false)) THEN
    ASM_SIMP_TAC[];
    UNDISCH_TAC `(u:B1->B2) x1 = x2` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
       (ASSUME `module_homomorphism r
                (X1:B1 group#(A->B1->B1),X2:B2 group#(A->B2->B2))
                (u:B1->B2)`)) THEN
    SIMP_TAC[group_homomorphism]]);;

let MODULE_PAIRING_LADDER_LEFT = prove
 (`!r (X0:B0 group#(A->B0->B0)) (X1:B1 group#(A->B1->B1))
    (X2:B2 group#(A->B2->B2)) (X3:B3 group#(A->B3->B3))
    (Y1:C1 group#(A->C1->C1)) (Y2:C2 group#(A->C2->C2))
    (Y3:C3 group#(A->C3->C3)) (Y4:C4 group#(A->C4->C4))
    d u v v' u' d' (P1:B1->C1->A) (P2:B2->C2->A) (P3:B3->C3->A)
    (Q:B0->C4->A) s.
        field r /\ module r X0 /\ module r X1 /\ module r Y1 /\ module r Y4 /\
        finitely_generated_module r Y4 /\
        module_homomorphism r (X0,X1) d /\
        module_homomorphism r (X1,X2) u /\ module_homomorphism r (X2,X3) v /\
        module_homomorphism r (Y3,Y2) v' /\ module_homomorphism r (Y2,Y1) u' /\
        module_homomorphism r (Y1,Y4) d' /\
        (!x. x IN group_carrier(FST X2) /\ v x = group_id(FST X3)
             ==> ?x1. x1 IN group_carrier(FST X1) /\ u x1 = x) /\
        (!y. y IN group_carrier(FST Y1) /\ d' y = group_id(FST Y4)
             ==> ?y2. y2 IN group_carrier(FST Y2) /\ u' y2 = y) /\
        (!x0. x0 IN group_carrier(FST X0) ==> u(d x0) = group_id(FST X2)) /\
        (!y. y IN group_carrier(FST Y1)
             ==> module_homomorphism r (X1,ring_module r) (\x. P1 x y)) /\
        (!x. x IN group_carrier(FST X1)
             ==> module_homomorphism r (Y1,ring_module r) (P1 x)) /\
        (!y. y IN group_carrier(FST Y4)
             ==> module_homomorphism r (X0,ring_module r) (\x. Q x y)) /\
        (!x1 y2. x1 IN group_carrier(FST X1) /\ y2 IN group_carrier(FST Y2)
                 ==> P2 (u x1) y2 = P1 x1 (u' y2)) /\
        (!x2 y3. x2 IN group_carrier(FST X2) /\ y3 IN group_carrier(FST Y3)
                 ==> P2 x2 (v' y3) = P3 (v x2) y3) /\
        s IN ring_carrier r /\ ~(s = ring_0 r) /\
        (!x0 y1. x0 IN group_carrier(FST X0) /\ y1 IN group_carrier(FST Y1)
                 ==> P1 (d x0) y1 = ring_mul r s (Q x0 (d' y1))) /\
        (!x3. x3 IN group_carrier(FST X3) /\
              (!y3. y3 IN group_carrier(FST Y3) ==> P3 x3 y3 = ring_0 r)
              ==> x3 = group_id(FST X3)) /\
        (!x1. x1 IN group_carrier(FST X1) /\
              (!y1. y1 IN group_carrier(FST Y1) ==> P1 x1 y1 = ring_0 r)
              ==> x1 = group_id(FST X1)) /\
        (!m. module_homomorphism r (Y4,ring_module r) m
             ==> ?x0. x0 IN group_carrier(FST X0) /\
                      !y4. y4 IN group_carrier(FST Y4) ==> Q x0 y4 = m y4)
        ==> !x2. x2 IN group_carrier(FST X2) /\
                 (!y2. y2 IN group_carrier(FST Y2) ==> P2 x2 y2 = ring_0 r)
                 ==> x2 = group_id(FST X2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x2:B2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B2->B3) x2 = group_id(FST(X3:B3 group#(A->B3->B3)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let v,b = dest_forall(concl th) in type_of v = `:B3` with _ ->
        false)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
       (ASSUME `module_homomorphism r
                (X2:B2 group#(A->B2->B2),X3:B3 group#(A->B3->B3))
                (v:B2->B3)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y3:C3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `(x2:B2) IN group_carrier(FST(X2:B2 group#(A->B2->B2)))`)
            (ASSUME `(y3:C3) IN
                     group_carrier(FST(Y3:C3 group#(A->C3->C3)))`)))]) o
      check (fun th -> try let v,b = dest_forall(concl th) in type_of
             v = `:B2` &&
        (let w,c = dest_forall b in type_of w = `:C3`) with _ -> false)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
       (ASSUME `module_homomorphism r
                (Y3:C3 group#(A->C3->C3),Y2:C2 group#(A->C2->C2))
                (v':C3->C2)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x2:B2` o check (fun th ->
    try let v,b = dest_forall(concl th) in type_of v = `:B2` && is_imp b &&
      is_exists(rand b) with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x1:B1` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `Y1:C1 group#(A->C1->C1)`;
                 `Y4:C4 group#(A->C4->C4)`;
                 `d':C1->C4`; `(P1:B1->C1->A) x1`]
    MODULE_HOMOMORPHISM_FACTOR_THROUGH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `y:C1` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:C1` o check (fun th ->
      try let v,b = dest_forall(concl th) in type_of v = `:C1` && is_imp b &&
        is_exists(rand b) with _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y2:C2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
                  (fun th -> concl th = `(u':C2->C1) y2 = y`)) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `(x1:B1) IN group_carrier(FST(X1:B1 group#(A->B1->B1)))`)
            (ASSUME `(y2:C2) IN
                     group_carrier(FST(Y2:C2 group#(A->C2->C2)))`)))]) o
      check (fun th -> try let v,b = dest_forall(concl th) in type_of
             v = `:B1` &&
        (let w,c = dest_forall b in type_of w = `:C2`) with _ -> false)) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `m:C4->A` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:C4->A` o check (fun th ->
    try let v,b = dest_forall(concl th) in type_of v = `:C4->A` with _ ->
      false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x0:B0` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `x0' = SND(X0:B0 group#(A->B0->B0))
              (ring_inv (r:A ring) s) x0` THEN
  SUBGOAL_THEN `(x0':B0) IN group_carrier(FST(X0:B0 group#(A->B0->B0))) /\
                ring_inv (r:A ring) s IN ring_carrier r /\
                ring_mul r s (ring_inv r s) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "x0'" THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN
        (ASSUME `module r (X0:B0 group#(A->B0->B0))`)) THEN
      ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:B0->B1) x0' IN group_carrier(FST(X1:B1 group#(A->B1->B1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
      (ASSUME `module_homomorphism r
               (X0:B0 group#(A->B0->B0),X1:B1 group#(A->B1->B1))
               (d:B0->B1)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x1 = (d:B0->B1) x0'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`FST(X1:B1 group#(A->B1->B1))`; `x1:B1`; `(d:B0->B1) x0'`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let v,b = dest_forall(concl th) in type_of v = `:B1` &&
        is_imp b && is_eq(rand b) with _ -> false)) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN X_GEN_TAC `y1:C1` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d':C1->C4) y1 IN group_carrier(FST(Y4:C4 group#(A->C4->C4)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
        (ASSUME `module_homomorphism r
                 (Y1:C1 group#(A->C1->C1),Y4:C4 group#(A->C4->C4))
                 (d':C1->C4)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`FST(X1:B1 group#(A->B1->B1))`;
                   `ring_additive_group(r:A ring)`;
                   `\x. (P1:B1->C1->A) x y1`] GROUP_HOMOMORPHISM_DIV) THEN
    ANTS_TAC THENL
     [MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
        (MP (SPEC `y1:C1`
             (ASSUME `!y. y IN group_carrier(FST(Y1:C1 group#(A->C1->C1)))
             ==> module_homomorphism r (X1:B1 group#(A->B1->B1),ring_module r)
                   (\x. (P1:B1->C1->A) x y)`))
            (ASSUME `(y1:C1) IN
                     group_carrier(FST(Y1:C1 group#(A->C1->C1)))`))) THEN
      REWRITE_TAC[ring_module];
      DISCH_THEN(MP_TAC o SPECL [`x1:B1`; `(d:B0->B1) x0'`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_div; RING_ADDITIVE_GROUP] THEN
    (SUBGOAL_THEN `(P1:B1->C1->A) ((d:B0->B1) x0') y1 = P1 x1 y1`
     SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(MP (SPEC `(d':C1->C4) y1` (ASSUME
      `!y. y IN group_carrier(FST(Y4:C4 group#(A->C4->C4)))
           ==> module_homomorphism r (X0:B0 group#(A->B0->B0),ring_module r)
                 (\x. (Q:B0->C4->A) x y)`))
      (ASSUME `(d':C1->C4) y1 IN
               group_carrier(FST(Y4:C4 group#(A->C4->C4)))`)) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ring_module; SND] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv r (s:A)`; `x0:B0`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(m:C4->A) ((d':C1->C4) y1) IN ring_carrier r` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
        (ASSUME `module_homomorphism r (Y4:C4 group#(A->C4->C4),ring_module r)
                 (m:C4->A)`)) THEN
      REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LID];
    ALL_TAC]) THEN
    (MATCH_MP_TAC RING_ADD_RNEG THEN
  MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
    (MP (SPEC `x1:B1` (ASSUME
      `!x. x IN group_carrier(FST(X1:B1 group#(A->B1->B1)))
           ==> module_homomorphism r (Y1:C1 group#(A->C1->C1),ring_module r)
                 ((P1:B1->C1->A) x)`))
      (ASSUME `(x1:B1) IN group_carrier(FST(X1:B1 group#(A->B1->B1)))`))) THEN
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  UNDISCH_TAC `(u:B1->B2) x1 = x2` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]);;

let DUAL_MODULE_SHORT_EXACT = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    u v.
        field r /\ module r M1 /\ module r M2 /\ module r M3 /\
        finitely_generated_module r M2 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> short_exact_module_sequence r
             (dual_module r M3,dual_module r M2,dual_module r M1)
             (dual_module_map M2 v,dual_module_map M1 u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN;
              MODULE_MONOMORPHISM_GEN; MODULE_EPIMORPHISM_GEN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      (dual_module r (M3:D group#(A->D->D)),
       dual_module r (M2:C group#(A->C->C)))
      (dual_module_map M2 (v:C->D)) /\
    module_homomorphism r (dual_module r M2,dual_module r M1)
      (dual_module_map M1 (u:B->C))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DUAL_MODULE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
    (!x. x IN group_carrier(FST M2)
         ==> (v:C->D) x IN group_carrier(FST(M3:D group#(A->D->D)))) /\
    (!x. x IN group_carrier(FST M1)
         ==> v(u x) = group_id(FST M3)) /\
    (!y. y IN group_carrier(FST M2) /\ v y = group_id(FST M3)
         ==> ?x. x IN group_carrier(FST M1) /\ u x = y)`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "group_image" ||
      (name_of(fst(strip_comb(concl th))) = "=" &&
       can (find_term (fun t -> try fst(dest_const t) = "group_image"
                                with Failure _ -> false)) (concl th))))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o check (fun th ->
        name_of(fst(strip_comb(concl th))) = "module_homomorphism" &&
        not(can (find_term (fun t -> try fst(dest_const t) = "dual_module"
                                     with Failure _ -> false))
                                       (concl th))))) THEN
    REWRITE_TAC[group_homomorphism; group_image; group_kernel; SUBSET;
                FORALL_IN_IMAGE; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:D->A`; `f':D->A`] THEN
  ASM_SIMP_TAC[IN_DUAL_MODULE] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(M3:D group#(A->D->D)))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:D` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?x. x IN group_carrier(FST(M2:C group#(A->C->C))) /\ (v:C->D) x = y`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `IMAGE (v:C->D)`)) (concl th))) THEN
    UNDISCH_TAC `(y:D) IN group_carrier(FST(M3:D group#(A->D->D)))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:C` o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "dual_module_map"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[dual_module_map; RESTRICTION];
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
  X_GEN_TAC `g:C->A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:D->A`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> can
               (find_term ((=) `dual_module_map
                                (M2:C group#(A->C->C)) (v:C->D)`))
                           (concl th))) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `(f:D->A) (group_id(FST(M3:D group#(A->D->D)))) = ring_0 r`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `M3:D group#(A->D->D)`; `f:D->A`]
          IN_DUAL_MODULE_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP
          MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
        SIMP_TAC[group_homomorphism; ring_module; RING_ADDITIVE_GROUP];
        ALL_TAC] THEN
      ASM_SIMP_TAC[DUAL_MODULE; dual_module_map; RESTRICTION_EXTENSION;
                   RESTRICTION]];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`;
                   `M3:D group#(A->D->D)`; `v:C->D`; `g:C->A`]
      MODULE_HOMOMORPHISM_FACTOR_THROUGH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`;
                       `M3:D group#(A->D->D)`; `v:C->D`]
          FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
        ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN];
        MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:C` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:C` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "?" with
                                     Failure _ -> false)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
          (SUBST1_TAC o SYM))) THEN
        FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (fun th ->
          is_eq(concl th) &&
          can (find_term ((=)
                          `dual_module_map (M1:B group#(A->B->B)) (u:B->C)`))
            (concl th))) THEN
        ASM_SIMP_TAC[DUAL_MODULE; dual_module_map; RESTRICTION]];
      DISCH_THEN(X_CHOOSE_THEN `m:D->A` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier(FST(M3:D group#(A->D->D)))) (m:D->A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(FST(M2:C group#(A->C->C)))` THEN
      REWRITE_TAC[dual_module_map; RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(g:C->A) IN group_carrier(FST(dual_module r
          (M2:C group#(A->C->C))))` THEN
        ASM_SIMP_TAC[IN_DUAL_MODULE];
        ASM_SIMP_TAC[RESTRICTION]];
      ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                   MODULE_HOMOMORPHISM_RESTRICTION_GEN]]];
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> can (find_term ((=)
        `dual_module_map (M1:B group#(A->B->B)) (u:B->C)`)) (concl th))) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `h:B->A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  ABBREV_TAC
   `U = IMAGE (u:B->C) (group_carrier(FST(M1:B group#(A->B->B))))` THEN
  ABBREV_TAC
   `m0 = \y:C. (h:B->A) (@x. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
                            (u:B->C) x = y)` THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
        ==> (m0:C->A) ((u:B->C) x) = h x`
  (LABEL_TAC "m0u") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "m0" THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (M2:C group#(A->C->C)) U` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `M1:B group#(A->B->B)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M1:B group#(A->B->B))`;
                   `SND(M1:B group#(A->B->B))`] SUBMODULE_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `group_carrier(subgroup_generated (FST(M2:C group#(A->C->C))) U) = U /\
    group_mul(subgroup_generated (FST(M2:C group#(A->C->C))) U) =
    group_mul (FST M2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      UNDISCH_TAC `submodule r (M2:C group#(A->C->C)) U` THEN
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
      MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      REWRITE_TAC[SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
           y IN group_carrier(FST M1)
           ==> group_mul (FST(M2:C group#(A->C->C))) ((u:B->C) x) (u y) =
               u(group_mul (FST M1) x y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M1)
           ==> SND M2 a (u x) = u(SND M1 a x))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      concl th = `module_homomorphism r (M1:B group#(A->B->B),
                                          M2:C group#(A->C->C)) (u:B->C)`)) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MATCH_MP IN_DUAL_MODULE (ASSUME
    `module (r:A ring) (M1:B group#(A->B->B))`)] o check (fun th ->
      concl th = `(h:B->A) IN group_carrier(FST(dual_module r
                    (M1:B group#(A->B->B))))`)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`; `U:C->bool`; `m0:C->A`]
    MODULE_HOMOMORPHISM_EXTEND_FROM_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; ring_module;
                RING_ADDITIVE_GROUP; FST; SND] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SYM(ASSUME `IMAGE (u:B->C)
      (group_carrier(FST(M1:B group#(A->B->B)))) = U`)] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; MATCH_MP MODULE_SMUL_GEN (ASSUME
      `module (r:A ring) (M1:B group#(A->B->B))`)];
    DISCH_THEN(X_CHOOSE_THEN `m:C->A` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC
   `RESTRICTION (group_carrier(FST(M2:C group#(A->C->C)))) (m:C->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(M1:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[dual_module_map; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(u:B->C) x IN U` ASSUME_TAC THENL
     [REWRITE_TAC[SYM(ASSUME `IMAGE (u:B->C)
        (group_carrier(FST(M1:B group#(A->B->B)))) = U`)] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION_GEN]]]);;

(* ------------------------------------------------------------------------- *)
(* Twisted duals. For a G-map u : M -> N, the transpose dual_module_map M u  *)
(* is a G-map between the duals with the actions hom_module_action twisted   *)
(* by any action on the coefficients                                         *)
(* (GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP). For a character chi : G ->   *)
(* k^x the twisted dual is a G-module (GROUP_MODULE_DUAL_TWIST), discrete    *)
(* when M is finite and discrete and the kernel of chi is open               *)
(* (DISCRETE_GROUP_MODULE_DUAL_TWIST), and dual_module_eval is a             *)
(* G-isomorphism of M with its twisted double dual over a field              *)
(* (DUAL_TWIST_DUAL_MODULE_EVAL).                                            *)
(*                                                                           *)
(* Pairings into cohomology. Evaluation (\m f. f m) pairs M with its dual    *)
(* module twisted by any action on ring_module r                             *)
(* (GROUP_MODULE_PAIRING_DUAL_EVAL). For invf linear on H^(p+q)(P), x |->    *)
(* RESTRICTION H^q(N) (\y. invf(x u y)) is r-linear into dual_module r       *)
(* H^q(N) (GROUP_CONTINUOUS_CUP_PRODUCT_DUAL), with values functionals of    *)
(* H^q(N) (GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL).                         *)
(* Also: the dual of a finite discrete module is discrete for any discrete   *)
(* r(1) (DISCRETE_GROUP_MODULE_DUAL_MODULE); for r(1) trivial on G its dual  *)
(* is trivial, of size |r|, with the evaluation pairing                      *)
(* (DISCRETE_GROUP_MODULE_DUAL_TRIVIAL_TWIST). For a profinite G acting      *)
(* trivially on r, every nonzero y in H^1(G,dual r) has a representative yt, *)
(* an F_p-linear lam : r -> Z/p and g0 such that chi(g) = lam(yt(g)(1)) is a *)
(* homomorphism G -> Z/p with open kernel and chi(g0) = 1                    *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_DUAL_TRIVIAL_CHARACTER, by                 *)
(* MODULE_FUNCTIONAL_NONZERO).                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B)
    (act':K->C->C) (acta:K->A->A) u.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u
        ==> group_module_homomorphism r G (dual_module r N,dual_module r M)
             (hom_module_action G N act' acta,hom_module_action G M act acta)
             (dual_module_map M u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B)) /\ module r
                (N:C group#(A->C->C))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_module_homomorphism] o
    check (fun th -> name_of(fst(strip_comb(concl th))) =
                     "group_module_homomorphism")) THEN
  REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC DUAL_MODULE_MAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))) /\
    (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
           ==> (act:K->B->B) g x IN group_carrier(FST M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        MATCH_MP GROUP_MODULE_ACTION o check (fun th -> concl th =
          `group_module r (G:K group) (M:B group#(A->B->B)) act`))];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `f:C->A`] THEN STRIP_TAC THEN
  REWRITE_TAC[dual_module_map; hom_module_action; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV]);;

let DISCRETE_GROUP_MODULE_DUAL_TWIST = prove
 (`!k (G:H group) (top:H topology) (M:X group#(K->X->X)) (act:H->X->X)
    (chi:H->K).
        topological_group G top /\ discrete_group_module k G top M act /\
        FINITE(group_carrier(FST M)) /\
        group_homomorphism(G,unit_group k) chi /\
        open_in top {g | g IN group_carrier G /\ chi g = ring_1 k}
        ==> discrete_group_module k G top (dual_module k M)
              (hom_module_action G M act (\g. ring_mul k (chi g)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[discrete_group_module] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_DUAL_TWIST THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  X_GEN_TAC `f:X->K` THEN DISCH_TAC THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`G:H group`;
    `INTERS {group_stabilizer G (act:H->X->X) x | x |
             x IN group_carrier(FST(M:X group#(K->X->X)))}
     INTER {g | g IN group_carrier G /\ (chi:H->K) g = ring_1 k}`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:H->X->X`)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `group_carrier(FST(dual_module k (M:X group#(K->X->X))))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module] o check (fun th ->
      is_comb(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "hom_module_action")) (concl th) &&
      not(is_forall(concl th)))) THEN
    SIMP_TAC[];
    MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_INTERS THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
                 GROUP_CARRIER_NONEMPTY];
    REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_GSPEC; IN_ELIM_THM;
                group_stabilizer; GROUP_ID] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
    SIMP_TAC[group_homomorphism; UNIT_GROUP];
    REWRITE_TAC[SUBSET; IN_INTER; IN_INTERS; FORALL_IN_GSPEC; IN_ELIM_THM;
                group_stabilizer] THEN
    X_GEN_TAC `g:H` THEN STRIP_TAC THEN ASM_REWRITE_TAC[hom_module_action] THEN
    MP_TAC(ISPECL [`k:K ring`; `M:X group#(K->X->X)`; `f:X->K`]
      IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier(FST(M:X group#(K->X->X)))) (f:X->K)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:H->X->X) (group_inv G g) x = x` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`G:H group`; `group_carrier(FST(M:X group#(K->X->X)))`;
                     `act:H->X->X`; `x:X`] SUBGROUP_OF_GROUP_STABILIZER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `group_module k G (M:X group#(K->X->X)) (act:H->X->X)` THEN
        SIMP_TAC[group_module];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `g:H` o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] IN_SUBGROUP_INV)) THEN
      ASM_SIMP_TAC[group_stabilizer; IN_ELIM_THM];
      ASM_SIMP_TAC[RING_MUL_LID]]]);;

let DUAL_TWIST_DUAL_MODULE_EVAL = prove
 (`!k (G:H group) (M:X group#(K->X->X)) (act:H->X->X) (chi:H->K).
        field k /\ group_module k G M act /\ finitely_generated_module k M /\
        group_homomorphism(G,unit_group k) chi
        ==> group_module_homomorphism k G
              (M,dual_module k (dual_module k M))
              (act,hom_module_action G (dual_module k M)
                     (hom_module_action G M act (\g. ring_mul k (chi g)))
                     (\g. ring_mul k (chi g)))
              (dual_module_eval k M) /\
            module_isomorphism k (M,dual_module k (dual_module k M))
              (dual_module_eval k M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:H group`; `M:X group#(K->X->X)`;
                 `act:H->X->X`; `chi:H->K`] GROUP_MODULE_DUAL_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "hom_module_action")) (concl th))) THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  MATCH_MP_TAC(TAUT `(p /\ r) /\ q ==> (p /\ q) /\ r`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DUAL_MODULE_EVAL THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `finitely_generated_module k (M:X group#(K->X->X))` THEN
      UNDISCH_TAC `module k (M:X group#(K->X->X))` THEN
      SPEC_TAC(`M:X group#(K->X->X)`,`M:X group#(K->X->X)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`V:X group`; `e:K->X->X`] THEN
      REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `V:X group`; `e:K->X->X`]
        FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:X->bool` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_EVAL THEN
      EXISTS_TAC `b:X->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:H`; `x:X`] THEN STRIP_TAC THEN
  REWRITE_TAC[dual_module_eval; hom_module_action] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `f:X->K` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `hom_module_action G (M:X group#(K->X->X)) (act:H->X->X)
      (\g. ring_mul k ((chi:H->K) g)) (group_inv G g) f IN
    group_carrier(FST(dual_module k M))`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[hom_module_action] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[GROUP_INV_INV] THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN
  MP_TAC(ISPECL [`k:K ring`; `M:X group#(K->X->X)`; `f:X->K`]
    IN_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(f:X->K) ((act:H->X->X) g x) IN ring_carrier k /\
                (chi:H->K) g IN ring_carrier k /\ ring_unit k (chi g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_LID]);;

let DISCRETE_GROUP_MODULE_DUAL_MODULE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (actp:K->A->A).
        topological_group G top /\ discrete_group_module r G top M act /\
        FINITE(group_carrier(FST M)) /\ FINITE(ring_carrier r) /\
        discrete_group_module r G top (ring_module r) actp
        ==> discrete_group_module r G top (dual_module r M)
              (hom_module_action G M act actp)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DUAL_MODULE_GEN] THEN
  MATCH_MP_TAC DISCRETE_GROUP_MODULE_HOM_MODULE THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_MESON_TAC[discrete_group_module];
    ASM_MESON_TAC[discrete_group_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    OPEN_IN_DISCRETE_GROUP_MODULE_KERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `ring_module(r:A ring)`; `actp:K->A->A`]
    OPEN_IN_DISCRETE_GROUP_MODULE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP OPEN_IN_INTER o ONCE_REWRITE_RULE[CONJ_SYM]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN MESON_TAC[]);;

let DISCRETE_GROUP_MODULE_DUAL_TRIVIAL_TWIST = prove
 (`!r G (top:K topology) (actp:K->A->A).
        field r /\ FINITE(ring_carrier r) /\ topological_group G top /\
        discrete_group_module r G top (ring_module r) actp /\
        (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a)
        ==> discrete_group_module r G top (dual_module r (ring_module r))
              (hom_module_action G (ring_module r) actp actp) /\
            (!g y. g IN group_carrier G /\
                   y IN group_carrier(FST(dual_module r (ring_module r)))
                   ==> hom_module_action G (ring_module r) actp actp g y = y) /\
            FINITE(group_carrier(FST(dual_module r (ring_module r)))) /\
            CARD(group_carrier(FST(dual_module r (ring_module r)))) =
            CARD(ring_carrier r) /\
            group_module_pairing r G
             (ring_module r,dual_module r (ring_module r),ring_module r)
             (actp,hom_module_action G (ring_module r) actp actp,actp)
             (\m f. f m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`] CARD_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ring_module] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\
          y IN group_carrier(FST(dual_module r (ring_module(r:A ring))))
          ==> hom_module_action G (ring_module r) (actp:K->A->A) actp g y = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `y:A->A`] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`; `y:A->A`]
      IN_DUAL_MODULE) THEN
    REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN
    STRIP_TAC THEN
    REWRITE_TAC[hom_module_action; ring_module; RING_ADDITIVE_GROUP; FST] THEN
    UNDISCH_TAC `(y:A->A) IN EXTENSIONAL (ring_carrier r)` THEN
    REWRITE_TAC[IN_EXTENSIONAL; FUN_EQ_THM; RESTRICTION] THEN
    DISCH_TAC THEN X_GEN_TAC `b:A` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_module r G (dual_module r (ring_module(r:A ring)))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp)`
  ASSUME_TAC THENL
   [REWRITE_TAC[DUAL_MODULE_GEN] THEN
    MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[discrete_group_module] THEN
    X_GEN_TAC `y:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_stabilizer G (hom_module_action G (ring_module r)
                    (actp:K->A->A) actp) (y:A->A) = group_carrier G`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_stabilizer; EXTENSION; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT1 o
        GEN_REWRITE_RULE I [topological_group] o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "topological_group"
        with Failure _ -> false)) THEN
      REWRITE_TAC[OPEN_IN_TOPSPACE]];
    MATCH_MP_TAC GROUP_MODULE_PAIRING_DUAL_EVAL THEN ASM_REWRITE_TAC[]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_DUAL_TRIVIAL_CHARACTER = prove
 (`!G (top:K topology) p (r:A ring) actp y.
     profinite_group G top /\ prime p /\ field r /\ FINITE(ring_carrier r) /\
     ring_char r = p /\
     discrete_group_module r G top (ring_module r) actp /\
     (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a) /\
     y IN group_carrier(FST(group_continuous_cohomology G top
            (dual_module r (ring_module r))
            (hom_module_action G (ring_module r) actp actp) 1)) /\
     ~(y = group_id(FST(group_continuous_cohomology G top
            (dual_module r (ring_module r))
            (hom_module_action G (ring_module r) actp actp) 1)))
     ==> ?yt lam g0.
           yt IN group_continuous_cocycles G top
                   (dual_module r (ring_module r))
                   (hom_module_action G (ring_module r) actp actp) 1 /\
           y = right_coset
                (subgroup_generated
                  (FST(group_cochains G (dual_module r (ring_module r)) 1))
                  (group_continuous_cocycles G top
                     (dual_module r (ring_module r))
                     (hom_module_action G (ring_module r) actp actp) 1))
                (group_continuous_coboundaries G top
                   (dual_module r (ring_module r))
                   (hom_module_action G (ring_module r) actp actp) 1) yt /\
           (!a. a IN ring_carrier r
                ==> lam a IN ring_carrier(integer_mod_ring p)) /\
           (!a b. a IN ring_carrier r /\ b IN ring_carrier r
                  ==> lam(ring_add r a b) = (lam a + lam b) rem &p) /\
           (!k a. k IN ring_carrier(integer_mod_ring p) /\
                  a IN ring_carrier r
                  ==> lam(ring_mul r (ring_of_int r k) a) =
                    (k * lam a) rem &p) /\
           g0 IN group_carrier G /\
           group_homomorphism(G,integer_mod_group p)
             (\g. lam(yt (\i:num. g) (ring_1 r))) /\
           lam(yt (\i:num. g0) (ring_1 r)) = &1 /\
           open_in top (group_kernel(G,integer_mod_group p)
             (\g. lam(yt (\i:num. g) (ring_1 r))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:K topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module (r:A ring) G (top:K topology)
      (dual_module r (ring_module r))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN
    ASM_REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[GSYM ring_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module (r:A ring) (G:K group) (dual_module r (ring_module r))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `discrete_group_module (r:A ring) G (top:K topology)
        (dual_module r (ring_module r))
        (hom_module_action G (ring_module r) (actp:K->A->A) actp)` THEN
    SIMP_TAC[discrete_group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g f. g IN group_carrier (G:K group) /\
          f IN group_carrier(FST(dual_module (r:A ring) (ring_module r)))
          ==> hom_module_action G (ring_module r) (actp:K->A->A) actp g f = f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[hom_module_action] THEN
    UNDISCH_TAC `(f:A->A) IN
                 group_carrier(FST(dual_module r (ring_module r)))` THEN
    SIMP_TAC[DUAL_MODULE; MODULE_RING_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[IN_EXTENSIONAL; ring_module; FST; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < p /\ 1 < p` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `dual_module (r:A ring) (ring_module r)`;
                 `hom_module_action G (ring_module r) (actp:K->A->A) actp`; `1`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o check
    (fun th' -> is_comb(concl th') &&
      (try fst(dest_const(rator(rator(concl th')))) = "IN" &&
           is_var(lhand(concl th')) with Failure _ -> false)))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `yt:(num->K)->A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  EXISTS_TAC `yt:(num->K)->A->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~((yt:(num->K)->A->A) IN group_continuous_coboundaries G (top:K topology)
       (dual_module r (ring_module r))
       (hom_module_action G (ring_module r) (actp:K->A->A) actp) 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `dual_module (r:A ring) (ring_module r)`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                   `1`; `yt:(num->K)->A->A`]
      GROUP_CONTINUOUS_COHOMOLOGY_CLASS_EQ_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `dual_module (r:A ring) (ring_module r)`;
                 `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                 `yt:(num->K)->A->A`] GROUP_CONTINUOUS_COCYCLES_1) THEN
  ASM_REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                  IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?g1. g1 IN group_carrier G /\
         ~((yt:(num->K)->A->A) (\i:num. g1) =
           group_id(FST(dual_module (r:A ring) (ring_module r))))`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    UNDISCH_TAC
     `~((yt:(num->K)->A->A) IN group_continuous_coboundaries G (top:K topology)
        (dual_module r (ring_module r))
        (hom_module_action G (ring_module r) (actp:K->A->A) actp) 1)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `dual_module (r:A ring) (ring_module r)`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`]
      GROUP_CONTINUOUS_COBOUNDARIES_1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_RING_MODULE];
                    DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `dual_module (r:A ring) (ring_module r)`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                   `yt:(num->K)->A->A`] GROUP_COBOUNDARIES_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
    EXISTS_TAC `group_id(FST(dual_module (r:A ring) (ring_module r)))` THEN
    REWRITE_TAC[GROUP_ID; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC `f0 = (yt:(num->K)->A->A) (\i:num. g1)` THEN
  SUBGOAL_THEN
   `(f0:A->A) IN group_carrier(FST(dual_module (r:A ring) (ring_module r)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "f0" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g1:K` o check (fun th ->
      is_forall(concl th) && not(is_forall(snd(dest_forall(concl th)))) &&
      can (find_term (fun t -> try fst(dest_const t) = "dual_module"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPEC `r:A ring` MODULE_ISOMORPHISM_RING_MODULE_DUAL) THEN
  DISCH_THEN(MP_TAC o SPEC `f0:A->A` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `a0 = (f0:A->A) (ring_1 r)` THEN
  SUBGOAL_THEN `~(a0:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~((f0:A->A) = group_id(FST(dual_module (r:A ring) (ring_module r))))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM(check
      (fun th -> is_eq(concl th) && rhs(concl th) = `f0:A->A` &&
                 is_comb(lhs(concl th)) &&
                 (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
                      "RESTRICTION" with Failure _ -> false)) th)]) THEN
    ASM_SIMP_TAC[DUAL_MODULE; MODULE_RING_MODULE] THEN
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  (* ----- an F_p-linear lam with lam a0 = 1 ----- *)
  SUBGOAL_THEN
   `module (integer_mod_ring p)
      (ring_additive_group r,\a. ring_mul r (ring_of_int (r:A ring) a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `r:A ring`; `ring_of_int (r:A ring)`;
                   `ring_additive_group (r:A ring)`; `ring_mul (r:A ring)`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL;
                    GSYM ring_module] THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`;
                 `(ring_additive_group r,\a. ring_mul r
                   (ring_of_int (r:A ring) a))`;
                 `a0:A`] MODULE_FUNCTIONAL_NONZERO) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; RING_ADDITIVE_GROUP] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    DISCH_THEN(X_CHOOSE_THEN `lam:A->int` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r
         ==> (lam:A->int) a IN ring_carrier(integer_mod_ring p)) /\
    (!a b. a IN ring_carrier r /\ b IN ring_carrier r
           ==> lam(ring_add r a b) = (lam a + lam b) rem &p) /\
    (!k a. k IN ring_carrier(integer_mod_ring p) /\ a IN ring_carrier r
           ==> lam(ring_mul r (ring_of_int r k) a) = (k * lam a) rem &p) /\
    lam(a0:A) = &1`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "module_homomorphism" &&
      can (find_term ((=) `lam:A->int`)) (concl th))) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; ring_module;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    MATCH_MP_TAC INT_REM_LT THEN ASM_SIMP_TAC[INT_OF_NUM_LT; INT_POS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `(lam:A->int) a0 = ring_1(integer_mod_ring p)`)) THEN
  (* ----- the values of yt ----- *)
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (yt:(num->K)->A->A) (\i. g) IN
            group_carrier(FST(dual_module r (ring_module r)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:K) IN group_carrier G`) o
      SPEC `g:K` o check (fun th ->
      is_forall(concl th) && not(is_forall(snd(dest_forall(concl th)))) &&
      can (find_term (fun t -> try fst(dest_const t) = "dual_module"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (yt:(num->K)->A->A) (\i. g) (ring_1 r) IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(g:K) IN group_carrier G`) o
      SPEC `g:K` o check (fun th ->
      try rand(snd(dest_imp(snd(dest_forall(concl th))))) =
          `group_carrier(FST(dual_module (r:A ring) (ring_module r)))`
      with Failure _ -> false)) THEN
    ASM_SIMP_TAC[DUAL_MODULE; MODULE_RING_MODULE;
                 IN_ELIM_THM] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; ring_module;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN group_carrier G /\ h IN group_carrier G
          ==> (yt:(num->K)->A->A) (\i. group_mul G g h) (ring_1 r) =
              ring_add r (yt (\i. g) (ring_1 r)) (yt (\i. h) (ring_1 r))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `h:K`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(g:K) IN group_carrier G`)
      (ASSUME `(h:K) IN group_carrier G`)) o SPECL [`g:K`; `h:K`] o
      check (fun th ->
      try is_forall(snd(dest_forall(concl th))) &&
          can (find_term (fun t -> try fst(dest_const t) =
                 "hom_module_action" with Failure _ -> false)) (concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "group_mul"
                                   with Failure _ -> false)) (concl th)
      with Failure _ -> false)) THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    ASM_SIMP_TAC[DUAL_MODULE; MODULE_RING_MODULE] THEN
    DISCH_THEN(MP_TAC o C AP_THM `ring_1 r:A`) THEN
    REWRITE_TAC[RESTRICTION; ring_module; RING_ADDITIVE_GROUP; FST; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> &0 <= (lam:A->int)((yt:(num->K)->A->A) (\i. g) (ring_1 r)) /\
            lam(yt (\i. g) (ring_1 r)) < &p`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(lam:A->int) ((yt:(num->K)->A->A) (\i. g) (ring_1 r)) IN
      ring_carrier(integer_mod_ring p)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < p ==> ~(p = 0)`];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`lam:A->int`; `g1:K`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; INTEGER_MOD_GROUP; SUBSET;
                 FORALL_IN_IMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{f | f IN group_carrier(FST(dual_module (r:A ring) (ring_module r))) /\
         (lam:A->int)(f(ring_1 r)) = &0}` o
    CONJUNCT2 o GEN_REWRITE_RULE I [CONTINUOUS_MAP] o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "continuous_map")) THEN
  REWRITE_TAC[OPEN_IN_DISCRETE_TOPOLOGY; SUBSET_RESTRICT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group] o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "topological_group")) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:K` THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM; INTEGER_MOD_GROUP] THEN
  ASM_CASES_TAC `(x:K) IN group_carrier G` THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let GROUP_CONTINUOUS_CUP_PRODUCT_DUAL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) act1 act2 act3 b p q invf.
        profinite_group G top /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        module_homomorphism r
          (group_continuous_cohomology G top P act3 (p + q),ring_module r)
          invf
        ==> module_homomorphism r
             (group_continuous_cohomology G top M act1 p,
              dual_module r (group_continuous_cohomology G top N act2 q))
             (\x. RESTRICTION
                    (group_carrier(FST(group_continuous_cohomology
                                         G top N act2 q)))
                    (\y. invf(group_continuous_cup_product G top P act3 act2 b
                                 p q x y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
    `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_DUAL_MODULE THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `group_continuous_cohomology G (top:K topology)
                (P:D group#(A->D->D)) act3 (p + q)` THEN
  ASM_SIMP_TAC[]);;

let GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) act1 act2 act3 b p q invf.
        profinite_group G top /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        module_homomorphism r
          (group_continuous_cohomology G top P act3 (p + q),ring_module r)
          invf
        ==> (!y. y IN group_carrier(FST(group_continuous_cohomology G
                                        top N act2 q))
                 ==> module_homomorphism r
                      (group_continuous_cohomology G top M act1 p,ring_module r)
                      (\x. invf(group_continuous_cup_product G top P act3 act2 b
                                  p q x y))) /\
            (!x. x IN group_carrier(FST(group_continuous_cohomology G
                                        top M act1 p))
                 ==> module_homomorphism r
                      (group_continuous_cohomology G top N act2 q,ring_module r)
                      (\y. invf(group_continuous_cup_product G top P act3 act2 b
                                  p q x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
    `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `group_continuous_cohomology G (top:K topology)
                (P:D group#(A->D->D)) act3 (p + q)` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Devissage. The left kernel                                                *)
(* of the pairing H^i(M2) x H^(2-i)(D2) -> H^2(N) is zero                    *)
(* (GROUP_CONTINUOUS_DUALITY_LEFT_KERNEL_SUC for i = SUC i', with the        *)
(* connecting sign of section 2 and the factorization lemma; _0 for i = 0),  *)
(* and so is the right kernel (GROUP_CONTINUOUS_DUALITY_RIGHT_KERNEL_SUC,    *)
(* _0, through the transposed pairings). With finiteness the pairing is      *)
(* perfect (GROUP_CONTINUOUS_DUALITY_DEVISSAGE).                             *)
(* GROUP_CONTINUOUS_DUALITY_DEVISSAGE_DUAL is devissage for the dual modules *)
(* with the evaluation pairings into r(1): it builds the dual sequence and   *)
(* the transposed maps and gives finiteness of H^i(M2) and of H^i of the     *)
(* dual of M2.                                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_DUALITY_LEFT_KERNEL_SUC = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (D1:E group#(A->E->E)) (D2:F group#(A->F->F))
    (D3:H group#(A->H->H)) (N:L group#(A->L->L))
    (act1:K->B->B) act2 act3 (actd1:K->E->E) actd2 actd3 (actn:K->L->L)
    u v u' v' b1 b2 b3 invf k j.
        field r /\ profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        discrete_group_module r G top D1 actd1 /\
        discrete_group_module r G top D2 actd2 /\
        discrete_group_module r G top D3 actd3 /\
        discrete_group_module r G top N actn /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        group_module_homomorphism r G (D3,D2) (actd3,actd2) v' /\
        group_module_homomorphism r G (D2,D1) (actd2,actd1) u' /\
        short_exact_module_sequence r (D3,D2,D1) (v',u') /\
        group_module_pairing r G (M1,D1,N) (act1,actd1,actn) b1 /\
        group_module_pairing r G (M2,D2,N) (act2,actd2,actn) b2 /\
        group_module_pairing r G (M3,D3,N) (act3,actd3,actn) b3 /\
        (!m d. m IN group_carrier(FST M1) /\ d IN group_carrier(FST D2)
               ==> b2 (u m) d = b1 m (u' d)) /\
        (!m d. m IN group_carrier(FST M2) /\ d IN group_carrier(FST D3)
               ==> b2 m (v' d) = b3 (v m) d) /\
        SUC k + j = 2 /\
        module_homomorphism r
          (group_continuous_cohomology G top N actn 2,ring_module r) invf /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top D3 actd3
                                   (SUC j)))) /\
        module_isomorphism r
          (group_continuous_cohomology G top M1 act1 (SUC k),
           dual_module r (group_continuous_cohomology G top D1 actd1 j))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top
                                   D1 actd1 j)))
                (\y. invf(group_continuous_cup_product G top N actn actd1 b1
                            (SUC k) j x y))) /\
        module_isomorphism r
          (group_continuous_cohomology G top M3 act3 (SUC k),
           dual_module r (group_continuous_cohomology G top D3 actd3 j))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top
                                   D3 actd3 j)))
                (\y. invf(group_continuous_cup_product G top N actn actd3 b3
                            (SUC k) j x y))) /\
        module_isomorphism r
          (group_continuous_cohomology G top M3 act3 k,
           dual_module r (group_continuous_cohomology G top D3 actd3 (SUC j)))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top D3 actd3
                                     (SUC j))))
                (\y. invf(group_continuous_cup_product G top N actn actd3 b3
                            k (SUC j) x y)))
        ==> !x. x IN group_carrier(FST(group_continuous_cohomology G top M2 act2
                                         (SUC k))) /\
                (!y. y IN group_carrier(FST(group_continuous_cohomology G top D2
                                              actd2 j))
                     ==> invf(group_continuous_cup_product G top N actn actd2 b2
                                (SUC k) j x y) = ring_0 r)
                ==> x = group_id(FST(group_continuous_cohomology G top M2 act2
                                       (SUC k)))`,
  let les_check maptm th =
    let c = concl th in
    is_forall c &&
    (try let n,b = dest_forall c in
         let f,args = strip_comb b in
         fst(dest_const f) = "module_exactness" &&
         (let s = snd(dest_pair(last args)) in
          let h = fst(strip_comb s) in
          (fst(dest_const h) = "group_continuous_cohomology_map" && rand
           s = maptm) ||
          (fst(dest_const h) = "group_continuous_connecting_map" &&
           rand(rator(rator(rator s))) = maptm))
     with Failure _ -> false) in
  let les_at maptm n = FIRST_ASSUM(MP_TAC o SPEC n o check (les_check maptm)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_continuous_cohomology G (top:K topology)
     (M3:D group#(A->D->D)) act3 k`;
    `group_continuous_cohomology G (top:K topology) (M1:B group#(A->B->B))
     act1 (SUC k)`;
    `group_continuous_cohomology G (top:K topology) (M2:C group#(A->C->C))
     act2 (SUC k)`;
    `group_continuous_cohomology G (top:K topology) (M3:D group#(A->D->D))
     act3 (SUC k)`;
    `group_continuous_cohomology G (top:K topology)
     (D1:E group#(A->E->E)) actd1 j`;
    `group_continuous_cohomology G (top:K topology)
     (D2:F group#(A->F->F)) actd2 j`;
    `group_continuous_cohomology G (top:K topology)
     (D3:H group#(A->H->H)) actd3 j`;
    `group_continuous_cohomology G (top:K topology) (D3:H group#(A->H->H))
     actd3 (SUC j)`;
    `group_continuous_connecting_map G (top:K topology)
       (M1:B group#(A->B->B),M2:C group#(A->C->C)) (act1:K->B->B,act2:K->C->C)
         (u:B->C,v:C->D) k`;
    `group_continuous_cohomology_map G (top:K topology) (M2:C group#(A->C->C))
     act2 (SUC k) (u:B->C)`;
    `group_continuous_cohomology_map G (top:K topology) (M3:D group#(A->D->D))
     act3 (SUC k) (v:C->D)`;
    `group_continuous_cohomology_map G (top:K topology) (D2:F group#(A->F->F))
     actd2 j (v':H->F)`;
    `group_continuous_cohomology_map G (top:K topology) (D1:E group#(A->E->E))
     actd1 j (u':F->E)`;
    `group_continuous_connecting_map G (top:K topology)
       (D3:H group#(A->H->H),D2:F group#(A->F->F)) (actd3:K->H->H,actd2:K->F->F)
         (v':H->F,u':F->E) j`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd1:K->E->E) (b1:B->E->L) (SUC k) j x y)`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd2:K->F->F) (b2:C->F->L) (SUC k) j x y)`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd3:K->H->H) (b3:D->H->L) (SUC k) j x y)`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd3:K->H->H) (b3:D->H->L) k (SUC j) x y)`;
    `if EVEN k then ring_neg r (ring_1 r) else ring_1(r:A ring)`]
   MODULE_PAIRING_LADDER_LEFT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `k + SUC j = 2 /\ SUC(k + j) = 2` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SUC k + j = 2` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `k:num` (ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`]
    GROUP_CONTINUOUS_CONNECTING_MAP)) THEN
  MP_TAC(SPEC `j:num` (ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                 `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                 `D1:E group#(A->E->E)`; `actd1:K->E->E`; `v':H->F`; `u':F->E`]
    GROUP_CONTINUOUS_CONNECTING_MAP)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `act1:K->B->B`; `M2:C group#(A->C->C)`;
    `act2:K->C->C`; `u:B->C`; `SUC k`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
    `act3:K->D->D`; `v:C->D`; `SUC k`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `D3:H group#(A->H->H)`; `actd3:K->H->H`; `D2:F group#(A->F->F)`;
    `actd2:K->F->F`; `v':H->F`; `j:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `D2:F group#(A->F->F)`; `actd2:K->F->F`; `D1:E group#(A->E->E)`;
    `actd1:K->E->E`; `u':F->E`; `j:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                 `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                 `D1:E group#(A->E->E)`; `actd1:K->E->E`; `v':H->F`; `u':F->E`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[module_exactness] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY;
               FINITE_IMP_FINITELY_GENERATED_MODULE] THENL
  [(les_at `v:C->D` `SUC k` THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel;
              EXTENSION; IN_IMAGE;
              IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->C)->bool` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);
   (les_at `(D3:H group#(A->H->H),D2:F group#(A->F->F))` `j:num` THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel; EXTENSION;
              IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((num->K)->E)->bool` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);
   (les_at `u:B->C` `k:num` THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel; EXTENSION;
              IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
    `group_continuous_connecting_map G (top:K topology)
       (M1:B group#(A->B->B),M2:C group#(A->C->C)) (act1:K->B->B,act2:K->C->C)
       (u:B->C,v:C->D) k x0` o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [EXISTS_TAC `x0:((num->K)->D)->bool` THEN ASM_REWRITE_TAC[];
                  SIMP_TAC[]]);
   (MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `D1:E group#(A->E->E)`; `N:L group#(A->L->L)`;
    `act1:K->B->B`; `actd1:K->E->E`; `actn:K->L->L`; `b1:B->E->L`;
    `SUC k`; `j:num`] GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((num->K)->E)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `group_continuous_cohomology G (top:K topology)
                (N:L group#(A->L->L)) actn 2` THEN
  ASM_REWRITE_TAC[]);
   (MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `D1:E group#(A->E->E)`; `N:L group#(A->L->L)`;
    `act1:K->B->B`; `actd1:K->E->E`; `actn:K->L->L`; `b1:B->E->L`;
    `SUC k`; `j:num`] GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `group_continuous_cohomology G (top:K topology)
                (N:L group#(A->L->L)) actn 2` THEN
  ASM_REWRITE_TAC[]);
   (MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M3:D group#(A->D->D)`; `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`;
    `act3:K->D->D`; `actd3:K->H->H`; `actn:K->L->L`; `b3:D->H->L`;
    `k:num`; `SUC j`] GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((num->K)->H)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `group_continuous_cohomology G (top:K topology)
                (N:L group#(A->L->L)) actn 2` THEN
  ASM_REWRITE_TAC[]);
   (AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `D1:E group#(A->E->E)`;
    `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`; `act1:K->B->B`;
    `act2:K->C->C`; `actd1:K->E->E`; `actd2:K->F->F`; `actn:K->L->L`;
    `u:B->C`; `u':F->E`; `b1:B->E->L`; `b2:C->F->L`; `SUC k`; `j:num`;
    `x1:((num->K)->B)->bool`; `y:((num->K)->F)->bool`]
    GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_LEFT) THEN
  ASM_REWRITE_TAC[]);
   (AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `D2:F group#(A->F->F)`;
    `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`; `act2:K->C->C`;
    `act3:K->D->D`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
    `v:C->D`; `v':H->F`; `b2:C->F->L`; `b3:D->H->L`; `SUC k`; `j:num`;
    `x:((num->K)->C)->bool`; `y3:((num->K)->H)->bool`]
    GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_RIGHT) THEN
  ASM_REWRITE_TAC[]);
   (COND_CASES_TAC THEN SIMP_TAC[RING_NEG; RING_1]);
   (POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL]);
   (MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
    `D1:E group#(A->E->E)`; `D2:F group#(A->F->F)`; `D3:H group#(A->H->H)`;
    `N:L group#(A->L->L)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `actd1:K->E->E`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
    `u:B->C`; `v:C->D`; `u':F->E`; `v':H->F`; `b1:B->E->L`; `b2:C->F->L`;
    `b3:D->H->L`; `k:num`; `j:num`; `x0:((num->K)->D)->bool`;
    `y1:((num->K)->E)->bool`]
      GROUP_CONTINUOUS_CONNECTING_MAP_CUP_PRODUCT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_continuous_cup_product G (top:K topology) (N:L group#(A->L->L)) actn
      (actd3:K->H->H) (b3:D->H->L) k (SUC j) x0
      (group_continuous_connecting_map G top
         (D3:H group#(A->H->H),D2:F group#(A->F->F))
         (actd3,actd2:K->F->F) (v':H->F,u':F->E) j y1) IN
    group_carrier(FST(group_continuous_cohomology G top N actn 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
      `M3:D group#(A->D->D)`; `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`;
      `act3:K->D->D`; `actd3:K->H->H`; `actn:K->L->L`; `b3:D->H->L`;
      `k:num`; `SUC j`] GROUP_CONTINUOUS_CUP_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x0:((num->K)->D)->bool` o CONJUNCT1 o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o BETA_RULE o
               MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
      (ASSUME `module_homomorphism r
        (group_continuous_cohomology G (top:K topology)
         (D1:E group#(A->E->E)) actd1 j,
         group_continuous_cohomology G top (D3:H group#(A->H->H)) actd3 (SUC j))
        (group_continuous_connecting_map G top (D3,D2:F group#(A->F->F))
           (actd3,actd2:K->F->F) (v':H->F,u':F->E) j)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(invf:(((num->K)->L)->bool)->A)
     (group_continuous_cup_product G (top:K topology) (N:L group#(A->L->L)) actn
      (actd3:K->H->H) (b3:D->H->L) k (SUC j) x0
      (group_continuous_connecting_map G top
         (D3:H group#(A->H->H),D2:F group#(A->F->F))
         (actd3,actd2:K->F->F) (v':H->F,u':F->E) j y1)) IN ring_carrier r`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
      (ASSUME `module_homomorphism r
        (group_continuous_cohomology G (top:K topology)
         (N:L group#(A->L->L)) actn 2,
         ring_module r) (invf:(((num->K)->L)->bool)->A)`)) THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[RING_MUL_LID] THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID] THEN
  MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
      (ASSUME `module_homomorphism r
        (group_continuous_cohomology G (top:K topology)
         (N:L group#(A->L->L)) actn 2,
         ring_module r) (invf:(((num->K)->L)->bool)->A)`)) THEN
  REWRITE_TAC[group_homomorphism; ring_module; FST; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);
   (MP_TAC(ISPECL [`r:A ring`;
    `group_continuous_cohomology G (top:K topology) (M3:D group#(A->D->D))
     act3 (SUC k)`;
    `group_continuous_cohomology G (top:K topology)
     (D3:H group#(A->H->H)) actd3 j`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd3:K->H->H) (b3:D->H->L) (SUC k) j x y)`]
    MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);
   (MP_TAC(ISPECL [`r:A ring`;
    `group_continuous_cohomology G (top:K topology) (M1:B group#(A->B->B))
     act1 (SUC k)`;
    `group_continuous_cohomology G (top:K topology)
     (D1:E group#(A->E->E)) actd1 j`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd1:K->E->E) (b1:B->E->L) (SUC k) j x y)`]
    MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);
   (MP_TAC(ISPECL [`r:A ring`;
    `group_continuous_cohomology G (top:K topology)
     (M3:D group#(A->D->D)) act3 k`;
    `group_continuous_cohomology G (top:K topology) (D3:H group#(A->H->H))
     actd3 (SUC j)`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd3:K->H->H) (b3:D->H->L) k (SUC j) x y)`]
    MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[])]);;

let GROUP_CONTINUOUS_DUALITY_LEFT_KERNEL_0 = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (D1:E group#(A->E->E)) (D2:F group#(A->F->F))
    (D3:H group#(A->H->H)) (N:L group#(A->L->L))
    (act1:K->B->B) act2 act3 (actd1:K->E->E) actd2 actd3 (actn:K->L->L)
    u v u' v' b1 b2 b3 invf.
        field r /\ profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        discrete_group_module r G top D1 actd1 /\
        discrete_group_module r G top D2 actd2 /\
        discrete_group_module r G top D3 actd3 /\
        discrete_group_module r G top N actn /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        group_module_homomorphism r G (D3,D2) (actd3,actd2) v' /\
        group_module_homomorphism r G (D2,D1) (actd2,actd1) u' /\
        short_exact_module_sequence r (D3,D2,D1) (v',u') /\
        group_module_pairing r G (M1,D1,N) (act1,actd1,actn) b1 /\
        group_module_pairing r G (M2,D2,N) (act2,actd2,actn) b2 /\
        group_module_pairing r G (M3,D3,N) (act3,actd3,actn) b3 /\
        (!m d. m IN group_carrier(FST M1) /\ d IN group_carrier(FST D2)
               ==> b2 (u m) d = b1 m (u' d)) /\
        (!m d. m IN group_carrier(FST M2) /\ d IN group_carrier(FST D3)
               ==> b2 m (v' d) = b3 (v m) d) /\
        module_homomorphism r
          (group_continuous_cohomology G top N actn 2,ring_module r) invf /\
        IMAGE (group_continuous_cohomology_map G top D1 actd1 2 u')
              (group_carrier(FST(group_continuous_cohomology G top D2
                                 actd2 2))) =
        group_carrier(FST(group_continuous_cohomology G top D1 actd1 2)) /\
        module_isomorphism r
          (group_continuous_cohomology G top M1 act1 0,
           dual_module r (group_continuous_cohomology G top D1 actd1 2))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top
                                   D1 actd1 2)))
                (\y. invf(group_continuous_cup_product G top N actn actd1 b1
                            0 2 x y))) /\
        module_isomorphism r
          (group_continuous_cohomology G top M3 act3 0,
           dual_module r (group_continuous_cohomology G top D3 actd3 2))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top
                                   D3 actd3 2)))
                (\y. invf(group_continuous_cup_product G top N actn actd3 b3
                            0 2 x y)))
        ==> !x. x IN group_carrier(FST(group_continuous_cohomology G top M2 act2
                                         0)) /\
                (!y. y IN group_carrier(FST(group_continuous_cohomology G top
                                            D2 actd2 2))
                     ==> invf(group_continuous_cup_product G top N actn actd2 b2
                                0 2 x y) = ring_0 r)
                ==> x = group_id(FST(group_continuous_cohomology G top M2 act2
                                       0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_continuous_cohomology G (top:K topology)
     (M1:B group#(A->B->B)) act1 0`;
    `group_continuous_cohomology G (top:K topology)
     (M2:C group#(A->C->C)) act2 0`;
    `group_continuous_cohomology G (top:K topology)
     (M3:D group#(A->D->D)) act3 0`;
    `group_continuous_cohomology G (top:K topology)
     (D1:E group#(A->E->E)) actd1 2`;
    `group_continuous_cohomology G (top:K topology)
     (D2:F group#(A->F->F)) actd2 2`;
    `group_continuous_cohomology G (top:K topology)
     (D3:H group#(A->H->H)) actd3 2`;
    `group_continuous_cohomology_map G (top:K topology) (M2:C group#(A->C->C))
     act2 0 (u:B->C)`;
    `group_continuous_cohomology_map G (top:K topology) (M3:D group#(A->D->D))
     act3 0 (v:C->D)`;
    `group_continuous_cohomology_map G (top:K topology) (D1:E group#(A->E->E))
     actd1 2 (u':F->E)`;
    `group_continuous_cohomology_map G (top:K topology) (D2:F group#(A->F->F))
     actd2 2 (v':H->F)`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd1:K->E->E) (b1:B->E->L) 0 2 x y)`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd2:K->F->F) (b2:C->F->L) 0 2 x y)`;
    `\x y. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd3:K->H->H) (b3:D->H->L) 0 2 x y)`]
   MODULE_PAIRING_LADDER_LEFT_ONTO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `act1:K->B->B`; `M2:C group#(A->C->C)`;
    `act2:K->C->C`; `u:B->C`; `0`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
    `act3:K->D->D`; `v:C->D`; `0`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `D3:H group#(A->H->H)`; `actd3:K->H->H`; `D2:F group#(A->F->F)`;
    `actd2:K->F->F`; `v':H->F`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `D2:F group#(A->F->F)`; `actd2:K->F->F`; `D1:E group#(A->E->E)`;
    `actd1:K->E->E`; `u':F->E`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel; EXTENSION;
              IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K)->C)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:((num->K)->C)->bool` o check (fun th ->
      is_forall(concl th) && (try type_of(fst(dest_forall(concl th))) =
        `:((num->K)->C)->bool` with _ -> false))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    X_GEN_TAC `y:((num->K)->E)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:((num->K)->E)->bool` o
                  REWRITE_RULE[EXTENSION] o
      check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE" with _ ->
         false))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x1:((num->K)->B)->bool`; `y:((num->K)->F)->bool`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
      `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `D1:E group#(A->E->E)`;
      `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`; `act1:K->B->B`;
      `act2:K->C->C`; `actd1:K->E->E`; `actd2:K->F->F`; `actn:K->L->L`;
      `u:B->C`; `u':F->E`; `b1:B->E->L`; `b2:C->F->L`; `0`; `2`;
      `x1:((num->K)->B)->bool`; `y:((num->K)->F)->bool`]
      GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_LEFT) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:((num->K)->C)->bool`; `y3:((num->K)->H)->bool`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
      `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `D2:F group#(A->F->F)`;
      `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`; `act2:K->C->C`;
      `act3:K->D->D`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
      `v:C->D`; `v':H->F`; `b2:C->F->L`; `b3:D->H->L`; `0`; `2`;
      `x:((num->K)->C)->bool`; `y3:((num->K)->H)->bool`]
      GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_RIGHT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`;
      `group_continuous_cohomology G (top:K topology)
       (M3:D group#(A->D->D)) act3 0`;
      `group_continuous_cohomology G (top:K topology)
       (D3:H group#(A->H->H)) actd3 2`;
      `\x y. (invf:(((num->K)->L)->bool)->A)
               (group_continuous_cup_product G (top:K topology)
                (N:L group#(A->L->L)) actn
                  (actd3:K->H->H) (b3:D->H->L) 0 2 x y)`]
      MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
    ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY];
    MP_TAC(ISPECL [`r:A ring`;
      `group_continuous_cohomology G (top:K topology)
       (M1:B group#(A->B->B)) act1 0`;
      `group_continuous_cohomology G (top:K topology)
       (D1:E group#(A->E->E)) actd1 2`;
      `\x y. (invf:(((num->K)->L)->bool)->A)
               (group_continuous_cup_product G (top:K topology)
                (N:L group#(A->L->L)) actn
                  (actd1:K->E->E) (b1:B->E->L) 0 2 x y)`]
      MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
    ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY]]);;

let GROUP_CONTINUOUS_DUALITY_RIGHT_KERNEL_SUC = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (D1:E group#(A->E->E)) (D2:F group#(A->F->F))
    (D3:H group#(A->H->H)) (N:L group#(A->L->L))
    (act1:K->B->B) act2 act3 (actd1:K->E->E) actd2 actd3 (actn:K->L->L)
    u v u' v' b1 b2 b3 invf k j.
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        discrete_group_module r G top D1 actd1 /\
        discrete_group_module r G top D2 actd2 /\
        discrete_group_module r G top D3 actd3 /\
        discrete_group_module r G top N actn /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        group_module_homomorphism r G (D3,D2) (actd3,actd2) v' /\
        group_module_homomorphism r G (D2,D1) (actd2,actd1) u' /\
        short_exact_module_sequence r (D3,D2,D1) (v',u') /\
        group_module_pairing r G (M1,D1,N) (act1,actd1,actn) b1 /\
        group_module_pairing r G (M2,D2,N) (act2,actd2,actn) b2 /\
        group_module_pairing r G (M3,D3,N) (act3,actd3,actn) b3 /\
        (!m d. m IN group_carrier(FST M1) /\ d IN group_carrier(FST D2)
               ==> b2 (u m) d = b1 m (u' d)) /\
        (!m d. m IN group_carrier(FST M2) /\ d IN group_carrier(FST D3)
               ==> b2 m (v' d) = b3 (v m) d) /\
        j + SUC k = 2 /\
        module_homomorphism r
          (group_continuous_cohomology G top N actn 2,ring_module r) invf /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top M1
                                 act1 j))) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top M1 act1
                                   (SUC j)))) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top M3
                                 act3 j))) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top D1
                                 actd1 k))) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top D1 actd1
                                   (SUC k)))) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top D3 actd3
                                   (SUC k)))) /\
        module_isomorphism r
          (group_continuous_cohomology G top M1 act1 j,
           dual_module r (group_continuous_cohomology G top D1 actd1 (SUC k)))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top D1 actd1
                                     (SUC k))))
                (\y. invf(group_continuous_cup_product G top N actn actd1 b1
                            j (SUC k) x y))) /\
        module_isomorphism r
          (group_continuous_cohomology G top M3 act3 j,
           dual_module r (group_continuous_cohomology G top D3 actd3 (SUC k)))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top D3 actd3
                                     (SUC k))))
                (\y. invf(group_continuous_cup_product G top N actn actd3 b3
                            j (SUC k) x y))) /\
        module_isomorphism r
          (group_continuous_cohomology G top M1 act1 (SUC j),
           dual_module r (group_continuous_cohomology G top D1 actd1 k))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top
                                   D1 actd1 k)))
                (\y. invf(group_continuous_cup_product G top N actn actd1 b1
                            (SUC j) k x y)))
        ==> !y. y IN group_carrier(FST(group_continuous_cohomology G
                                       top D2 actd2
                                         (SUC k))) /\
                (!x. x IN group_carrier(FST(group_continuous_cohomology G top M2
                                              act2 j))
                     ==> invf(group_continuous_cup_product G top N actn actd2 b2
                                j (SUC k) x y) = ring_0 r)
                ==> y = group_id(FST(group_continuous_cohomology G top D2 actd2
                                       (SUC k)))`,
  let les_check maptm th =
    let c = concl th in
    is_forall c &&
    (try let n,b = dest_forall c in
         let f,args = strip_comb b in
         fst(dest_const f) = "module_exactness" &&
         (let s = snd(dest_pair(last args)) in
          let h = fst(strip_comb s) in
          (fst(dest_const h) = "group_continuous_cohomology_map" && rand
           s = maptm) ||
          (fst(dest_const h) = "group_continuous_connecting_map" &&
           rand(rator(rator(rator s))) = maptm))
     with Failure _ -> false) in
  let les_at maptm n = FIRST_ASSUM(MP_TAC o SPEC n o check (les_check maptm)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_continuous_cohomology G (top:K topology)
     (D1:E group#(A->E->E)) actd1 k`;
    `group_continuous_cohomology G (top:K topology) (D3:H group#(A->H->H))
     actd3 (SUC k)`;
    `group_continuous_cohomology G (top:K topology) (D2:F group#(A->F->F))
     actd2 (SUC k)`;
    `group_continuous_cohomology G (top:K topology) (D1:E group#(A->E->E))
     actd1 (SUC k)`;
    `group_continuous_cohomology G (top:K topology)
     (M3:D group#(A->D->D)) act3 j`;
    `group_continuous_cohomology G (top:K topology)
     (M2:C group#(A->C->C)) act2 j`;
    `group_continuous_cohomology G (top:K topology)
     (M1:B group#(A->B->B)) act1 j`;
    `group_continuous_cohomology G (top:K topology) (M1:B group#(A->B->B))
     act1 (SUC j)`;
    `group_continuous_connecting_map G (top:K topology)
       (D3:H group#(A->H->H),D2:F group#(A->F->F)) (actd3:K->H->H,actd2:K->F->F)
       (v':H->F,u':F->E) k`;
    `group_continuous_cohomology_map G (top:K topology) (D2:F group#(A->F->F))
     actd2 (SUC k) (v':H->F)`;
    `group_continuous_cohomology_map G (top:K topology) (D1:E group#(A->E->E))
     actd1 (SUC k) (u':F->E)`;
    `group_continuous_cohomology_map G (top:K topology) (M2:C group#(A->C->C))
     act2 j (u:B->C)`;
    `group_continuous_cohomology_map G (top:K topology) (M3:D group#(A->D->D))
     act3 j (v:C->D)`;
    `group_continuous_connecting_map G (top:K topology)
       (M1:B group#(A->B->B),M2:C group#(A->C->C)) (act1:K->B->B,act2:K->C->C)
       (u:B->C,v:C->D) j`;
    `\y x. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd3:K->H->H) (b3:D->H->L) j (SUC k) x y)`;
    `\y x. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd2:K->F->F) (b2:C->F->L) j (SUC k) x y)`;
    `\y x. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd1:K->E->E) (b1:B->E->L) j (SUC k) x y)`;
    `\y x. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd1:K->E->E) (b1:B->E->L) (SUC j) k x y)`;
    `if EVEN j then ring_neg r (ring_1 r) else ring_1(r:A ring)`]
   MODULE_PAIRING_LADDER_LEFT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `SUC j + k = 2 /\ SUC(j + k) = 2` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `j + SUC k = 2` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `D1:E group#(A->E->E)`; `N:L group#(A->L->L)`;
    `act1:K->B->B`; `actd1:K->E->E`;
    `actn:K->L->L`; `b1:B->E->L`; `j:num`; `SUC k`;
    `invf:(((num->K)->L)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (M1:B group#(A->B->B)) (act1:K->B->B) (j:num)`;
                 `group_continuous_cohomology G (top:K topology)
                  (D1:E group#(A->E->E)) (actd1:K->E->E) (SUC k)`;
                 `\x y. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd1:K->E->E) (b1:B->E->L)
                   (j:num) (SUC k) x y)`] MODULE_PAIRING_RIGHT_ISOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (D1:E group#(A->E->E)) (actd1:K->E->E) (SUC k)`;
                 `group_continuous_cohomology G (top:K topology)
                  (M1:B group#(A->B->B)) (act1:K->B->B) (j:num)`;
                 `\y x. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd1:K->E->E) (b1:B->E->L)
                   (j:num) (SUC k) x y)`] MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  DISCH_THEN(fun dp1 -> ASSUME_TAC(CONJUNCT2 dp1) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M3:D group#(A->D->D)`; `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`;
    `act3:K->D->D`; `actd3:K->H->H`;
    `actn:K->L->L`; `b3:D->H->L`; `j:num`; `SUC k`;
    `invf:(((num->K)->L)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (M3:D group#(A->D->D)) (act3:K->D->D) (j:num)`;
                 `group_continuous_cohomology G (top:K topology)
                  (D3:H group#(A->H->H)) (actd3:K->H->H) (SUC k)`;
                 `\x y. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd3:K->H->H) (b3:D->H->L)
                   (j:num) (SUC k) x y)`] MODULE_PAIRING_RIGHT_ISOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (D3:H group#(A->H->H)) (actd3:K->H->H) (SUC k)`;
                 `group_continuous_cohomology G (top:K topology)
                  (M3:D group#(A->D->D)) (act3:K->D->D) (j:num)`;
                 `\y x. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd3:K->H->H) (b3:D->H->L)
                   (j:num) (SUC k) x y)`] MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  DISCH_THEN(fun dp2 -> ASSUME_TAC(CONJUNCT2 dp2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `D1:E group#(A->E->E)`; `N:L group#(A->L->L)`;
    `act1:K->B->B`; `actd1:K->E->E`;
    `actn:K->L->L`; `b1:B->E->L`; `SUC j`; `k:num`;
    `invf:(((num->K)->L)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (M1:B group#(A->B->B)) (act1:K->B->B) (SUC j)`;
                 `group_continuous_cohomology G (top:K topology)
                  (D1:E group#(A->E->E)) (actd1:K->E->E) (k:num)`;
                 `\x y. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd1:K->E->E) (b1:B->E->L)
                   (SUC j) (k:num) x y)`] MODULE_PAIRING_RIGHT_ISOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (D1:E group#(A->E->E)) (actd1:K->E->E) (k:num)`;
                 `group_continuous_cohomology G (top:K topology)
                  (M1:B group#(A->B->B)) (act1:K->B->B) (SUC j)`;
                 `\y x. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd1:K->E->E) (b1:B->E->L)
                   (SUC j) (k:num) x y)`] MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  DISCH_THEN(fun dp3 -> ASSUME_TAC(CONJUNCT2 dp3) THEN
  ALL_TAC THEN
  MP_TAC(SPEC `k:num` (ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                 `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                 `D1:E group#(A->E->E)`; `actd1:K->E->E`; `v':H->F`; `u':F->E`]
    GROUP_CONTINUOUS_CONNECTING_MAP)) THEN
  MP_TAC(SPEC `j:num` (ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`]
    GROUP_CONTINUOUS_CONNECTING_MAP)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `D3:H group#(A->H->H)`; `actd3:K->H->H`; `D2:F group#(A->F->F)`;
    `actd2:K->F->F`; `v':H->F`; `SUC k`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `D2:F group#(A->F->F)`; `actd2:K->F->F`; `D1:E group#(A->E->E)`;
    `actd1:K->E->E`; `u':F->E`; `SUC k`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `act1:K->B->B`; `M2:C group#(A->C->C)`;
    `act2:K->C->C`; `u:B->C`; `j:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
    `act3:K->D->D`; `v:C->D`; `j:num`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                 `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                 `D1:E group#(A->E->E)`; `actd1:K->E->E`; `v':H->F`; `u':F->E`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[CONJUNCT1 dp1; CONJUNCT1 dp2; CONJUNCT1 dp3] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY;
               FINITE_IMP_FINITELY_GENERATED_MODULE] THENL
  [(les_at `u':F->E` `SUC k` THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel; EXTENSION;
              IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->F)->bool` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);
   (les_at `(M1:B group#(A->B->B),M2:C group#(A->C->C))` `j:num` THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel; EXTENSION;
              IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((num->K)->D)->bool` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);
   (les_at `v':H->F` `k:num` THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel; EXTENSION;
              IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
    `group_continuous_connecting_map G (top:K topology)
       (D3:H group#(A->H->H),D2:F group#(A->F->F)) (actd3:K->H->H,actd2:K->F->F)
       (v':H->F,u':F->E) k x0` o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [EXISTS_TAC `x0:((num->K)->E)->bool` THEN ASM_REWRITE_TAC[];
                  SIMP_TAC[]]);
   (AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `D2:F group#(A->F->F)`;
    `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`; `act2:K->C->C`;
    `act3:K->D->D`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
    `v:C->D`; `v':H->F`; `b2:C->F->L`; `b3:D->H->L`; `j:num`; `SUC k`;
    `x:((num->K)->C)->bool`; `x1:((num->K)->H)->bool`]
    GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_RIGHT) THEN
  ASM_REWRITE_TAC[]);
   (AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `D1:E group#(A->E->E)`;
    `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`; `act1:K->B->B`;
    `act2:K->C->C`; `actd1:K->E->E`; `actd2:K->F->F`; `actn:K->L->L`;
    `u:B->C`; `u':F->E`; `b1:B->E->L`; `b2:C->F->L`; `j:num`; `SUC k`;
    `y3:((num->K)->B)->bool`; `y:((num->K)->F)->bool`]
    GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_LEFT) THEN
  ASM_REWRITE_TAC[]);
   (COND_CASES_TAC THEN SIMP_TAC[RING_NEG; RING_1]);
   (POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL]);
   (MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
    `D1:E group#(A->E->E)`; `D2:F group#(A->F->F)`; `D3:H group#(A->H->H)`;
    `N:L group#(A->L->L)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `actd1:K->E->E`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
    `u:B->C`; `v:C->D`; `u':F->E`; `v':H->F`; `b1:B->E->L`; `b2:C->F->L`;
    `b3:D->H->L`; `j:num`; `k:num`; `y1:((num->K)->D)->bool`;
    `x0:((num->K)->E)->bool`]
      GROUP_CONTINUOUS_CONNECTING_MAP_CUP_PRODUCT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_continuous_cup_product G (top:K topology) (N:L group#(A->L->L)) actn
      (actd3:K->H->H) (b3:D->H->L) j (SUC k) y1
      (group_continuous_connecting_map G top
         (D3:H group#(A->H->H),D2:F group#(A->F->F))
         (actd3,actd2:K->F->F) (v':H->F,u':F->E) k x0) IN
    group_carrier(FST(group_continuous_cohomology G top N actn 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
      `M3:D group#(A->D->D)`; `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`;
      `act3:K->D->D`; `actd3:K->H->H`; `actn:K->L->L`; `b3:D->H->L`;
      `j:num`; `SUC k`] GROUP_CONTINUOUS_CUP_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y1:((num->K)->D)->bool` o CONJUNCT1 o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o BETA_RULE o
               MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
      (ASSUME `module_homomorphism r
        (group_continuous_cohomology G (top:K topology)
         (D1:E group#(A->E->E)) actd1 k,
         group_continuous_cohomology G top (D3:H group#(A->H->H)) actd3 (SUC k))
        (group_continuous_connecting_map G top (D3,D2:F group#(A->F->F))
           (actd3,actd2:K->F->F) (v':H->F,u':F->E) k)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(invf:(((num->K)->L)->bool)->A)
     (group_continuous_cup_product G (top:K topology) (N:L group#(A->L->L)) actn
      (actd3:K->H->H) (b3:D->H->L) j (SUC k) y1
      (group_continuous_connecting_map G top
         (D3:H group#(A->H->H),D2:F group#(A->F->F))
         (actd3,actd2:K->F->F) (v':H->F,u':F->E) k x0)) IN ring_carrier r`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
      (ASSUME `module_homomorphism r
        (group_continuous_cohomology G (top:K topology)
         (N:L group#(A->L->L)) actn 2,
         ring_module r) (invf:(((num->K)->L)->bool)->A)`)) THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[RING_MUL_LID] THEN
  MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
      (ASSUME `module_homomorphism r
        (group_continuous_cohomology G (top:K topology)
         (N:L group#(A->L->L)) actn 2,
         ring_module r) (invf:(((num->K)->L)->bool)->A)`)) THEN
  REWRITE_TAC[group_homomorphism; ring_module; FST; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_NEG; RING_MUL_LID;
                              RING_NEG_NEG])]))));;

let GROUP_CONTINUOUS_DUALITY_RIGHT_KERNEL_0 = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (D1:E group#(A->E->E)) (D2:F group#(A->F->F))
    (D3:H group#(A->H->H)) (N:L group#(A->L->L))
    (act1:K->B->B) act2 act3 (actd1:K->E->E) actd2 actd3 (actn:K->L->L)
    u v u' v' b1 b2 b3 invf.
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        discrete_group_module r G top D1 actd1 /\
        discrete_group_module r G top D2 actd2 /\
        discrete_group_module r G top D3 actd3 /\
        discrete_group_module r G top N actn /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        group_module_homomorphism r G (D3,D2) (actd3,actd2) v' /\
        group_module_homomorphism r G (D2,D1) (actd2,actd1) u' /\
        short_exact_module_sequence r (D3,D2,D1) (v',u') /\
        group_module_pairing r G (M1,D1,N) (act1,actd1,actn) b1 /\
        group_module_pairing r G (M2,D2,N) (act2,actd2,actn) b2 /\
        group_module_pairing r G (M3,D3,N) (act3,actd3,actn) b3 /\
        (!m d. m IN group_carrier(FST M1) /\ d IN group_carrier(FST D2)
               ==> b2 (u m) d = b1 m (u' d)) /\
        (!m d. m IN group_carrier(FST M2) /\ d IN group_carrier(FST D3)
               ==> b2 m (v' d) = b3 (v m) d) /\
        module_homomorphism r
          (group_continuous_cohomology G top N actn 2,ring_module r) invf /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top M1
                                 act1 2))) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top M3
                                 act3 2))) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top D1
                                 actd1 0))) /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top D3
                                 actd3 0))) /\
        IMAGE (group_continuous_cohomology_map G top M3 act3 2 v)
              (group_carrier(FST(group_continuous_cohomology G top
                                 M2 act2 2))) =
        group_carrier(FST(group_continuous_cohomology G top M3 act3 2)) /\
        module_isomorphism r
          (group_continuous_cohomology G top M1 act1 2,
           dual_module r (group_continuous_cohomology G top D1 actd1 0))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top D1 actd1
                                     0)))
                (\y. invf(group_continuous_cup_product G top N actn actd1 b1
                            2 0 x y))) /\
        module_isomorphism r
          (group_continuous_cohomology G top M3 act3 2,
           dual_module r (group_continuous_cohomology G top D3 actd3 0))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top D3 actd3
                                     0)))
                (\y. invf(group_continuous_cup_product G top N actn actd3 b3
                            2 0 x y)))
        ==> !y. y IN group_carrier(FST(group_continuous_cohomology G
                                       top D2 actd2
                                         0)) /\
                (!x. x IN group_carrier(FST(group_continuous_cohomology G top M2
                                              act2 2))
                     ==> invf(group_continuous_cup_product G top N actn actd2 b2
                                2 0 x y) = ring_0 r)
                ==> y = group_id(FST(group_continuous_cohomology G top D2 actd2
                                       0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_continuous_cohomology G (top:K topology)
     (D3:H group#(A->H->H)) actd3 0`;
    `group_continuous_cohomology G (top:K topology)
     (D2:F group#(A->F->F)) actd2 0`;
    `group_continuous_cohomology G (top:K topology)
     (D1:E group#(A->E->E)) actd1 0`;
    `group_continuous_cohomology G (top:K topology)
     (M3:D group#(A->D->D)) act3 2`;
    `group_continuous_cohomology G (top:K topology)
     (M2:C group#(A->C->C)) act2 2`;
    `group_continuous_cohomology G (top:K topology)
     (M1:B group#(A->B->B)) act1 2`;
    `group_continuous_cohomology_map G (top:K topology) (D2:F group#(A->F->F))
     actd2 0 (v':H->F)`;
    `group_continuous_cohomology_map G (top:K topology) (D1:E group#(A->E->E))
     actd1 0 (u':F->E)`;
    `group_continuous_cohomology_map G (top:K topology) (M3:D group#(A->D->D))
     act3 2 (v:C->D)`;
    `group_continuous_cohomology_map G (top:K topology) (M2:C group#(A->C->C))
     act2 2 (u:B->C)`;
    `\y x. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd3:K->H->H) (b3:D->H->L) 2 0 x y)`;
    `\y x. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd2:K->F->F) (b2:C->F->L) 2 0 x y)`;
    `\y x. (invf:(((num->K)->L)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
              (N:L group#(A->L->L)) actn
                (actd1:K->E->E) (b1:B->E->L) 2 0 x y)`]
   MODULE_PAIRING_LADDER_LEFT_ONTO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `D1:E group#(A->E->E)`; `N:L group#(A->L->L)`;
    `act1:K->B->B`; `actd1:K->E->E`;
    `actn:K->L->L`; `b1:B->E->L`; `2`; `0`; `invf:(((num->K)->L)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (M1:B group#(A->B->B)) (act1:K->B->B) (2)`;
                 `group_continuous_cohomology G (top:K topology)
                  (D1:E group#(A->E->E)) (actd1:K->E->E) (0)`;
                 `\x y. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd1:K->E->E) (b1:B->E->L) (2)
                   (0) x y)`] MODULE_PAIRING_RIGHT_ISOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (D1:E group#(A->E->E)) (actd1:K->E->E) (0)`;
                 `group_continuous_cohomology G (top:K topology)
                  (M1:B group#(A->B->B)) (act1:K->B->B) (2)`;
                 `\y x. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd1:K->E->E) (b1:B->E->L) (2)
                   (0) x y)`] MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M3:D group#(A->D->D)`; `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`;
    `act3:K->D->D`; `actd3:K->H->H`;
    `actn:K->L->L`; `b3:D->H->L`; `2`; `0`; `invf:(((num->K)->L)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (M3:D group#(A->D->D)) (act3:K->D->D) (2)`;
                 `group_continuous_cohomology G (top:K topology)
                  (D3:H group#(A->H->H)) (actd3:K->H->H) (0)`;
                 `\x y. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd3:K->H->H) (b3:D->H->L) (2)
                   (0) x y)`] MODULE_PAIRING_RIGHT_ISOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                  (D3:H group#(A->H->H)) (actd3:K->H->H) (0)`;
                 `group_continuous_cohomology G (top:K topology)
                  (M3:D group#(A->D->D)) (act3:K->D->D) (2)`;
                 `\y x. (invf:(((num->K)->L)->bool)->A)
                  (group_continuous_cup_product G (top:K topology)
                   (N:L group#(A->L->L)) actn (actd3:K->H->H) (b3:D->H->L) (2)
                   (0) x y)`] MODULE_ISOMORPHISM_DUAL_PAIRING) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `D3:H group#(A->H->H)`; `actd3:K->H->H`; `D2:F group#(A->F->F)`;
    `actd2:K->F->F`; `v':H->F`; `0`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `D2:F group#(A->F->F)`; `actd2:K->F->F`; `D1:E group#(A->E->E)`;
    `actd1:K->E->E`; `u':F->E`; `0`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `act1:K->B->B`; `M2:C group#(A->C->C)`;
    `act2:K->C->C`; `u:B->C`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
    `act3:K->D->D`; `v:C->D`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `D3:H group#(A->H->H)`; `actd3:K->H->H`;
                 `D2:F group#(A->F->F)`; `actd2:K->F->F`;
                 `D1:E group#(A->E->E)`; `actd1:K->E->E`; `v':H->F`; `u':F->E`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel; EXTENSION;
              IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K)->F)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:((num->K)->F)->bool` o check (fun th ->
      is_forall(concl th) && (try type_of(fst(dest_forall(concl th))) =
        `:((num->K)->F)->bool` with _ -> false))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    X_GEN_TAC `y:((num->K)->D)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:((num->K)->D)->bool` o
                  REWRITE_RULE[EXTENSION] o
      check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE" with
         _ -> false) &&
        (try type_of(rand(lhs(concl th))) = `:(((num->K)->C)->bool)->bool` with
         _ -> false))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x1:((num->K)->H)->bool`; `y:((num->K)->C)->bool`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
      `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `D2:F group#(A->F->F)`;
      `D3:H group#(A->H->H)`; `N:L group#(A->L->L)`; `act2:K->C->C`;
      `act3:K->D->D`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
      `v:C->D`; `v':H->F`; `b2:C->F->L`; `b3:D->H->L`; `2`; `0`;
      `y:((num->K)->C)->bool`; `x1:((num->K)->H)->bool`]
      GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_RIGHT) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:((num->K)->F)->bool`; `y3:((num->K)->B)->bool`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
      `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `D1:E group#(A->E->E)`;
      `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`; `act1:K->B->B`;
      `act2:K->C->C`; `actd1:K->E->E`; `actd2:K->F->F`; `actn:K->L->L`;
      `u:B->C`; `u':F->E`; `b1:B->E->L`; `b2:C->F->L`; `2`; `0`;
      `y3:((num->K)->B)->bool`; `x:((num->K)->F)->bool`]
      GROUP_CONTINUOUS_CUP_PRODUCT_MAP_SWAP_LEFT) THEN
    ASM_REWRITE_TAC[]]);;

let GROUP_CONTINUOUS_DUALITY_DEVISSAGE = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (D1:E group#(A->E->E)) (D2:F group#(A->F->F))
    (D3:H group#(A->H->H)) (N:L group#(A->L->L))
    (act1:K->B->B) act2 act3 (actd1:K->E->E) actd2 actd3 (actn:K->L->L)
    u v u' v' b1 b2 b3 invf.
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        discrete_group_module r G top D1 actd1 /\
        discrete_group_module r G top D2 actd2 /\
        discrete_group_module r G top D3 actd3 /\
        discrete_group_module r G top N actn /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        group_module_homomorphism r G (D3,D2) (actd3,actd2) v' /\
        group_module_homomorphism r G (D2,D1) (actd2,actd1) u' /\
        short_exact_module_sequence r (D3,D2,D1) (v',u') /\
        group_module_pairing r G (M1,D1,N) (act1,actd1,actn) b1 /\
        group_module_pairing r G (M2,D2,N) (act2,actd2,actn) b2 /\
        group_module_pairing r G (M3,D3,N) (act3,actd3,actn) b3 /\
        (!m d. m IN group_carrier(FST M1) /\ d IN group_carrier(FST D2)
               ==> b2 (u m) d = b1 m (u' d)) /\
        (!m d. m IN group_carrier(FST M2) /\ d IN group_carrier(FST D3)
               ==> b2 m (v' d) = b3 (v m) d) /\
        module_homomorphism r
          (group_continuous_cohomology G top N actn 2,ring_module r) invf /\
        (!i. i <= 2
             ==> FINITE(group_carrier(FST(group_continuous_cohomology
                          G top M1 act1 i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top M2 act2 i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top M3 act3 i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top D1 actd1 i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top D2 actd2 i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top D3 actd3 i)))) /\
        IMAGE (group_continuous_cohomology_map G top M3 act3 2 v)
              (group_carrier(FST(group_continuous_cohomology G top
                                 M2 act2 2))) =
        group_carrier(FST(group_continuous_cohomology G top M3 act3 2)) /\
        IMAGE (group_continuous_cohomology_map G top D1 actd1 2 u')
              (group_carrier(FST(group_continuous_cohomology G top D2
                                 actd2 2))) =
        group_carrier(FST(group_continuous_cohomology G top D1 actd1 2)) /\
        (!i. i <= 2
             ==> module_isomorphism r
                  (group_continuous_cohomology G top M1 act1 i,
                   dual_module r (group_continuous_cohomology G top D1 actd1
                                    (2 - i)))
                  (\x. RESTRICTION
                        (group_carrier(FST(group_continuous_cohomology
                                             G top D1 actd1 (2 - i))))
                        (\y. invf(group_continuous_cup_product G top N actn
                                    actd1 b1 i (2 - i) x y)))) /\
        (!i. i <= 2
             ==> module_isomorphism r
                  (group_continuous_cohomology G top M3 act3 i,
                   dual_module r (group_continuous_cohomology G top D3 actd3
                                    (2 - i)))
                  (\x. RESTRICTION
                        (group_carrier(FST(group_continuous_cohomology
                                             G top D3 actd3 (2 - i))))
                        (\y. invf(group_continuous_cup_product G top N actn
                                    actd3 b3 i (2 - i) x y))))
        ==> !i. i <= 2
                ==> module_isomorphism r
                     (group_continuous_cohomology G top M2 act2 i,
                      dual_module r (group_continuous_cohomology G top D2 actd2
                                       (2 - i)))
                     (\x. RESTRICTION
                           (group_carrier(FST(group_continuous_cohomology
                                                G top D2 actd2 (2 - i))))
                           (\y. invf(group_continuous_cup_product G top N actn
                                       actd2 b2 i (2 - i) x y)))`,
  let inst_le2 th =
  map (fun n -> CONV_RULE NUM_REDUCE_CONV
         (MP (SPEC n th) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop
                                                   `(<=):num->num->bool` n
                                                   `2`)))))
      [`0`; `1`; `2`] in
  let is_le2_hyp th = let c = concl th in
  is_forall c && (try let i,b = dest_forall c in type_of i = `:num`
                  && is_imp b &&
    lhand b = mk_binop `(<=):num->num->bool` i `2` with Failure _ -> false) in
  let INST_LE2_TAC =
    REPEAT(FIRST_X_ASSUM((fun th -> MAP_EVERY (fun t -> STRIP_ASSUME_TAC t)
                          (inst_le2 th)) o check is_le2_hyp)) in
  let ctx_vars = [`r:A ring`; `G:K group`; `top:K topology`;
  `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
  `D1:E group#(A->E->E)`; `D2:F group#(A->F->F)`; `D3:H group#(A->H->H)`;
  `N:L group#(A->L->L)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
  `actd1:K->E->E`; `actd2:K->F->F`; `actd3:K->H->H`; `actn:K->L->L`;
  `u:B->C`; `v:C->D`; `u':F->E`; `v':H->F`; `b1:B->E->L`; `b2:C->F->L`;
  `b3:D->H->L`; `invf:(((num->K)->L)->bool)->A`] in
  let PERFECT_CASE_TAC p q lk rk =
  MP_TAC(ISPECL [`r:A ring`;
    mk_comb(`group_continuous_cohomology G (top:K topology)
             (M2:C group#(A->C->C)) act2`, p);
    mk_comb(`group_continuous_cohomology G (top:K topology)
             (D2:F group#(A->F->F)) actd2`, q);
    mk_abs(`x:((num->K)->C)->bool`, mk_abs(`y:((num->K)->F)->bool`,
      mk_comb(`invf:(((num->K)->L)->bool)->A`,
        list_mk_comb(`group_continuous_cup_product G (top:K topology)
          (N:L group#(A->L->L)) actn (actd2:K->F->F) (b2:C->F->L)`,
          [p; q; `x:((num->K)->C)->bool`; `y:((num->K)->F)->bool`]))))]
    MODULE_PAIRING_PERFECT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
    `M2:C group#(A->C->C)`; `D2:F group#(A->F->F)`; `N:L group#(A->L->L)`;
    `act2:K->C->C`; `actd2:K->F->F`; `actn:K->L->L`; `b2:C->F->L`; p; q;
    `invf:(((num->K)->L)->bool)->A`]
      GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC lk THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    MP_TAC rk THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THENL
   [INST_LE2_TAC THEN PERFECT_CASE_TAC `0` `2`
     (ISPECL ctx_vars GROUP_CONTINUOUS_DUALITY_LEFT_KERNEL_0)
     (ISPECL (ctx_vars @ [`1`; `0`]) GROUP_CONTINUOUS_DUALITY_RIGHT_KERNEL_SUC);
    INST_LE2_TAC THEN PERFECT_CASE_TAC `1` `1`
     (ISPECL (ctx_vars @ [`0`; `1`]) GROUP_CONTINUOUS_DUALITY_LEFT_KERNEL_SUC)
     (ISPECL (ctx_vars @ [`0`; `1`]) GROUP_CONTINUOUS_DUALITY_RIGHT_KERNEL_SUC);
    INST_LE2_TAC THEN PERFECT_CASE_TAC `2` `0`
     (ISPECL (ctx_vars @ [`1`; `0`]) GROUP_CONTINUOUS_DUALITY_LEFT_KERNEL_SUC)
     (ISPECL ctx_vars GROUP_CONTINUOUS_DUALITY_RIGHT_KERNEL_0)]);;

let GROUP_CONTINUOUS_DUALITY_DEVISSAGE_DUAL = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (act1:K->B->B) (act2:K->C->C) (act3:K->D->D)
    (actp:K->A->A) u v invf.
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        FINITE(group_carrier(FST M1)) /\ FINITE(group_carrier(FST M2)) /\
        FINITE(group_carrier(FST M3)) /\
        discrete_group_module r G top (ring_module r) actp /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        module_homomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 2,
           ring_module r) invf /\
        (!i. i <= 2
             ==> FINITE(group_carrier(FST(group_continuous_cohomology
                          G top M1 act1 i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top (dual_module r M1)
                          (hom_module_action G M1 act1 actp) i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top M3 act3 i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top (dual_module r M3)
                          (hom_module_action G M3 act3 actp) i)))) /\
        IMAGE (group_continuous_cohomology_map G top M3 act3 2 v)
              (group_carrier(FST(group_continuous_cohomology G top
                                 M2 act2 2))) =
        group_carrier(FST(group_continuous_cohomology G top M3 act3 2)) /\
        IMAGE (group_continuous_cohomology_map G top (dual_module r M1)
                 (hom_module_action G M1 act1 actp) 2
                 (dual_module_map M1 u))
              (group_carrier(FST(group_continuous_cohomology G top
                 (dual_module r M2) (hom_module_action G M2 act2 actp) 2))) =
        group_carrier(FST(group_continuous_cohomology G top
                 (dual_module r M1) (hom_module_action G M1 act1 actp) 2)) /\
        (!i. i <= 2
             ==> module_isomorphism r
                  (group_continuous_cohomology G top M1 act1 i,
                   dual_module r
                    (group_continuous_cohomology G top (dual_module r M1)
                       (hom_module_action G M1 act1 actp) (2 - i)))
                  (\x. RESTRICTION
                        (group_carrier(FST(group_continuous_cohomology
                           G top (dual_module r M1)
                           (hom_module_action G M1 act1 actp) (2 - i))))
                        (\y. invf(group_continuous_cup_product G top
                                  (ring_module r) actp
                                  (hom_module_action G M1 act1 actp)
                                  (\m f. f m) i (2 - i) x y)))) /\
        (!i. i <= 2
             ==> module_isomorphism r
                  (group_continuous_cohomology G top M3 act3 i,
                   dual_module r
                    (group_continuous_cohomology G top (dual_module r M3)
                       (hom_module_action G M3 act3 actp) (2 - i)))
                  (\x. RESTRICTION
                        (group_carrier(FST(group_continuous_cohomology
                           G top (dual_module r M3)
                           (hom_module_action G M3 act3 actp) (2 - i))))
                        (\y. invf(group_continuous_cup_product G top
                                  (ring_module r) actp
                                  (hom_module_action G M3 act3 actp)
                                  (\m f. f m) i (2 - i) x y))))
        ==> (!i. i <= 2
                 ==> FINITE(group_carrier(FST(group_continuous_cohomology
                              G top M2 act2 i))) /\
                     FINITE(group_carrier(FST(group_continuous_cohomology
                              G top (dual_module r M2)
                              (hom_module_action G M2 act2 actp) i)))) /\
            (!i. i <= 2
                 ==> module_isomorphism r
                      (group_continuous_cohomology G top M2 act2 i,
                       dual_module r
                        (group_continuous_cohomology G top (dual_module r M2)
                           (hom_module_action G M2 act2 actp) (2 - i)))
                      (\x. RESTRICTION
                            (group_carrier(FST(group_continuous_cohomology
                               G top (dual_module r M2)
                               (hom_module_action G M2 act2 actp) (2 - i))))
                            (\y. invf(group_continuous_cup_product G top
                                      (ring_module r) actp
                                      (hom_module_action G M2 act2 actp)
                                      (\m f. f m) i (2 - i) x y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  SUBGOAL_THEN
   `group_module r G (M1:B group#(A->B->B)) (act1:K->B->B) /\
    group_module r G (M2:C group#(A->C->C)) (act2:K->C->C) /\
    group_module r G (M3:D group#(A->D->D)) (act3:K->D->D) /\
    group_module r G (ring_module r) (actp:K->A->A)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (M1:B group#(A->B->B)) /\ module r (M2:C group#(A->C->C)) /\
    module r (M3:D group#(A->D->D))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology) (dual_module r M1)
      (hom_module_action G (M1:B group#(A->B->B)) (act1:K->B->B)
         (actp:K->A->A)) /\
    discrete_group_module r G top (dual_module r M2)
      (hom_module_action G (M2:C group#(A->C->C)) (act2:K->C->C) actp) /\
    discrete_group_module r G top (dual_module r M3)
      (hom_module_action G (M3:D group#(A->D->D)) (act3:K->D->D) actp)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
                 `M3:D group#(A->D->D)`; `u:B->C`; `v:C->D`]
    DUAL_MODULE_SHORT_EXACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism r G
     (dual_module r (M3:D group#(A->D->D)),dual_module r (M2:C group#(A->C->C)))
     (hom_module_action G M3 (act3:K->D->D) (actp:K->A->A),
      hom_module_action G M2 (act2:K->C->C) actp)
     (dual_module_map M2 (v:C->D)) /\
    group_module_homomorphism r G
     (dual_module r M2,dual_module r (M1:B group#(A->B->B)))
     (hom_module_action G M2 act2 actp,
      hom_module_action G M1 (act1:K->B->B) actp)
     (dual_module_map M1 (u:B->C))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= 2
        ==> FINITE(group_carrier(FST(group_continuous_cohomology
                     G (top:K topology) (M2:C group#(A->C->C))
                     (act2:K->C->C) i))) /\
            FINITE(group_carrier(FST(group_continuous_cohomology
                     G top (dual_module r M2)
                     (hom_module_action G M2 act2 (actp:K->A->A)) i)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M1:B group#(A->B->B)`; `act1:K->B->B`;
                     `M2:C group#(A->C->C)`; `act2:K->C->C`;
                     `M3:D group#(A->D->D)`; `act3:K->D->D`;
                     `u:B->C`; `v:C->D`; `i:num`]
        GROUP_CONTINUOUS_COHOMOLOGY_EXACTNESS_1);
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `dual_module r (M3:D group#(A->D->D))`;
                     `hom_module_action G (M3:D group#(A->D->D))
                        (act3:K->D->D) (actp:K->A->A)`;
                     `dual_module r (M2:C group#(A->C->C))`;
                     `hom_module_action G (M2:C group#(A->C->C))
                        (act2:K->C->C) (actp:K->A->A)`;
                     `dual_module r (M1:B group#(A->B->B))`;
                     `hom_module_action G (M1:B group#(A->B->B))
                        (act1:K->B->B) (actp:K->A->A)`;
                     `dual_module_map (M2:C group#(A->C->C)) (v:C->D)`;
                     `dual_module_map (M1:B group#(A->B->B)) (u:B->C)`;
                     `i:num`]
        GROUP_CONTINUOUS_COHOMOLOGY_EXACTNESS_1)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_EXACTNESS_IMP_GROUP_EXACTNESS) THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CARD_GROUP_EXACTNESS_LE)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`;
    `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
    `dual_module r (M1:B group#(A->B->B))`;
    `dual_module r (M2:C group#(A->C->C))`;
    `dual_module r (M3:D group#(A->D->D))`; `ring_module(r:A ring)`;
    `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `hom_module_action G (M1:B group#(A->B->B)) (act1:K->B->B) (actp:K->A->A)`;
    `hom_module_action G (M2:C group#(A->C->C)) (act2:K->C->C) (actp:K->A->A)`;
    `hom_module_action G (M3:D group#(A->D->D)) (act3:K->D->D) (actp:K->A->A)`;
    `actp:K->A->A`; `u:B->C`; `v:C->D`;
    `dual_module_map (M1:B group#(A->B->B)) (u:B->C)`;
    `dual_module_map (M2:C group#(A->C->C)) (v:C->D)`;
    `\(m:B) (f:B->A). f m`; `\(m:C) (f:C->A). f m`; `\(m:D) (f:D->A). f m`;
    `invf:(((num->K)->A)->bool)->A`]
   GROUP_CONTINUOUS_DUALITY_DEVISSAGE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC GROUP_MODULE_PAIRING_DUAL_EVAL THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) THEN
  TRY(SIMP_TAC[dual_module_map; RESTRICTION] THEN NO_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to an open subgroup (by the projection formula). For a        *)
(* subgroup h of G, a G-pairing b of M and N into P gives G-pairings of M    *)
(* with the coinduced module CoInd_h(N) into CoInd_h(P), and of CoInd_h(M)   *)
(* with N (GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP, _LEFT). For h open, the  *)
(* Shapiro map Sh has a right inverse that is an r-isomorphism               *)
(* (GROUP_CONTINUOUS_SHAPIRO_INVERSE), and for any right inverse sh the      *)
(* corestriction H(tr) o sh after restriction is multiplication by the index *)
(* (GROUP_CONTINUOUS_CORESTRICTION_RESTRICTION_EXPLICIT, an explicit form of *)
(* GROUP_CONTINUOUS_CORESTRICTION_RESTRICTION). Sh(x u Y) = res(x) u Sh(Y)   *)
(* (GROUP_CONTINUOUS_SHAPIRO_CUP_PRODUCT, _LEFT) and H(tr)(x u Y) = x u      *)
(* H(tr)(Y) for the trace tr of GROUP_COINDUCED_TRACE                        *)
(* (GROUP_CONTINUOUS_COINDUCED_TRACE_CUP_PRODUCT, _LEFT) give the projection *)
(* formulas cor(res(x) u y) = x u cor(y) and cor(x u res(y)) = cor(x) u y    *)
(* (GROUP_CONTINUOUS_CORESTRICTION_CUP_PRODUCT, _LEFT). If the index is a    *)
(* unit in r, H^2(h,P) and H^2(G,P) are isomorphic to r, and theta_i is      *)
(* bijective over h for every isomorphism of H^2(h,P) with r, then theta_i   *)
(* is bijective over G for i <= 2 (GROUP_CONTINUOUS_DUALITY_RESTRICTION: cor *)
(* is onto H^2(G,P), hence bijective, and both kernels vanish because        *)
(* restriction is injective).                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        h subgroup_of G
        ==> group_module_pairing r G
             (M,group_coinduced G h N act2,group_coinduced G h P act3)
             (act1,group_coinduced_action G,group_coinduced_action G)
             (\m f. RESTRICTION (group_carrier G) (\x. b (act1 x m) (f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    concl th = `group_module r (G:K group) (M:B group#(A->B->B)) act1`)) THEN
  SUBGOAL_THEN `!x. x IN h ==> (x:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act2:K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act2:K->C->C`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!m f. m IN group_carrier(FST(M:B group#(A->B->B))) /\
          f IN group_carrier(FST(group_coinduced G h (N:C group#(A->C->C))
                                   (act2:K->C->C)))
          ==> RESTRICTION (group_carrier G)
                (\x. (b:B->C->D) ((act1:K->B->B) x m) ((f:K->C) x)) IN
              group_carrier(FST(group_coinduced G h (P:D group#(A->D->D))
                                  (act3:K->D->D)))`
  (LABEL_TAC "mem") THENL
   [MAP_EVERY X_GEN_TAC [`m:B`; `f:K->C`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
                    IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_pairing] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:K->C` THEN REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `m:B` THEN DISCH_TAC THEN
      USE_THEN "mem" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `m:B` THEN DISCH_TAC THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN
      USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`g:K`; `m:B`; `f:K->C`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]]);;

let GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP_LEFT = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    (act1:K->B->B) act2 act3 b h.
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        h subgroup_of G
        ==> group_module_pairing r G
             (group_coinduced G h M act1,N,group_coinduced G h P act3)
             (group_coinduced_action G,act2,group_coinduced_action G)
             (\f n. RESTRICTION (group_carrier G) (\x. b (f x) (act2 x n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    concl th = `group_module r (G:K group) (N:C group#(A->C->C)) act2`)) THEN
  SUBGOAL_THEN `!x. x IN h ==> (x:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!f n. f IN group_carrier(FST(group_coinduced G h (M:B group#(A->B->B))
                                   (act1:K->B->B))) /\
          n IN group_carrier(FST(N:C group#(A->C->C)))
          ==> RESTRICTION (group_carrier G)
                (\x. (b:B->C->D) ((f:K->B) x) ((act2:K->C->C) x n)) IN
              group_carrier(FST(group_coinduced G h (P:D group#(A->D->D))
                                  (act3:K->D->D)))`
  (LABEL_TAC "mem") THENL
   [MAP_EVERY X_GEN_TAC [`f:K->B`; `n:C`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
                    IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_pairing] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:C` THEN DISCH_TAC THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
      USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `f:K->B` THEN REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:C` THEN DISCH_TAC THEN
      USE_THEN "mem" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`g:K`; `f:K->B`; `n:C`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]]);;

let GROUP_CONTINUOUS_SHAPIRO_INVERSE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) h n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        h subgroup_of G /\ open_in top h
        ==> ?sh. module_isomorphism r
                  (group_continuous_cohomology (subgroup_generated G h)
                     (subtopology top h) M act n,
                   group_continuous_cohomology G top
                     (group_coinduced G h M act) (group_coinduced_action G) n)
                  sh /\
                 !z. z IN group_carrier(FST(group_continuous_cohomology
                            (subgroup_generated G h) (subtopology top h)
                            M act n))
                     ==> sh z IN
                         group_carrier(FST(group_continuous_cohomology G top
                            (group_coinduced G h M act)
                            (group_coinduced_action G) n)) /\
                         group_continuous_shapiro_map G top h M act n (sh z) =
                         z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (M:B group#(A->B->B)) (act:K->B->B) /\
    profinite_group (subgroup_generated G h) (subtopology top h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP;
                 PROFINITE_GROUP_OPEN_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`]
                DISCRETE_GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`; `n:num`]
                GROUP_CONTINUOUS_SHAPIRO_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_continuous_cohomology (G:K group) top
       (group_coinduced G h (M:B group#(A->B->B)) act)
       (group_coinduced_action G) n`;
    `group_continuous_cohomology (subgroup_generated (G:K group) h)
       (subtopology top h) (M:B group#(A->B->B)) (act:K->B->B) n`;
    `group_continuous_shapiro_map (G:K group) top h
       (M:B group#(A->B->B)) act n`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sh:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
      is_comb(concl th) &&
      rand(concl th) =
        `sh:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)`)) THEN
  SIMP_TAC[]);;

let GROUP_CONTINUOUS_CORESTRICTION_RESTRICTION_EXPLICIT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) h n sh x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        h subgroup_of G /\ open_in top h /\
        (!z. z IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G h) (subtopology top h) M act n))
             ==> sh z IN group_carrier(FST(group_continuous_cohomology G top
                    (group_coinduced G h M act)
                      (group_coinduced_action G) n)) /\
                 group_continuous_shapiro_map G top h M act n (sh z) = z) /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> group_continuous_cohomology_map G top M act n
              (\f. group_sum (FST M) {left_coset G g h |g| g IN group_carrier G}
                     (\X. act (@g. g IN X) (f(group_inv G (@g. g IN X)))))
              (sh(group_continuous_restriction G top h M act n x)) =
            group_pow (FST(group_continuous_cohomology G top M act n)) x
              (CARD {left_coset G g h |g| g IN group_carrier G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  SUBGOAL_THEN `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (M:B group#(A->B->B)) (act:K->B->B) /\
    profinite_group (subgroup_generated G h) (subtopology top h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP;
                 PROFINITE_GROUP_OPEN_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`]
                DISCRETE_GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`]
    GROUP_COINDUCED_EMBEDDING_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tr = \f. group_sum (FST(M:B group#(A->B->B)))
              {left_coset G g h |g| g IN group_carrier G}
              (\X. (act:K->B->B) (@g. g IN X)
                     (f(group_inv G (@g. g IN X))))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`; `n:num`]
                GROUP_CONTINUOUS_SHAPIRO_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
    `group_coinduced_action G:K->(K->B)->(K->B)`;
    `group_coinduced_embedding G (act:K->B->B)`; `n:num`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`; `n:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_RESTRICTION_SHAPIRO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_continuous_shapiro_map G (top:K topology) h (M:B group#(A->B->B))
      (act:K->B->B) n
      (group_continuous_cohomology_map G top (group_coinduced G h M act)
         (group_coinduced_action G) n (group_coinduced_embedding G act) x) IN
    group_carrier(FST(group_continuous_cohomology (subgroup_generated G h)
                        (subtopology top h) M act n))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sh:(((num->K)->B)->bool)->(((num->K)->K->B)->bool))
     (group_continuous_shapiro_map G (top:K topology) h (M:B group#(A->B->B))
        (act:K->B->B) n
        (group_continuous_cohomology_map G top (group_coinduced G h M act)
           (group_coinduced_action G) n (group_coinduced_embedding G act) x)) =
    group_continuous_cohomology_map G top (group_coinduced G h M act)
      (group_coinduced_action G) n (group_coinduced_embedding G act) x`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `group_continuous_shapiro_map G (top:K topology) h (M:B group#(A->B->B))
        (act:K->B->B) n
        (group_continuous_cohomology_map G top (group_coinduced G h M act)
           (group_coinduced_action G) n (group_coinduced_embedding G act) x)` o
     check (fun th -> is_forall(concl th) &&
       can (find_term ((=)
         `sh:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)`))
           (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
                [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
             "module_isomorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
    `group_coinduced_action G:K->(K->B)->(K->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `group_coinduced_embedding G (act:K->B->B)`; `tr:(K->B)->B`; `n:num`;
    `x:((num->K)->B)->bool`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `(tr:(K->B)->B) o group_coinduced_embedding G (act:K->B->B)`;
    `\m. group_pow (FST(M:B group#(A->B->B))) m
          (CARD {left_coset G g h |g| g IN group_carrier (G:K group)})`;
    `n:num`; `x:((num->K)->B)->bool`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC
       [`group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
        `group_coinduced_action G:K->(K->B)->(K->B)`] THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "tr" THEN ASM_SIMP_TAC[o_THM]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_MAP_POW THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_SHAPIRO_CUP_PRODUCT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (act1:K->B->B) act2 act3 b h p q x y.
        profinite_group G top /\ h subgroup_of G /\ open_in top h /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act1 p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top
               (group_coinduced G h N act2) (group_coinduced_action G) q))
        ==> group_continuous_shapiro_map G top h P act3 (p + q)
             (group_continuous_cup_product G top (group_coinduced G h P act3)
                (group_coinduced_action G) (group_coinduced_action G)
                (\m f. RESTRICTION (group_carrier G)
                         (\x. b (act1 x m) (f x))) p q x y) =
            group_continuous_cup_product (subgroup_generated G h)
             (subtopology top h) P act3 act2 b p q
             (group_continuous_restriction G top h M act1 p x)
             (group_continuous_shapiro_map G top h N act2 q y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN
   `profinite_group (subgroup_generated G h) (subtopology (top:K topology) h) /\
    topological_group (subgroup_generated G h) (subtopology top h) /\
    group_homomorphism (subgroup_generated G h,G) (\x:K. x) /\
    continuous_map (subtopology top h,top) (\x:K. x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP] THEN
    ASM_SMT_TAC[profinite_group; PROFINITE_GROUP_OPEN_SUBGROUP;
                  GROUP_HOMOMORPHISM_INCLUSION;
                  CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated (G:K group) h)
      (subtopology (top:K topology) h) (M:B group#(A->B->B)) (act1:K->B->B) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (N:C group#(A->C->C)) (act2:K->C->C) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) (act3:K->D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
      (group_coinduced G h (N:C group#(A->C->C)) act2)
      (group_coinduced_action G) /\
    discrete_group_module r G top
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
                 `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
                 `b:B->C->D`; `h:K->bool`]
    GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G h) = (h:K->bool)`
  ASSUME_TAC THENL
  [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:K. z IN h ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act2:K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act2:K->C->C`; `h:K->bool`]
                   MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`]
                   MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evP")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evN")) THEN
  UNDISCH_TAC
   `(x:((num->K)->B)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (M:B group#(A->B->B)) act1 p))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act1:K->B->B`; `p:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->K->C)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (group_coinduced G h (N:C group#(A->C->C)) act2)
      (group_coinduced_action G) q))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `group_coinduced (G:K group) h (N:C group#(A->C->C))
                    (act2:K->C->C)`;
                 `group_coinduced_action G:K->(K->C)->(K->C)`; `q:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(num->K)->K->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cup_cochain G (group_coinduced_action G)
      (\m f. RESTRICTION (group_carrier G)
               (\x. (b:B->C->D) ((act1:K->B->B) x m) (f x))) p q
      (f:(num->K)->B) (k:(num->K)->K->C) IN
    group_continuous_cocycles G (top:K topology)
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G) (p + q) /\
    RESTRICTION (group_tuples (subgroup_generated G h) p) f IN
    group_continuous_cocycles (subgroup_generated G h) (subtopology top h)
      (M:B group#(A->B->B)) act1 p /\
    group_compatible_cochain_map (subgroup_generated G h) q (\x:K. x)
      (\F:K->C. F(group_id G)) k IN
    group_continuous_cocycles (subgroup_generated G h) (subtopology top h)
      (N:C group#(A->C->C)) (act2:K->C->C) q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_CUP_COCHAIN_CONTINUOUS_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `M:B group#(A->B->B)`;
        `group_coinduced (G:K group) h (N:C group#(A->C->C)) (act2:K->C->C)`;
        `act1:K->B->B`] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `subgroup_generated (G:K group) h`;
                     `subtopology (top:K topology) h`;
                     `M:B group#(A->B->B)`; `act1:K->B->B`;
                     `M:B group#(A->B->B)`; `act1:K->B->B`;
                     `\x:K. x`; `\x:B. x`; `p:num`; `f:(num->K)->B`]
        GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
      REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; MODULE_HOMOMORPHISM_ID] THEN
      ASM_MESON_TAC[group_module];
      MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `G:K group`; `top:K topology`;
        `group_coinduced (G:K group) h (N:C group#(A->C->C)) (act2:K->C->C)`;
        `group_coinduced_action G:K->(K->C)->(K->C)`] THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
      ASM_SMT_TAC[discrete_group_module]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `group_coinduced (G:K group) h (N:C group#(A->C->C)) (act2:K->C->C)`;
    `group_coinduced (G:K group) h (P:D group#(A->D->D)) (act3:K->D->D)`;
    `act1:K->B->B`; `group_coinduced_action G:K->(K->C)->(K->C)`;
    `group_coinduced_action G:K->(K->D)->(K->D)`;
    `\m f. RESTRICTION (group_carrier G)
             (\x. (b:B->C->D) ((act1:K->B->B) x m) ((f:K->C) x))`;
    `p:num`; `q:num`] GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) h`;
    `subtopology (top:K topology) h`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
    `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `act1:K->B->B`; `h:K->bool`; `p:num`] GROUP_CONTINUOUS_RESTRICTION) THEN
  REWRITE_TAC[group_continuous_shapiro_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
     `subgroup_generated (G:K group) h`; `subtopology (top:K topology) h`;
     `group_coinduced (G:K group) h (N:C group#(A->C->C)) (act2:K->C->C)`;
     `group_coinduced_action G:K->(K->C)->(K->C)`;
     `N:C group#(A->C->C)`; `act2:K->C->C`; `\x:K. x`;
     `\F:K->C. F(group_id G)`; `q:num`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
     `subgroup_generated (G:K group) h`; `subtopology (top:K topology) h`;
     `group_coinduced (G:K group) h (P:D group#(A->D->D)) (act3:K->D->D)`;
     `group_coinduced_action G:K->(K->D)->(K->D)`;
     `P:D group#(A->D->D)`; `act3:K->D->D`; `\x:K. x`;
     `\F:K->D. F(group_id G)`; `p + q:num`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_PAIRING_SUBGROUP_GENERATED] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[group_compatible_cochain_map; group_cup_cochain; o_DEF;
              ETA_AX] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `t:num->K` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:num->K) IN group_tuples (G:K group) (p + q) /\
    t IN group_tuples (subgroup_generated G h) p /\
    (\i. t(p + i)) IN group_tuples (subgroup_generated G h) q /\
    (\i. t(p + i)) IN group_tuples G q /\
    t IN group_tuples G p /\
    group_tuple_product G p t IN h /\
    group_tuple_product G p t IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples (subgroup_generated G h)
                 (p + q)` THEN
    ASM_REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!i. i < p ==> (t:num->K) i IN h` ASSUME_TAC THENL
     [ASM_SMT_TAC[ARITH_RULE `(i:num) < p ==> i < p + q`]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[ARITH_RULE `(i:num) < q ==> p + i < p + q`];
      ASM_SMT_TAC[ARITH_RULE `(i:num) < q ==> p + i < p + q`];
      ASM_SMT_TAC[];
      MP_TAC(ISPECL [`subgroup_generated (G:K group) h`; `p:num`; `t:num->K`]
        GROUP_TUPLE_PRODUCT) THEN
      ASM_REWRITE_TAC[GROUP_TUPLE_PRODUCT_SUBGROUP_GENERATED];
      MP_TAC(ISPECL [`G:K group`; `p:num`; `t:num->K`] GROUP_TUPLE_PRODUCT) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (r:A ring) (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:(num->K)->B) t IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(num->K)->B) IN group_continuous_cocycles G (top:K topology)
                   (M:B group#(A->B->B)) act1 p` THEN
    REWRITE_TAC[group_continuous_cocycles; IN_INTER] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
      `module (r:A ring) (M:B group#(A->B->B))`)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (group_coinduced (G:K group) h (N:C group#(A->C->C)) act2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(k:(num->K)->K->C) (\i. t(p + i)) IN
    group_carrier(FST(group_coinduced (G:K group) h (N:C group#(A->C->C))
                        (act2:K->C->C)))`
  MP_TAC THENL
   [UNDISCH_TAC `(k:(num->K)->K->C) IN group_continuous_cocycles G
       (top:K topology) (group_coinduced G h (N:C group#(A->C->C)) act2)
       (group_coinduced_action G) q` THEN
    REWRITE_TAC[group_continuous_cocycles; IN_INTER] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
      `module (r:A ring) (group_coinduced (G:K group) h
         (N:C group#(A->C->C)) act2)`)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; group_coinduced_action; GROUP_ID; GROUP_MUL_LID;
               GROUP_TUPLE_PRODUCT_SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN
   `(k:(num->K)->K->C) (\i. t(p + i)) (group_tuple_product G p t) =
    act2 (group_tuple_product G p t) (k (\i. t(p + i)) (group_id G))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`group_tuple_product G p (t:num->K)`;
                                  `group_id G:K`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `act2:K->C->C`)) (concl th) &&
      can (find_term ((=) `k:(num->K)->K->C`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
      concl th = `group_module r (G:K group) (M:B group#(A->B->B)) act1`)) THEN
  ASM_SIMP_TAC[]);;

let GROUP_CONTINUOUS_SHAPIRO_CUP_PRODUCT_LEFT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (act1:K->B->B) act2 act3 b h p q x y.
        profinite_group G top /\ h subgroup_of G /\ open_in top h /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        x IN group_carrier(FST(group_continuous_cohomology G top
               (group_coinduced G h M act1) (group_coinduced_action G) p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top N act2 q))
        ==> group_continuous_shapiro_map G top h P act3 (p + q)
             (group_continuous_cup_product G top (group_coinduced G h P act3)
                (group_coinduced_action G) act2
                (\f n. RESTRICTION (group_carrier G)
                         (\x. b (f x) (act2 x n))) p q x y) =
            group_continuous_cup_product (subgroup_generated G h)
             (subtopology top h) P act3 act2 b p q
             (group_continuous_shapiro_map G top h M act1 p x)
             (group_continuous_restriction G top h N act2 q y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN
   `profinite_group (subgroup_generated G h) (subtopology (top:K topology) h) /\
    topological_group (subgroup_generated G h) (subtopology top h) /\
    group_homomorphism (subgroup_generated G h,G) (\x:K. x) /\
    continuous_map (subtopology top h,top) (\x:K. x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP] THEN
    ASM_SMT_TAC[profinite_group; PROFINITE_GROUP_OPEN_SUBGROUP;
                  GROUP_HOMOMORPHISM_INCLUSION;
                  CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated (G:K group) h)
      (subtopology (top:K topology) h) (M:B group#(A->B->B)) (act1:K->B->B) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (N:C group#(A->C->C)) (act2:K->C->C) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) (act3:K->D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
      (group_coinduced G h (M:B group#(A->B->B)) act1)
      (group_coinduced_action G) /\
    discrete_group_module r G top
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
                 `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
                 `b:B->C->D`; `h:K->bool`]
    GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G h) = (h:K->bool)`
  ASSUME_TAC THENL
  [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:K. z IN h ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `h:K->bool`]
                   MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`]
                   MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evP")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "evM")) THEN
  UNDISCH_TAC
   `(x:((num->K)->K->B)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (group_coinduced G h (M:B group#(A->B->B)) act1)
      (group_coinduced_action G) p))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `group_coinduced (G:K group) h (M:B group#(A->B->B))
                    (act1:K->B->B)`;
                 `group_coinduced_action G:K->(K->B)->(K->B)`; `p:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC
   `(y:((num->K)->C)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (N:C group#(A->C->C)) act2 q))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `N:C group#(A->C->C)`; `act2:K->C->C`; `q:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(num->K)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_cup_cochain G (act2:K->C->C)
      (\f n. RESTRICTION (group_carrier G)
               (\x. (b:B->C->D) (f x) (act2 x n))) p q
      (f:(num->K)->K->B) (k:(num->K)->C) IN
    group_continuous_cocycles G (top:K topology)
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G) (p + q) /\
    group_compatible_cochain_map (subgroup_generated G h) p (\x:K. x)
      (\F:K->B. F(group_id G)) f IN
    group_continuous_cocycles (subgroup_generated G h) (subtopology top h)
      (M:B group#(A->B->B)) (act1:K->B->B) p /\
    RESTRICTION (group_tuples (subgroup_generated G h) q) k IN
    group_continuous_cocycles (subgroup_generated G h) (subtopology top h)
      (N:C group#(A->C->C)) act2 q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_CUP_COCHAIN_CONTINUOUS_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`;
        `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act1:K->B->B)`;
        `N:C group#(A->C->C)`;
        `group_coinduced_action G:K->(K->B)->(K->B)`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `G:K group`; `top:K topology`;
        `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act1:K->B->B)`;
        `group_coinduced_action G:K->(K->B)->(K->B)`] THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
      ASM_SMT_TAC[discrete_group_module];
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `subgroup_generated (G:K group) h`;
                     `subtopology (top:K topology) h`;
                     `N:C group#(A->C->C)`; `act2:K->C->C`;
                     `N:C group#(A->C->C)`; `act2:K->C->C`;
                     `\x:K. x`; `\x:C. x`; `q:num`; `k:(num->K)->C`]
        GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
      REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; MODULE_HOMOMORPHISM_ID] THEN
      ASM_MESON_TAC[group_module]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`;
    `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act1:K->B->B)`;
    `N:C group#(A->C->C)`;
    `group_coinduced (G:K group) h (P:D group#(A->D->D)) (act3:K->D->D)`;
    `group_coinduced_action G:K->(K->B)->(K->B)`; `act2:K->C->C`;
    `group_coinduced_action G:K->(K->D)->(K->D)`;
    `\f n. RESTRICTION (group_carrier G)
             (\x. (b:B->C->D) ((f:K->B) x) ((act2:K->C->C) x n))`;
    `p:num`; `q:num`] GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) h`;
    `subtopology (top:K topology) h`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
    `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
   GROUP_CONTINUOUS_CUP_PRODUCT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `N:C group#(A->C->C)`;
    `act2:K->C->C`; `h:K->bool`; `q:num`] GROUP_CONTINUOUS_RESTRICTION) THEN
  REWRITE_TAC[group_continuous_shapiro_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
     `subgroup_generated (G:K group) h`; `subtopology (top:K topology) h`;
     `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act1:K->B->B)`;
     `group_coinduced_action G:K->(K->B)->(K->B)`;
     `M:B group#(A->B->B)`; `act1:K->B->B`; `\x:K. x`;
     `\F:K->B. F(group_id G)`; `p:num`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
     `subgroup_generated (G:K group) h`; `subtopology (top:K topology) h`;
     `group_coinduced (G:K group) h (P:D group#(A->D->D)) (act3:K->D->D)`;
     `group_coinduced_action G:K->(K->D)->(K->D)`;
     `P:D group#(A->D->D)`; `act3:K->D->D`; `\x:K. x`;
     `\F:K->D. F(group_id G)`; `p + q:num`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_PAIRING_SUBGROUP_GENERATED] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[group_compatible_cochain_map; group_cup_cochain; o_DEF;
              ETA_AX] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `t:num->K` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:num->K) IN group_tuples (G:K group) (p + q) /\
    t IN group_tuples (subgroup_generated G h) p /\
    (\i. t(p + i)) IN group_tuples (subgroup_generated G h) q /\
    (\i. t(p + i)) IN group_tuples G q /\
    group_tuple_product G p t IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples (subgroup_generated G h)
                 (p + q)` THEN
    ASM_REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[ARITH_RULE `(i:num) < p ==> i < p + q`];
      ASM_SMT_TAC[ARITH_RULE `(i:num) < q ==> p + i < p + q`];
      ASM_SMT_TAC[ARITH_RULE `(i:num) < q ==> p + i < p + q`];
      MP_TAC(ISPECL [`G:K group`; `p:num`; `t:num->K`] GROUP_TUPLE_PRODUCT) THEN
      ASM_SMT_TAC[ARITH_RULE `(i:num) < p ==> i < p + q`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (r:A ring) (N:C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:(num->K)->C) (\i. t(p + i)) IN
                group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(k:(num->K)->C) IN group_continuous_cocycles G (top:K topology)
                   (N:C group#(A->C->C)) act2 q` THEN
    REWRITE_TAC[group_continuous_cocycles; IN_INTER] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
      `module (r:A ring) (N:C group#(A->C->C))`)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    concl th = `group_module r (G:K group) (N:C group#(A->C->C)) act2`)) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_TUPLE_PRODUCT_SUBGROUP_GENERATED]);;

let GROUP_CONTINUOUS_COINDUCED_TRACE_CUP_PRODUCT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (act1:K->B->B) act2 act3 b h p q x y.
        profinite_group G top /\ h subgroup_of G /\ open_in top h /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act1 p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top
               (group_coinduced G h N act2) (group_coinduced_action G) q))
        ==> group_continuous_cohomology_map G top P act3 (p + q)
              (\f. group_sum (FST P) {left_coset G g h |g| g IN group_carrier G}
                     (\X. act3 (@g. g IN X) (f(group_inv G (@g. g IN X)))))
              (group_continuous_cup_product G top (group_coinduced G h P act3)
                 (group_coinduced_action G) (group_coinduced_action G)
                 (\m f. RESTRICTION (group_carrier G)
                          (\x. b (act1 x m) (f x))) p q x y) =
            group_continuous_cup_product G top P act3 act2 b p q x
              (group_continuous_cohomology_map G top N act2 q
                 (\f. group_sum (FST N)
                        {left_coset G g h |g| g IN group_carrier G}
                        (\X. act2 (@g. g IN X) (f(group_inv G (@g. g IN X)))))
                 y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset G g (h:K->bool) |g| g IN group_carrier G}
        ==> (@g. g IN X) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(g:K) IN left_coset G g h` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `(@x:K. x IN left_coset G g h) IN left_coset G g h`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `(s:K->bool) SUBSET t ==> (x:K) IN s ==> x IN t`) THEN
    MATCH_MP_TAC LEFT_COSET THEN ASM_SMT_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated (G:K group) h)
      (subtopology (top:K topology) h) (N:C group#(A->C->C)) (act2:K->C->C) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) (act3:K->D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
      (group_coinduced G h (N:C group#(A->C->C)) act2)
      (group_coinduced_action G) /\
    discrete_group_module r G top
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
                 `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
                 `b:B->C->D`; `h:K->bool`]
    GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act2:K->C->C`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    concl th = `group_module r (G:K group) (M:B group#(A->B->B)) act1`)) THEN
  SUBGOAL_THEN
   `abelian_group(FST(N:C group#(A->C->C))) /\
    abelian_group(FST(P:D group#(A->D->D)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module; MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m f. m IN group_carrier(FST(M:B group#(A->B->B))) /\
          f IN group_carrier(FST(group_coinduced (G:K group) h
                 (N:C group#(A->C->C)) (act2:K->C->C)))
          ==> group_sum (FST(P:D group#(A->D->D)))
                {left_coset G g h |g| g IN group_carrier G}
                (\X. (act3:K->D->D) (@g. g IN X)
                       (RESTRICTION (group_carrier G)
                         (\x. (b:B->C->D) ((act1:K->B->B) x m) (f x))
                         (group_inv G (@g. g IN X)))) =
              b ((\x:B. x) m)
                (group_sum (FST N) {left_coset G g h |g| g IN group_carrier G}
                  (\X. act2 (@g. g IN X)
                   ((f:K->C) (group_inv G (@g. g IN X)))))`
  (LABEL_TAC "tr") THENL
   [MAP_EVERY X_GEN_TAC [`m:B`; `f:K->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier G
          ==> (f:K->C) z IN group_carrier(FST(N:C group#(A->C->C)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(f:K->C) IN group_carrier(FST(group_coinduced (G:K group) h
                    (N:C group#(A->C->C)) (act2:K->C->C)))` THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                     `act2:K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`FST(N:C group#(A->C->C))`; `FST(P:D group#(A->D->D))`;
                   `(b:B->C->D) m`;
                   `{left_coset G g (h:K->bool) |g| g IN group_carrier G}`;
                   `\X. (act2:K->C->C) (@g:K. g IN X)
                          ((f:K->C)(group_inv G (@g. g IN X)))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{left_coset G g (h:K->bool) |g| g IN group_carrier G}` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP GROUP_MODULE_ACTION (ASSUME
          `group_module r (G:K group) (N:C group#(A->C->C)) act2`)))) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    ABBREV_TAC `gX = @g:K. g IN X` THEN
    SUBGOAL_THEN `(gX:K) IN group_carrier G /\ group_inv G gX IN
                  group_carrier G`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "gX" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(act3:K->D->D) gX ((b:B->C->D) ((act1:K->B->B) (group_inv G gX) m)
                          ((f:K->C) (group_inv G gX))) =
      b (act1 gX (act1 (group_inv G gX) m))
        ((act2:K->C->C) gX (f (group_inv G gX)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`gX:K`; `group_inv G gX:K`; `m:B`] o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_mul (G:K group)`)) (concl th) &&
        can (find_term ((=) `act1:K->B->B`)) (concl th) &&
        not(can (find_term ((=) `b:B->C->D`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SIMP_TAC[GROUP_MUL_RINV; ASSUME `(gX:K) IN group_carrier G`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `group_coinduced (G:K group) h (N:C group#(A->C->C)) (act2:K->C->C)`;
    `group_coinduced (G:K group) h (P:D group#(A->D->D)) (act3:K->D->D)`;
    `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
    `act1:K->B->B`; `group_coinduced_action G:K->(K->C)->(K->C)`;
    `group_coinduced_action G:K->(K->D)->(K->D)`;
    `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `\m f. RESTRICTION (group_carrier G)
             (\x. (b:B->C->D) ((act1:K->B->B) x m) ((f:K->C) x))`;
    `b:B->C->D`; `\x:B. x`;
    `\f. group_sum (FST(N:C group#(A->C->C)))
           {left_coset G g (h:K->bool) |g| g IN group_carrier G}
           (\X. (act2:K->C->C) (@g. g IN X)
            ((f:K->C)(group_inv G (@g. g IN X))))`;
    `\f. group_sum (FST(P:D group#(A->D->D)))
           {left_coset G g (h:K->bool) |g| g IN group_carrier G}
           (\X. (act3:K->D->D) (@g. g IN X)
            ((f:K->D)(group_inv G (@g. g IN X))))`;
    `p:num`; `q:num`; `x:((num->K)->B)->bool`; `y:((num->K)->K->C)->bool`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP_CUP_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
    USE_THEN "tr" (ACCEPT_TAC o REWRITE_RULE[]);
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act1:K->B->B`; `p:num`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_ID) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_continuous_compatible_cohomology_map;
              group_continuous_cohomology_map;
              GROUP_COCHAIN_MAP_AS_COMPATIBLE]);;

let GROUP_CONTINUOUS_COINDUCED_TRACE_CUP_PRODUCT_LEFT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (act1:K->B->B) act2 act3 b h p q x y.
        profinite_group G top /\ h subgroup_of G /\ open_in top h /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        x IN group_carrier(FST(group_continuous_cohomology G top
               (group_coinduced G h M act1) (group_coinduced_action G) p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top N act2 q))
        ==> group_continuous_cohomology_map G top P act3 (p + q)
              (\f. group_sum (FST P) {left_coset G g h |g| g IN group_carrier G}
                     (\X. act3 (@g. g IN X) (f(group_inv G (@g. g IN X)))))
              (group_continuous_cup_product G top (group_coinduced G h P act3)
                 (group_coinduced_action G) act2
                 (\f n. RESTRICTION (group_carrier G)
                          (\x. b (f x) (act2 x n))) p q x y) =
            group_continuous_cup_product G top P act3 act2 b p q
              (group_continuous_cohomology_map G top M act1 p
                 (\f. group_sum (FST M)
                        {left_coset G g h |g| g IN group_carrier G}
                        (\X. act1 (@g. g IN X) (f(group_inv G (@g. g IN X)))))
                 x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset G g (h:K->bool) |g| g IN group_carrier G}
        ==> (@g. g IN X) IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(g:K) IN left_coset G g h` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `(@x:K. x IN left_coset G g h) IN left_coset G g h`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `(s:K->bool) SUBSET t ==> (x:K) IN s ==> x IN t`) THEN
    MATCH_MP_TAC LEFT_COSET THEN ASM_SMT_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated (G:K group) h)
      (subtopology (top:K topology) h) (M:B group#(A->B->B)) (act1:K->B->B) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) (act3:K->D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
      (group_coinduced G h (M:B group#(A->B->B)) act1)
      (group_coinduced_action G) /\
    discrete_group_module r G top
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
                 `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
                 `b:B->C->D`; `h:K->bool`]
    GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    concl th = `group_module r (G:K group) (N:C group#(A->C->C)) act2`)) THEN
  SUBGOAL_THEN
   `abelian_group(FST(M:B group#(A->B->B))) /\
    abelian_group(FST(P:D group#(A->D->D)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module; MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f n. f IN group_carrier(FST(group_coinduced (G:K group) h
                 (M:B group#(A->B->B)) (act1:K->B->B))) /\
          n IN group_carrier(FST(N:C group#(A->C->C)))
          ==> group_sum (FST(P:D group#(A->D->D)))
                {left_coset G g h |g| g IN group_carrier G}
                (\X. (act3:K->D->D) (@g. g IN X)
                       (RESTRICTION (group_carrier G)
                         (\x. (b:B->C->D) ((f:K->B) x) ((act2:K->C->C) x n))
                         (group_inv G (@g. g IN X)))) =
              b (group_sum (FST M) {left_coset G g h |g| g IN group_carrier G}
                  (\X. act1 (@g. g IN X) (f (group_inv G (@g. g IN X)))))
                ((\x:C. x) n)`
  (LABEL_TAC "tr") THENL
   [MAP_EVERY X_GEN_TAC [`f:K->B`; `n:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier G
          ==> (f:K->B) z IN group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(f:K->B) IN group_carrier(FST(group_coinduced (G:K group) h
                    (M:B group#(A->B->B)) (act1:K->B->B)))` THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act1:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(P:D group#(A->D->D))`;
                   `\x. (b:B->C->D) x n`;
                   `{left_coset G g (h:K->bool) |g| g IN group_carrier G}`;
                   `\X. (act1:K->B->B) (@g:K. g IN X)
                          ((f:K->B)(group_inv G (@g. g IN X)))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{left_coset G g (h:K->bool) |g| g IN group_carrier G}` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP GROUP_MODULE_ACTION (ASSUME
          `group_module r (G:K group) (M:B group#(A->B->B)) act1`)))) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    ABBREV_TAC `gX = @g:K. g IN X` THEN
    SUBGOAL_THEN `(gX:K) IN group_carrier G /\ group_inv G gX IN
                  group_carrier G`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "gX" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(act3:K->D->D) gX ((b:B->C->D) ((f:K->B) (group_inv G gX))
                          ((act2:K->C->C) (group_inv G gX) n)) =
      b ((act1:K->B->B) gX (f (group_inv G gX)))
        (act2 gX (act2 (group_inv G gX) n))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`gX:K`; `group_inv G gX:K`; `n:C`] o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_mul (G:K group)`)) (concl th) &&
        can (find_term ((=) `act2:K->C->C`)) (concl th) &&
        not(can (find_term ((=) `b:B->C->D`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SIMP_TAC[GROUP_MUL_RINV; ASSUME `(gX:K) IN group_carrier G`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`;
    `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act1:K->B->B)`;
    `N:C group#(A->C->C)`;
    `group_coinduced (G:K group) h (P:D group#(A->D->D)) (act3:K->D->D)`;
    `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
    `group_coinduced_action G:K->(K->B)->(K->B)`; `act2:K->C->C`;
    `group_coinduced_action G:K->(K->D)->(K->D)`;
    `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `\f n. RESTRICTION (group_carrier G)
             (\x. (b:B->C->D) ((f:K->B) x) ((act2:K->C->C) x n))`;
    `b:B->C->D`;
    `\f. group_sum (FST(M:B group#(A->B->B)))
           {left_coset G g (h:K->bool) |g| g IN group_carrier G}
           (\X. (act1:K->B->B) (@g. g IN X)
            ((f:K->B)(group_inv G (@g. g IN X))))`;
    `\x:C. x`;
    `\f. group_sum (FST(P:D group#(A->D->D)))
           {left_coset G g (h:K->bool) |g| g IN group_carrier G}
           (\X. (act3:K->D->D) (@g. g IN X)
            ((f:K->D)(group_inv G (@g. g IN X))))`;
    `p:num`; `q:num`; `x:((num->K)->K->B)->bool`; `y:((num->K)->C)->bool`]
   GROUP_CONTINUOUS_COHOMOLOGY_MAP_CUP_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
    USE_THEN "tr" (ACCEPT_TAC o REWRITE_RULE[]);
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `N:C group#(A->C->C)`; `act2:K->C->C`; `q:num`;
                 `y:((num->K)->C)->bool`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_ID) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_continuous_compatible_cohomology_map;
              group_continuous_cohomology_map;
              GROUP_COCHAIN_MAP_AS_COMPATIBLE]);;

let GROUP_CONTINUOUS_CORESTRICTION_CUP_PRODUCT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (act1:K->B->B) act2 act3 b h shN shP p q x y.
        profinite_group G top /\ h subgroup_of G /\ open_in top h /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        (!z. z IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G h) (subtopology top h) N act2 q))
             ==> shN z IN group_carrier(FST(group_continuous_cohomology G top
                    (group_coinduced G h N act2)
                      (group_coinduced_action G) q)) /\
                 group_continuous_shapiro_map G top h N act2 q (shN z) = z) /\
        (!z. z IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G h) (subtopology top h) P
                      act3 (p + q)))
             ==> shP z IN group_carrier(FST(group_continuous_cohomology G top
                    (group_coinduced G h P act3) (group_coinduced_action G)
                    (p + q))) /\
                 group_continuous_shapiro_map G top h P act3 (p + q)
                   (shP z) = z) /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act1 p)) /\
        y IN group_carrier(FST(group_continuous_cohomology
               (subgroup_generated G h) (subtopology top h) N act2 q))
        ==> group_continuous_cohomology_map G top P act3 (p + q)
              (\f. group_sum (FST P) {left_coset G g h |g| g IN group_carrier G}
                     (\X. act3 (@g. g IN X) (f(group_inv G (@g. g IN X)))))
              (shP (group_continuous_cup_product (subgroup_generated G h)
                     (subtopology top h) P act3 act2 b p q
                     (group_continuous_restriction G top h M act1 p x) y)) =
            group_continuous_cup_product G top P act3 act2 b p q x
              (group_continuous_cohomology_map G top N act2 q
                 (\f. group_sum (FST N)
                        {left_coset G g h |g| g IN group_carrier G}
                        (\X. act2 (@g. g IN X) (f(group_inv G (@g. g IN X)))))
                 (shN y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated (G:K group) h)
      (subtopology (top:K topology) h) (N:C group#(A->C->C)) (act2:K->C->C) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) (act3:K->D->D) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (M:B group#(A->B->B)) (act1:K->B->B) /\
    profinite_group (subgroup_generated G h) (subtopology top h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP; PROFINITE_GROUP_OPEN_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
      (group_coinduced G h (N:C group#(A->C->C)) act2)
      (group_coinduced_action G) /\
    discrete_group_module r G top
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
                 `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
                 `b:B->C->D`; `h:K->bool`]
    GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:((num->K)->C)->bool` o check (fun th ->
    is_forall(concl th) && can
      (find_term ((=) `shN:(((num->K)->C)->bool)->(((num->K)->K->C)->bool)`))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Y = (shN:(((num->K)->C)->bool)->(((num->K)->K->C)->bool)) y` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`;
                 `act3:K->D->D`; `b:B->C->D`; `h:K->bool`; `p:num`; `q:num`;
                 `x:((num->K)->B)->bool`; `Y:((num->K)->K->C)->bool`]
    GROUP_CONTINUOUS_SHAPIRO_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_continuous_restriction G top h (M:B group#(A->B->B)) act1 p x IN
    group_carrier(FST(group_continuous_cohomology (subgroup_generated G h)
      (subtopology (top:K topology) h) M act1 p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act1:K->B->B`; `h:K->bool`; `p:num`]
      GROUP_CONTINUOUS_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cup_product (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D) p q
      (group_continuous_restriction G (top:K topology) h
        (M:B group#(A->B->B)) act1 p x) y IN
    group_carrier(FST(group_continuous_cohomology (subgroup_generated G h)
      (subtopology top h) P act3 (p + q))) /\
    group_continuous_cup_product G top (group_coinduced G h P act3)
      (group_coinduced_action G) (group_coinduced_action G)
      (\m f. RESTRICTION (group_carrier G) (\x. b ((act1:K->B->B) x m) (f x)))
      p q x Y IN
    group_carrier(FST(group_continuous_cohomology G top
      (group_coinduced G h P act3) (group_coinduced_action G) (p + q)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `subgroup_generated (G:K group) h`;
        `subtopology (top:K topology) h`; `M:B group#(A->B->B)`;
        `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
        `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
       GROUP_CONTINUOUS_CUP_PRODUCT);
      MP_TAC(ISPECL
       [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
        `group_coinduced (G:K group) h (N:C group#(A->C->C)) (act2:K->C->C)`;
        `group_coinduced (G:K group) h (P:D group#(A->D->D)) (act3:K->D->D)`;
        `act1:K->B->B`; `group_coinduced_action G:K->(K->C)->(K->C)`;
        `group_coinduced_action G:K->(K->D)->(K->D)`;
        `\m f. RESTRICTION (group_carrier G)
                 (\x. (b:B->C->D) ((act1:K->B->B) x m) ((f:K->C) x))`;
        `p:num`; `q:num`] GROUP_CONTINUOUS_CUP_PRODUCT)] THEN
    ASM_SIMP_TAC[GROUP_MODULE_PAIRING_SUBGROUP_GENERATED] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(shP:(((num->K)->D)->bool)->(((num->K)->K->D)->bool))
     (group_continuous_cup_product (subgroup_generated G h) (subtopology top h)
       (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D) p q
       (group_continuous_restriction G (top:K topology) h
          (M:B group#(A->B->B)) act1 p x) y) =
    group_continuous_cup_product G top (group_coinduced G h P act3)
      (group_coinduced_action G) (group_coinduced_action G)
      (\m f. RESTRICTION (group_carrier G) (\x. b ((act1:K->B->B) x m) (f x)))
      p q x Y`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `P:D group#(A->D->D)`; `act3:K->D->D`; `h:K->bool`;
                   `p + q:num`] GROUP_CONTINUOUS_SHAPIRO_ALL) THEN
    ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_continuous_cup_product (subgroup_generated G h) (subtopology top h)
       (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D) p q
       (group_continuous_restriction G (top:K topology) h
          (M:B group#(A->B->B)) act1 p x) y` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=)
                      `shP:(((num->K)->D)->bool)->(((num->K)->K->D)->bool)`))
        (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`;
                 `act3:K->D->D`; `b:B->C->D`; `h:K->bool`; `p:num`; `q:num`;
                 `x:((num->K)->B)->bool`; `Y:((num->K)->K->C)->bool`]
    GROUP_CONTINUOUS_COINDUCED_TRACE_CUP_PRODUCT) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_CORESTRICTION_CUP_PRODUCT_LEFT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (act1:K->B->B) act2 act3 b h shM shP p q x y.
        profinite_group G top /\ h subgroup_of G /\ open_in top h /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        (!z. z IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G h) (subtopology top h) M act1 p))
             ==> shM z IN group_carrier(FST(group_continuous_cohomology G top
                    (group_coinduced G h M act1)
                      (group_coinduced_action G) p)) /\
                 group_continuous_shapiro_map G top h M act1 p (shM z) = z) /\
        (!z. z IN group_carrier(FST(group_continuous_cohomology
                    (subgroup_generated G h) (subtopology top h) P
                      act3 (p + q)))
             ==> shP z IN group_carrier(FST(group_continuous_cohomology G top
                    (group_coinduced G h P act3) (group_coinduced_action G)
                    (p + q))) /\
                 group_continuous_shapiro_map G top h P act3 (p + q)
                   (shP z) = z) /\
        x IN group_carrier(FST(group_continuous_cohomology
               (subgroup_generated G h) (subtopology top h) M act1 p)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top N act2 q))
        ==> group_continuous_cohomology_map G top P act3 (p + q)
              (\f. group_sum (FST P) {left_coset G g h |g| g IN group_carrier G}
                     (\X. act3 (@g. g IN X) (f(group_inv G (@g. g IN X)))))
              (shP (group_continuous_cup_product (subgroup_generated G h)
                     (subtopology top h) P act3 act2 b p q x
                     (group_continuous_restriction G top h N act2 q y))) =
            group_continuous_cup_product G top P act3 act2 b p q
              (group_continuous_cohomology_map G top M act1 p
                 (\f. group_sum (FST M)
                        {left_coset G g h |g| g IN group_carrier G}
                        (\X. act1 (@g. g IN X) (f(group_inv G (@g. g IN X)))))
                 (shM x)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated (G:K group) h)
      (subtopology (top:K topology) h) (N:C group#(A->C->C)) (act2:K->C->C) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) (act3:K->D->D) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (M:B group#(A->B->B)) (act1:K->B->B) /\
    profinite_group (subgroup_generated G h) (subtopology top h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP; PROFINITE_GROUP_OPEN_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
      (group_coinduced G h (M:B group#(A->B->B)) act1)
      (group_coinduced_action G) /\
    discrete_group_module r G top
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
                 `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
                 `b:B->C->D`; `h:K->bool`]
    GROUP_MODULE_PAIRING_COINDUCED_SUBGROUP_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:((num->K)->B)->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `shM:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)`))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `X = (shM:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)) x` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`;
                 `act3:K->D->D`; `b:B->C->D`; `h:K->bool`; `p:num`; `q:num`;
                 `X:((num->K)->K->B)->bool`; `y:((num->K)->C)->bool`]
    GROUP_CONTINUOUS_SHAPIRO_CUP_PRODUCT_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_continuous_restriction G top h (N:C group#(A->C->C)) act2 q y IN
    group_carrier(FST(group_continuous_cohomology (subgroup_generated G h)
      (subtopology (top:K topology) h) N act2 q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `N:C group#(A->C->C)`; `act2:K->C->C`; `h:K->bool`; `q:num`]
      GROUP_CONTINUOUS_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cup_product (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D) p q x
      (group_continuous_restriction G (top:K topology) h
        (N:C group#(A->C->C)) act2 q y) IN
    group_carrier(FST(group_continuous_cohomology (subgroup_generated G h)
      (subtopology top h) P act3 (p + q))) /\
    group_continuous_cup_product G top (group_coinduced G h P act3)
      (group_coinduced_action G) act2
      (\f n. RESTRICTION (group_carrier G) (\x. b ((f:K->B) x) (act2 x n)))
      p q X y IN
    group_carrier(FST(group_continuous_cohomology G top
      (group_coinduced G h P act3) (group_coinduced_action G) (p + q)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `subgroup_generated (G:K group) h`;
        `subtopology (top:K topology) h`; `M:B group#(A->B->B)`;
        `N:C group#(A->C->C)`; `P:D group#(A->D->D)`; `act1:K->B->B`;
        `act2:K->C->C`; `act3:K->D->D`; `b:B->C->D`; `p:num`; `q:num`]
       GROUP_CONTINUOUS_CUP_PRODUCT);
      MP_TAC(ISPECL
       [`r:A ring`; `G:K group`; `top:K topology`;
        `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act1:K->B->B)`;
        `N:C group#(A->C->C)`;
        `group_coinduced (G:K group) h (P:D group#(A->D->D)) (act3:K->D->D)`;
        `group_coinduced_action G:K->(K->B)->(K->B)`; `act2:K->C->C`;
        `group_coinduced_action G:K->(K->D)->(K->D)`;
        `\f n. RESTRICTION (group_carrier G)
                 (\x. (b:B->C->D) ((f:K->B) x) ((act2:K->C->C) x n))`;
        `p:num`; `q:num`] GROUP_CONTINUOUS_CUP_PRODUCT)] THEN
    ASM_SIMP_TAC[GROUP_MODULE_PAIRING_SUBGROUP_GENERATED] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(shP:(((num->K)->D)->bool)->(((num->K)->K->D)->bool))
     (group_continuous_cup_product (subgroup_generated G h) (subtopology top h)
       (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D) p q x
       (group_continuous_restriction G (top:K topology) h
          (N:C group#(A->C->C)) act2 q y)) =
    group_continuous_cup_product G top (group_coinduced G h P act3)
      (group_coinduced_action G) act2
      (\f n. RESTRICTION (group_carrier G) (\x. b ((f:K->B) x) (act2 x n)))
      p q X y`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `P:D group#(A->D->D)`; `act3:K->D->D`; `h:K->bool`;
                   `p + q:num`] GROUP_CONTINUOUS_SHAPIRO_ALL) THEN
    ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_continuous_cup_product (subgroup_generated G h) (subtopology top h)
       (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D) p q x
       (group_continuous_restriction G (top:K topology) h
          (N:C group#(A->C->C)) act2 q y)` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=)
                      `shP:(((num->K)->D)->bool)->(((num->K)->K->D)->bool)`))
        (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`;
                 `act3:K->D->D`; `b:B->C->D`; `h:K->bool`; `p:num`; `q:num`;
                 `X:((num->K)->K->B)->bool`; `y:((num->K)->C)->bool`]
    GROUP_CONTINUOUS_COINDUCED_TRACE_CUP_PRODUCT_LEFT) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_DUALITY_RESTRICTION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (act1:K->B->B) act2 act3 b h invf.
        field r /\ FINITE(ring_carrier r) /\
        profinite_group G top /\ h subgroup_of G /\ open_in top h /\
        ring_unit r
         (ring_of_num r (CARD {left_coset G g h |g| g IN group_carrier G})) /\
        group_module_pairing r G (M,N,P) (act1,act2,act3) b /\
        discrete_group_module r G top M act1 /\
        discrete_group_module r G top N act2 /\
        discrete_group_module r G top P act3 /\
        (!i. i <= 2
             ==> FINITE(group_carrier(FST(group_continuous_cohomology
                          (subgroup_generated G h) (subtopology top h)
                          M act1 i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          (subgroup_generated G h) (subtopology top h)
                          N act2 i)))) /\
        module_isomorphism r
          (group_continuous_cohomology G top P act3 2,ring_module r) invf /\
        (?invh. module_isomorphism r
                 (group_continuous_cohomology (subgroup_generated G h)
                    (subtopology top h) P act3 2,ring_module r) invh) /\
        (!invh. module_isomorphism r
                 (group_continuous_cohomology (subgroup_generated G h)
                    (subtopology top h) P act3 2,ring_module r) invh
                ==> !i. i <= 2
                        ==> module_isomorphism r
                             (group_continuous_cohomology
                                (subgroup_generated G h) (subtopology top h)
                                M act1 i,
                              dual_module r
                               (group_continuous_cohomology
                                  (subgroup_generated G h) (subtopology top h)
                                  N act2 (2 - i)))
                             (\x. RESTRICTION
                                   (group_carrier(FST
                                     (group_continuous_cohomology
                                       (subgroup_generated G h)
                                       (subtopology top h) N act2 (2 - i))))
                                   (\y. invh(group_continuous_cup_product
                                          (subgroup_generated G h)
                                          (subtopology top h) P act3 act2 b
                                          i (2 - i) x y))))
        ==> !i. i <= 2
                ==> module_isomorphism r
                     (group_continuous_cohomology G top M act1 i,
                      dual_module r
                        (group_continuous_cohomology G top N act2 (2 - i)))
                     (\x. RESTRICTION
                           (group_carrier(FST(group_continuous_cohomology
                                                G top N act2 (2 - i))))
                           (\y. invf(group_continuous_cup_product G top P act3
                                       act2 b i (2 - i) x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_PAIRING) THEN
  SUBGOAL_THEN `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated (G:K group) h)
      (subtopology (top:K topology) h) (M:B group#(A->B->B)) (act1:K->B->B) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (N:C group#(A->C->C)) (act2:K->C->C) /\
    discrete_group_module r (subgroup_generated G h) (subtopology top h)
      (P:D group#(A->D->D)) (act3:K->D->D) /\
    profinite_group (subgroup_generated G h) (subtopology top h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP; PROFINITE_GROUP_OPEN_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
      (group_coinduced G h (M:B group#(A->B->B)) act1)
      (group_coinduced_action G) /\
    discrete_group_module r G top
      (group_coinduced G h (N:C group#(A->C->C)) act2)
      (group_coinduced_action G) /\
    discrete_group_module r G top
      (group_coinduced G h (P:D group#(A->D->D)) act3)
      (group_coinduced_action G)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act1:K->B->B`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act2:K->C->C`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (group_continuous_cohomology G (top:K topology) (P:D group#(A->D->D))
        act3 2,ring_module r)
     (invf:(((num->K)->D)->bool)->A)`
  ASSUME_TAC THENL
  [ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  (* ----- the Shapiro inverse and the corestriction in degree 2 ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `P:D group#(A->D->D)`; `act3:K->D->D`; `h:K->bool`; `2`]
    GROUP_CONTINUOUS_SHAPIRO_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `shP:(((num->K)->D)->bool)->(((num->K)->K->D)->bool)` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `cor = group_continuous_cohomology_map G (top:K topology)
            (P:D group#(A->D->D)) act3 2
            (\f. group_sum (FST P)
                   {left_coset G g (h:K->bool) |g| g IN group_carrier G}
                   (\X. (act3:K->D->D) (@g. g IN X)
                          ((f:K->D)(group_inv G (@g. g IN X))))) o
          (shP:(((num->K)->D)->bool)->(((num->K)->K->D)->bool))` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (group_continuous_cohomology (subgroup_generated G h)
        (subtopology (top:K topology) h) (P:D group#(A->D->D)) act3 2,
      group_continuous_cohomology G top P act3 2)
     (cor:(((num->K)->D)->bool)->(((num->K)->D)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "cor" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `group_continuous_cohomology (G:K group) top
        (group_coinduced G h (P:D group#(A->D->D)) act3)
        (group_coinduced_action G) 2` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `top:K topology`;
      `group_coinduced (G:K group) h (P:D group#(A->D->D)) act3`;
      `group_coinduced_action G:K->(K->D)->(K->D)`;
      `P:D group#(A->D->D)`; `act3:K->D->D`;
      `\f. group_sum (FST(P:D group#(A->D->D)))
             {left_coset G g (h:K->bool) |g| g IN group_carrier G}
             (\X. (act3:K->D->D) (@g. g IN X)
                    ((f:K->D)(group_inv G (@g. g IN X))))`; `2`]
     GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
                                 (P:D group#(A->D->D)) act3 2))
        ==> (cor:(((num->K)->D)->bool)->(((num->K)->D)->bool))
              (group_continuous_restriction G top h P act3 2 w) =
            group_pow (FST(group_continuous_cohomology G top P act3 2)) w
              (CARD {left_coset G g (h:K->bool) |g| g IN group_carrier G})`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:((num->K)->D)->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "cor" THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_CORESTRICTION_RESTRICTION_EXPLICIT THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (cor:(((num->K)->D)->bool)->(((num->K)->D)->bool))
      (group_carrier(FST(group_continuous_cohomology (subgroup_generated G h)
        (subtopology (top:K topology) h) (P:D group#(A->D->D)) act3 2))) =
    group_carrier(FST(group_continuous_cohomology G top P act3 2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `w:((num->K)->D)->bool` THEN DISCH_TAC THEN
    ABBREV_TAC
     `k = CARD {left_coset G g (h:K->bool) |g| g IN group_carrier G}` THEN
    ABBREV_TAC
     `u = SND(group_continuous_cohomology G (top:K topology)
                (P:D group#(A->D->D)) act3 2)
             (ring_inv r (ring_of_num r k)) (w:((num->K)->D)->bool)` THEN
    SUBGOAL_THEN
     `module r (group_continuous_cohomology G (top:K topology)
                  (P:D group#(A->D->D)) act3 2)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_num r k IN ring_carrier r /\
      ring_inv r (ring_of_num r k) IN ring_carrier(r:A ring) /\
      ring_mul r (ring_of_num r k) (ring_inv r (ring_of_num r k)) = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM; RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:((num->K)->D)->bool) IN
      group_carrier(FST(group_continuous_cohomology G (top:K topology)
                          (P:D group#(A->D->D)) act3 2))`
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `group_continuous_restriction G (top:K topology) h
                  (P:D group#(A->D->D)) act3 2 u` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`;
                     `FST(group_continuous_cohomology G (top:K topology)
                            (P:D group#(A->D->D)) act3 2)`;
                     `SND(group_continuous_cohomology G (top:K topology)
                            (P:D group#(A->D->D)) act3 2)`]
        MODULE_OF_NUM_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      EXPAND_TAC "u" THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL_GEN th);
                     MATCH_MP MODULE_1_SMUL_GEN th]);
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `P:D group#(A->D->D)`; `act3:K->D->D`; `h:K->bool`; `2`]
        GROUP_CONTINUOUS_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        CONJUNCT1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (group_continuous_cohomology (subgroup_generated G h)
        (subtopology (top:K topology) h) (P:D group#(A->D->D)) act3 2,
      group_continuous_cohomology G top P act3 2)
     (cor:(((num->K)->D)->bool)->(((num->K)->D)->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
    SUBGOAL_THEN
     `group_carrier(FST(group_continuous_cohomology (subgroup_generated G h)
        (subtopology (top:K topology) h) (P:D group#(A->D->D)) act3 2)) =_c
      ring_carrier(r:A ring) /\
      group_carrier(FST(group_continuous_cohomology G top P act3 2)) =_c
      ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT1 RING_ADDITIVE_GROUP)] THEN
      CONJ_TAC THEN MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
      MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MODULE_ISOMORPHISM_GEN;
                                  ring_module; FST]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(FST(group_continuous_cohomology
        (subgroup_generated G h) (subtopology (top:K topology) h)
        (P:D group#(A->D->D)) act3 2))) /\
      FINITE(group_carrier(FST(group_continuous_cohomology G top P act3 2))) /\
      CARD(group_carrier(FST(group_continuous_cohomology
        (subgroup_generated G h) (subtopology top h) P act3 2))) =
      CARD(group_carrier(FST(group_continuous_cohomology G top P act3 2)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[CARD_FINITE_CONG; CARD_EQ_CARD_IMP; CARD_EQ_SYM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_EQ_EPIMORPHISM_FINITE] THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(invf:(((num->K)->D)->bool)->A) o
    (cor:(((num->K)->D)->bool)->(((num->K)->D)->bool))` o
    check (fun th -> is_forall(concl th) &&
      (let v,bd = dest_forall(concl th) in
       try fst(dest_const(fst(strip_comb(lhand bd)))) = "module_isomorphism"
       with Failure _ -> false))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `group_continuous_cohomology G (top:K topology)
                  (P:D group#(A->D->D)) act3 2` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  (* ----- fix the degree ----- *)
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i + (2 - i) = 2 /\ 2 - i <= 2` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `i <= 2` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `cor:(((num->K)->D)->bool)->(((num->K)->D)->bool)`))
      (concl th))) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `i <= 2`) o SPEC `i:num` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "FINITE"
                               with Failure _ -> false)) (concl th))) THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `2 - i <= 2`) o SPEC `2 - i` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "FINITE"
                               with Failure _ -> false)) (concl th))) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act1:K->B->B`; `h:K->bool`; `i:num`]
    GROUP_CONTINUOUS_SHAPIRO_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `shM:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `N:C group#(A->C->C)`; `act2:K->C->C`; `h:K->bool`; `2 - i`]
    GROUP_CONTINUOUS_SHAPIRO_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `shN:(((num->K)->C)->bool)->(((num->K)->K->C)->bool)` STRIP_ASSUME_TAC) THEN
  (* ----- transfer of classes ----- *)
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(group_continuous_cohomology
            (subgroup_generated G h) (subtopology (top:K topology) h)
            (M:B group#(A->B->B)) act1 i))
         ==> group_continuous_cohomology_map G top M act1 i
               (\f. group_sum (FST M)
                      {left_coset G g (h:K->bool) |g| g IN group_carrier G}
                      (\X. (act1:K->B->B) (@g. g IN X)
                             ((f:K->B)(group_inv G (@g. g IN X)))))
               ((shM:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)) x) IN
             group_carrier(FST(group_continuous_cohomology G top M act1 i))) /\
    (!y. y IN group_carrier(FST(group_continuous_cohomology
            (subgroup_generated G h) (subtopology (top:K topology) h)
            (N:C group#(A->C->C)) act2 (2 - i)))
         ==> group_continuous_cohomology_map G top N act2 (2 - i)
               (\f. group_sum (FST N)
                      {left_coset G g (h:K->bool) |g| g IN group_carrier G}
                      (\X. (act2:K->C->C) (@g. g IN X)
                             ((f:K->C)(group_inv G (@g. g IN X)))))
               ((shN:(((num->K)->C)->bool)->(((num->K)->K->C)->bool)) y) IN
             group_carrier(FST(group_continuous_cohomology G top N act2
                                 (2 - i))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `G:K group`; `top:K topology`;
        `group_coinduced (G:K group) h (M:B group#(A->B->B)) act1`;
        `group_coinduced_action G:K->(K->B)->(K->B)`;
        `M:B group#(A->B->B)`; `act1:K->B->B`;
        `\f. group_sum (FST(M:B group#(A->B->B)))
               {left_coset G g (h:K->bool) |g| g IN group_carrier G}
               (\X. (act1:K->B->B) (@g. g IN X)
                      ((f:K->B)(group_inv G (@g. g IN X))))`; `i:num`]
       GROUP_CONTINUOUS_COHOMOLOGY_MAP);
      MP_TAC(ISPECL
       [`r:A ring`; `G:K group`; `top:K topology`;
        `group_coinduced (G:K group) h (N:C group#(A->C->C)) act2`;
        `group_coinduced_action G:K->(K->C)->(K->C)`;
        `N:C group#(A->C->C)`; `act2:K->C->C`;
        `\f. group_sum (FST(N:C group#(A->C->C)))
               {left_coset G g (h:K->bool) |g| g IN group_carrier G}
               (\X. (act2:K->C->C) (@g. g IN X)
                      ((f:K->C)(group_inv G (@g. g IN X))))`; `2 - i`]
       GROUP_CONTINUOUS_COHOMOLOGY_MAP)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
            (M:B group#(A->B->B)) act1 i))
         ==> group_continuous_restriction G top h M act1 i x IN
             group_carrier(FST(group_continuous_cohomology
               (subgroup_generated G h) (subtopology top h) M act1 i))) /\
    (!y. y IN group_carrier(FST(group_continuous_cohomology G top
            (N:C group#(A->C->C)) act2 (2 - i)))
         ==> group_continuous_restriction G top h N act2 (2 - i) y IN
             group_carrier(FST(group_continuous_cohomology
               (subgroup_generated G h) (subtopology top h) N act2 (2 - i)))) /\
    module_monomorphism r
     (group_continuous_cohomology G top M act1 i,
      group_continuous_cohomology (subgroup_generated G h)
        (subtopology top h) M act1 i)
     (group_continuous_restriction G top h M act1 i) /\
    module_monomorphism r
     (group_continuous_cohomology G top N act2 (2 - i),
      group_continuous_cohomology (subgroup_generated G h)
        (subtopology top h) N act2 (2 - i))
     (group_continuous_restriction G top h N act2 (2 - i))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M:B group#(A->B->B)`; `act1:K->B->B`; `h:K->bool`;
                     `i:num`] GROUP_CONTINUOUS_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        CONJUNCT1);
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `N:C group#(A->C->C)`; `act2:K->C->C`; `h:K->bool`;
                     `2 - i`] GROUP_CONTINUOUS_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        CONJUNCT1);
      MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_INJECTIVE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_INJECTIVE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* ----- finiteness over G ----- *)
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (M:B group#(A->B->B)) act1 i))) /\
    FINITE(group_carrier(FST(group_continuous_cohomology G top
      (N:C group#(A->C->C)) act2 (2 - i))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`group_continuous_restriction G (top:K topology) h
                        (M:B group#(A->B->B)) act1 i`;
                     `group_carrier(FST(group_continuous_cohomology G
                        (top:K topology) (M:B group#(A->B->B)) act1 i))`]
        FINITE_IMAGE_INJ_EQ);
      MP_TAC(ISPECL [`group_continuous_restriction G (top:K topology) h
                        (N:C group#(A->C->C)) act2 (2 - i)`;
                     `group_carrier(FST(group_continuous_cohomology G
                        (top:K topology) (N:C group#(A->C->C)) act2 (2 - i)))`]
        FINITE_IMAGE_INJ_EQ)] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_MONOMORPHISM_GEN]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `group_carrier(FST(group_continuous_cohomology
        (subgroup_generated G h) (subtopology (top:K topology) h)
        (M:B group#(A->B->B)) act1 i))`;
      EXISTS_TAC `group_carrier(FST(group_continuous_cohomology
        (subgroup_generated G h) (subtopology (top:K topology) h)
        (N:C group#(A->C->C)) act2 (2 - i)))`] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  (* ----- the pairing over G ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`;
                 `act3:K->D->D`; `b:B->C->D`; `i:num`; `2 - i`;
                 `invf:(((num->K)->D)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_continuous_cohomology G (top:K topology) (M:B group#(A->B->B))
       act1 i`;
    `group_continuous_cohomology G (top:K topology) (N:C group#(A->C->C))
       act2 (2 - i)`;
    `\x y. (invf:(((num->K)->D)->bool)->A)
             (group_continuous_cup_product G (top:K topology)
                (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D)
                i (2 - i) x y)`]
   MODULE_PAIRING_PERFECT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  CONJ_TAC THENL
   [(* left kernel *)
    X_GEN_TAC `x:((num->K)->B)->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [MODULE_MONOMORPHISM_KERNEL_GEN] o check (fun th ->
        is_comb(concl th) &&
        rand(concl th) = `group_continuous_restriction G (top:K topology) h
                            (M:B group#(A->B->B)) act1 i`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> is_comb(concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) =
             "module_isomorphism" &&
             can (find_term ((=)
               `cor:(((num->K)->D)->bool)->(((num->K)->D)->bool)`)) (concl th)
         with Failure _ -> false))) THEN
    REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `group_continuous_cohomology (subgroup_generated G h)
                      (subtopology (top:K topology) h) (N:C group#(A->C->C))
                      act2 (2 - i)`] DUAL_MODULE) THEN
    ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:((num->K)->C)->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "cor" THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                   `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`;
                   `act3:K->D->D`; `b:B->C->D`; `h:K->bool`;
                   `shN:(((num->K)->C)->bool)->(((num->K)->K->C)->bool)`;
                   `shP:(((num->K)->D)->bool)->(((num->K)->K->D)->bool)`;
                   `i:num`; `2 - i`; `x:((num->K)->B)->bool`;
                   `y:((num->K)->C)->bool`]
      GROUP_CONTINUOUS_CORESTRICTION_CUP_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    (* right kernel *)
    X_GEN_TAC `y:((num->K)->C)->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [MODULE_MONOMORPHISM_KERNEL_GEN] o check (fun th ->
        is_comb(concl th) &&
        rand(concl th) = `group_continuous_restriction G (top:K topology) h
                            (N:C group#(A->C->C)) act2 (2 - i)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `group_continuous_cohomology (subgroup_generated G h)
         (subtopology (top:K topology) h) (M:B group#(A->B->B)) act1 i`;
      `group_continuous_cohomology (subgroup_generated G h)
         (subtopology (top:K topology) h) (N:C group#(A->C->C)) act2 (2 - i)`;
      `\x y. (invf:(((num->K)->D)->bool)->A)
               ((cor:(((num->K)->D)->bool)->(((num->K)->D)->bool))
                 (group_continuous_cup_product (subgroup_generated G h)
                    (subtopology (top:K topology) h)
                    (P:D group#(A->D->D)) act3 (act2:K->C->C) (b:B->C->D)
                    i (2 - i) x y))`]
     MODULE_PAIRING_RIGHT_ISOMORPHISM) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
      MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                     `subtopology (top:K topology) h`;
                     `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                     `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`;
                     `act3:K->D->D`; `b:B->C->D`; `i:num`; `2 - i`;
                     `(invf:(((num->K)->D)->bool)->A) o
                      (cor:(((num->K)->D)->bool)->(((num->K)->D)->bool))`]
        GROUP_CONTINUOUS_CUP_PRODUCT_FUNCTIONAL) THEN
      ASM_SIMP_TAC[GROUP_MODULE_PAIRING_SUBGROUP_GENERATED; o_THM] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `group_continuous_cohomology G (top:K topology)
                      (P:D group#(A->D->D)) act3 2` THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[o_DEF]];
      DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> is_comb(concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) =
             "module_isomorphism" &&
             can (find_term ((=)
               `cor:(((num->K)->D)->bool)->(((num->K)->D)->bool)`))
                 (concl th) &&
             can (find_term ((=) `dual_module r
               (group_continuous_cohomology (subgroup_generated G h)
                 (subtopology (top:K topology) h) (M:B group#(A->B->B))
                 act1 i)`)) (concl th)
         with Failure _ -> false))) THEN
    REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `group_continuous_cohomology (subgroup_generated G h)
                      (subtopology (top:K topology) h) (M:B group#(A->B->B))
                      act1 i`] DUAL_MODULE) THEN
    ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "cor" THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                   `P:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`;
                   `act3:K->D->D`; `b:B->C->D`; `h:K->bool`;
                   `shM:(((num->K)->B)->bool)->(((num->K)->K->B)->bool)`;
                   `shP:(((num->K)->D)->bool)->(((num->K)->K->D)->bool)`;
                   `i:num`; `2 - i`; `x:((num->K)->B)->bool`;
                   `y:((num->K)->C)->bool`]
      GROUP_CONTINUOUS_CORESTRICTION_CUP_PRODUCT_LEFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Products. The cohomology map, and any compatible map such as a            *)
(* restriction, depends only on the group of the target module, not its      *)
(* scalars (GROUP_CONTINUOUS_COHOMOLOGY_MAP_SCALARS and                      *)
(* GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_SCALARS, companions of         *)
(* GROUP_CONTINUOUS_COHOMOLOGY_SCALARS). For a finite s, H^n(G,              *)
(* product_module s (\i. M)) with the coordinatewise action is r-isomorphic  *)
(* to product_module s (\i. H^n(G,M)) through the cohomology maps of the     *)
(* projections (GROUP_CONTINUOUS_COHOMOLOGY_PRODUCT_MODULE: a tuple of       *)
(* continuous cochains is continuous, with an open normal subgroup in the    *)
(* intersection, and a cochain into the product is determined by its         *)
(* coordinates), so it has |H^n(G,M)|^|s| elements                           *)
(* (CARD_GROUP_CONTINUOUS_COHOMOLOGY_PRODUCT_MODULE, in every degree; the    *)
(* degree 1 case is kummerlocal's                                            *)
(* CARD_GROUP_CONTINUOUS_COHOMOLOGY_1_PRODUCT_MODULE).                       *)
(* Also on cohomology maps: an isomorphism of discrete G-modules gives       *)
(* isomorphisms in every degree                                              *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_MAP_ISOMORPHISM), multiplication by a scalar *)
(* induces the scalar action (GROUP_CONTINUOUS_COHOMOLOGY_MAP_SMUL), and the *)
(* zero module has zero cohomology                                           *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_MODULE).                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COHOMOLOGY_MAP_SCALARS = prove
 (`!G (top:K topology) (N:C group#(A->C->C)) (N':C group#(A'->C->C))
    (act:K->C->C) n (u:B->C).
        FST N' = FST N
        ==> group_continuous_cohomology_map G top N' act n u =
            group_continuous_cohomology_map G top N act n u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. FST(group_cochains (G:K group) (N':C group#(A'->C->C)) n) =
        FST(group_cochains G (N:C group#(A->C->C)) n)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_cochains]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_coboundary (G:K group) (N':C group#(A'->C->C)) (act:K->C->C) n =
        group_coboundary G (N:C group#(A->C->C)) act n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; group_coboundary]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_continuous_cochains (G:K group) top (N':C group#(A'->C->C)) n =
        group_continuous_cochains G top (N:C group#(A->C->C)) n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_continuous_cochains]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cocycles (G:K group) top (N':C group#(A'->C->C))
      (act:K->C->C) n =
    group_continuous_cocycles G top (N:C group#(A->C->C)) act n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_continuous_cocycles; group_cocycles]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_coboundaries (G:K group) top (N':C group#(A'->C->C))
      (act:K->C->C) n =
    group_continuous_coboundaries G top (N:C group#(A->C->C)) act n`
  ASSUME_TAC THENL
   [STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    ASM_REWRITE_TAC[group_continuous_coboundaries];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; group_continuous_cohomology_map]);;

let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_SCALARS = prove
 (`!G' (top':L topology) (N:C group#(A->C->C)) (N':C group#(A'->C->C))
    (act':L->C->C) n (p:L->K) (f:B->C).
        FST N' = FST N
        ==> group_continuous_compatible_cohomology_map G' top' N' act' n p f =
            group_continuous_compatible_cohomology_map G' top' N act' n p f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. FST(group_cochains (G':L group) (N':C group#(A'->C->C)) n) =
        FST(group_cochains G' (N:C group#(A->C->C)) n)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_cochains]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_coboundary (G':L group) (N':C group#(A'->C->C)) (act':L->C->C) n =
        group_coboundary G' (N:C group#(A->C->C)) act' n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; group_coboundary]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_continuous_cochains (G':L group) top' (N':C group#(A'->C->C)) n =
        group_continuous_cochains G' top' (N:C group#(A->C->C)) n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_continuous_cochains]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cocycles (G':L group) top' (N':C group#(A'->C->C))
      (act':L->C->C) n =
    group_continuous_cocycles G' top' (N:C group#(A->C->C)) act' n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_continuous_cocycles; group_cocycles]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_coboundaries (G':L group) top' (N':C group#(A'->C->C))
      (act':L->C->C) n =
    group_continuous_coboundaries G' top' (N:C group#(A->C->C)) act' n`
  ASSUME_TAC THENL
   [STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    ASM_REWRITE_TAC[group_continuous_coboundaries];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; group_continuous_compatible_cohomology_map]);;

let GROUP_CONTINUOUS_COHOMOLOGY_MAP_ISOMORPHISM = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (N:C group#(A->C->C)) (act':K->C->C) u n.
        profinite_group G top /\
        discrete_group_module r G top M act /\
        discrete_group_module r G top N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        module_isomorphism r (M,N) u
        ==> module_isomorphism r
             (group_continuous_cohomology G top M act n,
              group_continuous_cohomology G top N act' n)
             (group_continuous_cohomology_map G top N act' n u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `u:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map G (top:K topology) (N:C group#(A->C->C))
      act' n (u:B->C) =
    group_continuous_compatible_cohomology_map G top N act' n (\x:K. x) u`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; group_continuous_compatible_cohomology_map;
                group_continuous_cohomology_map;
                GROUP_COCHAIN_MAP_AS_COMPATIBLE];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM THEN
  EXISTS_TAC `\x:K. x` THEN EXISTS_TAC `w:C->B` THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let GROUP_CONTINUOUS_COHOMOLOGY_MAP_SMUL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n a x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        a IN ring_carrier r /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> group_continuous_cohomology_map G top M act n (SND M a) x =
            SND(group_continuous_cohomology G top M act n) a x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module]) THEN
  SUBGOAL_THEN
   `group_module_homomorphism (r:A ring) (G:K group)
      (M:B group#(A->B->B),M) (act:K->B->B,act) (SND M a)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
    ALL_TAC] THEN
  UNDISCH_TAC
   `x IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
                            (M:B group#(A->B->B)) (act:K->B->B) n))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `SND (M:B group#(A->B->B)) a`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `c:(num->K)->B`] o CONJUNCT1 o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[group_cochain_map; group_cochains]);;

let TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_MODULE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        trivial_group(FST M)
        ==> trivial_group(FST(group_continuous_cohomology G top M act n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  REWRITE_TAC[trivial_group] THEN
  MATCH_MP_TAC(SET_RULE
   `(a:X) IN s /\ (!x y. x IN s /\ y IN s ==> x = y) ==> s = {a}`) THEN
  REWRITE_TAC[GROUP_ID] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `c:(num->K)->B` THEN DISCH_TAC THEN
  X_GEN_TAC `d:(num->K)->B` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!e. e IN group_continuous_cocycles G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) n
        ==> e = RESTRICTION (group_tuples G n) (\t. group_id(FST M))`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `e:(num->K)->B` THEN
  REWRITE_TAC[group_continuous_cocycles; IN_INTER] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS
    (ASSUME `module r (M:B group#(A->B->B))`)] THEN
  UNDISCH_TAC `trivial_group(FST(M:B group#(A->B->B)))` THEN
  REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_SING; IN_EXTENSIONAL; FUN_EQ_THM; RESTRICTION] THEN
  STRIP_TAC THEN X_GEN_TAC `t:num->K` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[]);;

let GROUP_CONTINUOUS_COHOMOLOGY_PRODUCT_MODULE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (s:I->bool) n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        FINITE s
        ==> module_isomorphism r
             (group_continuous_cohomology G top (product_module s (\i. M))
                (\g x. RESTRICTION s (\i. act g (x i))) n,
              product_module s (\i. group_continuous_cohomology G top M act n))
             (\x. RESTRICTION s
                   (\i. group_continuous_cohomology_map G top M act n
                          (\y. y i) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = product_module (s:I->bool) (\i. M:B group#(A->B->B))` THEN
  ABBREV_TAC
   `actP = \g (x:I->B). RESTRICTION (s:I->bool) (\i. (act:K->B->B) g (x i))`
  THEN
  SUBGOAL_THEN `topological_group (G:K group) top` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (G:K group) top
      (P:(I->B)group#(A->(I->B)->(I->B))) actP`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "actP"] THEN
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_PRODUCT_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (G:K group) (M:B group#(A->B->B)) act /\
    group_module r G (P:(I->B)group#(A->(I->B)->(I->B))) actP /\
    module r M /\ module r P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(P:(I->B)group#(A->(I->B)->(I->B)))) =
    cartesian_product s (\i:I. group_carrier(FST(M:B group#(A->B->B)))) /\
    group_id(FST P) = RESTRICTION s (\i:I. group_id(FST M))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[product_module; PRODUCT_GROUP; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> group_module_homomorphism r (G:K group)
             (P:(I->B)group#(A->(I->B)->(I->B)),M:B group#(A->B->B))
             (actP,act:K->B->B) (\y:I->B. y i)`
  (LABEL_TAC "proj") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN
      MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `s:I->bool`;
                               `\i:I. M:B group#(A->B->B)`; `i:I`]
        MODULE_HOMOMORPHISM_PRODUCT_PROJECTION)) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "actP" THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d i. i IN s
          ==> group_cochain_map (G:K group) d (\y:I->B. y i)
                (group_id(FST(group_cochains G
                   (P:(I->B)group#(A->(I->B)->(I->B))) d))) =
              group_id(FST(group_cochains G (M:B group#(A->B->B)) d))`
  (LABEL_TAC "projid") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[MATCH_MP GROUP_COCHAINS (ASSUME
      `module (r:A ring) (P:(I->B)group#(A->(I->B)->(I->B)))`)] THEN
    REWRITE_TAC[MATCH_MP GROUP_COCHAINS (ASSUME
      `module (r:A ring) (M:B group#(A->B->B))`)] THEN
    ASM_REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d a b. a IN group_carrier(FST(group_cochains (G:K group)
                (P:(I->B)group#(A->(I->B)->(I->B))) d)) /\
            b IN group_carrier(FST(group_cochains G P d)) /\
            (!i. i IN s
                 ==> group_cochain_map G d (\y:I->B. y i) a =
                     group_cochain_map G d (\y:I->B. y i) b)
            ==> a = b`
  (LABEL_TAC "projeq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `P:(I->B)group#(A->(I->B)->(I->B))`; `d:num`;
                   `a:(num->K)->I->B`; `b:(num->K)->I->B`]
      GROUP_COCHAINS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`s:I->bool`; `\i:I. group_carrier(FST(M:B group#(A->B->B)))`] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `(a:(num->K)->I->B) IN group_carrier(FST(group_cochains G
           (P:(I->B)group#(A->(I->B)->(I->B))) d))` THEN
      REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
        `module (r:A ring) (P:(I->B)group#(A->(I->B)->(I->B)))`)] THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC
       `(b:(num->K)->I->B) IN group_carrier(FST(group_cochains G
           (P:(I->B)group#(A->(I->B)->(I->B))) d))` THEN
      REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
        `module (r:A ring) (P:(I->B)group#(A->(I->B)->(I->B)))`)] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM `t:num->K`) THEN
      ASM_SIMP_TAC[group_cochain_map; RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d (bq:I->(num->K)->B).
        (!i. i IN s ==> bq i IN group_continuous_cochains G top
                                 (M:B group#(A->B->B)) d)
        ==> RESTRICTION (group_tuples G d)
              (\t. RESTRICTION s (\i. bq i t)) IN
            group_continuous_cochains G top
              (P:(I->B)group#(A->(I->B)->(I->B))) d /\
            !i. i IN s
                ==> group_cochain_map G d (\y:I->B. y i)
                      (RESTRICTION (group_tuples G d)
                         (\t. RESTRICTION s (\i. bq i t))) = bq i`
  (LABEL_TAC "tuple") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. i IN s
          ==> (bq:I->(num->K)->B) i IN EXTENSIONAL (group_tuples G d) /\
              (!t. t IN group_tuples G d
                   ==> bq i t IN group_carrier(FST(M:B group#(A->B->B)))) /\
              (!x y. (!j. j < d ==> x j = y j) ==> bq i x = bq i y)`
    (LABEL_TAC "bbc") THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
      REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
        `module (r:A ring) (M:B group#(A->B->B))`)] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?u. !i. i IN s
              ==> u i normal_subgroup_of (G:K group) /\ open_in top (u i) /\
                  !x y. x IN group_tuples G d /\ y IN group_tuples G d /\
                        (!j. j < d ==> y j IN right_coset G (u i) (x j))
                        ==> (bq:I->(num->K)->B) i y = bq i x`
    (X_CHOOSE_TAC `u:I->K->bool`) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
                     `d:num`; `(bq:I->(num->K)->B) i`]
        GROUP_CONTINUOUS_COCHAINS_UNIFORM) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_CONTINUOUS_COCHAINS_PROFINITE] THEN CONJ_TAC THENL
       [REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
          `module (r:A ring) (P:(I->B)group#(A->(I->B)->(I->B)))`)] THEN
        ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
         [X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[RESTRICTION; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
          ASM_SIMP_TAC[];
          MAP_EVERY X_GEN_TAC [`x:num->K`; `y:num->K`] THEN DISCH_TAC THEN
          SUBGOAL_THEN
           `x IN group_tuples (G:K group) d <=> y IN group_tuples G d`
          ASSUME_TAC THENL
           [REWRITE_TAC[IN_GROUP_TUPLES] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
          REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
          COND_CASES_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
          X_GEN_TAC `i:I` THEN DISCH_TAC THEN
          USE_THEN "bbc" (MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
          ASM_REWRITE_TAC[]];
        MP_TAC(ISPECL [`G:K group`; `top:K topology`;
                       `IMAGE (u:I->K->bool) s`]
          OPEN_NORMAL_SUBGROUP_INTERS_CARRIER) THEN
        ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
        EXISTS_TAC
         `group_carrier G INTER INTERS (IMAGE (u:I->K->bool) s)` THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`x:num->K`; `y:num->K`] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `i:I` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o check (fun th ->
          can (find_term ((=) `u:I->K->bool`)) (concl th) &&
          is_forall(concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
          can (find_term ((=) `right_coset (G:K group)`)) (concl th) &&
          is_forall(concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(SET_RULE
                     `(a:K->bool) SUBSET b ==> (z:K) IN a ==> z IN b`) THEN
        MATCH_MP_TAC RIGHT_COSET_MONO THEN
        REWRITE_TAC[SUBSET; IN_INTER; INTERS_IMAGE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[]];
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      USE_THEN "bbc" (MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[group_cochain_map; FUN_EQ_THM] THEN
      X_GEN_TAC `t:num->K` THEN REWRITE_TAC[RESTRICTION] THEN BETA_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!d c. c IN group_carrier(FST(group_cochains (G:K group)
                (P:(I->B)group#(A->(I->B)->(I->B))) d)) /\
          (!i. i IN s
               ==> group_cochain_map G d (\y:I->B. y i) c IN
                   group_continuous_coboundaries G top
                     (M:B group#(A->B->B)) act d)
          ==> c IN group_continuous_coboundaries G top P actP d`
  (LABEL_TAC "kern") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[group_continuous_coboundaries; IN_SING] THEN
      REPEAT STRIP_TAC THEN
      USE_THEN "projeq" (MATCH_MP_TAC o SPEC `0`) THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      USE_THEN "projid" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    REWRITE_TAC[group_continuous_coboundaries; IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
      check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_coboundary (G:K group)
              (M:B group#(A->B->B)) (act:K->B->B) d`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `bq:I->(num->K)->B` (LABEL_TAC "bq")) THEN
    USE_THEN "tuple" (MP_TAC o SPECL [`d:num`; `bq:I->(num->K)->B`]) THEN
    ANTS_TAC THENL [USE_THEN "bq" (fun th -> MESON_TAC[th]); STRIP_TAC] THEN
    EXISTS_TAC `RESTRICTION (group_tuples G d)
                  (\t. RESTRICTION s (\i. (bq:I->(num->K)->B) i t))` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "projeq" (MATCH_MP_TAC o SPEC `SUC d`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[IN_GROUP_CONTINUOUS_COCHAINS];
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      USE_THEN "bq" (MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                     `P:(I->B)group#(A->(I->B)->(I->B))`;
                     `actP:K->(I->B)->(I->B)`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `\y:I->B. y i`; `d:num`;
                     `RESTRICTION (group_tuples G d)
                       (\t. RESTRICTION s
                             (\i. (bq:I->(num->K)->B) i t))`]
        GROUP_COBOUNDARY_COCHAIN_MAP) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_GROUP_CONTINUOUS_COCHAINS];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (group_continuous_cohomology (G:K group) (top:K topology)
        (P:(I->B)group#(A->(I->B)->(I->B))) (actP:K->(I->B)->(I->B)) n,
      product_module s (\i:I. group_continuous_cohomology G top
                                 (M:B group#(A->B->B)) act n))
     (\x. RESTRICTION s (\i. group_continuous_cohomology_map G top M act n
                               (\y:I->B. y i) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
       `group_continuous_cohomology (G:K group) (top:K topology)
          (P:(I->B)group#(A->(I->B)->(I->B))) (actP:K->(I->B)->(I->B)) n`;
       `\i:I. group_continuous_cohomology (G:K group) (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) n`;
       `\i:I. group_continuous_cohomology_map (G:K group) (top:K topology)
                (M:B group#(A->B->B)) (act:K->B->B) n (\y:I->B. y i)`;
       `s:I->bool`] MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
       `P:(I->B)group#(A->(I->B)->(I->B))`; `actP:K->(I->B)->(I->B)`;
       `M:B group#(A->B->B)`; `act:K->B->B`; `\y:I->B. y i`; `n:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GSYM
                  GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT; group_epimorphism] THEN
  FIRST_ASSUM(ASSUME_TAC o
              MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K)->I->B)->bool` THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `P:(I->B)group#(A->(I->B)->(I->B))`;
                 `actP:K->(I->B)->(I->B)`; `n:num`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> LABEL_TAC "k0" (CONJUNCT2 th) THEN
                       MP_TAC(CONJUNCT1 th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->I->B`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `P:(I->B)group#(A->(I->B)->(I->B))`;
                 `actP:K->(I->B)->(I->B)`; `n:num`;
                 `c:(num->K)->I->B`]
                   GROUP_CONTINUOUS_COHOMOLOGY_CLASS_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "kern" MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(c:(num->K)->I->B) IN group_continuous_cocycles G top
                   (P:(I->B)group#(A->(I->B)->(I->B))) actP n` THEN
    REWRITE_TAC[group_continuous_cocycles; group_cocycles; group_kernel;
                IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_cochain_map (G:K group) n (\y:I->B. y i) c IN
    group_continuous_cocycles G top (M:B group#(A->B->B)) act n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
       `P:(I->B)group#(A->(I->B)->(I->B))`; `actP:K->(I->B)->(I->B)`;
       `M:B group#(A->B->B)`; `act:K->B->B`; `\y:I->B. y i`; `n:num`;
       `c:(num->K)->I->B`] GROUP_CONTINUOUS_COCHAIN_MAP_COCYCLES) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
       `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`;
       `group_cochain_map (G:K group) n (\y:I->B. y i) c`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
       `P:(I->B)group#(A->(I->B)->(I->B))`; `actP:K->(I->B)->(I->B)`;
       `M:B group#(A->B->B)`; `act:K->B->B`; `\y:I->B. y i`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->I->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "k0" (MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
  SIMP_TAC[];
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "group_homomorphism")) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; product_module; PRODUCT_GROUP; FST; IN_IMAGE] THEN
  X_GEN_TAC `y:I->((num->K)->B)->bool` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yext") (LABEL_TAC "ycomp")) THEN
  SUBGOAL_THEN
   `?cq. !i. i IN s
             ==> (cq:I->(num->K)->B) i IN
                 group_continuous_cocycles G top (M:B group#(A->B->B)) act n /\
                 (y:I->((num->K)->B)->bool) i =
                 right_coset (subgroup_generated (FST(group_cochains G M n))
                                (group_continuous_cocycles G top M act n))
                             (group_continuous_coboundaries G top M act n)
                             (cq i)`
  (X_CHOOSE_THEN `cq:I->(num->K)->B` (LABEL_TAC "cq")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "ycomp" (MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
      CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "tuple" (MP_TAC o SPECL [`n:num`; `cq:I->(num->K)->B`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "cq" (MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
    SIMP_TAC[group_continuous_cocycles; IN_INTER];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tupi"))] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples G n)
      (\t. RESTRICTION s (\i. (cq:I->(num->K)->B) i t)) IN
    group_continuous_cocycles G top (P:(I->B)group#(A->(I->B)->(I->B))) actP n`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `RESTRICTION (group_tuples G n)
        (\t. RESTRICTION s (\i. (cq:I->(num->K)->B) i t)) IN
      group_carrier(FST(group_cochains G
        (P:(I->B)group#(A->(I->B)->(I->B))) n))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GROUP_CONTINUOUS_COCHAINS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_continuous_cocycles; group_cocycles; group_kernel;
                    IN_INTER; IN_ELIM_THM] THEN
    USE_THEN "projeq" (MATCH_MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `P:(I->B)group#(A->(I->B)->(I->B))`;
                   `actP:K->(I->B)->(I->B)`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `\y:I->B. y i`; `n:num`;
                   `RESTRICTION (group_tuples G n)
                     (\t. RESTRICTION s (\i. (cq:I->(num->K)->B) i t))`]
      GROUP_COBOUNDARY_COCHAIN_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "tupi" (fun th ->
                     REWRITE_TAC[MATCH_MP th (ASSUME `(i:I) IN s`)]) THEN
    USE_THEN "cq" (MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
    REWRITE_TAC[group_continuous_cocycles; group_cocycles; group_kernel;
                IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> group_continuous_cohomology_map G top (M:B group#(A->B->B)) act n
              (\y:I->B. y i)
              (right_coset (subgroup_generated (FST(group_cochains G
                   (P:(I->B)group#(A->(I->B)->(I->B))) n))
                  (group_continuous_cocycles G top P actP n))
               (group_continuous_coboundaries G top P actP n)
               (RESTRICTION (group_tuples G n)
                  (\t. RESTRICTION s (\i. (cq:I->(num->K)->B) i t)))) =
            (y:I->((num->K)->B)->bool) i`
  (LABEL_TAC "comp") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "cq" (MP_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
       `P:(I->B)group#(A->(I->B)->(I->B))`; `actP:K->(I->B)->(I->B)`;
       `M:B group#(A->B->B)`; `act:K->B->B`; `\y:I->B. y i`; `n:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    USE_THEN "proj" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(i:I) IN s`)]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `RESTRICTION (group_tuples G n)
        (\t. RESTRICTION s (\i. (cq:I->(num->K)->B) i t))` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "tupi" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(i:I) IN s`)]);
    ALL_TAC] THEN
  EXISTS_TAC
   `right_coset (subgroup_generated (FST(group_cochains G
                   (P:(I->B)group#(A->(I->B)->(I->B))) n))
                  (group_continuous_cocycles G top P actP n))
               (group_continuous_coboundaries G top P actP n)
               (RESTRICTION (group_tuples G n)
                  (\t. RESTRICTION s (\i. (cq:I->(num->K)->B) i t)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`s:I->bool`;
      `\i:I. group_carrier(FST(group_continuous_cohomology (G:K group)
                (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n))`] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    USE_THEN "comp" (fun th -> SIMP_TAC[th; RESTRICTION]) THEN
    USE_THEN "ycomp" (fun th -> SIMP_TAC[th]);
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `P:(I->B)group#(A->(I->B)->(I->B))`;
                   `actP:K->(I->B)->(I->B)`; `n:num`]
      CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `RESTRICTION (group_tuples G n)
                  (\t. RESTRICTION s (\i. (cq:I->(num->K)->B) i t))` THEN
    ASM_REWRITE_TAC[]]]);;

let CARD_GROUP_CONTINUOUS_COHOMOLOGY_PRODUCT_MODULE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (s:I->bool) n N.
        profinite_group G top /\ discrete_group_module r G top M act /\
        FINITE s /\
        group_carrier(FST(group_continuous_cohomology G top M act n))
        HAS_SIZE N
        ==> group_carrier(FST(group_continuous_cohomology G top
              (product_module s (\i. M))
              (\g x. RESTRICTION s (\i. act g (x i))) n)) HAS_SIZE
            N EXP CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `s:I->bool`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(fun th ->
              REWRITE_TAC[GSYM(MATCH_MP HAS_SIZE_IMAGE_INJ_EQ th)]) THEN
  ASM_REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
  MP_TAC(ISPECL [`ARB:((num->K)->B)->bool`; `N:num`;
                 `group_carrier(FST(group_continuous_cohomology G top
                    (M:B group#(A->B->B)) (act:K->B->B) n))`;
                 `CARD(s:I->bool)`; `s:I->bool`] HAS_SIZE_FUNSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* p-groups, Sylow levels and a criterion for duality.                       *)
(* An action trivial on a normal n factors through G/n                       *)
(* (GROUP_ACTION_QUOTIENT_GROUP). A finite nonzero module in characteristic  *)
(* p on which G acts through a finite p-group has a nonzero fixed vector     *)
(* (GROUP_MODULE_PGROUP_FIXED_VECTOR), so a proper G-submodule s of M is the *)
(* kernel of a G-map onto r(1) on a larger submodule s'                      *)
(* (GROUP_SUBMODULE_PGROUP_LINE, r(1) trivial). For M finite and r(1)        *)
(* discrete there is an open S of index prime to p, trivial on r(1), with an *)
(* open normal n of S trivial on M and S/n a finite p-group                  *)
(* (PROFINITE_GROUP_SYLOW_LEVEL). Duality transports along G-isomorphisms    *)
(* (GROUP_CONTINUOUS_DUALITY_ISOMORPHIC). For trivial r(1), theta_0 and      *)
(* theta_2 hold (dimension one), and with theta_1 and FINITE H^1 they give   *)
(* theta_i for i <= 2 (GROUP_CONTINUOUS_DUALITY_TRIVIAL_TWIST); the zero     *)
(* module is GROUP_CONTINUOUS_DUALITY_TRIVIAL_MODULE. By induction on CARD M *)
(* - CARD s over the lines s < s', with                                      *)
(* GROUP_CONTINUOUS_DUALITY_DEVISSAGE_DUAL and H^2 right exactness, theta_i  *)
(* holds for M when G acts through a p-group                                 *)
(* (GROUP_CONTINUOUS_DUALITY_PGROUP). The criterion: duality for a finite M  *)
(* over a profinite G holds once, at every open S on which r(1) is trivial,  *)
(* H^2(S,r(1)) is isomorphic to r, H^1(S,r(1)) is finite, theta_1 holds for  *)
(* r(1) and H^2 is right exact (GROUP_CONTINUOUS_DUALITY_CRITERION, through  *)
(* the Sylow level and GROUP_CONTINUOUS_DUALITY_RESTRICTION).                *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_QUOTIENT_GROUP = prove
 (`!G n s (a:A->X->X).
        group_action G s a /\ n normal_subgroup_of G /\
        (!g x. g IN n /\ x IN s ==> a g x = x)
        ==> group_action (quotient_group G n) s (\c x. a (@g. g IN c) x) /\
            !g x. g IN group_carrier G /\ x IN s
                  ==> a (@h. h IN right_coset G n g) x = a g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (@h. h IN right_coset G n g) IN right_coset G n (g:A) /\
            (@h. h IN right_coset G n g) IN group_carrier G`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@h. h IN right_coset G n g) IN right_coset G n (g:A)`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:A` THEN
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `g:A`] RIGHT_COSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\ x IN s
          ==> (a:A->X->X) (@h. h IN right_coset G n g) x = a g x`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A`; `x:X`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:A) IN group_carrier G`) o
      SPEC `g:A` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term is_select) (concl th))) THEN
    ABBREV_TAC `h0 = @h. h IN right_coset G n (g:A)` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `h0:A`; `g:A`]
      IN_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `h0 = group_mul G (group_mul G h0 (group_inv G g)) (g:A)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G h0 (group_inv G g) IN group_carrier G /\
                  (g:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_action] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@h:A. h IN n) IN n` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `group_id G:A` THEN
      ASM_SMT_TAC[subgroup_of];
      ASM_MESON_TAC[]];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET; GROUP_MUL]]);;

let GROUP_MODULE_PGROUP_FIXED_VECTOR = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n p.
        field r /\ prime p /\ ring_char r = p /\
        group_module r G M act /\ FINITE(group_carrier(FST M)) /\
        ~(group_carrier(FST M) = {group_id(FST M)}) /\
        n normal_subgroup_of G /\
        (!g x. g IN n /\ x IN group_carrier(FST M) ==> act g x = x) /\
        FINITE(group_carrier(quotient_group G n)) /\
        pgroup {p} (quotient_group G n)
        ==> ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                !g. g IN group_carrier G ==> act g x = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`G:K group`; `n:K->bool`;
                 `group_carrier(FST(M:B group#(A->B->B)))`; `act:K->B->B`]
    GROUP_ACTION_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_group G (n:K->bool)`;
                 `group_carrier(FST(M:B group#(A->B->B)))`;
                 `\c x. (act:K->B->B) (@g. g IN c) x`; `p:num`]
    PGROUP_ACTION_FIXPOINTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
         !c. c IN group_carrier(quotient_group G n)
             ==> (act:K->B->B) (@g. g IN c) x = x} =
    {x | x IN group_carrier(FST M) /\
         !g. g IN group_carrier G ==> act g x = x}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p divides CARD(group_carrier(FST(M:B group#(A->B->B))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `pgroup {p} (FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
     [REWRITE_TAC[pgroup; IN_SING] THEN
      MAP_EVERY X_GEN_TAC [`q:num`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_element_order (FST(M:B group#(A->B->B))) x divides p`
      ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
                    REWRITE_TAC[GSYM(MATCH_MP GROUP_POW_EQ_ID th)]) THEN
        MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                       `SND(M:B group#(A->B->B))`] MODULE_OF_NUM_SMUL) THEN
        MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                       `SND(M:B group#(A->B->B))`] MODULE_0_SMUL) THEN
        ASM_REWRITE_TAC[PAIR] THEN
        DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        DISCH_THEN(MP_TAC o SPECL [`p:num`; `x:B`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `p:num`)) THEN
        REWRITE_TAC[RING_OF_NUM_CHAR];
        ASM_SMT_TAC[DIVIDES_TRANS; DIVIDES_PRIME_PRIME]];
      ALL_TAC] THEN
    MP_TAC(SPEC `CARD(group_carrier(FST(M:B group#(A->B->B))))`
      PRIME_FACTOR) THEN
    ANTS_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(group_carrier(FST(M:B group#(A->B->B))) =
                     {group_id(FST M)})` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_carrier(FST(M:B group#(A->B->B))) HAS_SIZE 1`
      MP_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
      CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
      DISCH_THEN(X_CHOOSE_TAC `a:B`) THEN
      MP_TAC(ISPEC `FST(M:B group#(A->B->B))` GROUP_ID) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`{p:num}`; `FST(M:B group#(A->B->B))`] FINITE_PGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `p divides CARD {x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
                        !g. g IN group_carrier G ==> (act:K->B->B) g x = x}`
  MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!a b p:num. (a == b) (mod p) /\ p divides b ==> p divides a`) THEN
    EXISTS_TAC `CARD(group_carrier(FST(M:B group#(A->B->B))))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
         !g. g IN group_carrier G ==> (act:K->B->B) g x = x} =
    {group_id(FST M)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_ID]];
    REWRITE_TAC[CARD_SING; DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1]]);;

let GROUP_SUBMODULE_PGROUP_LINE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (actp:K->A->A) n p s.
        field r /\ prime p /\ ring_char r = p /\
        group_module r G M act /\ FINITE(group_carrier(FST M)) /\
        group_module r G (ring_module r) actp /\
        (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a) /\
        n normal_subgroup_of G /\
        (!g x. g IN n /\ x IN group_carrier(FST M) ==> act g x = x) /\
        FINITE(group_carrier(quotient_group G n)) /\
        pgroup {p} (quotient_group G n) /\
        group_submodule r G M act s /\ ~(s = group_carrier(FST M))
        ==> ?s' l. group_submodule r G M act s' /\ s PSUBSET s' /\
                   group_module_homomorphism r G
                    ((subgroup_generated (FST M) s,SND M),
                     (subgroup_generated (FST M) s',SND M)) (act,act)
                    (\x. x) /\
                   group_module_homomorphism r G
                    ((subgroup_generated (FST M) s',SND M),ring_module r)
                    (act,actp) l /\
                   short_exact_module_sequence r
                    ((subgroup_generated (FST M) s,SND M),
                     (subgroup_generated (FST M) s',SND M),ring_module r)
                    ((\x. x),l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B)) s /\ s subgroup_of FST M /\
    s normal_subgroup_of FST M /\ s SUBSET group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                [group_submodule]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                [SUBMODULE_GEN]) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_carrier(FST(quotient_module (M:B group#(A->B->B)) s)) =
      {group_id(FST(quotient_module M s))})`
  ASSUME_TAC THENL [ASM_SMT_TAC[QUOTIENT_MODULE_TRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `module r (quotient_module (M:B group#(A->B->B)) s)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id(FST(quotient_module (M:B group#(A->B->B)) s)) = s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_MODULE_ALT; FST; QUOTIENT_GROUP_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* ----- a fixed vector of the quotient ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `quotient_module (M:B group#(A->B->B)) s`;
                 `group_quotient_module_action (M:B group#(A->B->B)) s
                    (act:K->B->B)`;
                 `n:K->bool`; `p:num`] GROUP_MODULE_PGROUP_FIXED_VECTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                    SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `s:B->bool`; `g:K`; `y:B`]
      GROUP_QUOTIENT_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?x0. x0 IN group_carrier(FST(M:B group#(A->B->B))) /\
         X = right_coset (FST M) s x0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `X IN group_carrier(FST(quotient_module
                       (M:B group#(A->B->B)) s))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~((x0:B) IN s)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(right_coset (FST(M:B group#(A->B->B))) s x0 =
                   group_id(FST(quotient_module M s)))` THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP];
    ALL_TAC] THEN
  (* ----- a functional on the quotient ----- *)
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (M:B group#(A->B->B)) s`;
                 `right_coset (FST(M:B group#(A->B->B))) s x0`]
    MODULE_FUNCTIONAL_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `m:(B->bool)->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `module_homomorphism r (M:B group#(A->B->B),ring_module r)
      (\z. (m:(B->bool)->A) (right_coset (FST M) s z))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\z. (m:(B->bool)->A) (right_coset (FST(M:B group#(A->B->B))) s z)) =
      m o right_coset (FST M) s`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_module (M:B group#(A->B->B)) s` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[group_module_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN s
        ==> (m:(B->bool)->A) (right_coset (FST(M:B group#(A->B->B))) s y) =
            ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `right_coset (FST(M:B group#(A->B->B))) s y = s`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `m:(B->bool)->A`)) THEN
    ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (quotient_module (M:B group#(A->B->B)) s)
      {SND(quotient_module M s) a (right_coset (FST M) s x0) | a |
       a IN ring_carrier r}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(quotient_module (M:B group#(A->B->B)) s)`;
                   `SND(quotient_module (M:B group#(A->B->B)) s)`;
                   `right_coset (FST(M:B group#(A->B->B))) s x0`]
      MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B))
      {z | z IN group_carrier(FST M) /\
           right_coset (FST M) s z IN
           {SND(quotient_module M s) a (right_coset (FST M) s x0) | a |
            a IN ring_carrier r}}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`;
                   `FST(quotient_module (M:B group#(A->B->B)) s)`;
                   `SND(quotient_module (M:B group#(A->B->B)) s)`;
                   `right_coset (FST(M:B group#(A->B->B))) s`;
                   `{SND(quotient_module (M:B group#(A->B->B)) s) a
                       (right_coset (FST M) s x0) | a | a IN ring_carrier r}`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[group_module_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(quotient_module (M:B group#(A->B->B)) s))
         ==> SND(quotient_module M s) (ring_0 r) x =
             group_id(FST(quotient_module M s))) /\
    (!x. x IN group_carrier(FST(quotient_module (M:B group#(A->B->B)) s))
         ==> SND(quotient_module M s) (ring_1 r) x = x)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(quotient_module (M:B group#(A->B->B)) s)`;
                   `SND(quotient_module (M:B group#(A->B->B)) s)`]
      MODULE_0_SMUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(quotient_module (M:B group#(A->B->B)) s)`;
                   `SND(quotient_module (M:B group#(A->B->B)) s)`]
      MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (m:(B->bool)->A) (SND(quotient_module (M:B group#(A->B->B)) s) a
                                 (right_coset (FST M) s x0)) = a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
      [`a:A`; `right_coset (FST(M:B group#(A->B->B))) s x0`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `m:(B->bool)->A`)) THEN
    ASM_REWRITE_TAC[ring_module; SND] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule r G (M:B group#(A->B->B)) (act:K->B->B)
      {z | z IN group_carrier(FST M) /\
           right_coset (FST M) s z IN
           {SND(quotient_module M s) a (right_coset (FST M) s x0) | a |
            a IN ring_carrier r}}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_submodule] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `z:B`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `s:B->bool`; `g:K`; `z:B`]
      GROUP_QUOTIENT_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o last o CONJUNCTS o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> rand(concl th) =
        `group_quotient_module_action (M:B group#(A->B->B)) s
         (act:K->B->B)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s PSUBSET
    {z | z IN group_carrier(FST(M:B group#(A->B->B))) /\
         right_coset (FST M) s z IN
         {SND(quotient_module M s) a (right_coset (FST M) s x0) | a |
          a IN ring_carrier r}}`
  ASSUME_TAC THENL
   [REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_0 r:A` THEN ASM_SIMP_TAC[RING_0] THEN
      ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBSET];
      EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN group_carrier(FST(M:B group#(A->B->B))) /\
         right_coset (FST M) s z IN
         {SND(quotient_module M s) a (right_coset (FST M) s x0) | a |
          a IN ring_carrier r}} subgroup_of FST M`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`{z | z IN group_carrier(FST(M:B group#(A->B->B))) /\
          right_coset (FST M) s z IN
          {SND(quotient_module M s) a (right_coset (FST M) s x0) | a |
           a IN ring_carrier r}}`;
    `\z. (m:(B->bool)->A) (right_coset (FST(M:B group#(A->B->B))) s z)`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                FST; SND] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
                 GROUP_HOMOMORPHISM_INCLUSION;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID] THEN
    ASM_SMT_TAC[PSUBSET];
    FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> rand(concl th) =
        `\z. (m:(B->bool)->A)
         (right_coset (FST(M:B group#(A->B->B))) s z)`)) THEN
    REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                FST; SND] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
    CONJ_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `z:B`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `s:B->bool`; `g:K`; `z:B`]
      GROUP_QUOTIENT_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o last o CONJUNCTS o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> rand(concl th) =
        `group_quotient_module_action (M:B group#(A->B->B)) s
         (act:K->B->B)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
                    MODULE_EXACTNESS_GEN; MODULE_EPIMORPHISM_GEN] THEN
    REWRITE_TAC[FST; group_image; group_kernel] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN EQ_TAC THENL
       [DISCH_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o check (fun th ->
            try fst(dest_const(fst(strip_comb(concl th)))) = "PSUBSET"
            with Failure _ -> false)) THEN
          REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN
          DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[]];
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `ring_0 r:A`)) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
        SUBGOAL_THEN `right_coset (FST(M:B group#(A->B->B))) s y = s`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `right_coset (FST(M:B group#(A->B->B))) s y`)) THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    EXISTS_TAC `SND (M:B group#(A->B->B)) a x0` THEN
    SUBGOAL_THEN
     `right_coset (FST(M:B group#(A->B->B))) s (SND M a x0) =
      SND(quotient_module M s) a (right_coset (FST M) s x0)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `x0:B`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_module_homomorphism] o
        check (fun th -> rand(concl th) =
          `right_coset (FST(M:B group#(A->B->B))) s`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_SMUL) THEN
      ASM_SIMP_TAC[PAIR];
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]]]);;

let PROFINITE_GROUP_SYLOW_LEVEL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) act actp p.
        field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
        profinite_group G top /\
        discrete_group_module r G top M act /\ FINITE(group_carrier(FST M)) /\
        discrete_group_module r G top (ring_module r) actp
        ==> ?S n. S subgroup_of G /\ open_in top S /\
                  ~(p divides CARD
                    {left_coset G g S |g| g IN group_carrier G}) /\
                  (!g a. g IN S /\ a IN ring_carrier r ==> actp g a = a) /\
                  n normal_subgroup_of (subgroup_generated G S) /\
                  open_in top n /\
                  (!g x. g IN n /\ x IN group_carrier(FST M) ==> act g x = x) /\
                  FINITE(group_carrier
                          (quotient_group (subgroup_generated G S) n)) /\
                  pgroup {p} (quotient_group (subgroup_generated G S) n)`,
  let inv_tac v ft mem =
    FIRST_ASSUM(MP_TAC o C MP (ASSUME mem) o SPEC v o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "group_invariants"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) ft)) (concl th))) THEN
    REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 NORMAL_SUBGROUP_IMP_SUBGROUP] in
  REWRITE_TAC[ring_module] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  (* ----- an open normal subgroup acting trivially on M and on r(1) ----- *)
  SUBGOAL_THEN
   `?U. U normal_subgroup_of G /\ open_in top U /\
        (!g x. g IN U /\ x IN group_carrier(FST(M:B group#(A->B->B)))
               ==> (act:K->B->B) g x = x) /\
        (!g a. g IN U /\ a IN ring_carrier r ==> (actp:K->A->A) g a = a)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
      DISCRETE_GROUP_MODULE_OPEN_INVARIANTS) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(ring_additive_group r,ring_mul r):A group#(A->A->A)`;
                   `actp:K->A->A`]
      DISCRETE_GROUP_MODULE_OPEN_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[discrete_group_module]) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; FST] THEN
    DISCH_THEN(X_CHOOSE_TAC `vf:A->K->bool` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `uf:B->K->bool` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    EXISTS_TAC
     `group_carrier G INTER
      INTERS (IMAGE (uf:B->K->bool) (group_carrier(FST(M:B group#(A->B->B))))
              UNION IMAGE (vf:A->K->bool) (ring_carrier r))` THEN
    MP_TAC(ISPECL
     [`G:K group`; `top:K topology`;
      `IMAGE (uf:B->K->bool) (group_carrier(FST(M:B group#(A->B->B))))
       UNION IMAGE (vf:A->K->bool) (ring_carrier r)`]
      OPEN_NORMAL_SUBGROUP_INTERS_CARRIER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
      REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
      SIMP_TAC[]] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[IN_INTER; INTERS_UNION; IN_INTERS; FORALL_IN_IMAGE;
                FORALL_IN_UNION] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
      inv_tac `x:B` `uf:B->K->bool`
        `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))`;
      MAP_EVERY X_GEN_TAC [`g:K`; `a:A`] THEN STRIP_TAC THEN
      inv_tac `a:A` `vf:A->K->bool` `(a:A) IN ring_carrier(r:A ring)`];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  (* ----- the finite quotient and a Sylow subgroup ----- *)
  SUBGOAL_THEN `FINITE(group_carrier(quotient_group G (U:K->bool)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT2 o
      GEN_REWRITE_RULE I [NORMAL_SUBGROUP_LEFT_EQ_RIGHT_COSETS]) THEN
    MATCH_MP_TAC PROFINITE_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e = index p
              (CARD(group_carrier(quotient_group G (U:K->bool))))` THEN
  MP_TAC(ISPECL [`quotient_group G (U:K->bool)`; `p:num`; `e:num`]
    SYLOW_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "e" THEN
    REWRITE_TAC[EXP_INDEX_DIVIDES];
    DISCH_THEN(X_CHOOSE_THEN `P:(K->bool)->bool` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
   `S = {x | x IN group_carrier G /\ right_coset G (U:K->bool) x IN P}` THEN
  SUBGOAL_THEN `(S:K->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `quotient_group G (U:K->bool)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:K->bool) SUBSET S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `u:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `right_coset G (U:K->bool) u = U` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `right_coset G (U:K->bool) (group_id G)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_ID; group_div; GROUP_INV_ID;
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[RIGHT_COSET_ID]];
      MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [subgroup_of]
        (ASSUME `(P:(K->bool)->bool) subgroup_of quotient_group G U`)))) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`S:K->bool`; `U:K->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  (* ----- S is open ----- *)
  SUBGOAL_THEN `open_in top (S:K->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `U:K->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subgroup_of];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [(* ----- the index is prime to p ----- *)
    SUBGOAL_THEN
     `{left_coset G g S |g| g IN group_carrier G} =_c
      {left_coset (quotient_group G U) X (P:(K->bool)->bool) |X|
       X IN group_carrier(quotient_group G (U:K->bool))}`
    ASSUME_TAC THENL
     [TRANS_TAC CARD_EQ_TRANS `group_cosets G (S:K->bool)` THEN
      ASM_SIMP_TAC[CARD_EQ_LEFT_COSETS_GROUP_COSETS] THEN
      TRANS_TAC CARD_EQ_TRANS
       `group_cosets (quotient_group G (U:K->bool)) P` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "S" THEN MATCH_MP_TAC CARD_EQ_GROUP_COSETS_PREIMAGE THEN
        ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET; ETA_AX];
        ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN
        ASM_SIMP_TAC[CARD_EQ_LEFT_COSETS_GROUP_COSETS]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_group G (U:K->bool)`; `P:(K->bool)->bool`]
      LAGRANGE_THEOREM_LEFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FINITE {left_coset (quotient_group G U) X (P:(K->bool)->bool) |X|
              X IN group_carrier(quotient_group G (U:K->bool))}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{s | s SUBSET
                   group_carrier(quotient_group G (U:K->bool))}` THEN
      ASM_SIMP_TAC[FINITE_POWERSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
      ASM_SMT_TAC[LEFT_COSET; SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD {left_coset G g S |g| g IN group_carrier G} =
      CARD {left_coset (quotient_group G U) X (P:(K->bool)->bool) |X|
            X IN group_carrier(quotient_group G (U:K->bool))}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL
     [`CARD(group_carrier(quotient_group G (U:K->bool)))`; `p:num`;
      `SUC e`] PRIMEPOW_DIVIDES_INDEX) THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> (p <=> q) ==> F`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `CARD(group_carrier(quotient_group G
                                            (U:K->bool)))`)) THEN
      ASM_REWRITE_TAC[EXP] THEN
      MATCH_MP_TAC(NUMBER_RULE
       `!a b c:num. a divides b ==> a * c divides b * c`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ; ARITH_RULE `~(SUC e <= e)`] THEN
      ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* ----- S acts trivially on r(1) ----- *)
    MAP_EVERY X_GEN_TAC [`g:K`; `a:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G /\ right_coset G U g IN P`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(g:K) IN S` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> rand(concl th) = `actp:K->A->A`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_ADDITIVE_GROUP; FST; SND]) THEN
    SUBGOAL_THEN
     `!m. (actp:K->A->A) (group_pow G g m) (ring_1 r) =
          ring_pow r (actp g (ring_1 r)) m`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[group_pow; ring_pow] THENL
       [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_POW; RING_1] THEN
      SUBGOAL_THEN `(actp:K->A->A) g (ring_1 r) IN ring_carrier r`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow r ((actp:K->A->A) g (ring_1 r)) m =
        ring_mul r (ring_pow r (actp g (ring_1 r)) m) (ring_1 r)`
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_SIMP_TAC[RING_MUL_RID; RING_POW]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_1; RING_POW] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (g:K) (p EXP e) IN U` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `g:K`; `p EXP e`]
        QUOTIENT_GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `CARD(P:(K->bool)->bool)`)) THEN
      MP_TAC(ISPECL [`subgroup_generated (quotient_group G (U:K->bool)) P`;
                     `right_coset G (U:K->bool) g`] GROUP_POW_GROUP_ORDER) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_POW_SUBGROUP_GENERATED;
                   CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(actp:K->A->A) g (ring_1 r) = ring_1 r` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `e:num`]
        RING_MONOMORPHISM_FROBENIUS_ITERATE) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_1; RING_POW_ONE] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_pow"
                                 with Failure _ -> false)) (concl th))) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM(MATCH_MP RING_MUL_RID
      (ASSUME `(a:A) IN ring_carrier r`))] THEN
    ASM_SIMP_TAC[RING_1] THEN ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* ----- U is normal in the subgroup ----- *)
    MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- the quotient of S by U is P ----- *)
  SUBGOAL_THEN
   `group_carrier(quotient_group (subgroup_generated G S) (U:K->bool)) = P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(U:K->bool) normal_subgroup_of (subgroup_generated G S)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    SUBGOAL_THEN
     `!x. right_coset (subgroup_generated G S) U x = right_coset G
      (U:K->bool) x`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[right_coset; group_setmul; SUBGROUP_GENERATED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
      concl th = `(P:(K->bool)->bool) subgroup_of quotient_group G U`)) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN EXPAND_TAC "S" THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(P:(K->bool)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`quotient_group (subgroup_generated G S) (U:K->bool)`; `p:num`]
    FINITE_PGROUP_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_DUALITY_TRIVIAL_TWIST_2 = prove
 (`!r G (top:K topology) (actp:K->A->A) invf.
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top (ring_module r) actp /\
        (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a) /\
        module_isomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 2,
           ring_module r) invf
        ==> module_isomorphism r
             (group_continuous_cohomology G top (ring_module r) actp 2,
              dual_module r
               (group_continuous_cohomology G top
                  (dual_module r (ring_module r))
                  (hom_module_action G (ring_module r) actp actp) 0))
             (\x. RESTRICTION
                   (group_carrier(FST(group_continuous_cohomology G top
                      (dual_module r (ring_module r))
                      (hom_module_action G (ring_module r) actp actp) 0)))
                   (\y. invf(group_continuous_cup_product G top
                             (ring_module r) actp
                             (hom_module_action G (ring_module r) actp actp)
                             (\m f. f m) 2 0 x y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `actp:K->A->A`]
    DISCRETE_GROUP_MODULE_DUAL_TRIVIAL_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r G (dual_module r (ring_module(r:A ring)))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp)`
  ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  (* ----- the map is r-linear ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `ring_module(r:A ring)`;
                 `dual_module r (ring_module(r:A ring))`;
                 `ring_module(r:A ring)`; `actp:K->A->A`;
                 `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                 `actp:K->A->A`; `\(m:A) (f:A->A). f m`; `2`; `0`;
                 `invf:(((num->K)->A)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_DUAL) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  (* ----- sizes ----- *)
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (ring_module r) (actp:K->A->A) 2))) /\
    CARD(group_carrier(FST(group_continuous_cohomology G top
      (ring_module r) actp 2))) = CARD(ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `invf:(((num->K)->A)->bool)->A`)) THEN
    REWRITE_TAC[ring_module; FST] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th) THEN
      MP_TAC(MATCH_MP ISOMORPHIC_GROUP_FINITENESS th)) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
    ASM_SMT_TAC[CARD_EQ_CARD_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants G (dual_module r (ring_module(r:A ring)))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp) =
    group_carrier(FST(dual_module r (ring_module r)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (dual_module r (ring_module(r:A ring)))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp) 0)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `dual_module r (ring_module(r:A ring))`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`]
      GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module r
      (group_continuous_cohomology G (top:K topology)
         (dual_module r (ring_module(r:A ring)))
         (hom_module_action G (ring_module r) (actp:K->A->A) actp) 0)))) /\
    CARD(group_carrier(FST(dual_module r
      (group_continuous_cohomology G top (dual_module r (ring_module r))
         (hom_module_action G (ring_module r) actp actp) 0)))) =
    CARD(ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `group_continuous_cohomology G (top:K topology)
                      (dual_module r (ring_module(r:A ring)))
                      (hom_module_action G (ring_module r) (actp:K->A->A)
                         actp) 0`] CARD_DUAL_MODULE) THEN
    ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `dual_module r (ring_module(r:A ring))`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`]
      CARD_GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- an injective map between finite sets of the same size ----- *)
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(group_continuous_cohomology G (top:K topology) (ring_module r)
          (actp:K->A->A) 2)`;
    `FST(dual_module r (group_continuous_cohomology G (top:K topology)
          (dual_module r (ring_module(r:A ring)))
          (hom_module_action G (ring_module r) (actp:K->A->A) actp) 0))`;
    `\x. RESTRICTION
          (group_carrier(FST(group_continuous_cohomology G (top:K topology)
             (dual_module r (ring_module(r:A ring)))
             (hom_module_action G (ring_module r) (actp:K->A->A) actp) 0)))
          (\y. (invf:(((num->K)->A)->bool)->A)
                (group_continuous_cup_product G top (ring_module r) actp
                  (hom_module_action G (ring_module r) actp actp)
                  (\m f. f m) 2 0 x y))`]
    GROUP_ISOMORPHISM_EQ_MONOMORPHISM_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:((num->K)->A)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                    (dual_module r (ring_module(r:A ring)))
                    (hom_module_action G (ring_module r) (actp:K->A->A) actp)
                    0`] DUAL_MODULE) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
    [CONJUNCT1(CONJUNCT2(CONJUNCT2 th))])) THEN
  ABBREV_TAC `phi1 = RESTRICTION (ring_carrier r)
                       (\b. ring_mul r (ring_1 r) (b:A))` THEN
  SUBGOAL_THEN
   `(phi1:A->A) IN group_carrier(FST(dual_module r (ring_module r)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "phi1" THEN
    MP_TAC(CONJUNCT1(SPEC `r:A ring` MODULE_ISOMORPHISM_RING_MODULE_DUAL)) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 r:A` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `dual_module r (ring_module(r:A ring))`;
                 `hom_module_action G (ring_module r) (actp:K->A->A) actp`]
    GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `phi1:A->A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{\t:num->K. phi1:A->A} IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (dual_module r (ring_module(r:A ring)))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp) 0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `dual_module r (ring_module(r:A ring))`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`]
      GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `phi1:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `{\t:num->K. phi1:A->A}` o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION"
     with Failure _ -> false))) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  UNDISCH_TAC
   `x IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
                            (ring_module(r:A ring)) (actp:K->A->A) 2))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `ring_module(r:A ring)`; `actp:K->A->A`; `2`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->A` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `{\t:num->K. phi1:A->A}`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `ring_module(r:A ring)`;
                 `dual_module r (ring_module(r:A ring))`;
                 `ring_module(r:A ring)`; `actp:K->A->A`;
                 `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                 `actp:K->A->A`; `\(m:A) (f:A->A). f m`]
    GROUP_CONTINUOUS_CUP_PRODUCT_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`2`; `f:(num->K)->A`; `phi1:A->A`] o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples G 2) (\t. (phi1:A->A) ((f:(num->K)->A) t)) = f`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(f:(num->K)->A) IN
      group_carrier(FST(group_cochains (G:K group) (ring_module(r:A ring)) 2))`
    MP_TAC THENL
     [UNDISCH_TAC `(f:(num->K)->A) IN group_continuous_cocycles G
                     (top:K topology) (ring_module r) (actp:K->A->A) 2` THEN
      REWRITE_TAC[group_continuous_cocycles; IN_INTER] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS
                (SPEC `r:A ring` MODULE_RING_MODULE)] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
    REWRITE_TAC[IN_EXTENSIONAL; FUN_EQ_THM; RESTRICTION] THEN
    STRIP_TAC THEN X_GEN_TAC `t:num->K` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "phi1" THEN
    ASM_SIMP_TAC[RESTRICTION; RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `right_coset
     (subgroup_generated (FST(group_cochains G (ring_module(r:A ring)) 2))
       (group_continuous_cocycles G (top:K topology) (ring_module r)
          (actp:K->A->A) 2))
     (group_continuous_coboundaries G top (ring_module r) actp 2)
     (f:(num->K)->A) IN
    group_carrier(FST(group_continuous_cohomology G top
                      (ring_module r) actp 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`; `actp:K->A->A`; `2`]
      CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:(num->K)->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `invf:(((num->K)->A)->bool)->A`)) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism" &&
        rand(concl th) = `invf:(((num->K)->A)->bool)->A`
    with Failure _ -> false)) THEN
  REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]);;

let GROUP_CONTINUOUS_DUALITY_TRIVIAL_TWIST_0 = prove
 (`!r G (top:K topology) (actp:K->A->A) invf.
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top (ring_module r) actp /\
        (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a) /\
        module_isomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 2,
           ring_module r) invf
        ==> module_isomorphism r
             (group_continuous_cohomology G top (ring_module r) actp 0,
              dual_module r
               (group_continuous_cohomology G top
                  (dual_module r (ring_module r))
                  (hom_module_action G (ring_module r) actp actp) 2))
             (\x. RESTRICTION
                   (group_carrier(FST(group_continuous_cohomology G top
                      (dual_module r (ring_module r))
                      (hom_module_action G (ring_module r) actp actp) 2)))
                   (\y. invf(group_continuous_cup_product G top
                             (ring_module r) actp
                             (hom_module_action G (ring_module r) actp actp)
                             (\m f. f m) 0 2 x y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `actp:K->A->A`]
    DISCRETE_GROUP_MODULE_DUAL_TRIVIAL_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r G (dual_module r (ring_module(r:A ring)))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp)`
  ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  (* ----- the map a |-> (b |-> a b) from r(1) onto its dual ----- *)
  ABBREV_TAC `ps = \a. RESTRICTION (ring_carrier r)
                         (\b. ring_mul r (a:A) (b:A))` THEN
  SUBGOAL_THEN
   `module_isomorphism r (ring_module r,dual_module r (ring_module r))
      (ps:A->A->A) /\
    group_module_homomorphism r G
      (ring_module r,dual_module r (ring_module r))
      (actp,hom_module_action G (ring_module r) (actp:K->A->A) actp) ps`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    REWRITE_TAC[CONJUNCT1(SPEC `r:A ring`
                          MODULE_ISOMORPHISM_RING_MODULE_DUAL)] THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                 CONJUNCT1(SPEC `r:A ring`
                           MODULE_ISOMORPHISM_RING_MODULE_DUAL)] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `a:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[ring_module; RING_ADDITIVE_GROUP; FST]) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1(SPEC `r:A ring` MODULE_ISOMORPHISM_RING_MODULE_DUAL)) THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST];
    ALL_TAC] THEN
  (* ----- the map is r-linear ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `ring_module(r:A ring)`;
                 `dual_module r (ring_module(r:A ring))`;
                 `ring_module(r:A ring)`; `actp:K->A->A`;
                 `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                 `actp:K->A->A`; `\(m:A) (f:A->A). f m`; `0`; `2`;
                 `invf:(((num->K)->A)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_DUAL) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  (* ----- sizes ----- *)
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (ring_module r) (actp:K->A->A) 2))) /\
    CARD(group_carrier(FST(group_continuous_cohomology G top
      (ring_module r) actp 2))) = CARD(ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `invf:(((num->K)->A)->bool)->A`)) THEN
    REWRITE_TAC[ring_module; FST] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th) THEN
      MP_TAC(MATCH_MP ISOMORPHIC_GROUP_FINITENESS th)) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
    ASM_SMT_TAC[CARD_EQ_CARD_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (group_continuous_cohomology G (top:K topology) (ring_module r)
        (actp:K->A->A) 2,
      group_continuous_cohomology G top (dual_module r (ring_module(r:A ring)))
        (hom_module_action G (ring_module r) actp actp) 2)
     (group_continuous_cohomology_map G top (dual_module r (ring_module r))
        (hom_module_action G (ring_module r) actp actp) 2 (ps:A->A->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_MAP_ISOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (dual_module r (ring_module(r:A ring)))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp) 2))) /\
    CARD(group_carrier(FST(group_continuous_cohomology G top
      (dual_module r (ring_module r))
      (hom_module_action G (ring_module r) actp actp) 2))) =
    CARD(ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> try fst(dest_const(fst(strip_comb(rand(concl th))))) =
                           "group_continuous_cohomology_map"
                       with Failure _ -> false)) THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th) THEN
      MP_TAC(MATCH_MP ISOMORPHIC_GROUP_FINITENESS th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SMT_TAC[CARD_EQ_CARD_IMP; CARD_EQ_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module r
      (group_continuous_cohomology G (top:K topology)
         (dual_module r (ring_module(r:A ring)))
         (hom_module_action G (ring_module r) (actp:K->A->A) actp) 2)))) /\
    CARD(group_carrier(FST(dual_module r
      (group_continuous_cohomology G top (dual_module r (ring_module r))
         (hom_module_action G (ring_module r) actp actp) 2)))) =
    CARD(ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `group_continuous_cohomology G (top:K topology)
                      (dual_module r (ring_module(r:A ring)))
                      (hom_module_action G (ring_module r) (actp:K->A->A)
                         actp) 2`] CARD_DUAL_MODULE) THEN
    ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants G (ring_module(r:A ring)) (actp:K->A->A) =
    ring_carrier r`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (ring_module(r:A ring)) (actp:K->A->A) 0))) /\
    CARD(group_carrier(FST(group_continuous_cohomology G top
      (ring_module r) actp 0))) = CARD(ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`; `actp:K->A->A`]
      CARD_GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`; `actp:K->A->A`]
      GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
    ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
    REWRITE_TAC[GSYM ring_module] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  (* ----- the value at H^2(ps)(z), invf z = 1 ----- *)
  SUBGOAL_THEN
   `?z. z IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
             (ring_module(r:A ring)) (actp:K->A->A) 2)) /\
        (invf:(((num->K)->A)->bool)->A) z = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
                [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `invf:(((num->K)->A)->bool)->A`)) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; ring_module; FST; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN REWRITE_TAC[RING_1] THEN
    REWRITE_TAC[GSYM ring_module] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `y1 = group_continuous_cohomology_map G (top:K topology)
           (dual_module r (ring_module(r:A ring)))
           (hom_module_action G (ring_module r) (actp:K->A->A) actp) 2
           (ps:A->A->A) z` THEN
  SUBGOAL_THEN
   `(y1:((num->K)->A->A)->bool) IN
    group_carrier(FST(group_continuous_cohomology G (top:K topology)
      (dual_module r (ring_module(r:A ring)))
      (hom_module_action G (ring_module r) (actp:K->A->A) actp) 2))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y1" THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> try fst(dest_const(fst(strip_comb(rand(concl th))))) =
                           "group_continuous_cohomology_map"
                       with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN ring_carrier r
        ==> (invf:(((num->K)->A)->bool)->A)
              (group_continuous_cup_product G (top:K topology)
                 (ring_module(r:A ring)) (actp:K->A->A)
                 (hom_module_action G (ring_module r) actp actp)
                 (\m f. f m) 0 2 {\t:num->K. m} y1) = m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:A` THEN DISCH_TAC THEN EXPAND_TAC "y1" THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `y1:((num->K)->A->A)->bool`)) THEN
    SUBGOAL_THEN
     `?g. g IN group_continuous_cocycles G (top:K topology)
               (ring_module(r:A ring)) (actp:K->A->A) 2 /\
          z = right_coset
                (subgroup_generated (FST(group_cochains G (ring_module r) 2))
                  (group_continuous_cocycles G top (ring_module r) actp 2))
                (group_continuous_coboundaries G top (ring_module r) actp 2)
                g`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `ring_module(r:A ring)`; `actp:K->A->A`; `2`]
        CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      UNDISCH_TAC
       `z IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
               (ring_module(r:A ring)) (actp:K->A->A) 2))` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(num->K)->A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`; `actp:K->A->A`;
                   `dual_module r (ring_module(r:A ring))`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                   `ps:A->A->A`; `2`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `g:(num->K)->A` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_cochain_map G 2 (ps:A->A->A) (g:(num->K)->A) IN
      group_continuous_cocycles G (top:K topology)
        (dual_module r (ring_module(r:A ring)))
        (hom_module_action G (ring_module r) (actp:K->A->A) actp) 2`
    ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_COCHAIN_MAP_AS_COMPATIBLE] THEN
      MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `G:K group`; `top:K topology`; `ring_module(r:A ring)`;
        `actp:K->A->A`] THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`; `actp:K->A->A`]
      GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `m:A` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`;
                   `dual_module r (ring_module(r:A ring))`;
                   `ring_module(r:A ring)`; `actp:K->A->A`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                   `actp:K->A->A`; `\(m:A) (f:A->A). f m`]
      GROUP_CONTINUOUS_CUP_PRODUCT_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`2`; `m:A`;
      `group_cochain_map G 2 (ps:A->A->A) (g:(num->K)->A)`] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`; `actp:K->A->A`; `2`]
      GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:A`; `g:(num->K)->A`] o CONJUNCT1 o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `SND(group_cochains G (ring_module(r:A ring)) 2) m (g:(num->K)->A) =
      RESTRICTION (group_tuples G 2)
        (\t. group_cochain_map G 2 (ps:A->A->A) g t m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_cochains; group_cochain_map; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN EXPAND_TAC "ps" THEN
      SUBGOAL_THEN `(g:(num->K)->A) t IN ring_carrier r` ASSUME_TAC THENL
       [UNDISCH_TAC `(g:(num->K)->A) IN group_continuous_cocycles G
                       (top:K topology) (ring_module r) (actp:K->A->A) 2` THEN
        REWRITE_TAC[group_continuous_cocycles; IN_INTER] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS
          (SPEC `r:A ring` MODULE_RING_MODULE)] THEN
        REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION; ring_module; SND] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                [MODULE_ISOMORPHISM_GEN] o
      check (fun th -> rand(concl th) = `invf:(((num->K)->A)->bool)->A`)) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:A`;
      `right_coset
        (subgroup_generated (FST(group_cochains G (ring_module(r:A ring)) 2))
          (group_continuous_cocycles G (top:K topology) (ring_module r)
             (actp:K->A->A) 2))
        (group_continuous_coboundaries G top (ring_module r) actp 2)
        (g:(num->K)->A)`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ring_module; SND] THEN ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  (* ----- an injective map between finite sets of the same size ----- *)
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(group_continuous_cohomology G (top:K topology) (ring_module r)
          (actp:K->A->A) 0)`;
    `FST(dual_module r (group_continuous_cohomology G (top:K topology)
          (dual_module r (ring_module(r:A ring)))
          (hom_module_action G (ring_module r) (actp:K->A->A) actp) 2))`;
    `\x. RESTRICTION
          (group_carrier(FST(group_continuous_cohomology G (top:K topology)
             (dual_module r (ring_module(r:A ring)))
             (hom_module_action G (ring_module r) (actp:K->A->A) actp) 2)))
          (\y. (invf:(((num->K)->A)->bool)->A)
                (group_continuous_cup_product G top (ring_module r) actp
                  (hom_module_action G (ring_module r) actp actp)
                  (\m f. f m) 0 2 x y))`]
    GROUP_ISOMORPHISM_EQ_MONOMORPHISM_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `ring_module(r:A ring)`; `actp:K->A->A`]
    GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `m:A` THEN DISCH_TAC THEN X_GEN_TAC `m':A` THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `y1:((num->K)->A->A)->bool`) THEN
  ASM_SIMP_TAC[RESTRICTION] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

let GROUP_CONTINUOUS_DUALITY_TRIVIAL_TWIST = prove
 (`!r G (top:K topology) (actp:K->A->A) invf.
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top (ring_module r) actp /\
        (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a) /\
        module_isomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 2,
           ring_module r) invf /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top
                                   (ring_module r) actp 1))) /\
        module_isomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 1,
           dual_module r
            (group_continuous_cohomology G top (dual_module r (ring_module r))
               (hom_module_action G (ring_module r) actp actp) 1))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top
                   (dual_module r (ring_module r))
                   (hom_module_action G (ring_module r) actp actp) 1)))
                (\y. invf(group_continuous_cup_product G top
                          (ring_module r) actp
                          (hom_module_action G (ring_module r) actp actp)
                          (\m f. f m) 1 1 x y)))
        ==> (!i. i <= 2
                 ==> FINITE(group_carrier(FST(group_continuous_cohomology
                              G top (ring_module r) actp i))) /\
                     FINITE(group_carrier(FST(group_continuous_cohomology
                              G top (dual_module r (ring_module r))
                              (hom_module_action G (ring_module r) actp actp)
                              i)))) /\
            (!i. i <= 2
                 ==> module_isomorphism r
                      (group_continuous_cohomology G top (ring_module r) actp i,
                       dual_module r
                        (group_continuous_cohomology G top
                           (dual_module r (ring_module r))
                           (hom_module_action G (ring_module r) actp actp)
                           (2 - i)))
                      (\x. RESTRICTION
                            (group_carrier(FST(group_continuous_cohomology
                               G top (dual_module r (ring_module r))
                               (hom_module_action G (ring_module r) actp actp)
                               (2 - i))))
                            (\y. invf(group_continuous_cup_product G top
                                      (ring_module r) actp
                                      (hom_module_action G (ring_module r)
                                         actp actp)
                                      (\m f. f m) i (2 - i) x y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `actp:K->A->A`]
    DISCRETE_GROUP_MODULE_DUAL_TRIVIAL_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    GEN_TAC THEN REWRITE_TAC[ARITH_RULE
                             `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC GROUP_CONTINUOUS_DUALITY_TRIVIAL_TWIST_0;
      MATCH_MP_TAC GROUP_CONTINUOUS_DUALITY_TRIVIAL_TWIST_2] THEN
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `ps = \a. RESTRICTION (ring_carrier r)
                         (\b. ring_mul r (a:A) (b:A))` THEN
  SUBGOAL_THEN
   `module_isomorphism r (ring_module r,dual_module r (ring_module r))
      (ps:A->A->A) /\
    group_module_homomorphism r G
      (ring_module r,dual_module r (ring_module r))
      (actp,hom_module_action G (ring_module r) (actp:K->A->A) actp) ps`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    REWRITE_TAC[CONJUNCT1(SPEC `r:A ring`
                          MODULE_ISOMORPHISM_RING_MODULE_DUAL)] THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                 CONJUNCT1(SPEC `r:A ring`
                           MODULE_ISOMORPHISM_RING_MODULE_DUAL)] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `a:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[ring_module; RING_ADDITIVE_GROUP; FST]) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1(SPEC `r:A ring` MODULE_ISOMORPHISM_RING_MODULE_DUAL)) THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `i <= 2` THEN
    REWRITE_TAC[ARITH_RULE `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `ring_module(r:A ring)`; `actp:K->A->A`]
        GROUP_CONTINUOUS_COHOMOLOGY_0_EXPLICIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(ring_module(r:A ring)))` THEN
      REWRITE_TAC[group_invariants; SUBSET; IN_ELIM_THM] THEN
      REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
        CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
        check (fun th -> rand(concl th) = `invf:(((num->K)->A)->bool)->A`)) THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
      ASM_REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`; `actp:K->A->A`;
                   `dual_module r (ring_module(r:A ring))`;
                   `hom_module_action G (ring_module r) (actp:K->A->A) actp`;
                   `ps:A->A->A`; `i:num`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
    ASM_REWRITE_TAC[]]);;

let GROUP_CONTINUOUS_DUALITY_TRIVIAL_MODULE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (actp:K->A->A)
    invf.
        field r /\ FINITE(ring_carrier r) /\ profinite_group G top /\
        discrete_group_module r G top M act /\ trivial_group(FST M) /\
        discrete_group_module r G top (ring_module r) actp /\
        module_homomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 2,
           ring_module r) invf
        ==> (!i. FINITE(group_carrier(FST(group_continuous_cohomology
                          G top M act i))) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          G top (dual_module r M)
                          (hom_module_action G M act actp) i)))) /\
            (!i. i <= 2
                 ==> module_isomorphism r
                      (group_continuous_cohomology G top M act i,
                       dual_module r
                        (group_continuous_cohomology G top (dual_module r M)
                           (hom_module_action G M act actp) (2 - i)))
                      (\x. RESTRICTION
                            (group_carrier(FST(group_continuous_cohomology
                               G top (dual_module r M)
                               (hom_module_action G M act actp) (2 - i))))
                            (\y. invf(group_continuous_cup_product G top
                                      (ring_module r) actp
                                      (hom_module_action G M act actp)
                                      (\m f. f m) i (2 - i) x y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  SUBGOAL_THEN
   `group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\ module r M /\
    group_module r G (ring_module r) (actp:K->A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(FST(M:B group#(A->B->B))))` ASSUME_TAC
  THENL [ASM_MESON_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology) (dual_module r M)
      (hom_module_action G (M:B group#(A->B->B)) (act:K->B->B)
         (actp:K->A->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `trivial_group(FST(dual_module r (M:B group#(A->B->B))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `trivial_group(FST(M:B group#(A->B->B)))` THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] CARD_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. trivial_group(FST(group_continuous_cohomology G (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) i)) /\
        trivial_group(FST(group_continuous_cohomology G top (dual_module r M)
          (hom_module_action G M act (actp:K->A->A)) i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_MODULE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `dual_module r (M:B group#(A->B->B))`;
                 `ring_module(r:A ring)`; `act:K->B->B`;
                 `hom_module_action G (M:B group#(A->B->B)) (act:K->B->B)
                    (actp:K->A->A)`;
                 `actp:K->A->A`; `\(m:B) (f:B->A). f m`; `i:num`; `2 - i`;
                 `invf:(((num->K)->A)->bool)->A`]
    GROUP_CONTINUOUS_CUP_PRODUCT_DUAL) THEN
  ASM_SIMP_TAC[ARITH_RULE `i <= 2 ==> i + (2 - i) = 2`;
               GROUP_MODULE_PAIRING_DUAL_EVAL] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
              MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_SIMP_TAC[GROUP_MONOMORPHISM_FROM_TRIVIAL_GROUP;
               GROUP_EPIMORPHISM_FROM_TRIVIAL_GROUP] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_continuous_cohomology G (top:K topology)
                    (dual_module r (M:B group#(A->B->B)))
                    (hom_module_action G M (act:K->B->B) (actp:K->A->A))
                    (2 - i)`] CARD_DUAL_MODULE) THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE];
                  ALL_TAC] THEN
  REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN
  ASM_SMT_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE]);;

let GROUP_CONTINUOUS_DUALITY_PGROUP = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (actp:K->A->A)
    n p invf.
        field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
        profinite_group G top /\
        discrete_group_module r G top M act /\ FINITE(group_carrier(FST M)) /\
        discrete_group_module r G top (ring_module r) actp /\
        (!g a. g IN group_carrier G /\ a IN ring_carrier r ==> actp g a = a) /\
        n normal_subgroup_of G /\
        (!g x. g IN n /\ x IN group_carrier(FST M) ==> act g x = x) /\
        FINITE(group_carrier(quotient_group G n)) /\
        pgroup {p} (quotient_group G n) /\
        module_isomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 2,
           ring_module r) invf /\
        FINITE(group_carrier(FST(group_continuous_cohomology G top
                                   (ring_module r) actp 1))) /\
        module_isomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 1,
           dual_module r
            (group_continuous_cohomology G top (dual_module r (ring_module r))
               (hom_module_action G (ring_module r) actp actp) 1))
          (\x. RESTRICTION
                (group_carrier(FST(group_continuous_cohomology G top
                   (dual_module r (ring_module r))
                   (hom_module_action G (ring_module r) actp actp) 1)))
                (\y. invf(group_continuous_cup_product G top
                          (ring_module r) actp
                          (hom_module_action G (ring_module r) actp actp)
                          (\m f. f m) 1 1 x y))) /\
        (!(X:B group#(A->B->B)) actx f.
             discrete_group_module r G top X actx /\
             FINITE(group_carrier(FST X)) /\
             group_module_homomorphism r G (X,ring_module r) (actx,actp) f /\
             IMAGE f (group_carrier(FST X)) = ring_carrier r
             ==> IMAGE (group_continuous_cohomology_map G top (ring_module r)
                          actp 2 f)
                       (group_carrier(FST(group_continuous_cohomology G top
                                            X actx 2))) =
                 group_carrier(FST(group_continuous_cohomology G top
                                     (ring_module r) actp 2))) /\
        (!(X:(B->A) group#(A->(B->A)->(B->A)))
          (Y:(B->A) group#(A->(B->A)->(B->A))) actx acty f.
             discrete_group_module r G top X actx /\
             discrete_group_module r G top Y acty /\
             FINITE(group_carrier(FST X)) /\
             group_module_homomorphism r G (X,Y) (actx,acty) f /\
             IMAGE f (group_carrier(FST X)) = group_carrier(FST Y)
             ==> IMAGE (group_continuous_cohomology_map G top Y acty 2 f)
                       (group_carrier(FST(group_continuous_cohomology G top
                                            X actx 2))) =
                 group_carrier(FST(group_continuous_cohomology G top
                                     Y acty 2)))
        ==> (!i. i <= 2
                 ==> FINITE(group_carrier(FST(group_continuous_cohomology
                              G top M act i))) /\
                     FINITE(group_carrier(FST(group_continuous_cohomology
                              G top (dual_module r M)
                              (hom_module_action G M act actp) i)))) /\
            (!i. i <= 2
                 ==> module_isomorphism r
                      (group_continuous_cohomology G top M act i,
                       dual_module r
                        (group_continuous_cohomology G top (dual_module r M)
                           (hom_module_action G M act actp) (2 - i)))
                      (\x. RESTRICTION
                            (group_carrier(FST(group_continuous_cohomology
                               G top (dual_module r M)
                               (hom_module_action G M act actp) (2 - i))))
                            (\y. invf(group_continuous_cup_product G top
                                      (ring_module r) actp
                                      (hom_module_action G M act actp)
                                      (\m f. f m) i (2 - i) x y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  SUBGOAL_THEN
   `group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\ module r M /\
    group_module r G (ring_module r) (actp:K->A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `actp:K->A->A`;
                 `invf:(((num->K)->A)->bool)->A`]
    GROUP_CONTINUOUS_DUALITY_TRIVIAL_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k s. group_submodule r G (M:B group#(A->B->B))
                (act:K->B->B) s /\
         CARD(group_carrier(FST M)) - CARD s = k /\
         (!i. i <= 2
              ==> FINITE(group_carrier(FST(group_continuous_cohomology
                           G (top:K topology)
                             (subgroup_generated (FST(M:B group#(A->B->B))) s,
                              SND M) (act:K->B->B) i))) /\
                  FINITE(group_carrier(FST(group_continuous_cohomology
                           G top (dual_module r
                                  (subgroup_generated
                                   (FST(M:B group#(A->B->B))) s,SND M))
                           (hom_module_action G
                            (subgroup_generated (FST(M:B group#(A->B->B))) s,
                             SND M) act (actp:K->A->A)) i)))) /\
         (!i. i <= 2
              ==> module_isomorphism r
                   (group_continuous_cohomology G (top:K topology)
                    (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
                    (act:K->B->B) i,
                    dual_module r
                     (group_continuous_cohomology G top
                      (dual_module r (subgroup_generated
                                      (FST(M:B group#(A->B->B))) s,SND M))
                        (hom_module_action G
                         (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
                         act (actp:K->A->A)) (2 - i)))
                   (\x. RESTRICTION
                         (group_carrier(FST(group_continuous_cohomology
                            G top (dual_module r
                                   (subgroup_generated
                                    (FST(M:B group#(A->B->B))) s,SND M))
                            (hom_module_action G
                             (subgroup_generated (FST(M:B group#(A->B->B))) s,
                              SND M) act actp) (2 - i))))
                         (\y. (invf:(((num->K)->A)->bool)->A)
                               (group_continuous_cup_product G top
                                   (ring_module r) actp
                                   (hom_module_action G
                                    (subgroup_generated
                                     (FST(M:B group#(A->B->B))) s,
                                     SND M) act actp)
                                   (\m f. f m) i (2 - i) x y))))
         ==> (!i. i <= 2
                  ==> FINITE(group_carrier(FST(group_continuous_cohomology
                               G (top:K topology)
                                 (subgroup_generated (FST(M:B group#(A->B->B)))
                                  (group_carrier(FST M)),SND M)
                                 (act:K->B->B) i))) /\
                      FINITE(group_carrier(FST(group_continuous_cohomology
                               G top (dual_module r
                                      (subgroup_generated
                                       (FST(M:B group#(A->B->B)))
                                       (group_carrier(FST M)),SND M))
                               (hom_module_action G
                                (subgroup_generated (FST(M:B group#(A->B->B)))
                                 (group_carrier(FST M)),SND M) act
                                (actp:K->A->A)) i)))) /\
             (!i. i <= 2
                  ==> module_isomorphism r
                       (group_continuous_cohomology G (top:K topology)
                        (subgroup_generated (FST(M:B group#(A->B->B)))
                         (group_carrier(FST M)),SND M) (act:K->B->B) i,
                        dual_module r
                         (group_continuous_cohomology G top
                          (dual_module r (subgroup_generated
                                          (FST(M:B group#(A->B->B)))
                                          (group_carrier(FST M)),SND M))
                            (hom_module_action G
                             (subgroup_generated (FST(M:B group#(A->B->B)))
                              (group_carrier(FST M)),SND M) act
                             (actp:K->A->A)) (2 - i)))
                       (\x. RESTRICTION
                             (group_carrier(FST(group_continuous_cohomology
                                G top (dual_module r
                                       (subgroup_generated
                                        (FST(M:B group#(A->B->B)))
                                        (group_carrier(FST M)),SND M))
                                (hom_module_action G
                                 (subgroup_generated (FST(M:B group#(A->B->B)))
                                  (group_carrier(FST M)),SND M) act
                                 actp) (2 - i))))
                             (\y. (invf:(((num->K)->A)->bool)->A)
                                   (group_continuous_cup_product G top
                                       (ring_module r) actp
                                       (hom_module_action G
                                        (subgroup_generated
                                         (FST(M:B group#(A->B->B)))
                                         (group_carrier(FST M)),SND M) act actp)
                                       (\m f. f m) i (2 - i) x y))))`
                                         MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `s = group_carrier(FST(M:B group#(A->B->B)))` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `actp:K->A->A`; `n:K->bool`; `p:num`;
                   `s:B->bool`] GROUP_SUBMODULE_PGROUP_LINE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (X_CHOOSE_THEN `l:B->A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `s subgroup_of FST(M:B group#(A->B->B)) /\ t subgroup_of FST M /\
      s SUBSET group_carrier(FST M) /\ t SUBSET group_carrier(FST M) /\
      FINITE s /\ FINITE t`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                    FINITE_SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `CARD(group_carrier(FST(M:B group#(A->B->B)))) - CARD(t:B->bool)` o
      check (fun th -> try rand(fst(dest_imp(snd(dest_forall(concl th))))) =
                           `k:num` with Failure _ -> false)) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `CARD(s:B->bool) < CARD(t:B->bool) /\
        CARD t <= CARD(group_carrier(FST(M:B group#(A->B->B))))`
      MP_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC CARD_PSUBSET; MATCH_MP_TAC
                        CARD_SUBSET] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `CARD(group_carrier(FST(M:B group#(A->B->B)))) -
        CARD(s:B->bool) = k` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `discrete_group_module r G (top:K topology)
        (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M) (act:K->B->B) /\
      discrete_group_module r G top (subgroup_generated (FST M) t,SND M) act /\
      FINITE(group_carrier(FST(subgroup_generated (FST M) s,SND M))) /\
      FINITE(group_carrier(FST(subgroup_generated (FST M) t,SND M)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GROUP_SUBMODULE; FST;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module r G (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
        (act:K->B->B) /\
      group_module r G (subgroup_generated (FST M) t,SND M) act /\
      module r (subgroup_generated (FST M) s,SND M) /\
      module r (subgroup_generated (FST M) t,SND M)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) t,SND M)`;
                   `ring_module(r:A ring)`; `\x:B. x`; `l:B->A`]
      DUAL_MODULE_SHORT_EXACT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_RING_MODULE; FINITE_IMP_FINITELY_GENERATED_MODULE];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `top:K topology`;
      `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
      `(subgroup_generated (FST(M:B group#(A->B->B))) t,SND M)`;
      `ring_module(r:A ring)`; `act:K->B->B`; `act:K->B->B`; `actp:K->A->A`;
      `actp:K->A->A`; `\x:B. x`; `l:B->A`;
      `invf:(((num->K)->A)->bool)->A`]
     GROUP_CONTINUOUS_DUALITY_DEVISSAGE_DUAL) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [SHORT_EXACT_MODULE_SEQUENCE_GEN] o
        check (can (term_match []
          `short_exact_module_sequence (r:A ring)
            (a:B group#(A->B->B),b:B group#(A->B->B),ring_module r)
            (u:B->B,v:B->A)`) o concl)) THEN
      SIMP_TAC[MODULE_EPIMORPHISM_GEN; ring_module; RING_ADDITIVE_GROUP; FST];
      FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`r:A ring`;
                       `(subgroup_generated (FST(M:B group#(A->B->B))) t,
                         SND M)`] CARD_DUAL_MODULE) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_DUAL_MODULE_MAP THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
          GEN_REWRITE_RULE I [SHORT_EXACT_MODULE_SEQUENCE_GEN] o
          check (can (term_match []
            `short_exact_module_sequence (r:A ring)
              (a:(A->A) group#(A->(A->A)->(A->A)),
               b:(B->A) group#(A->(B->A)->(B->A)),
               c:(B->A) group#(A->(B->A)->(B->A)))
              (u:(A->A)->(B->A),v:(B->A)->(B->A))`) o concl)) THEN
        SIMP_TAC[MODULE_EPIMORPHISM_GEN]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule r G (M:B group#(A->B->B)) (act:K->B->B) {group_id(FST M)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule; IN_SING] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
      ASM_REWRITE_TAC[PAIR];
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o
        check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`CARD(group_carrier(FST(M:B group#(A->B->B)))) -
     CARD{group_id(FST(M:B group#(A->B->B)))}`;
    `{group_id(FST(M:B group#(A->B->B)))}`]) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `(subgroup_generated (FST(M:B group#(A->B->B)))
                     {group_id(FST M)},SND M)`;
                 `act:K->B->B`; `actp:K->A->A`;
                 `invf:(((num->K)->A)->bool)->A`]
    GROUP_CONTINUOUS_DUALITY_TRIVIAL_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GROUP_SUBMODULE; FST;
                 TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL; SUBSET_REFL;
                 MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    SIMP_TAC[]]);;

let GROUP_CONTINUOUS_DUALITY_CRITERION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (actp:K->A->A)
    p invf.
        field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
        profinite_group G top /\
        discrete_group_module r G top M act /\ FINITE(group_carrier(FST M)) /\
        discrete_group_module r G top (ring_module r) actp /\
        module_isomorphism r
          (group_continuous_cohomology G top (ring_module r) actp 2,
           ring_module r) invf /\
        (!S. S subgroup_of G /\ open_in top S /\
             (!g a. g IN S /\ a IN ring_carrier r ==> actp g a = a)
             ==> (?invh. module_isomorphism r
                          (group_continuous_cohomology (subgroup_generated G S)
                             (subtopology top S) (ring_module r) actp 2,
                           ring_module r) invh) /\
                 FINITE(group_carrier(FST(group_continuous_cohomology
                          (subgroup_generated G S) (subtopology top S)
                          (ring_module r) actp 1))) /\
                 (!invh.
                    module_isomorphism r
                     (group_continuous_cohomology (subgroup_generated G S)
                        (subtopology top S) (ring_module r) actp 2,
                      ring_module r) invh
                    ==> module_isomorphism r
                         (group_continuous_cohomology (subgroup_generated G S)
                            (subtopology top S) (ring_module r) actp 1,
                          dual_module r
                           (group_continuous_cohomology
                              (subgroup_generated G S) (subtopology top S)
                              (dual_module r (ring_module r))
                              (hom_module_action (subgroup_generated G S)
                                 (ring_module r) actp actp) 1))
                         (\x. RESTRICTION
                               (group_carrier(FST(group_continuous_cohomology
                                  (subgroup_generated G S) (subtopology top S)
                                  (dual_module r (ring_module r))
                                  (hom_module_action (subgroup_generated G S)
                                     (ring_module r) actp actp) 1)))
                               (\y. invh(group_continuous_cup_product
                                     (subgroup_generated G S)
                                     (subtopology top S)
                                     (ring_module r) actp
                                     (hom_module_action (subgroup_generated G S)
                                        (ring_module r) actp actp)
                                     (\m f. f m) 1 1 x y)))) /\
                 (!(X:B group#(A->B->B)) actx f.
                    discrete_group_module r (subgroup_generated G S)
                      (subtopology top S) X actx /\
                    FINITE(group_carrier(FST X)) /\
                    group_module_homomorphism r (subgroup_generated G S)
                      (X,ring_module r) (actx,actp) f /\
                    IMAGE f (group_carrier(FST X)) = ring_carrier r
                    ==> IMAGE (group_continuous_cohomology_map
                                (subgroup_generated G S) (subtopology top S)
                                (ring_module r) actp 2 f)
                              (group_carrier(FST(group_continuous_cohomology
                                 (subgroup_generated G S) (subtopology top S)
                                 X actx 2))) =
                        group_carrier(FST(group_continuous_cohomology
                          (subgroup_generated G S) (subtopology top S)
                          (ring_module r) actp 2))) /\
                 (!(X:(B->A) group#(A->(B->A)->(B->A)))
                   (Y:(B->A) group#(A->(B->A)->(B->A))) actx acty f.
                    discrete_group_module r (subgroup_generated G S)
                      (subtopology top S) X actx /\
                    discrete_group_module r (subgroup_generated G S)
                      (subtopology top S) Y acty /\
                    FINITE(group_carrier(FST X)) /\
                    group_module_homomorphism r (subgroup_generated G S)
                      (X,Y) (actx,acty) f /\
                    IMAGE f (group_carrier(FST X)) = group_carrier(FST Y)
                    ==> IMAGE (group_continuous_cohomology_map
                                (subgroup_generated G S) (subtopology top S)
                                Y acty 2 f)
                              (group_carrier(FST(group_continuous_cohomology
                                 (subgroup_generated G S) (subtopology top S)
                                 X actx 2))) =
                        group_carrier(FST(group_continuous_cohomology
                          (subgroup_generated G S) (subtopology top S)
                          Y acty 2))))
        ==> !i. i <= 2
                ==> module_isomorphism r
                     (group_continuous_cohomology G top M act i,
                      dual_module r
                       (group_continuous_cohomology G top (dual_module r M)
                          (hom_module_action G M act actp) (2 - i)))
                     (\x. RESTRICTION
                           (group_carrier(FST(group_continuous_cohomology
                              G top (dual_module r M)
                              (hom_module_action G M act actp) (2 - i))))
                           (\y. invf(group_continuous_cup_product G top
                                     (ring_module r) actp
                                     (hom_module_action G M act actp)
                                     (\m f. f m) i (2 - i) x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  SUBGOAL_THEN
   `group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\ module r M /\
    group_module r G (ring_module r) (actp:K->A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `actp:K->A->A`; `p:num`]
    PROFINITE_GROUP_SYLOW_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:K->bool` (X_CHOOSE_THEN `n:K->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `S:K->bool` o check (fun th ->
    try fst(dest_var(fst(dest_forall(concl th)))) = "S"
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[HOM_MODULE_ACTION_SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `invh0:(((num->K)->A)->bool)->A`)
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `profinite_group (subgroup_generated G S) (subtopology (top:K topology) S) /\
    discrete_group_module r (subgroup_generated G S) (subtopology top S)
      (M:B group#(A->B->B)) (act:K->B->B) /\
    discrete_group_module r (subgroup_generated G S) (subtopology top S)
      (ring_module r) (actp:K->A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!invh. module_isomorphism r
            (group_continuous_cohomology (subgroup_generated G S)
               (subtopology (top:K topology) S) (ring_module r)
               (actp:K->A->A) 2,
             ring_module r) invh
           ==> (!i. i <= 2
                    ==> FINITE(group_carrier(FST(group_continuous_cohomology
                          (subgroup_generated G S) (subtopology top S)
                          (M:B group#(A->B->B)) (act:K->B->B) i))) /\
                        FINITE(group_carrier(FST(group_continuous_cohomology
                          (subgroup_generated G S) (subtopology top S)
                          (dual_module r M)
                          (hom_module_action G M act actp) i)))) /\
               (!i. i <= 2
                    ==> module_isomorphism r
                         (group_continuous_cohomology (subgroup_generated G S)
                            (subtopology top S) M act i,
                          dual_module r
                           (group_continuous_cohomology
                              (subgroup_generated G S) (subtopology top S)
                              (dual_module r M)
                              (hom_module_action G M act actp) (2 - i)))
                         (\x. RESTRICTION
                               (group_carrier(FST(group_continuous_cohomology
                                  (subgroup_generated G S) (subtopology top S)
                                  (dual_module r M)
                                  (hom_module_action G M act actp) (2 - i))))
                               (\y. invh(group_continuous_cup_product
                                     (subgroup_generated G S)
                                     (subtopology top S)
                                     (ring_module r) actp
                                     (hom_module_action G M act actp)
                                     (\m f. f m) i (2 - i) x y))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `invh:(((num->K)->A)->bool)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `subtopology (top:K topology) S`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `actp:K->A->A`; `n:K->bool`; `p:num`;
                   `invh:(((num->K)->A)->bool)->A`]
      GROUP_CONTINUOUS_DUALITY_PGROUP) THEN
    REWRITE_TAC[HOM_MODULE_ACTION_SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_DUALITY_RESTRICTION THEN
  EXISTS_TAC `S:K->bool` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0];
    MATCH_MP_TAC GROUP_MODULE_PAIRING_DUAL_EVAL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_DUAL_MODULE THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `invh0:(((num->K)->A)->bool)->A` o check
      (fun th -> is_forall(concl th) &&
                 fst(dest_var(fst(dest_forall(concl th)))) = "invh" &&
                 can (find_term (fun t -> try fst(dest_const t) = "FINITE"
                                         with Failure _ -> false))
                                           (concl th))) THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `invh0:(((num->K)->A)->bool)->A` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* H^2 right exactness through a cyclic tower (the fifth input of the        *)
(* duality criterion, at the level of classes). Two sums first: a            *)
(* telescoping sum over {i | i < n} (GROUP_SUM_NUMSEG_LT_TELESCOPE) and a    *)
(* d-periodic sum over {i | i < d m} (GROUP_SUM_NUMSEG_LT_PERIODIC), and an  *)
(* index count: for U normal and a normal N inside S INTER U with G/N        *)
(* finite, [U : S INTER U] divides [G : S]                                   *)
(* (CARD_LEFT_COSETS_INTER_NORMAL_DIVIDES, in G/N).                          *)
(* Restriction is transitive and commutes with cohomology maps, also inside  *)
(* an open subgroup H (GROUP_CONTINUOUS_RESTRICTION_TRANS,                   *)
(* GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP and their _GEN forms, through *)
(* GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE).                           *)
(* Connecting maps are natural for maps of short exact sequences over one    *)
(* group (GROUP_CONTINUOUS_CONNECTING_MAP_NATURAL), and the kernel of an     *)
(* epimorphism of discrete modules gives a short exact sequence              *)
(* (DISCRETE_GROUP_MODULE_KERNEL_SEQUENCE).                                  *)
(* CoInd_U M is inside CoInd_V M for V SUBSET U                              *)
(* (GROUP_COINDUCED_SUBGROUP_INCLUSION), and the Shapiro map at V after this *)
(* inclusion is the restriction from U to V of the Shapiro map at U          *)
(* (GROUP_CONTINUOUS_SHAPIRO_SUBGROUP_INCLUSION). For U normal and z in G    *)
(* the cyclic shift E f(x) = z f(z^-1 x) - f(x) is a G-endomorphism of       *)
(* CoInd_U M (GROUP_COINDUCED_CYCLIC_SHIFT), natural in M                    *)
(* (GROUP_COINDUCED_CYCLIC_SHIFT_NATURAL); when every g is z^k u with u in U *)
(* its kernel is the image of M (GROUP_COINDUCED_CYCLIC_SHIFT_KERNEL), so 0  *)
(* -> M -> CoInd_U M -> K_U(M) -> 0 is short exact for K_U(M) = E(CoInd_U M) *)
(* (GROUP_COINDUCED_CYCLIC_SHIFT_SEQUENCE), K_U is exact in M                *)
(* (GROUP_COINDUCED_CYCLIC_SHIFT_SHORT_EXACT) and K_U(M) SUBSET K_V(M)       *)
(* (GROUP_COINDUCED_CYCLIC_SHIFT_INCLUSION). If z has exact order n modulo   *)
(* U, z^d is in V and n = d m with m = 0 in r, then CoInd_V M SUBSET K_U(M)  *)
(* for M finite (GROUP_COINDUCED_CYCLIC_SHIFT_IMAGE): CoInd_U M is finite    *)
(* (FINITE_GROUP_COINDUCED_CYCLIC), the trace tau f = sum over i < n of z^i  *)
(* f(z^-i) is onto M and kills E(CoInd_U M), which is therefore its kernel   *)
(* by CARD_GROUP_KERNEL_IMAGE, and on CoInd_V M it is m times a partial      *)
(* trace. Then GROUP_CONTINUOUS_COHOMOLOGY_2_CYCLIC_TOWER: for 0 -> M1 -> M2 *)
(* -> M3 -> 0 with M1 finite and open normal U3 SUBSET U2 SUBSET U1 with G = *)
(* <z> U3 and p | [U2:U3], a class x of H^2(G,M3) restricting to 0 on U1 is  *)
(* in the image of H^2(G,M2) when every class of H^2(U1,M1) restricts to 0   *)
(* on U2: x = delta(y) for 0 -> M3 -> CoInd_U1 M3 -> K_U1(M3) -> 0 by        *)
(* Shapiro, delta(y) in H^2(K_U1(M1)) dies in H^2(K_U3(M1)) since the        *)
(* inclusion factors through CoInd_U2 M1, on which H^2 of it vanishes by     *)
(* Shapiro and the hypothesis on U1, so the image of y in H^1(K_U3(M3))      *)
(* lifts to w in H^1(K_U3(M2)), and delta(w) in H^2(G,M2) maps to x by       *)
(* naturality. The same proof with the levels chosen class by class is       *)
(* GROUP_CONTINUOUS_COHOMOLOGY_2_CYCLIC_LEVELS: one z generating G modulo    *)
(* every level, each class of H^2(G,M3) dying on a level, each class of      *)
(* H^2(U,M1) dying on a level inside U, and the order data on a level inside *)
(* each level. If every class of H^2(W,r(1)), for W open and trivial on      *)
(* r(1), dies on W INTER U for some level U, then so does every class of     *)
(* H^2(G,M) for M finite (GROUP_CONTINUOUS_COHOMOLOGY_2_LEVEL_KILL: at a     *)
(* Sylow level S by induction over the lines of GROUP_SUBMODULE_PGROUP_LINE  *)
(* at the open subgroups of S, then at a level U by                          *)
(* GROUP_CONTINUOUS_RESTRICTION_INJECTIVE, since [U : S INTER U] divides [G  *)
(* : S]), and H^2 is right exact on finite modules                           *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_2_RIGHT_EXACT_LEVELS).                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_NUMSEG_LT_PERIODIC = prove
 (`!G (a:num->A) d m.
        abelian_group G /\ (!i. a i IN group_carrier G) /\
        (!i. a(i + d) = a i)
        ==> group_sum G {i | i < d * m} a =
            group_pow G (group_sum G {i | i < d} a) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k j. (a:num->A)(d * k + j) = a j` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    GEN_TAC THEN
    ONCE_REWRITE_TAC[ARITH_RULE
     `((d:num) + d * k) + (j:num) = (d * k + j) + d`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; NUMSEG_CLAUSES_LT; GROUP_SUM_CLAUSES_EXISTS;
                group_pow];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{i | i < d * SUC m} =
    {i | i < d * m} UNION IMAGE (\j. d * m + j) {j:num | j < d}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; MULT_CLAUSES] THEN
    X_GEN_TAC `k:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_CASES_TAC `k:num < d * m` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `k - d * m:num` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; IN_IMAGE;
                NOT_IN_EMPTY] THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o lhand o snd)
  THEN ANTS_TAC THENL
   [SIMP_TAC[EQ_ADD_LCANCEL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[o_DEF; group_pow; ETA_AX] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [ABELIAN_GROUP_MUL_AC]) THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_SUM]);;

let CARD_LEFT_COSETS_INTER_NORMAL_DIVIDES = prove
 (`!G (S:A->bool) U N.
        S subgroup_of G /\ U normal_subgroup_of G /\ N normal_subgroup_of G /\
        N SUBSET S /\ N SUBSET U /\ FINITE(group_carrier(quotient_group G N))
        ==> CARD {left_coset G x (S INTER U) |x| x IN U} divides
            CARD {left_coset G x S |x| x IN group_carrier G}`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
      check (fun th -> lhand(concl th) = t)))
   [`U:A->bool`; `N:A->bool`] THEN
  SUBGOAL_THEN
   `(S:A->bool) SUBSET group_carrier G /\ (U:A->bool) SUBSET group_carrier G /\
    (S INTER U) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_INTER]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_RIGHT_COSET o
    check (fun th -> lhand(concl th) = `N:A->bool`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`G:A group`; `N:A->bool`; `S:A->bool`]
    CARD_EQ_GROUP_COSETS_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST [`U:A->bool`,`s:A->bool`]
   (ISPECL [`G:A group`; `quotient_group G (N:A->bool)`;
            `right_coset G (N:A->bool)`]
      GROUP_EPIMORPHISM_BETWEEN_SUBGROUPS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `Q = quotient_group G (N:A->bool)` THEN
  ABBREV_TAC `f = right_coset G (N:A->bool)` THEN
  SUBGOAL_THEN
   `IMAGE (f:A->A->bool) S subgroup_of Q /\
    IMAGE (f:A->A->bool) U normal_subgroup_of Q`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE;
                  NORMAL_SUBGROUP_OF_EPIMORPHIC_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> lhand(concl th) = `IMAGE (f:A->A->bool) U`)) THEN
  ABBREV_TAC `Sb = IMAGE (f:A->A->bool) S` THEN
  ABBREV_TAC `Ub = IMAGE (f:A->A->bool) U` THEN
  SUBGOAL_THEN
   `(Sb INTER Ub) subgroup_of Q /\
    (Sb INTER Ub) subgroup_of subgroup_generated Q (Ub:(A->bool)->bool) /\
    group_carrier(subgroup_generated Q (Ub:(A->bool)->bool)) = Ub /\
    group_carrier(subgroup_generated G (U:A->bool)) = U /\
    (S INTER U) subgroup_of subgroup_generated G (U:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    SET_TAC[];
    ALL_TAC] THEN
  (* ----- the preimage of Sb INTER Ub in U is S INTER U ----- *)
  SUBGOAL_THEN
   `{x | x IN group_carrier(subgroup_generated G U) /\
         (f:A->A->bool) x IN Sb INTER Ub} = S INTER U`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(f:A->A->bool) x IN Sb` THEN
      EXPAND_TAC "Sb" THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `(f:A->A->bool) x = f s` THEN EXPAND_TAC "f" THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G /\ (s:A) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
      SUBGOAL_THEN `x = group_mul G (group_div G x s) (s:A)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM SET_TAC[]];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC ["Sb"; "Ub"] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (U:A->bool)`;
                 `subgroup_generated Q (Ub:(A->bool)->bool)`;
                 `f:A->A->bool`; `Sb INTER Ub:(A->bool)->bool`]
    CARD_EQ_GROUP_COSETS_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* ----- left cosets in a subgroup are left cosets in the group ----- *)
  SUBGOAL_THEN
   `{left_coset (subgroup_generated G U) x (S INTER U) |x|
       x IN group_carrier(subgroup_generated G U)} =
    {left_coset G x (S INTER U) |x| x IN (U:A->bool)} /\
    {left_coset (subgroup_generated Q Ub) x (Sb INTER Ub) |x|
       x IN group_carrier(subgroup_generated Q Ub)} =
    {left_coset Q x (Sb INTER Ub) |x| x IN (Ub:(A->bool)->bool)}`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[left_coset; group_setmul; CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (U:A->bool)`; `S INTER U:A->bool`]
    CARD_EQ_LEFT_COSETS_GROUP_COSETS) THEN
  MP_TAC(ISPECL [`subgroup_generated Q (Ub:(A->bool)->bool)`;
                 `Sb INTER Ub:(A->bool)->bool`]
    CARD_EQ_LEFT_COSETS_GROUP_COSETS) THEN
  MP_TAC(ISPECL [`G:A group`; `S:A->bool`]
    CARD_EQ_LEFT_COSETS_GROUP_COSETS) THEN
  MP_TAC(ISPECL [`Q:(A->bool) group`; `Sb:(A->bool)->bool`]
    CARD_EQ_LEFT_COSETS_GROUP_COSETS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  (* ----- finiteness ----- *)
  SUBGOAL_THEN
   `FINITE(Sb:(A->bool)->bool) /\ FINITE(Ub:(A->bool)->bool) /\
    FINITE(Sb INTER Ub:(A->bool)->bool) /\
    FINITE {left_coset Q x Sb |x| x IN group_carrier Q} /\
    FINITE {left_coset Q x (Sb INTER Ub) |x| x IN (Ub:(A->bool)->bool)} /\
    FINITE(group_setmul Q Ub Sb:(A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `FINITE(Sb:(A->bool)->bool) /\ FINITE(Ub:(A->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(Q:(A->bool) group)` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      ASM_SIMP_TAC[FINITE_INTER; SIMPLE_IMAGE; FINITE_IMAGE;
                   FINITE_GROUP_SETMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {left_coset G x S |x| x IN group_carrier G} =
    CARD {left_coset Q x Sb |x| x IN group_carrier Q} /\
    CARD {left_coset G x (S INTER U) |x| x IN (U:A->bool)} =
    CARD {left_coset Q x (Sb INTER Ub) |x| x IN (Ub:(A->bool)->bool)}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[] THENL
     [TRANS_TAC CARD_EQ_TRANS `group_cosets G (S:A->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC CARD_EQ_TRANS `group_cosets Q (Sb:(A->bool)->bool)`;
      TRANS_TAC CARD_EQ_TRANS
       `group_cosets (subgroup_generated G U) (S INTER U:A->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC CARD_EQ_TRANS
       `group_cosets (subgroup_generated Q Ub) (Sb INTER Ub:(A->bool)->bool)`]
    THEN ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- counting in the finite group Q ----- *)
  MP_TAC(ISPECL [`Q:(A->bool) group`; `Sb:(A->bool)->bool`]
    LAGRANGE_THEOREM_LEFT) THEN
  MP_TAC(ISPECL [`subgroup_generated Q (Ub:(A->bool)->bool)`;
                 `Sb INTER Ub:(A->bool)->bool`] LAGRANGE_THEOREM_LEFT) THEN
  MP_TAC(ISPECL [`Q:(A->bool) group`; `Ub:(A->bool)->bool`;
                 `Sb:(A->bool)->bool`] CARD_GROUP_SETMUL_MUL) THEN
  MP_TAC(ISPECL [`Q:(A->bool) group`; `Ub:(A->bool)->bool`;
                 `Sb:(A->bool)->bool`] GROUP_SETMUL_NORMAL_SUBGROUP_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Q:(A->bool) group`; `group_setmul Q Ub Sb:(A->bool)->bool`]
    LAGRANGE_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(CARD(Sb:(A->bool)->bool) = 0) /\
    ~(CARD(Ub INTER Sb:(A->bool)->bool) = 0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; FINITE_INTER; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    CONJ_TAC THEN EXISTS_TAC `group_id Q:A->bool` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[INTER_ACI] THEN
  MAP_EVERY SPEC_TAC
   [`CARD {left_coset Q x (Sb INTER Ub) |x| x IN (Ub:(A->bool)->bool)}`,`a:num`;
    `CARD {left_coset Q x Sb |x| x IN
           group_carrier(Q:(A->bool) group)}`,`b:num`;
    `CARD(Sb:(A->bool)->bool)`,`s:num`;
    `CARD(Ub:(A->bool)->bool)`,`u:num`;
    `CARD(Sb INTER Ub:(A->bool)->bool)`,`i:num`;
    `CARD(group_setmul Q Ub Sb:(A->bool)->bool)`,`m:num`;
    `CARD(group_carrier(Q:(A->bool) group))`,`q:num`] THEN
  REWRITE_TAC[divides] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC) THEN
  DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_TAC THEN
  EXISTS_TAC `c:num` THEN
  SUBGOAL_THEN `m = a * s:num` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `m * i = (a * i) * s:num` THEN
    SUBGOAL_THEN `(a * i) * s = (a * s) * i:num` SUBST1_TAC THENL
     [ARITH_TAC; ASM_REWRITE_TAC[EQ_MULT_RCANCEL]];
    UNDISCH_TAC `b * s = (a * s) * c:num` THEN
    SUBGOAL_THEN `(a * s) * c = (a * c) * s:num` SUBST1_TAC THENL
     [ARITH_TAC; ASM_REWRITE_TAC[EQ_MULT_RCANCEL]]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE = prove
 (`!(G:K group) (top:K topology) (N:C group#(A->C->C)) (act':K->C->C) n
    (f:B->C).
        group_continuous_cohomology_map G top N act' n f =
        group_continuous_compatible_cohomology_map G top N act' n (\x. x) f`,
  REWRITE_TAC[FUN_EQ_THM; group_continuous_compatible_cohomology_map;
              group_continuous_cohomology_map;
              GSYM GROUP_COCHAIN_MAP_AS_COMPATIBLE]);;

let GROUP_CONTINUOUS_RESTRICTION_TRANS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U V n x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U subgroup_of G /\ open_in top U /\ V subgroup_of G /\
        open_in top V /\ V SUBSET U /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> group_continuous_restriction (subgroup_generated G U)
              (subtopology top U) V M act n
              (group_continuous_restriction G top U M act n x) =
            group_continuous_restriction G top V M act n x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  SUBGOAL_THEN
   `subgroup_generated (subgroup_generated G U) V = subgroup_generated G V /\
    subtopology (subtopology top U) V = subtopology (top:K topology) V`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBTOPOLOGY_SUBTOPOLOGY] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_continuous_restriction] THEN
  SUBGOAL_THEN
   `profinite_group (subgroup_generated G U) (subtopology top U) /\
    profinite_group (subgroup_generated G V) (subtopology (top:K topology) V) /\
    discrete_group_module r (subgroup_generated G U) (subtopology top U)
      (M:B group#(A->B->B)) (act:K->B->B) /\
    discrete_group_module r (subgroup_generated G V) (subtopology top V)
      M act`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top U,top) (\x:K. x) /\
    continuous_map (subtopology top V,subtopology top U) (\x:K. x) /\
    group_homomorphism (subgroup_generated G U,G) (\x:K. x) /\
    group_homomorphism (subgroup_generated G V,subgroup_generated G U)
      (\x:K. x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID;
             GROUP_HOMOMORPHISM_INCLUSION] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID] THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IMAGE_ID] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_continuous_compatible_cohomology_map (subgroup_generated G V)
      (subtopology top V) (M:B group#(A->B->B)) (act:K->B->B) n
      ((\x:K. x) o (\x:K. x)) ((\x:B. x) o (\x:B. x)) x` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `G:K group`; `top:K topology`;
      `M:B group#(A->B->B)`; `act:K->B->B`] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    SUBGOAL_THEN `(\x:K. x) o (\x:K. x) = (\x. x) /\
                  (\x:B. x) o (\x:B. x) = (\x. x)`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM]]);;

let GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (N:C group#(A->C->C)) (act':K->C->C) f U n x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        discrete_group_module r G top N act' /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        U subgroup_of G /\ open_in top U /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> group_continuous_restriction G top U N act' n
              (group_continuous_cohomology_map G top N act' n f x) =
            group_continuous_cohomology_map (subgroup_generated G U)
              (subtopology top U) N act' n f
              (group_continuous_restriction G top U M act n x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_continuous_restriction;
              GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  SUBGOAL_THEN
   `profinite_group (subgroup_generated G U) (subtopology (top:K topology) U) /\
    discrete_group_module r (subgroup_generated G U) (subtopology top U)
      (M:B group#(A->B->B)) (act:K->B->B) /\
    discrete_group_module r (subgroup_generated G U) (subtopology top U)
      (N:C group#(A->C->C)) (act':K->C->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top U,top) (\x:K. x) /\
    group_homomorphism (subgroup_generated G U,G) (\x:K. x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID;
             GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_module_homomorphism r G (M:B group#(A->B->B),N:C group#(A->C->C))
      (act:K->B->B,act':K->C->C) (f:B->C)` THEN
  REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_continuous_compatible_cohomology_map (subgroup_generated G U)
      (subtopology top U) (N:C group#(A->C->C)) (act':K->C->C) n
      ((\x:K. x) o (\x:K. x)) ((\y:C. y) o (f:B->C)) x` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `G:K group`; `top:K topology`;
      `M:B group#(A->B->B)`; `act:K->B->B`] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; GROUP_HOMOMORPHISM_ID;
                 CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_continuous_compatible_cohomology_map (subgroup_generated G U)
      (subtopology top U) (N:C group#(A->C->C)) (act':K->C->C) n
      ((\x:K. x) o (\x:K. x)) ((f:B->C) o (\x:B. x)) x` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `G:K group`; `top:K topology`;
    `M:B group#(A->B->B)`; `act:K->B->B`] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; GROUP_HOMOMORPHISM_ID;
               CONTINUOUS_MAP_ID] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

let GROUP_CONTINUOUS_RESTRICTION_TRANS_GEN = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) H U V n x.
        profinite_group G top /\ H subgroup_of G /\ open_in top H /\
        discrete_group_module r (subgroup_generated G H) (subtopology top H)
          M act /\
        U subgroup_of G /\ open_in top U /\ V subgroup_of G /\
        open_in top V /\ V SUBSET U /\ U SUBSET H /\
        x IN group_carrier(FST(group_continuous_cohomology
               (subgroup_generated G H) (subtopology top H) M act n))
        ==> group_continuous_restriction (subgroup_generated G U)
              (subtopology top U) V M act n
              (group_continuous_restriction (subgroup_generated G H)
                 (subtopology top H) U M act n x) =
            group_continuous_restriction (subgroup_generated G H)
              (subtopology top H) V M act n x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `subgroup_generated (subgroup_generated G H) (U:K->bool) =
    subgroup_generated G U /\
    subtopology (subtopology top H) (U:K->bool) = subtopology top U`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBTOPOLOGY_SUBTOPOLOGY] THEN AP_TERM_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(U:K->bool) subgroup_of subgroup_generated G H /\
    (V:K->bool) subgroup_of subgroup_generated G H /\
    open_in (subtopology top H) (U:K->bool) /\
    open_in (subtopology top H) (V:K->bool)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[];
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC `U:K->bool` THEN
      ASM SET_TAC[];
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC `V:K->bool` THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (H:K->bool)`;
                 `subtopology (top:K topology) H`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`; `n:num`;
                 `x:((num->K)->B)->bool`]
                   GROUP_CONTINUOUS_RESTRICTION_TRANS) THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP]);;

let GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP_GEN = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (N:C group#(A->C->C)) (act':K->C->C) f H U n x.
        profinite_group G top /\ H subgroup_of G /\ open_in top H /\
        discrete_group_module r (subgroup_generated G H) (subtopology top H)
          M act /\
        discrete_group_module r (subgroup_generated G H) (subtopology top H)
          N act' /\
        group_module_homomorphism r (subgroup_generated G H) (M,N)
          (act,act') f /\
        U subgroup_of G /\ open_in top U /\ U SUBSET H /\
        x IN group_carrier(FST(group_continuous_cohomology
               (subgroup_generated G H) (subtopology top H) M act n))
        ==> group_continuous_restriction (subgroup_generated G H)
              (subtopology top H) U N act' n
              (group_continuous_cohomology_map (subgroup_generated G H)
                 (subtopology top H) N act' n f x) =
            group_continuous_cohomology_map (subgroup_generated G U)
              (subtopology top U) N act' n f
              (group_continuous_restriction (subgroup_generated G H)
                 (subtopology top H) U M act n x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `subgroup_generated (subgroup_generated G H) (U:K->bool) =
    subgroup_generated G U /\
    subtopology (subtopology top H) (U:K->bool) = subtopology top U`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBTOPOLOGY_SUBTOPOLOGY] THEN AP_TERM_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(U:K->bool) subgroup_of subgroup_generated G H /\
    open_in (subtopology top H) (U:K->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC `U:K->bool` THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (H:K->bool)`;
                 `subtopology (top:K topology) H`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:C group#(A->C->C)`; `act':K->C->C`;
                 `f:B->C`; `U:K->bool`; `n:num`; `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP]);;

let GROUP_CONTINUOUS_CONNECTING_MAP_NATURAL = prove
 (`!r G (top:K topology)
    (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D)
    (N1:E group#(A->E->E)) (bct1:K->E->E) (N2:F group#(A->F->F))
    (bct2:K->F->F) (N3:H group#(A->H->H)) (bct3:K->H->H)
    u v u' v' f1 f2 f3 n y.
        profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        discrete_group_module r G top N1 bct1 /\
        discrete_group_module r G top N2 bct2 /\
        discrete_group_module r G top N3 bct3 /\
        group_module_homomorphism r G (N1,N2) (bct1,bct2) u' /\
        group_module_homomorphism r G (N2,N3) (bct2,bct3) v' /\
        short_exact_module_sequence r (N1,N2,N3) (u',v') /\
        group_module_homomorphism r G (M1,N1) (act1,bct1) f1 /\
        group_module_homomorphism r G (M2,N2) (act2,bct2) f2 /\
        group_module_homomorphism r G (M3,N3) (act3,bct3) f3 /\
        (!x. x IN group_carrier(FST M1) ==> f2(u x) = u'(f1 x)) /\
        (!x. x IN group_carrier(FST M2) ==> f3(v x) = v'(f2 x)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top M3 act3 n))
        ==> group_continuous_connecting_map G top (N1,N2) (bct1,bct2)
              (u',v') n (group_continuous_cohomology_map G top N3 bct3 n f3 y) =
            group_continuous_cohomology_map G top N1 bct1 (SUC n) f1
              (group_continuous_connecting_map G top (M1,M2) (act1,act2)
                 (u,v) n y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_CONNECTING_MAP_COMPATIBLE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `M3:D group#(A->D->D)`; `act3:K->D->D`; `f2:C->F`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  ASM_REWRITE_TAC[group_module_homomorphism; GROUP_HOMOMORPHISM_ID;
                  CONTINUOUS_MAP_ID]);;

let DISCRETE_GROUP_MODULE_KERNEL_SEQUENCE = prove
 (`!r G (top:K topology) (X:B group#(A->B->B)) (actx:K->B->B)
    (Y:C group#(A->C->C)) (acty:K->C->C) f.
        discrete_group_module r G top X actx /\ group_module r G Y acty /\
        group_module_homomorphism r G (X,Y) (actx,acty) f /\
        IMAGE f (group_carrier(FST X)) = group_carrier(FST Y)
        ==> discrete_group_module r G top
              (subgroup_generated (FST X) (group_kernel (FST X,FST Y) f),
               SND X) actx /\
            group_module_homomorphism r G
              ((subgroup_generated (FST X) (group_kernel (FST X,FST Y) f),
                SND X),X)
              (actx,actx) (\x:B. x) /\
            short_exact_module_sequence r
              ((subgroup_generated (FST X) (group_kernel (FST X,FST Y) f),
                SND X),X,Y) ((\x:B. x),f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_module r G (X:B group#(A->B->B)) (actx:K->B->B)`
  ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (X:B group#(A->B->B)) /\ module r (Y:C group#(A->C->C))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [group_module_homomorphism] o check (fun th ->
      rand(concl th) = `f:B->C`)) THEN
  SUBGOAL_THEN
   `group_submodule r G (X:B group#(A->B->B)) (actx:K->B->B)
      (group_kernel (FST X,FST(Y:C group#(A->C->C))) f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(X:B group#(A->B->B))`;
                     `SND(X:B group#(A->B->B))`; `FST(Y:C group#(A->C->C))`;
                     `SND(Y:C group#(A->C->C))`; `f:B->C`]
        SUBMODULE_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
        check (fun th -> rand(concl th) = `actx:K->B->B`)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
        check (fun th -> rand(concl th) = `acty:K->C->C`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GROUP_SUBMODULE] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((subgroup_generated (FST(X:B group#(A->B->B)))
        (group_kernel (FST X,FST(Y:C group#(A->C->C))) f),SND X),X)
     (\x:B. x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `X:B group#(A->B->B)`;
                   `group_kernel (FST(X:B group#(A->B->B)),
                                  FST(Y:C group#(A->C->C))) f`]
      MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
    SIMP_TAC[MODULE_MONOMORPHISM_KERNEL_GEN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN;
              MODULE_EPIMORPHISM_GEN;
              MODULE_MONOMORPHISM_SUBMODULE_INCLUSION] THEN
  ASM_REWRITE_TAC[group_image; IMAGE_ID] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  MATCH_MP_TAC GROUP_SUBMODULE_IMP_SUBGROUP THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `G:K group`; `actx:K->B->B`] THEN
  ASM_REWRITE_TAC[]);;

let GROUP_COINDUCED_SUBGROUP_INCLUSION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V.
        group_module r G M act /\ U subgroup_of G /\ V subgroup_of G /\
        V SUBSET U
        ==> group_carrier(FST(group_coinduced G U M act)) SUBSET
            group_carrier(FST(group_coinduced G V M act)) /\
            group_module_homomorphism r G
             (group_coinduced G U M act,group_coinduced G V M act)
             (group_coinduced_action G,group_coinduced_action G) (\f. f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`] GROUP_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`] GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[]);;

let GROUP_CONTINUOUS_SHAPIRO_SUBGROUP_INCLUSION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U V n x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U subgroup_of G /\ open_in top U /\ V subgroup_of G /\
        open_in top V /\ V SUBSET U /\
        x IN group_carrier(FST(group_continuous_cohomology G top
                (group_coinduced G U M act) (group_coinduced_action G) n))
        ==> group_continuous_shapiro_map G top V M act n
              (group_continuous_cohomology_map G top
                 (group_coinduced G V M act) (group_coinduced_action G) n
                 (\f. f) x) =
            group_continuous_restriction (subgroup_generated G U)
              (subtopology top U) V M act n
              (group_continuous_shapiro_map G top U M act n x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  SUBGOAL_THEN
   `subgroup_generated (subgroup_generated G U) V = subgroup_generated G V /\
    subtopology (subtopology top U) V = subtopology (top:K topology) V`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBTOPOLOGY_SUBTOPOLOGY] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_continuous_shapiro_map; group_continuous_restriction;
                  GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  SUBGOAL_THEN
   `profinite_group (subgroup_generated G U) (subtopology top U) /\
    profinite_group (subgroup_generated G V) (subtopology (top:K topology) V) /\
    discrete_group_module r (subgroup_generated G U) (subtopology top U)
      (M:B group#(A->B->B)) (act:K->B->B) /\
    discrete_group_module r (subgroup_generated G V) (subtopology top V)
      M act /\
    discrete_group_module r G top (group_coinduced G U M act)
      (group_coinduced_action G) /\
    discrete_group_module r G top (group_coinduced G V M act)
      (group_coinduced_action G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
                 DISCRETE_GROUP_MODULE_COINDUCED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`]
    GROUP_COINDUCED_SUBGROUP_INCLUSION) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`]
    MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top U,top) (\x:K. x) /\
    continuous_map (subtopology top V,top) (\x:K. x) /\
    continuous_map (subtopology top V,subtopology top U) (\x:K. x) /\
    group_homomorphism (subgroup_generated G U,G) (\x:K. x) /\
    group_homomorphism (subgroup_generated G V,G) (\x:K. x) /\
    group_homomorphism (subgroup_generated G V,subgroup_generated G U)
      (\x:K. x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID;
             GROUP_HOMOMORPHISM_INCLUSION] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID] THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IMAGE_ID] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_continuous_compatible_cohomology_map (subgroup_generated G V)
      (subtopology top V) (M:B group#(A->B->B)) (act:K->B->B) n
      ((\x:K. x) o (\x:K. x)) ((\f:K->B. f(group_id G)) o (\f:K->B. f)) x` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `G:K group`; `top:K topology`;
      `group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B)`;
      `group_coinduced_action G:K->(K->B)->(K->B)`] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_continuous_compatible_cohomology_map (subgroup_generated G V)
      (subtopology top V) (M:B group#(A->B->B)) (act:K->B->B) n
      ((\x:K. x) o (\x:K. x)) ((\y:B. y) o (\f:K->B. f(group_id G))) x` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `G:K group`; `top:K topology`;
    `group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B)`;
    `group_coinduced_action G:K->(K->B)->(K->B)`] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let GROUP_COINDUCED_CYCLIC_SHIFT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U z.
        group_module r G M act /\ U normal_subgroup_of G /\
        z IN group_carrier G
        ==> group_module_homomorphism r G
             (group_coinduced G U M act,group_coinduced G U M act)
             (group_coinduced_action G,group_coinduced_action G)
             (\f. RESTRICTION (group_carrier G)
                   (\x. group_div (FST M)
                         (act z (f(group_mul G (group_inv G z) x))) (f x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!y. y IN U
        ==> group_mul G (group_inv G z) (group_mul G y z) IN (U:K->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `group_inv G z:K` o CONJUNCT2 o
      GEN_REWRITE_RULE I [NORMAL_SUBGROUP_CONJUGATION]) THEN
    ASM_SIMP_TAC[GROUP_INV; SUBSET; FORALL_IN_IMAGE; group_conjugation;
                 GROUP_INV_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`] GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!f x. f IN group_carrier(FST(group_coinduced G U
                                   (M:B group#(A->B->B)) act)) /\
           x IN group_carrier G
           ==> (f:K->B) x IN group_carrier(FST M)) /\
    (!f y x. f IN group_carrier(FST(group_coinduced G U
                                     (M:B group#(A->B->B)) act)) /\
             y IN U /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G
         ==> group_mul G (group_inv G z) x IN group_carrier G) /\
    (!f x. f IN group_carrier(FST(group_coinduced G U
                                   (M:B group#(A->B->B)) act)) /\
           x IN group_carrier G
           ==> (act:K->B->B) z ((f:K->B)(group_mul G (group_inv G z) x)) IN
               group_carrier(FST M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d. a IN group_carrier(FST(M:B group#(A->B->B))) /\
              b IN group_carrier(FST M) /\ c IN group_carrier(FST M) /\
              d IN group_carrier(FST M)
              ==> group_div (FST M) (group_mul (FST M) a b)
                                    (group_mul (FST M) c d) =
                  group_mul (FST M) (group_div (FST M) a c)
                                    (group_div (FST M) b d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ; GROUP_MUL;
                                       GROUP_DIV] THEN
    TRANS_TAC EQ_TRANS
     `group_mul (FST(M:B group#(A->B->B)))
        (group_mul (FST M) c (group_div (FST M) a c))
        (group_mul (FST M) d (group_div (FST M) b d))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_DIV_CANCEL];
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
        [ABELIAN_GROUP_MUL_AC] o check (fun th ->
          concl th = `abelian_group(FST(M:B group#(A->B->B)))`)) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_DIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g a b. g IN group_carrier G /\
            a IN group_carrier(FST(M:B group#(A->B->B))) /\
            b IN group_carrier(FST M)
            ==> (act:K->B->B) g (group_div (FST M) a b) =
                group_div (FST M) (act g a) (act g b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[group_div; GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhs(concl th) = `group_carrier(FST(group_coinduced G U
                            (M:B group#(A->B->B)) (act:K->B->B)))`
      then GEN_REWRITE_TAC RAND_CONV [th] else NO_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
      MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_DIV];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:K) IN U` THEN
      UNDISCH_TAC `(U:K->bool) SUBSET group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV; GROUP_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `x:K`; `y:K`; `z:K`] (GROUP_RULE
     `!G x y z:K.
        x IN group_carrier G /\ y IN group_carrier G /\ z IN group_carrier G
        ==> group_mul G (group_inv G z) (group_mul G y x) =
            group_mul G (group_mul G (group_inv G z) (group_mul G y z))
                        (group_mul G (group_inv G z) x)`)) THEN
    MP_TAC(ISPECL [`G:K group`; `y:K`; `z:K`] (GROUP_RULE
     `!G y z:K.
        y IN group_carrier G /\ z IN group_carrier G
        ==> group_mul G z (group_mul G (group_inv G z) (group_mul G y z)) =
            group_mul G y z`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`f:K->B`;
                  `group_mul G (group_inv G z) (group_mul G y z):K`;
                  `group_mul G (group_inv G z) x:K`]
      (ASSUME `!f y x. f IN group_carrier(FST(group_coinduced G U
                                     (M:B group#(A->B->B)) act)) /\
             y IN U /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x)`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC]
    THEN
    TRANS_TAC EQ_TRANS
     `(act:K->B->B)
        (group_mul G z (group_mul G (group_inv G z) (group_mul G y z)))
        ((f:K->B)(group_mul G (group_inv G z) x))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    MAP_EVERY X_GEN_TAC [`f:K->B`; `g:K->B`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV; GROUP_DIV];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:K->B`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] MODULE_SMUL_DIV) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV; GROUP_DIV];
    MAP_EVERY X_GEN_TAC [`g:K`; `f:K->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC]]);;

let GROUP_COINDUCED_CYCLIC_SHIFT_KERNEL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U z.
        group_module r G M act /\ U normal_subgroup_of G /\
        z IN group_carrier G /\
        (!g. g IN group_carrier G
             ==> ?n u. u IN U /\ g = group_mul G (group_pow G z n) u)
        ==> group_kernel (FST(group_coinduced G U M act),
                          FST(group_coinduced G U M act))
              (\f. RESTRICTION (group_carrier G)
                    (\x. group_div (FST M)
                          (act z (f(group_mul G (group_inv G z) x))) (f x))) =
            group_image (FST M,FST(group_coinduced G U M act))
              (group_coinduced_embedding G act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    GROUP_COINDUCED_EMBEDDING_SUBGROUP) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  REWRITE_TAC[group_kernel; group_image] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`] GROUP_COINDUCED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))] THEN
                       STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `(!f x. f IN group_carrier(FST(group_coinduced G U
                                   (M:B group#(A->B->B)) act)) /\
           x IN group_carrier G
           ==> (f:K->B) x IN group_carrier(FST M)) /\
    (!f. f IN group_carrier(FST(group_coinduced G U
                                 (M:B group#(A->B->B)) act))
         ==> EXTENSIONAL (group_carrier G) (f:K->B)) /\
    (!f y x. f IN group_carrier(FST(group_coinduced G U
                                     (M:B group#(A->B->B)) act)) /\
             y IN U /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN SMT_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:K->B` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> (f:K->B)(group_mul G z x) = (act:K->B->B) z (f x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G z x:K` o check (fun th ->
        try fst(dest_const(fst(strip_comb(lhs(snd(dest_imp(snd(dest_forall
              (concl th))))))))) = "group_div"
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID; GROUP_DIV_EQ_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. x IN group_carrier G
            ==> (f:K->B)(group_mul G (group_pow G z n) x) =
                (act:K->B->B) (group_pow G z n) (f x)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN X_GEN_TAC `x:K` THEN DISCH_TAC THENL
       [ASM_SIMP_TAC[group_pow; GROUP_MUL_LID];
        ASM_SIMP_TAC[group_pow; GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_MUL]];
      ALL_TAC] THEN
    EXISTS_TAC `(f:K->B)(group_id G)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[GROUP_ID]] THEN
    REWRITE_TAC[group_coinduced_embedding; RESTRICTION_UNIQUE_ALT] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
      try is_exists(snd(dest_imp(snd(dest_forall(concl th)))))
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:K`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(u:K) IN U` THEN
      UNDISCH_TAC `(U:K->bool) SUBSET group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`f:K->B`; `u:K`; `group_id G:K`] (ASSUME
     `!f y x. f IN group_carrier(FST(group_coinduced G U
                                     (M:B group#(A->B->B)) act)) /\
             y IN U /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x)`)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_ID];
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ID; GROUP_POW]] THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS `(f:K->B)(group_mul G u (group_id G))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_RID]; ASM_SIMP_TAC[GROUP_ID]];
    DISCH_THEN(X_CHOOSE_THEN `m:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
    THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[group_coinduced_embedding] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `(act:K->B->B) z (act (group_inv G z) (act x m)) = act x m`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(act:K->B->B) (group_mul G z (group_inv G z)) (act x m)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_INV];
        ASM_SIMP_TAC[GROUP_MUL_RINV]];
      ASM_SIMP_TAC[GROUP_DIV_REFL]]]);;

let GROUP_COINDUCED_CYCLIC_SHIFT_NATURAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act'
    u U z f.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        U subgroup_of G /\ z IN group_carrier G /\
        f IN group_carrier(FST(group_coinduced G U M act))
        ==> RESTRICTION (group_carrier G)
             (\x. group_div (FST N)
                   (act' z (RESTRICTION (group_carrier G) (\x. u(f x))
                              (group_mul G (group_inv G z) x)))
                   (RESTRICTION (group_carrier G) (\x. u(f x)) x)) =
            RESTRICTION (group_carrier G)
             (\x. u(RESTRICTION (group_carrier G)
                     (\x. group_div (FST M)
                           (act z (f(group_mul G (group_inv G z) x)))
                           (f x)) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check
    (fun th -> concl th = `group_module r G (M:B group#(A->B->B))
                                        (act:K->B->B)`)) THEN
  UNDISCH_TAC
   `group_module_homomorphism r G (M:B group#(A->B->B),N:C group#(A->C->C))
      (act:K->B->B,act':K->C->C) (u:B->C)` THEN
  REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (f:K->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `U:K->bool`] GROUP_COINDUCED) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `f IN group_carrier(FST(group_coinduced G U
                              (M:B group#(A->B->B)) (act:K->B->B)))` THEN
     REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN
   `(f:K->B)(group_mul G (group_inv G z) x) IN
    group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) z (f(group_mul G (group_inv G z) x)) IN
    group_carrier(FST(M:B group#(A->B->B))) /\
    (f:K->B) x IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]));;

let GROUP_COINDUCED_CYCLIC_SHIFT_SEQUENCE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U z.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\ z IN group_carrier G /\
        (!g. g IN group_carrier G
             ==> ?n u. u IN U /\ g = group_mul G (group_pow G z n) u)
        ==> discrete_group_module r G top ((group_coinduced G U M act))
              (group_coinduced_action G) /\
            discrete_group_module r G top
              (subgroup_generated (FST(group_coinduced G U M act))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M)
                        (act z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M act)))),
               SND(group_coinduced G U M act))
              (group_coinduced_action G) /\
            group_module_homomorphism r G (M,(group_coinduced G U M act))
              (act,group_coinduced_action G)
              (group_coinduced_embedding G act) /\
            group_module_homomorphism r G
              ((group_coinduced G U M act),
               (subgroup_generated (FST(group_coinduced G U M act))
                (IMAGE (\f. RESTRICTION (group_carrier G)
                        (\x. group_div (FST M)
                         (act z (f(group_mul G (group_inv G z) x))) (f x)))
                 (group_carrier(FST(group_coinduced G U M act)))),
                SND(group_coinduced G U M act)))
              (group_coinduced_action G,group_coinduced_action G)
              (\f. RESTRICTION (group_carrier G)
               (\x. group_div (FST M)
                (act z (f(group_mul G (group_inv G z) x))) (f x))) /\
            short_exact_module_sequence r
              (M,(group_coinduced G U M act),
               (subgroup_generated (FST(group_coinduced G U M act))
                (IMAGE (\f. RESTRICTION (group_carrier G)
                        (\x. group_div (FST M)
                         (act z (f(group_mul G (group_inv G z) x))) (f x)))
                 (group_carrier(FST(group_coinduced G U M act)))),
                SND(group_coinduced G U M act)))
              (group_coinduced_embedding G act,
               (\f. RESTRICTION (group_carrier G)
                (\x. group_div (FST M)
                 (act z (f(group_mul G (group_inv G z) x))) (f x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `E = \f. RESTRICTION (group_carrier G)
             (\x. group_div (FST(M:B group#(A->B->B)))
                   ((act:K->B->B) z (f(group_mul G (group_inv G z) x)))
                   ((f:K->B) x))` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_submodule r G
      (group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))
      (group_coinduced_action G)
      (IMAGE (E:(K->B)->(K->B))
         (group_carrier(FST(group_coinduced G U M act))))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [group_module_homomorphism] o check (fun th ->
        rand(concl th) = `E:(K->B)->(K->B)`)) THEN
    REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `FST(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
        `SND(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
        `FST(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
        `SND(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
        `E:(K->B)->(K->B)`] SUBMODULE_GROUP_IMAGE) THEN
      REWRITE_TAC[PAIR; group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_module] o check (fun th ->
          try rand(concl th) = `group_coinduced_action G:K->(K->B)->(K->B)`
          with Failure _ -> false));
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `f:K->B` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `group_coinduced_action G g (f:K->B)` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
          try rand(concl th) = `group_coinduced_action G:K->(K->B)->(K->B)`
          with Failure _ -> false)) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
      (group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))
      (group_coinduced_action G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GROUP_SUBMODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    GROUP_COINDUCED_EMBEDDING_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      rand(concl th) = `E:(K->B)->(K->B)`)) THEN
    REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_INTO_SUBMODULE; SUBSET_REFL] THEN
    REWRITE_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[REWRITE_RULE[PAIR] (ISPECL
   [`FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `group_coinduced_embedding G (act:K->B->B)`; `r:A ring`;
    `FST(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
    `SND(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
    `subgroup_generated
      (FST(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B)))
      (IMAGE (E:(K->B)->(K->B))
        (group_carrier(FST(group_coinduced G U M act))))`;
    `SND(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
    `E:(K->B)->(K->B)`]
   short_exact_module_sequence)] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MODULE_EXACTNESS_GEN;
              MODULE_EPIMORPHISM_GEN; PAIR] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_INTO_SUBMODULE; SUBSET_REFL;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `group_id G:K` o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `group_coinduced_embedding G (act:K->B->B)`))
    THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel"
       with Failure _ -> false))) THEN
    REWRITE_TAC[group_kernel; SUBGROUP_GENERATED]]);;

let GROUP_COINDUCED_CYCLIC_SHIFT_SHORT_EXACT = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v U z.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        U normal_subgroup_of G /\ z IN group_carrier G /\
        (!g. g IN group_carrier G
             ==> ?n w. w IN U /\ g = group_mul G (group_pow G z n) w)
        ==> group_module_homomorphism r G
             ((subgroup_generated (FST(group_coinduced G U M1 act1))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M1)
                        (act1 z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M1 act1)))),
               SND(group_coinduced G U M1 act1)),
              (subgroup_generated (FST(group_coinduced G U M2 act2))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M2)
                        (act2 z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M2 act2)))),
               SND(group_coinduced G U M2 act2)))
             (group_coinduced_action G,group_coinduced_action G)
               (\f. RESTRICTION (group_carrier G) (\x:K. u(f x))) /\
            group_module_homomorphism r G
             ((subgroup_generated (FST(group_coinduced G U M2 act2))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M2)
                        (act2 z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M2 act2)))),
               SND(group_coinduced G U M2 act2)),
              (subgroup_generated (FST(group_coinduced G U M3 act3))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M3)
                        (act3 z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M3 act3)))),
               SND(group_coinduced G U M3 act3)))
             (group_coinduced_action G,group_coinduced_action G)
               (\f. RESTRICTION (group_carrier G) (\x:K. v(f x))) /\
            short_exact_module_sequence r
             ((subgroup_generated (FST(group_coinduced G U M1 act1))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M1)
                        (act1 z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M1 act1)))),
               SND(group_coinduced G U M1 act1)),
              (subgroup_generated (FST(group_coinduced G U M2 act2))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M2)
                        (act2 z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M2 act2)))),
               SND(group_coinduced G U M2 act2)),
              (subgroup_generated (FST(group_coinduced G U M3 act3))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M3)
                        (act3 z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M3 act3)))),
               SND(group_coinduced G U M3 act3)))
             ((\f. RESTRICTION (group_carrier G) (\x:K. u(f x))),
              (\f. RESTRICTION (group_carrier G) (\x:K. v(f x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  ABBREV_TAC `E1 =
              (\f. RESTRICTION (group_carrier G)
               (\x. group_div (FST(M1:B group#(A->B->B)))
                ((act1:K->B->B) z (f(group_mul G (group_inv G z) x)))
                ((f:K->B) x)))` THEN
  ABBREV_TAC `E2 =
              (\f. RESTRICTION (group_carrier G)
               (\x. group_div (FST(M2:C group#(A->C->C)))
                ((act2:K->C->C) z (f(group_mul G (group_inv G z) x)))
                ((f:K->C) x)))` THEN
  ABBREV_TAC `E3 =
              (\f. RESTRICTION (group_carrier G)
               (\x. group_div (FST(M3:D group#(A->D->D)))
                ((act3:K->D->D) z (f(group_mul G (group_inv G z) x)))
                ((f:K->D) x)))` THEN
  (* ----- the coinduced sequence ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `U:K->bool`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`]
    GROUP_COINDUCED_SHORT_EXACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `U:K->bool`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`; `u:B->C`]
    GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `U:K->bool`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `v:C->D`]
    GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED];
    DISCH_TAC] THEN
  (* ----- the shifts, their kernels and naturality ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                 `act3:K->D->D`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT_KERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                 `act3:K->D->D`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!f. f IN group_carrier(FST(group_coinduced G U
                                   (M1:B group#(A->B->B)) (act1:K->B->B)))
         ==> (E2:(K->C)->(K->C))
           ((\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x))) f) =
             (\f. RESTRICTION (group_carrier G) (\x:K. u(f x)))
               ((E1:(K->B)->(K->B)) f)) /\
    (!f. f IN group_carrier(FST(group_coinduced G U
                                   (M2:C group#(A->C->C)) (act2:K->C->C)))
         ==> (E3:(K->D)->(K->D))
           ((\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x))) f) =
             (\f. RESTRICTION (group_carrier G) (\x:K. v(f x)))
               ((E2:(K->C)->(K->C)) f))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["E1"; "E2"] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                     `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                     `u:B->C`; `U:K->bool`; `z:K`; `f:K->B`]
        GROUP_COINDUCED_CYCLIC_SHIFT_NATURAL);
      X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["E2"; "E3"] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                     `act2:K->C->C`; `M3:D group#(A->D->D)`; `act3:K->D->D`;
                     `v:C->D`; `U:K->bool`; `z:K`; `f:K->C`]
        GROUP_COINDUCED_CYCLIC_SHIFT_NATURAL)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun e -> FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[group_image] o
     MATCH_MP SUBGROUP_GROUP_IMAGE o
     MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1 o
     GEN_REWRITE_RULE I [group_module_homomorphism] o
     check (fun th -> rand(concl th) = e)))
   [`E1:(K->B)->(K->B)`; `E2:(K->C)->(K->C)`; `E3:(K->D)->(K->D)`] THEN
  SUBGOAL_THEN
   `(!f. f IN group_carrier(FST(group_coinduced G U
              (M1:B group#(A->B->B)) (act1:K->B->B)))
         ==> (E1:(K->B)->(K->B)) f IN
             group_carrier(FST(group_coinduced G U M1 act1)) /\
             (\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x))) f IN
             group_carrier(FST(group_coinduced G U
               (M2:C group#(A->C->C)) (act2:K->C->C)))) /\
    (!f. f IN group_carrier(FST(group_coinduced G U
              (M2:C group#(A->C->C)) (act2:K->C->C)))
         ==> (E2:(K->C)->(K->C)) f IN
             group_carrier(FST(group_coinduced G U M2 act2)) /\
             (\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x))) f IN
             group_carrier(FST(group_coinduced G U
               (M3:D group#(A->D->D)) (act3:K->D->D)))) /\
    (!f. f IN group_carrier(FST(group_coinduced G U
              (M3:D group#(A->D->D)) (act3:K->D->D)))
         ==> (E3:(K->D)->(K->D)) f IN
             group_carrier(FST(group_coinduced G U M3 act3)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      CONJUNCT1 o check (fun th -> try
        fst(dest_const(fst(strip_comb(lhand(concl th))))) =
          "module_homomorphism" with Failure _ -> false))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [group_module_homomorphism] o check (fun th -> rand(concl th) = t)))
   [`(\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x)))`;
    `(\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))`] THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  SUBGOAL_THEN
   `group_module_homomorphism r G
     ((subgroup_generated
       (FST(group_coinduced G U (M1:B group#(A->B->B)) (act1:K->B->B)))
       (IMAGE E1 (group_carrier(FST(group_coinduced G U (M1:B group#(A->B->B))
                                    (act1:K->B->B))))),
       SND(group_coinduced G U (M1:B group#(A->B->B)) (act1:K->B->B))),
      (subgroup_generated
       (FST(group_coinduced G U (M2:C group#(A->C->C)) (act2:K->C->C)))
       (IMAGE E2 (group_carrier(FST(group_coinduced G U (M2:C group#(A->C->C))
                                    (act2:K->C->C))))),
       SND(group_coinduced G U (M2:C group#(A->C->C)) (act2:K->C->C))))
     (group_coinduced_action G,group_coinduced_action G)
       (\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                     FORALL_IN_IMAGE] THEN
        X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `(\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x)))
                    f` THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMP_CONJ;
                   RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism r G
     ((subgroup_generated
       (FST(group_coinduced G U (M2:C group#(A->C->C)) (act2:K->C->C)))
       (IMAGE E2 (group_carrier(FST(group_coinduced G U (M2:C group#(A->C->C))
                                    (act2:K->C->C))))),
       SND(group_coinduced G U (M2:C group#(A->C->C)) (act2:K->C->C))),
      (subgroup_generated
       (FST(group_coinduced G U (M3:D group#(A->D->D)) (act3:K->D->D)))
       (IMAGE E3 (group_carrier(FST(group_coinduced G U (M3:D group#(A->D->D))
                                    (act3:K->D->D))))),
       SND(group_coinduced G U (M3:D group#(A->D->D)) (act3:K->D->D))))
     (group_coinduced_action G,group_coinduced_action G)
       (\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                     FORALL_IN_IMAGE] THEN
        X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `(\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))
                    f` THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMP_CONJ;
                   RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* ----- the short exact sequence ----- *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
     try fst(dest_const(fst(strip_comb(concl th)))) =
           "short_exact_module_sequence" &&
         rand(concl th) =
           `((\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x))),
             (\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x))))`
     with Failure _ -> false)) THEN
  REWRITE_TAC[REWRITE_RULE[PAIR] (ISPECL
   [`FST(group_coinduced G U (M1:B group#(A->B->B)) (act1:K->B->B))`;
    `SND(group_coinduced G U (M1:B group#(A->B->B)) (act1:K->B->B))`;
    `(\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x)))`; `r:A ring`;
    `FST(group_coinduced G U (M2:C group#(A->C->C)) (act2:K->C->C))`;
    `SND(group_coinduced G U (M2:C group#(A->C->C)) (act2:K->C->C))`;
    `FST(group_coinduced G U (M3:D group#(A->D->D)) (act3:K->D->D))`;
    `SND(group_coinduced G U (M3:D group#(A->D->D)) (act3:K->D->D))`;
    `(\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))`]
   short_exact_module_sequence)] THEN
  REWRITE_TAC[short_exact_module_sequence] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MODULE_EXACTNESS_GEN;
              MODULE_EPIMORPHISM_GEN; FST; SND] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module_homomorphism]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(group_coinduced G U
              (M1:B group#(A->B->B)) (act1:K->B->B)))
         ==> (\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))
           ((\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x))) x) =
             group_id(FST(group_coinduced G U
               (M3:D group#(A->D->D)) (act3:K->D->D)))) /\
    (!y. y IN group_carrier(FST(group_coinduced G U
              (M2:C group#(A->C->C)) (act2:K->C->C))) /\
         (\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x))) y =
         group_id(FST(group_coinduced G U
           (M3:D group#(A->D->D)) (act3:K->D->D)))
         ==> ?x. x IN group_carrier(FST(group_coinduced G U M1 act1)) /\
                 y = (\f. RESTRICTION (group_carrier G)
                      (\x:K. (u:B->C)(f x))) x)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_image"
      with Failure _ -> false)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x))) x IN
        group_kernel (FST(group_coinduced G U
                          (M2:C group#(A->C->C)) (act2:K->C->C)),
                      FST(group_coinduced G U
                          (M3:D group#(A->D->D)) (act3:K->D->D)))
                     (\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))`
      MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_image"
          with Failure _ -> false)) THEN
        REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `x:K->B` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN SIMP_TAC[]];
      X_GEN_TAC `y:K->C` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(y:K->C) IN
        group_image (FST(group_coinduced G U
                          (M1:B group#(A->B->B)) (act1:K->B->B)),
                     FST(group_coinduced G U
                          (M2:C group#(A->C->C)) (act2:K->C->C)))
                    (\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x)))`
      MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_image"
          with Failure _ -> false)) THEN
        RULE_ASSUM_TAC BETA_RULE THEN
        ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM];
        REWRITE_TAC[group_image; IN_IMAGE] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN X_GEN_TAC `g:K->B` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try is_eq(snd(dest_imp(snd(strip_forall(concl th))))) &&
          can (find_term ((=) `group_coinduced G U (M1:B group#(A->B->B))
                                 (act1:K->B->B)`)) (concl th) &&
          length(fst(strip_forall(concl th))) = 2
      with Failure _ -> false)) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[group_image; group_kernel] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `k:K->C` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:K->B` (CONJUNCTS_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `f:K->B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))))
      THEN CONJ_TAC THENL
       [EXISTS_TAC `(\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x)))
                    f` THEN ASM_SIMP_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          try is_eq(snd(dest_imp(snd(dest_forall(concl th))))) &&
              rand(snd(dest_imp(snd(dest_forall(concl th))))) =
              `group_id(FST(group_coinduced G U (M3:D group#(A->D->D))
                              (act3:K->D->D)))`
          with Failure _ -> false)) THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `g:K->C` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `k:K->C`)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                   `act2:K->C->C`; `U:K->bool`]
      GROUP_COINDUCED_EMBEDDING_SUBGROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                   `act3:K->D->D`; `U:K->bool`]
      GROUP_COINDUCED_EMBEDDING_SUBGROUP) THEN
    ASM_REWRITE_TAC[group_module_homomorphism] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) =
            "short_exact_module_sequence" &&
          rand(concl th) = `(u:B->C,v:C->D)`
      with Failure _ -> false)) THEN
    REWRITE_TAC[REWRITE_RULE[PAIR] (ISPECL
     [`FST(M1:B group#(A->B->B))`; `SND(M1:B group#(A->B->B))`; `u:B->C`;
      `r:A ring`; `FST(M2:C group#(A->C->C))`; `SND(M2:C group#(A->C->C))`;
      `FST(M3:D group#(A->D->D))`; `SND(M3:D group#(A->D->D))`; `v:C->D`]
     short_exact_module_sequence)] THEN
    REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN
     `(\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x))) g IN
      group_kernel (FST(group_coinduced G U (M3:D group#(A->D->D))
                                           (act3:K->D->D)),
                    FST(group_coinduced G U M3 act3)) (E3:(K->D)->(K->D))`
    MP_TAC THENL
     [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `group_kernel (FST(group_coinduced G U
        (M3:D group#(A->D->D)) (act3:K->D->D)),
        FST(group_coinduced G U M3 act3)) (E3:(K->D)->(K->D))`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[group_image; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:D` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
    THEN
    SUBGOAL_THEN
     `?b. b IN group_carrier(FST(M2:C group#(A->C->C))) /\ (v:C->D) b = c`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(c:D) IN group_carrier(FST(M3:D group#(A->D->D)))` THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        lhs(concl th) =
          `IMAGE (v:C->D) (group_carrier(FST(M2:C group#(A->C->C))))`
        then REWRITE_TAC[SYM th] else NO_TAC) THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coinduced_embedding G (act2:K->C->C) b IN
      group_carrier(FST(group_coinduced G U (M2:C group#(A->C->C)) act2)) /\
      (\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))
        (group_coinduced_embedding G act2 b) =
      group_coinduced_embedding G (act3:K->D->D) c /\
      (E2:(K->C)->(K->C)) (group_coinduced_embedding G act2 b) =
      group_id(FST(group_coinduced G U M2 act2))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `group_coinduced_embedding G
                                             (act2:K->C->C)`)) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th = `(v:C->D) b = c`)) THEN
        REWRITE_TAC[group_coinduced_embedding; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
          [group_module_homomorphism] o check (fun th ->
            rand(concl th) = `v:C->D`)) THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `group_coinduced_embedding G (act2:K->C->C) b IN
          group_kernel (FST(group_coinduced G U (M2:C group#(A->C->C)) act2),
                        FST(group_coinduced G U M2 act2)) (E2:(K->C)->(K->C))`
        MP_TAC THENL
         [FIRST_ASSUM(fun th -> if is_eq(concl th) &&
            lhs(concl th) = `group_kernel (FST(group_coinduced G U
              (M2:C group#(A->C->C)) (act2:K->C->C)),
              FST(group_coinduced G U M2 act2)) (E2:(K->C)->(K->C))`
            then REWRITE_TAC[th] else NO_TAC) THEN
          REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `b:C` THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN SIMP_TAC[]]];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP GROUP_HOMOMORPHISM_DIV o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th ->
        rand(concl th) =
          `(\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))` &&
        (try fst(dest_const(fst(strip_comb(concl th)))) =
               "module_homomorphism"
         with Failure _ -> false))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1 o
      check (fun th -> rand(lhand(concl th)) = `E2:(K->C)->(K->C)`)) THEN
    RULE_ASSUM_TAC BETA_RULE THEN
    SUBGOAL_THEN
     `?a. a IN group_carrier(FST(group_coinduced G U
                   (M1:B group#(A->B->B)) (act1:K->B->B))) /\
          group_div (FST(group_coinduced G U (M2:C group#(A->C->C))
                                             (act2:K->C->C)))
            g (group_coinduced_embedding G act2 b) =
          RESTRICTION (group_carrier G) (\x:K. (u:B->C) (a x))`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        try is_exists(snd(dest_imp(snd(dest_forall(concl th))))) &&
            can (find_term ((=) `group_id(FST(group_coinduced G U
                     (M3:D group#(A->D->D)) (act3:K->D->D)))`)) (concl th)
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL] THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) =
          `group_coinduced_embedding G (act3:K->D->D)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `(E1:(K->B)->(K->B)) a` THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `a:K->B` THEN ASM_REWRITE_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `(E2:(K->C)->(K->C)) (group_div (FST(group_coinduced G U
         (M2:C group#(A->C->C)) (act2:K->C->C))) g
         (group_coinduced_embedding G act2 b))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN
      REWRITE_TAC[group_div; GROUP_INV_ID] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_RID THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `IMAGE
                       (\f. RESTRICTION (group_carrier G) (\x:K. (v:C->D)(f x)))
        (group_carrier(FST(group_coinduced G U (M2:C group#(A->C->C))
                                             (act2:K->C->C))))`
      then GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th] else NO_TAC) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f:(K->C)->(K->D)) x = g x)
      ==> IMAGE f s = IMAGE g s`) THEN
    X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[]]);;

let GROUP_COINDUCED_CYCLIC_SHIFT_INCLUSION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V z.
        group_module r G M act /\ U normal_subgroup_of G /\
        V normal_subgroup_of G /\ V SUBSET U /\ z IN group_carrier G
        ==> group_module_homomorphism r G
             ((subgroup_generated (FST(group_coinduced G U M act))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M)
                        (act z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M act)))),
               SND(group_coinduced G U M act)),group_coinduced G U M act)
             (group_coinduced_action G,group_coinduced_action G) (\f. f) /\
            group_module_homomorphism r G
             ((subgroup_generated (FST(group_coinduced G U M act))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M)
                        (act z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G U M act)))),
               SND(group_coinduced G U M act)),
              (subgroup_generated (FST(group_coinduced G V M act))
               (IMAGE (\f. RESTRICTION (group_carrier G)
                       (\x. group_div (FST M)
                        (act z (f(group_mul G (group_inv G z) x))) (f x)))
                (group_carrier(FST(group_coinduced G V M act)))),
               SND(group_coinduced G V M act)))
             (group_coinduced_action G,group_coinduced_action G) (\f. f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
      check (fun th -> lhand(concl th) = t)))
   [`U:K->bool`; `V:K->bool`] THEN
  ABBREV_TAC
   `E = \f. RESTRICTION (group_carrier G)
             (\x. group_div (FST(M:B group#(A->B->B)))
                   ((act:K->B->B) z (f(group_mul G (group_inv G z) x)))
                   ((f:K->B) x))` THEN
  MAP_EVERY (fun uu ->
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; uu; `z:K`] GROUP_COINDUCED_CYCLIC_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[group_image] o
      MATCH_MP SUBGROUP_GROUP_IMAGE o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_module_homomorphism]))
   [`U:K->bool`; `V:K->bool`] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`]
    GROUP_COINDUCED_SUBGROUP_INCLUSION) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    CONJUNCT1) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN;
    GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] o check (fun th ->
      rand(concl th) = `\f:K->B. f`)) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE]);;

let FINITE_GROUP_COINDUCED_CYCLIC = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U z n.
        group_module r G M act /\ FINITE(group_carrier(FST M)) /\
        U normal_subgroup_of G /\ z IN group_carrier G /\
        (!g. g IN group_carrier G
             ==> ?k u. u IN U /\ g = group_mul G (group_pow G z k) u) /\
        ~(n = 0) /\ group_pow G z n IN U
        ==> FINITE(group_carrier(FST(group_coinduced G U M act)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`] GROUP_COINDUCED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; STRIP_TAC]
  THEN
  SUBGOAL_THEN
   `(!f x. f IN group_carrier(FST(group_coinduced G U
                                   (M:B group#(A->B->B)) act)) /\
           x IN group_carrier G
           ==> (f:K->B) x IN group_carrier(FST M)) /\
    (!f. f IN group_carrier(FST(group_coinduced G U
                                 (M:B group#(A->B->B)) act))
         ==> (f:K->B) IN EXTENSIONAL (group_carrier G)) /\
    (!f y x. f IN group_carrier(FST(group_coinduced G U
                                     (M:B group#(A->B->B)) act)) /\
             y IN U /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN] THEN SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\f:K->B. RESTRICTION {i | i < n} (\i. f(group_pow G z i))`;
    `group_carrier(FST(group_coinduced G U (M:B group#(A->B->B))
                         (act:K->B->B)))`] FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{h:num->B | (!x. x IN {i | i < n}
                       ==> h x IN group_carrier(FST(M:B group#(A->B->B)))) /\
                  (!x. ~(x IN {i | i < n}) ==> h x = ARB)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION] THEN
    X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      try rand(snd(dest_imp(snd(strip_forall(concl th))))) =
          `group_carrier(FST(M:B group#(A->B->B)))`
      with Failure _ -> false)) THEN
    ASM_SIMP_TAC[GROUP_POW]] THEN
  MAP_EVERY X_GEN_TAC [`f:K->B`; `g:K->B`] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. (f:K->B)(group_pow G z k) = (g:K->B)(group_pow G z k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `k:num < n` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
      REWRITE_RULE[NOT_LT; LE_EXISTS] o
      check (fun th -> concl th = `~(k:num < n)`)) THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check (fun th ->
      try fst(dest_var(fst(dest_forall(concl th)))) = "m"
      with Failure _ -> false)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier G:K->bool` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:K` o check (fun th ->
    try is_exists(snd(dest_imp(snd(dest_forall(concl th)))))
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:K`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:K) IN U` THEN
    UNDISCH_TAC `(U:K->bool) SUBSET group_carrier G` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_pow G z k) (group_mul G u (group_inv G
      (group_pow G z k))) IN (U:K->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `group_pow G z k:K` o CONJUNCT2 o
      GEN_REWRITE_RULE I [NORMAL_SUBGROUP_CONJUGATION]) THEN
    ASM_SIMP_TAC[GROUP_POW; SUBSET; FORALL_IN_IMAGE; group_conjugation];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `group_pow G z k:K`; `u:K`] (GROUP_RULE
   `!G x u:K.
      x IN group_carrier G /\ u IN group_carrier G
      ==> group_mul G x u =
          group_mul G (group_mul G x (group_mul G u (group_inv G x))) x`)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW]);;

let GROUP_COINDUCED_CYCLIC_SHIFT_IMAGE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V z n d m.
        group_module r G M act /\ FINITE(group_carrier(FST M)) /\
        U normal_subgroup_of G /\ V normal_subgroup_of G /\ U SUBSET V /\
        z IN group_carrier G /\
        (!g. g IN group_carrier G
             ==> ?k u. u IN U /\ g = group_mul G (group_pow G z k) u) /\
        ~(n = 0) /\ group_pow G z n IN U /\
        (!i. 0 < i /\ i < n ==> ~(group_pow G z i IN U)) /\
        group_pow G z d IN V /\ n = d * m /\ ring_of_num r m = ring_0 r
        ==> group_carrier(FST(group_coinduced G V M act)) SUBSET
            IMAGE (\f. RESTRICTION (group_carrier G)
                        (\x. group_div (FST M)
                              (act z (f(group_mul G (group_inv G z) x)))
                              (f x)))
                  (group_carrier(FST(group_coinduced G U M act)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o check
    (fun th -> lhand(concl th) = `U:K->bool`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o check
    (fun th -> lhand(concl th) = `V:K->bool`)) THEN
  SUBGOAL_THEN `(U:K->bool) SUBSET group_carrier G /\
                (V:K->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `n:num`)) THEN
  SUBGOAL_THEN
   `(!i. group_pow (G:K group) z i IN group_carrier G) /\
    (!i. group_pow G (group_inv G z) i IN group_carrier G) /\
    group_inv G z IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g a b. g IN group_carrier G /\
            a IN group_carrier(FST(M:B group#(A->B->B))) /\
            b IN group_carrier(FST M)
            ==> (act:K->B->B) g (group_div (FST M) a b) =
                group_div (FST M) (act g a) (act g b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[group_div; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (act:K->B->B) g (act (group_inv G g) x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `(act:K->B->B) (group_mul G g (group_inv G g)) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  (* ----- the shift E, its kernel, and Coind_U M ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT_KERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `z:K`; `n:num`]
    FINITE_GROUP_COINDUCED_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `E = \f. RESTRICTION (group_carrier G)
             (\x. group_div (FST(M:B group#(A->B->B)))
                   ((act:K->B->B) z (f(group_mul G (group_inv G z) x)))
                   ((f:K->B) x))` THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `E:(K->B)->(K->B)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) = `E:(K->B)->(K->B)`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    GROUP_COINDUCED_EMBEDDING_SUBGROUP) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`] GROUP_COINDUCED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`] GROUP_COINDUCED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; STRIP_TAC]
  THEN
  SUBGOAL_THEN
   `(!f x. f IN group_carrier(FST(group_coinduced G U
                                   (M:B group#(A->B->B)) act)) /\
           x IN group_carrier G
           ==> (f:K->B) x IN group_carrier(FST M)) /\
    (!f y x. f IN group_carrier(FST(group_coinduced G U
                                     (M:B group#(A->B->B)) act)) /\
             y IN U /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x)) /\
    group_carrier(FST(group_coinduced G V (M:B group#(A->B->B)) act))
    SUBSET group_carrier(FST(group_coinduced G U M act)) /\
    (!f y x. f IN group_carrier(FST(group_coinduced G V
                                     (M:B group#(A->B->B)) act)) /\
             y IN V /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; SUBSET] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  (* ----- the trace ----- *)
  ABBREV_TAC
   `trc = \f. group_sum (FST(M:B group#(A->B->B))) {i | i < n}
                (\i. (act:K->B->B) (group_pow G z i)
                      ((f:K->B)(group_pow G (group_inv G z) i)))` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(group_coinduced G U (M:B group#(A->B->B)) act),FST M)
     (trc:(K->B)->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [EXPAND_TAC "trc" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:K->B`; `g:K->B`] THEN STRIP_TAC THEN
    EXPAND_TAC "trc" THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_POW; GROUP_INV] THEN
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 GROUP_POW; GROUP_INV];
    ALL_TAC] THEN
  (* ----- trc o E = 0 by telescoping ----- *)
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(group_coinduced G U
                                (M:B group#(A->B->B)) act))
        ==> (trc:(K->B)->B) ((E:(K->B)->(K->B)) f) = group_id(FST M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`;
      `\i. (act:K->B->B) (group_pow G z i)
             ((f:K->B)(group_pow G (group_inv G z) i))`; `n:num`]
     GROUP_SUM_NUMSEG_LT_TELESCOPE) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_INV] THEN
    MATCH_MP_TAC(MESON[] `(a:B) = b /\ (c:B) = d ==> a = c ==> b = d`) THEN
    CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["trc"; "E"] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_POW; GROUP_INV] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 group_pow)] THEN
      ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `group_pow G z (SUC i) = group_mul G (group_pow G z i) (z:K)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ADD1; GROUP_POW_ADD; GROUP_POW_1]; ALL_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_pow] THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_ID] THEN
    SUBGOAL_THEN
     `(f:K->B)(group_inv G (group_pow G z n)) =
      (act:K->B->B) (group_inv G (group_pow G z n)) (f(group_id G))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(f:K->B)(group_mul G (group_inv G (group_pow G z n)) (group_id G))`
      THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV; GROUP_POW];
        MP_TAC(SPECL [`f:K->B`; `group_inv G (group_pow G z n):K`;
                      `group_id G:K`]
         (ASSUME `!f y x. f IN group_carrier(FST(group_coinduced G U
                                     (M:B group#(A->B->B)) act)) /\
             y IN U /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x)`)) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ID; IN_SUBGROUP_INV];
                        REWRITE_TAC[]]];
      ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_ID]];
    ALL_TAC] THEN
  (* ----- trc is onto ----- *)
  SUBGOAL_THEN
   `IMAGE (trc:(K->B)->B)
          (group_carrier(FST(group_coinduced G U
                               (M:B group#(A->B->B)) act))) =
    group_carrier(FST M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [GROUP_HOMOMORPHISM] o check (fun th ->
          rand(concl th) = `trc:(K->B)->B`)) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier G)
        (\x. if x IN U then (act:K->B->B) x y
             else group_id(FST(M:B group#(A->B->B))))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "trc" THEN
      MP_TAC(ISPECL
       [`FST(M:B group#(A->B->B))`; `{i:num | i < n}`; `{0:num}`;
        `\i. (act:K->B->B) (group_pow G z i)
               (RESTRICTION (group_carrier G)
                 (\x. if x IN U then act x y
                      else group_id(FST(M:B group#(A->B->B))))
                 (group_pow G (group_inv G z) i))`]
       GROUP_SUM_SUPERSET) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; IN_SING; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; GROUP_POW; GROUP_INV] THEN
        SUBGOAL_THEN `~(group_pow G (group_inv G z) i IN (U:K->bool))`
          (fun th -> ASM_SIMP_TAC[th; GROUP_POW]) THEN
        ASM_SIMP_TAC[GSYM GROUP_INV_POW] THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
          try is_neg(snd(dest_imp(snd(dest_forall(concl th)))))
          with Failure _ -> false)) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]] THEN
        MP_TAC(ISPECL [`G:K group`; `U:K->bool`;
                       `group_inv G (group_pow G z i):K`] IN_SUBGROUP_INV) THEN
        ASM_SIMP_TAC[GROUP_INV_INV];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GROUP_SUM_SING; group_pow] THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_ID; IN_SUBGROUP_ID];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhs(concl th) = `group_carrier(FST(group_coinduced G U
                            (M:B group#(A->B->B)) (act:K->B->B)))`
      then GEN_REWRITE_TAC RAND_CONV [th] else NO_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
      MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:K) IN U` THEN
      UNDISCH_TAC `(U:K->bool) SUBSET group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:K`; `x:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(u:K) IN U` THEN
      UNDISCH_TAC `(U:K->bool) SUBSET group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    SUBGOAL_THEN `group_mul G u x IN (U:K->bool) <=> x IN U`
     (fun th -> REWRITE_TAC[th]) THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN `x = group_mul G (group_inv G u) (group_mul G u x:K)`
         SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_LID];
          MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* ----- counting: the image of E is the kernel of trc ----- *)
  SUBGOAL_THEN
   `IMAGE (E:(K->B)->(K->B))
          (group_carrier(FST(group_coinduced G U
                               (M:B group#(A->B->B)) act))) =
    group_kernel (FST(group_coinduced G U M act),FST M) (trc:(K->B)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(group_coinduced G U
                    (M:B group#(A->B->B)) (act:K->B->B)))` THEN
      ASM_REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          try rand(snd(dest_imp(snd(dest_forall(concl th))))) =
              `group_carrier(FST(group_coinduced G U
                         (M:B group#(A->B->B)) (act:K->B->B)))`
          with Failure _ -> false)) THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          try lhs(snd(dest_imp(snd(dest_forall(concl th))))) =
              `(trc:(K->B)->B) ((E:(K->B)->(K->B)) f)`
          with Failure _ -> false)) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
      `FST(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
      `E:(K->B)->(K->B)`] CARD_GROUP_KERNEL_IMAGE) THEN
    MP_TAC(ISPECL
     [`FST(group_coinduced G U (M:B group#(A->B->B)) (act:K->B->B))`;
      `FST(M:B group#(A->B->B))`; `trc:(K->B)->B`]
     CARD_GROUP_KERNEL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_image] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `CARD(IMAGE (group_coinduced_embedding G (act:K->B->B))
                 (group_carrier(FST(M:B group#(A->B->B))))) =
      CARD(group_carrier(FST M))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `group_id G:K`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(CARD(group_carrier(FST(M:B group#(A->B->B)))) = 0)`
    MP_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      MESON_TAC[GROUP_ID];
      ALL_TAC] THEN
    SMT_TAC[EQ_MULT_LCANCEL; MULT_SYM];
    ALL_TAC] THEN
  (* ----- trc vanishes on Coind_V M ----- *)
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
     with Failure _ -> false) &&
    rand(rator(lhs(concl th))) = `E:(K->B)->(K->B)`)) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(f:K->B) IN group_carrier(FST(group_coinduced G U
                   (M:B group#(A->B->B)) (act:K->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(f:K->B) IN group_carrier(FST(group_coinduced G V
                   (M:B group#(A->B->B)) (act:K->B->B)))` THEN
    UNDISCH_TAC `group_carrier(FST(group_coinduced G V
                   (M:B group#(A->B->B)) (act:K->B->B))) SUBSET
                 group_carrier(FST(group_coinduced G U M act))` THEN
    SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  EXPAND_TAC "trc" THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `(d:num) * m = n`)) THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`;
    `\i. (act:K->B->B) (group_pow G z i)
           ((f:K->B)(group_pow G (group_inv G z) i))`; `d:num`; `m:num`]
   GROUP_SUM_NUMSEG_LT_PERIODIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [GEN_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN
     `group_pow G (group_inv G z) (i + d) =
      group_mul G (group_inv G (group_pow G z d))
                  (group_pow G (group_inv G z) i) /\
      group_pow G z (i + d) = group_mul G (group_pow G z i) (group_pow G z d:K)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [ONCE_REWRITE_TAC[ARITH_RULE `(i:num) + d = d + i`] THEN
        ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_INV_POW];
        ASM_SIMP_TAC[GROUP_POW_ADD]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`f:K->B`; `group_inv G (group_pow G z d):K`;
                  `group_pow G (group_inv G z) i:K`]
     (ASSUME `!f y x. f IN group_carrier(FST(group_coinduced G V
                                     (M:B group#(A->B->B)) act)) /\
             y IN V /\ x IN group_carrier G
             ==> (f:K->B)(group_mul G y x) = (act:K->B->B) y (f x)`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_OF_NUM_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_0_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `SND(M:B group#(A->B->B)) (ring_of_num r m)
      (group_sum (FST M) {i | i < d}
        (\i. (act:K->B->B) (group_pow G z i)
               ((f:K->B)(group_pow G (group_inv G z) i))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      try fst(dest_var(fst(dest_forall(concl th)))) = "n"
      with Failure _ -> false)) THEN REWRITE_TAC[GROUP_SUM];
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      try fst(dest_var(fst(dest_forall(concl th)))) = "x" &&
          rand(snd(dest_imp(snd(dest_forall(concl th))))) =
          `group_id(FST(M:B group#(A->B->B)))`
      with Failure _ -> false)) THEN REWRITE_TAC[GROUP_SUM]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_2_CYCLIC_LEVELS = prove
 (`!r G (top:K topology) (M1:B group#(A->B->B)) (act1:K->B->B)
    (M2:C group#(A->C->C)) (act2:K->C->C) (M3:D group#(A->D->D))
    (act3:K->D->D) u v z lev.
        profinite_group G top /\
        discrete_group_module r G top M1 act1 /\
        discrete_group_module r G top M2 act2 /\
        discrete_group_module r G top M3 act3 /\
        FINITE(group_carrier(FST M1)) /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        z IN group_carrier G /\
        (!U. lev U
             ==> U normal_subgroup_of G /\ open_in top U /\
                 !g. g IN group_carrier G
                     ==> ?k w. w IN U /\ g = group_mul G (group_pow G z k) w) /\
        (!x. x IN group_carrier(FST(group_continuous_cohomology G top
                                      M3 act3 2))
             ==> ?U. lev U /\
                     group_continuous_restriction G top U M3 act3 2 x =
                     group_id(FST(group_continuous_cohomology
                       (subgroup_generated G U) (subtopology top U)
                       M3 act3 2))) /\
        (!U y. lev U /\
               y IN group_carrier(FST(group_continuous_cohomology
                      (subgroup_generated G U) (subtopology top U)
                      M1 act1 2))
               ==> ?V. lev V /\ V SUBSET U /\
                       group_continuous_restriction (subgroup_generated G U)
                         (subtopology top U) V M1 act1 2 y =
                       group_id(FST(group_continuous_cohomology
                         (subgroup_generated G V) (subtopology top V)
                         M1 act1 2))) /\
        (!U. lev U
             ==> ?V n d m. lev V /\ V SUBSET U /\ ~(n = 0) /\
                           group_pow G z n IN V /\
                           (!i. 0 < i /\ i < n ==> ~(group_pow G z i IN V)) /\
                           group_pow G z d IN U /\ n = d * m /\
                           ring_of_num r m = ring_0 r)
        ==> IMAGE (group_continuous_cohomology_map G top M3 act3 2 v)
                  (group_carrier(FST(group_continuous_cohomology G top
                                       M2 act2 2))) =
            group_carrier(FST(group_continuous_cohomology G top M3 act3 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r G (M1:B group#(A->B->B)) (act1:K->B->B) /\
    group_module r G (M2:C group#(A->C->C)) (act2:K->C->C) /\
    group_module r G (M3:D group#(A->D->D)) (act3:K->D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M2:C group#(A->C->C)`; `act2:K->C->C`;
                   `M3:D group#(A->D->D)`; `act3:K->D->D`; `v:C->D`; `2`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1)
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:((num->K)->D)->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:((num->K)->D)->bool` o check (fun th ->
    try let v,bod = dest_forall(concl th) in
        fst(dest_var v) = "x" && is_imp bod && is_exists(rand bod)
    with Failure _ -> false)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `U1:K->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(MP_TAC o SPEC `U1:K->bool` o check (fun th ->
    try let v,bod = dest_forall(concl th) in
        is_imp bod && rator(lhand bod) = `lev:(K->bool)->bool` &&
        is_conj(rand bod)
    with Failure _ -> false)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> lhand(concl th) = `U1:K->bool`)) THEN
  SUBGOAL_THEN `(U1:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `E1 =
              (\f. RESTRICTION (group_carrier G)
               (\x. group_div (FST(M1:B group#(A->B->B)))
                ((act1:K->B->B) z (f(group_mul G (group_inv G z) x)))
                ((f:K->B) x)))` THEN
  ABBREV_TAC `E2 =
              (\f. RESTRICTION (group_carrier G)
               (\x. group_div (FST(M2:C group#(A->C->C)))
                ((act2:K->C->C) z (f(group_mul G (group_inv G z) x)))
                ((f:K->C) x)))` THEN
  ABBREV_TAC `E3 =
              (\f. RESTRICTION (group_carrier G)
               (\x. group_div (FST(M3:D group#(A->D->D)))
                ((act3:K->D->D) z (f(group_mul G (group_inv G z) x)))
                ((f:K->D) x)))` THEN
  ABBREV_TAC
   `ui = \f:K->B. RESTRICTION (group_carrier G) (\x:K. (u:B->C) (f x))` THEN
  ABBREV_TAC
   `vi = \f:K->C. RESTRICTION (group_carrier G) (\x:K. (v:C->D) (f x))` THEN
  MAP_EVERY (fun (m,a) ->
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; m; a;
                   `U1:K->bool`; `z:K`]
      GROUP_COINDUCED_CYCLIC_SHIFT_SEQUENCE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`M1:B group#(A->B->B)`,`act1:K->B->B`;
    `M2:C group#(A->C->C)`,`act2:K->C->C`;
    `M3:D group#(A->D->D)`,`act3:K->D->D`] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`;
                 `U1:K->bool`; `z:K`]
                   GROUP_COINDUCED_CYCLIC_SHIFT_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* ----- Step 1: iota_* x = 0, so x = delta(y) for alpha_1(M3) ----- *)
  SUBGOAL_THEN
   `group_continuous_cohomology_map G top
    (group_coinduced G U1 (M3:D group#(A->D->D)) (act3:K->D->D))
    (group_coinduced_action G:K->(K->D)->(K->D)) 2
      (group_coinduced_embedding G (act3:K->D->D)) x =
    group_id(FST(group_continuous_cohomology G top
                 (group_coinduced G U1 (M3:D group#(A->D->D)) (act3:K->D->D))
                   (group_coinduced_action G:K->(K->D)->(K->D)) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M3:D group#(A->D->D)`; `act3:K->D->D`; `U1:K->bool`;
                   `2`; `x:((num->K)->D)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_SHAPIRO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M3:D group#(A->D->D)`; `act3:K->D->D`; `U1:K->bool`; `2`]
      GROUP_CONTINUOUS_SHAPIRO_ALL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
               [GROUP_MONOMORPHISM_ALT] o
      MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M3:D group#(A->D->D)`; `act3:K->D->D`;
                   `(group_coinduced G U1 (M3:D group#(A->D->D))
                     (act3:K->D->D))`;
                   `(group_coinduced_action G:K->(K->D)->(K->D))`;
                   `group_coinduced_embedding G (act3:K->D->D)`; `2`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`;
                 `(group_coinduced G U1 (M3:D group#(A->D->D)) (act3:K->D->D))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U1 (M3:D group#(A->D->D))
                        (act3:K->D->D)))
                   (IMAGE (E3:(K->D)->(K->D))
                    (group_carrier(FST(group_coinduced G U1
                                       (M3:D group#(A->D->D))
                                       (act3:K->D->D))))),
                   SND(group_coinduced G U1 (M3:D group#(A->D->D))
                       (act3:K->D->D)))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `group_coinduced_embedding G (act3:K->D->D)`;
                 `E3:(K->D)->(K->D)`; `1`]
    GROUP_CONTINUOUS_COHOMOLOGY_EXACTNESS_3) THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC 1 = 2`; MODULE_EXACTNESS_GEN] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->D)->bool` o
    REWRITE_RULE[group_image; group_kernel; IN_IMAGE; IN_ELIM_THM] o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((num->K)->(K->D))->bool` STRIP_ASSUME_TAC) THEN
  (* ----- Step 2: w1 = delta(y) for the K-sequence at U1 ----- *)
  ABBREV_TAC
   `w1 = group_continuous_connecting_map G top
          ((subgroup_generated
            (FST(group_coinduced G U1 (M1:B group#(A->B->B)) (act1:K->B->B)))
            (IMAGE (E1:(K->B)->(K->B))
             (group_carrier(FST(group_coinduced G U1 (M1:B group#(A->B->B))
                                (act1:K->B->B))))),
            SND(group_coinduced G U1 (M1:B group#(A->B->B)) (act1:K->B->B))),
           (subgroup_generated
            (FST(group_coinduced G U1 (M2:C group#(A->C->C)) (act2:K->C->C)))
            (IMAGE (E2:(K->C)->(K->C))
             (group_carrier(FST(group_coinduced G U1 (M2:C group#(A->C->C))
                                (act2:K->C->C))))),
            SND(group_coinduced G U1 (M2:C group#(A->C->C)) (act2:K->C->C))))
          ((group_coinduced_action G:K->(K->B)->(K->B)),
           (group_coinduced_action G:K->(K->C)->(K->C)))
            (ui:(K->B)->(K->C),vi:(K->C)->(K->D)) 1
          (y:((num->K)->(K->D))->bool)` THEN
  SUBGOAL_THEN
   `w1 IN group_carrier(FST(group_continuous_cohomology G top
            (subgroup_generated
             (FST(group_coinduced G U1 (M1:B group#(A->B->B)) (act1:K->B->B)))
             (IMAGE (E1:(K->B)->(K->B))
              (group_carrier(FST(group_coinduced G U1 (M1:B group#(A->B->B))
                                 (act1:K->B->B))))),
             SND(group_coinduced G U1 (M1:B group#(A->B->B)) (act1:K->B->B)))
              (group_coinduced_action G:K->(K->B)->(K->B)) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated
                     (FST(group_coinduced G U1 (M1:B group#(A->B->B))
                          (act1:K->B->B)))
                     (IMAGE (E1:(K->B)->(K->B))
                      (group_carrier(FST(group_coinduced G U1
                                         (M1:B group#(A->B->B))
                                         (act1:K->B->B))))),
                     SND(group_coinduced G U1 (M1:B group#(A->B->B))
                         (act1:K->B->B)))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `(subgroup_generated
                     (FST(group_coinduced G U1 (M2:C group#(A->C->C))
                          (act2:K->C->C)))
                     (IMAGE (E2:(K->C)->(K->C))
                      (group_carrier(FST(group_coinduced G U1
                                         (M2:C group#(A->C->C))
                                         (act2:K->C->C))))),
                     SND(group_coinduced G U1 (M2:C group#(A->C->C))
                         (act2:K->C->C)))`;
                   `(group_coinduced_action G:K->(K->C)->(K->C))`;
                   `(subgroup_generated
                     (FST(group_coinduced G U1 (M3:D group#(A->D->D))
                          (act3:K->D->D)))
                     (IMAGE (E3:(K->D)->(K->D))
                      (group_carrier(FST(group_coinduced G U1
                                         (M3:D group#(A->D->D))
                                         (act3:K->D->D))))),
                     SND(group_coinduced G U1 (M3:D group#(A->D->D))
                         (act3:K->D->D)))`;
                   `(group_coinduced_action G:K->(K->D)->(K->D))`;
                   `ui:(K->B)->(K->C)`; `vi:(K->C)->(K->D)`; `1`]
      GROUP_CONTINUOUS_CONNECTING_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:((num->K)->(K->D))->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1 o
      REWRITE_RULE[ARITH_RULE `SUC 1 = 2`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- Step 3: Shapiro and kill_2 ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `U1:K->bool`; `U1:K->bool`; `z:K`]
    GROUP_COINDUCED_CYCLIC_SHIFT_INCLUSION) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `w1' = group_continuous_cohomology_map G top
    (group_coinduced G U1 (M1:B group#(A->B->B)) (act1:K->B->B))
            (group_coinduced_action G:K->(K->B)->(K->B)) 2 (\f:K->B. f) w1` THEN
  SUBGOAL_THEN
   `w1' IN group_carrier(FST(group_continuous_cohomology G top
            (group_coinduced G U1 (M1:B group#(A->B->B)) (act1:K->B->B))
              (group_coinduced_action G:K->(K->B)->(K->B)) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated
                     (FST(group_coinduced G U1 (M1:B group#(A->B->B))
                          (act1:K->B->B)))
                     (IMAGE (E1:(K->B)->(K->B))
                      (group_carrier(FST(group_coinduced G U1
                                         (M1:B group#(A->B->B))
                                         (act1:K->B->B))))),
                     SND(group_coinduced G U1 (M1:B group#(A->B->B))
                         (act1:K->B->B)))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `(group_coinduced G U1 (M1:B group#(A->B->B))
                     (act1:K->B->B))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `\f:K->B. f`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w1:((num->K)->(K->B))->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- choose U2 killing Sh_U1(w1'), then U3 below U2 ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M1:B group#(A->B->B)`; `act1:K->B->B`; `U1:K->bool`; `2`]
    GROUP_CONTINUOUS_SHAPIRO_ALL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w1':((num->K)->(K->B))->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`U1:K->bool`;
    `group_continuous_shapiro_map G top U1 (M1:B group#(A->B->B))
       (act1:K->B->B) 2 w1'`] o check (fun th ->
    try let vs,bod = strip_forall(concl th) in
        length vs = 2 && is_imp bod &&
        rator(lhand(lhand bod)) = `lev:(K->bool)->bool`
    with Failure _ -> false)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `U2:K->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `U2:K->bool` o check (fun th ->
    try let v,bod = dest_forall(concl th) in
        is_imp bod && rator(lhand bod) = `lev:(K->bool)->bool` &&
        is_exists(rand bod)
    with Failure _ -> false)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `U3:K->bool` (X_CHOOSE_THEN `n:num`
      (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))))]
  THEN
  MAP_EVERY (fun t ->
    FIRST_ASSUM(MP_TAC o SPEC t o check (fun th ->
      try let v,bod = dest_forall(concl th) in
          is_imp bod && rator(lhand bod) = `lev:(K->bool)->bool` &&
          is_conj(rand bod)
      with Failure _ -> false)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC])
   [`U2:K->bool`; `U3:K->bool`] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try let v,bod = dest_forall(concl th) in
        is_imp bod && rator(lhand bod) = `lev:(K->bool)->bool`
    with Failure _ -> false)) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
      check (fun th -> lhand(concl th) = t)))
   [`U2:K->bool`; `U3:K->bool`] THEN
  SUBGOAL_THEN
   `(U2:K->bool) SUBSET group_carrier G /\ (U3:K->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MAP_EVERY (fun (m,a) ->
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; m; a;
                   `U3:K->bool`; `z:K`]
      GROUP_COINDUCED_CYCLIC_SHIFT_SEQUENCE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`M1:B group#(A->B->B)`,`act1:K->B->B`;
    `M2:C group#(A->C->C)`,`act2:K->C->C`;
    `M3:D group#(A->D->D)`,`act3:K->D->D`] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`;
                 `U3:K->bool`; `z:K`]
                   GROUP_COINDUCED_CYCLIC_SHIFT_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* ----- the level inclusions ----- *)
  MAP_EVERY (fun (m,a) ->
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; m; a; `U1:K->bool`; `U3:K->bool`;
                   `z:K`] GROUP_COINDUCED_CYCLIC_SHIFT_INCLUSION) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS]; STRIP_TAC])
   [`M1:B group#(A->B->B)`,`act1:K->B->B`;
    `M2:C group#(A->C->C)`,`act2:K->C->C`;
    `M3:D group#(A->D->D)`,`act3:K->D->D`] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `U1:K->bool`; `U2:K->bool`]
    GROUP_COINDUCED_SUBGROUP_INCLUSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `U2:K->bool`; `U3:K->bool`]
    GROUP_COINDUCED_SUBGROUP_INCLUSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                 `act3:K->D->D`; `U1:K->bool`; `U3:K->bool`]
    GROUP_COINDUCED_SUBGROUP_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS]; STRIP_TAC] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `U3:K->bool`; `U2:K->bool`; `z:K`;
                 `n:num`; `d:num`; `m:num`]
    GROUP_COINDUCED_CYCLIC_SHIFT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_module_homomorphism r G
     ((group_coinduced G U2 (M1:B group#(A->B->B)) (act1:K->B->B)),
      (subgroup_generated
       (FST(group_coinduced G U3 (M1:B group#(A->B->B)) (act1:K->B->B)))
       (IMAGE (E1:(K->B)->(K->B))
        (group_carrier(FST(group_coinduced G U3 (M1:B group#(A->B->B))
                           (act1:K->B->B))))),
       SND(group_coinduced G U3 (M1:B group#(A->B->B)) (act1:K->B->B))))
     ((group_coinduced_action G:K->(K->B)->(K->B)),
      (group_coinduced_action G:K->(K->B)->(K->B))) (\f:K->B. f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_REWRITE_TAC[IMAGE_ID] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_module_homomorphism] o check (fun th ->
        rand(concl th) = `\f:K->B. f` &&
        can (find_term ((=) `U2:K->bool`)) (concl th) &&
        can (find_term ((=) `U3:K->bool`)) (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r G (top:K topology)
    (group_coinduced G U2 (M1:B group#(A->B->B)) (act1:K->B->B))
    (group_coinduced_action G:K->(K->B)->(K->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_COINDUCED THEN
    ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map G top
    (group_coinduced G U2 (M1:B group#(A->B->B)) (act1:K->B->B))
    (group_coinduced_action G:K->(K->B)->(K->B)) 2
      (\f:K->B. f) w1' =
    group_id(FST(group_continuous_cohomology G top
                 (group_coinduced G U2 (M1:B group#(A->B->B)) (act1:K->B->B))
                   (group_coinduced_action G:K->(K->B)->(K->B)) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M1:B group#(A->B->B)`; `act1:K->B->B`; `U1:K->bool`;
                   `U2:K->bool`; `2`; `w1':((num->K)->(K->B))->bool`]
      GROUP_CONTINUOUS_SHAPIRO_SUBGROUP_INCLUSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M1:B group#(A->B->B)`; `act1:K->B->B`; `U2:K->bool`; `2`]
      GROUP_CONTINUOUS_SHAPIRO_ALL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
               [GROUP_MONOMORPHISM_ALT] o
      MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(group_coinduced G U1 (M1:B group#(A->B->B))
                     (act1:K->B->B))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `(group_coinduced G U2 (M1:B group#(A->B->B))
                     (act1:K->B->B))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `\f:K->B. f`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w1':((num->K)->(K->B))->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- Step 4: the inclusion of K_U1 in K_U3 kills w1 ----- *)
  SUBGOAL_THEN
   `group_module_homomorphism r G
     ((subgroup_generated
       (FST(group_coinduced G U1 (M1:B group#(A->B->B)) (act1:K->B->B)))
       (IMAGE (E1:(K->B)->(K->B))
        (group_carrier(FST(group_coinduced G U1 (M1:B group#(A->B->B))
                           (act1:K->B->B))))),
       SND(group_coinduced G U1 (M1:B group#(A->B->B)) (act1:K->B->B))),
      (group_coinduced G U2 (M1:B group#(A->B->B)) (act1:K->B->B)))
     ((group_coinduced_action G:K->(K->B)->(K->B)),
      (group_coinduced_action G:K->(K->B)->(K->B))) (\f:K->B. f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_module_homomorphism] o check (fun th ->
        rand(concl th) = `\f:K->B. f` &&
        can (find_term ((=) `U1:K->bool`)) (concl th) &&
        can (find_term ((=) `U2:K->bool`)) (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map G top
    (group_coinduced G U2 (M1:B group#(A->B->B)) (act1:K->B->B))
    (group_coinduced_action G:K->(K->B)->(K->B)) 2
      (\f:K->B. f) w1 =
    group_id(FST(group_continuous_cohomology G top
                 (group_coinduced G U2 (M1:B group#(A->B->B)) (act1:K->B->B))
                   (group_coinduced_action G:K->(K->B)->(K->B)) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated
                     (FST(group_coinduced G U1 (M1:B group#(A->B->B))
                          (act1:K->B->B)))
                     (IMAGE (E1:(K->B)->(K->B))
                      (group_carrier(FST(group_coinduced G U1
                                         (M1:B group#(A->B->B))
                                         (act1:K->B->B))))),
                     SND(group_coinduced G U1 (M1:B group#(A->B->B))
                         (act1:K->B->B)))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `(group_coinduced G U1 (M1:B group#(A->B->B))
                     (act1:K->B->B))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `(group_coinduced G U2 (M1:B group#(A->B->B))
                     (act1:K->B->B))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `\f:K->B. f`; `\f:K->B. f`; `2`;
                   `w1:((num->K)->(K->B))->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_COMPOSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map G top
    (subgroup_generated
     (FST(group_coinduced G U3 (M1:B group#(A->B->B)) (act1:K->B->B)))
     (IMAGE (E1:(K->B)->(K->B))
      (group_carrier(FST(group_coinduced G U3 (M1:B group#(A->B->B))
                         (act1:K->B->B))))),
     SND(group_coinduced G U3 (M1:B group#(A->B->B)) (act1:K->B->B)))
    (group_coinduced_action G:K->(K->B)->(K->B)) 2
      (\f:K->B. f) w1 =
    group_id(FST(group_continuous_cohomology G top
                 (subgroup_generated
                  (FST(group_coinduced G U3 (M1:B group#(A->B->B))
                       (act1:K->B->B)))
                  (IMAGE (E1:(K->B)->(K->B))
                   (group_carrier(FST(group_coinduced G U3
                                      (M1:B group#(A->B->B)) (act1:K->B->B))))),
                  SND(group_coinduced G U3 (M1:B group#(A->B->B))
                      (act1:K->B->B)))
                   (group_coinduced_action G:K->(K->B)->(K->B)) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated
                     (FST(group_coinduced G U1 (M1:B group#(A->B->B))
                          (act1:K->B->B)))
                     (IMAGE (E1:(K->B)->(K->B))
                      (group_carrier(FST(group_coinduced G U1
                                         (M1:B group#(A->B->B))
                                         (act1:K->B->B))))),
                     SND(group_coinduced G U1 (M1:B group#(A->B->B))
                         (act1:K->B->B)))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `(group_coinduced G U2 (M1:B group#(A->B->B))
                     (act1:K->B->B))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `(subgroup_generated
                     (FST(group_coinduced G U3 (M1:B group#(A->B->B))
                          (act1:K->B->B)))
                     (IMAGE (E1:(K->B)->(K->B))
                      (group_carrier(FST(group_coinduced G U3
                                         (M1:B group#(A->B->B))
                                         (act1:K->B->B))))),
                     SND(group_coinduced G U3 (M1:B group#(A->B->B))
                         (act1:K->B->B)))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `\f:K->B. f`; `\f:K->B. f`; `2`;
                   `w1:((num->K)->(K->B))->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP_COMPOSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(group_coinduced G U2 (M1:B group#(A->B->B))
                     (act1:K->B->B))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `(subgroup_generated
                     (FST(group_coinduced G U3 (M1:B group#(A->B->B))
                          (act1:K->B->B)))
                     (IMAGE (E1:(K->B)->(K->B))
                      (group_carrier(FST(group_coinduced G U3
                                         (M1:B group#(A->B->B))
                                         (act1:K->B->B))))),
                     SND(group_coinduced G U3 (M1:B group#(A->B->B))
                         (act1:K->B->B)))`;
                   `(group_coinduced_action G:K->(K->B)->(K->B))`;
                   `\f:K->B. f`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  (* ----- Step 5: lift through the K-sequence at U3 ----- *)
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `(subgroup_generated
                   (FST(group_coinduced G U1 (M1:B group#(A->B->B))
                        (act1:K->B->B)))
                   (IMAGE (E1:(K->B)->(K->B))
                    (group_carrier(FST(group_coinduced G U1
                                       (M1:B group#(A->B->B))
                                       (act1:K->B->B))))),
                   SND(group_coinduced G U1 (M1:B group#(A->B->B))
                       (act1:K->B->B)))`;
                 `(group_coinduced_action G:K->(K->B)->(K->B))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U1 (M2:C group#(A->C->C))
                        (act2:K->C->C)))
                   (IMAGE (E2:(K->C)->(K->C))
                    (group_carrier(FST(group_coinduced G U1
                                       (M2:C group#(A->C->C))
                                       (act2:K->C->C))))),
                   SND(group_coinduced G U1 (M2:C group#(A->C->C))
                       (act2:K->C->C)))`;
                 `(group_coinduced_action G:K->(K->C)->(K->C))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U1 (M3:D group#(A->D->D))
                        (act3:K->D->D)))
                   (IMAGE (E3:(K->D)->(K->D))
                    (group_carrier(FST(group_coinduced G U1
                                       (M3:D group#(A->D->D))
                                       (act3:K->D->D))))),
                   SND(group_coinduced G U1 (M3:D group#(A->D->D))
                       (act3:K->D->D)))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M1:B group#(A->B->B))
                        (act1:K->B->B)))
                   (IMAGE (E1:(K->B)->(K->B))
                    (group_carrier(FST(group_coinduced G U3
                                       (M1:B group#(A->B->B))
                                       (act1:K->B->B))))),
                   SND(group_coinduced G U3 (M1:B group#(A->B->B))
                       (act1:K->B->B)))`;
                 `(group_coinduced_action G:K->(K->B)->(K->B))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M2:C group#(A->C->C))
                        (act2:K->C->C)))
                   (IMAGE (E2:(K->C)->(K->C))
                    (group_carrier(FST(group_coinduced G U3
                                       (M2:C group#(A->C->C))
                                       (act2:K->C->C))))),
                   SND(group_coinduced G U3 (M2:C group#(A->C->C))
                       (act2:K->C->C)))`;
                 `(group_coinduced_action G:K->(K->C)->(K->C))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M3:D group#(A->D->D))
                        (act3:K->D->D)))
                   (IMAGE (E3:(K->D)->(K->D))
                    (group_carrier(FST(group_coinduced G U3
                                       (M3:D group#(A->D->D))
                                       (act3:K->D->D))))),
                   SND(group_coinduced G U3 (M3:D group#(A->D->D))
                       (act3:K->D->D)))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `ui:(K->B)->(K->C)`; `vi:(K->C)->(K->D)`;
                 `ui:(K->B)->(K->C)`; `vi:(K->C)->(K->D)`;
                 `\f:K->B. f`; `\f:K->C. f`; `\f:K->D. f`; `1`;
                 `y:((num->K)->(K->D))->bool`]
    GROUP_CONTINUOUS_CONNECTING_MAP_NATURAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map G top
    (subgroup_generated
     (FST(group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D)))
     (IMAGE (E3:(K->D)->(K->D))
      (group_carrier(FST(group_coinduced G U3 (M3:D group#(A->D->D))
                         (act3:K->D->D))))),
     SND(group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D)))
    (group_coinduced_action G:K->(K->D)->(K->D)) 1
      (\f:K->D. f) y IN
    group_carrier(FST(group_continuous_cohomology G top
      (subgroup_generated
       (FST(group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D)))
       (IMAGE (E3:(K->D)->(K->D))
        (group_carrier(FST(group_coinduced G U3 (M3:D group#(A->D->D))
                           (act3:K->D->D))))),
       SND(group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D)))
        (group_coinduced_action G:K->(K->D)->(K->D)) 1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated
                     (FST(group_coinduced G U1 (M3:D group#(A->D->D))
                          (act3:K->D->D)))
                     (IMAGE (E3:(K->D)->(K->D))
                      (group_carrier(FST(group_coinduced G U1
                                         (M3:D group#(A->D->D))
                                         (act3:K->D->D))))),
                     SND(group_coinduced G U1 (M3:D group#(A->D->D))
                         (act3:K->D->D)))`;
                   `(group_coinduced_action G:K->(K->D)->(K->D))`;
                   `(subgroup_generated
                     (FST(group_coinduced G U3 (M3:D group#(A->D->D))
                          (act3:K->D->D)))
                     (IMAGE (E3:(K->D)->(K->D))
                      (group_carrier(FST(group_coinduced G U3
                                         (M3:D group#(A->D->D))
                                         (act3:K->D->D))))),
                     SND(group_coinduced G U3 (M3:D group#(A->D->D))
                         (act3:K->D->D)))`;
                   `(group_coinduced_action G:K->(K->D)->(K->D))`;
                   `\f:K->D. f`; `1`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:((num->K)->(K->D))->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M1:B group#(A->B->B))
                        (act1:K->B->B)))
                   (IMAGE (E1:(K->B)->(K->B))
                    (group_carrier(FST(group_coinduced G U3
                                       (M1:B group#(A->B->B))
                                       (act1:K->B->B))))),
                   SND(group_coinduced G U3 (M1:B group#(A->B->B))
                       (act1:K->B->B)))`;
                 `(group_coinduced_action G:K->(K->B)->(K->B))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M2:C group#(A->C->C))
                        (act2:K->C->C)))
                   (IMAGE (E2:(K->C)->(K->C))
                    (group_carrier(FST(group_coinduced G U3
                                       (M2:C group#(A->C->C))
                                       (act2:K->C->C))))),
                   SND(group_coinduced G U3 (M2:C group#(A->C->C))
                       (act2:K->C->C)))`;
                 `(group_coinduced_action G:K->(K->C)->(K->C))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M3:D group#(A->D->D))
                        (act3:K->D->D)))
                   (IMAGE (E3:(K->D)->(K->D))
                    (group_carrier(FST(group_coinduced G U3
                                       (M3:D group#(A->D->D))
                                       (act3:K->D->D))))),
                   SND(group_coinduced G U3 (M3:D group#(A->D->D))
                       (act3:K->D->D)))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `ui:(K->B)->(K->C)`; `vi:(K->C)->(K->D)`; `1`]
    GROUP_CONTINUOUS_COHOMOLOGY_EXACTNESS_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; ARITH_RULE `SUC 1 = 2`] THEN
  DISCH_THEN(MP_TAC o SPEC
    `group_continuous_cohomology_map G top
     (subgroup_generated
      (FST(group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D)))
      (IMAGE (E3:(K->D)->(K->D))
       (group_carrier(FST(group_coinduced G U3 (M3:D group#(A->D->D))
                          (act3:K->D->D))))),
      SND(group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D)))
     (group_coinduced_action G:K->(K->D)->(K->D)) 1
       (\f:K->D. f) y` o
    REWRITE_RULE[group_image; group_kernel; IN_IMAGE; IN_ELIM_THM] o
    GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((num->K)->(K->C))->bool` STRIP_ASSUME_TAC) THEN
  (* ----- Step 6: c = delta(w) for alpha_3(M2) maps to x ----- *)
  SUBGOAL_THEN
   `group_module_homomorphism r G
    ((group_coinduced G U3 (M2:C group#(A->C->C)) (act2:K->C->C)),
     (group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D)))
      ((group_coinduced_action G:K->(K->C)->(K->C)),
       (group_coinduced_action G:K->(K->D)->(K->D))) (vi:(K->C)->(K->D)) /\
    (!b. b IN group_carrier(FST M2)
         ==> vi(group_coinduced_embedding G act2 b) =
             group_coinduced_embedding G act3 ((v:C->D) b)) /\
    (!f. f IN group_carrier(FST (group_coinduced G U3 (M2:C group#(A->C->C))
                                 (act2:K->C->C)))
         ==> (E3:(K->D)->(K->D)) (vi f) = vi ((E2:(K->C)->(K->C)) f))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["vi"; "E2"; "E3"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COINDUCED THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                   GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED];
      X_GEN_TAC `b:C` THEN DISCH_TAC THEN
      REWRITE_TAC[group_coinduced_embedding; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
        [group_module_homomorphism] o check (fun th ->
          rand(concl th) = `v:C->D`)) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                     `act2:K->C->C`; `M3:D group#(A->D->D)`; `act3:K->D->D`;
                     `v:C->D`; `U3:K->bool`; `z:K`; `f:K->C`]
        GROUP_COINDUCED_CYCLIC_SHIFT_NATURAL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `(group_coinduced G U3 (M2:C group#(A->C->C)) (act2:K->C->C))`;
                 `(group_coinduced_action G:K->(K->C)->(K->C))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M2:C group#(A->C->C))
                        (act2:K->C->C)))
                   (IMAGE (E2:(K->C)->(K->C))
                    (group_carrier(FST(group_coinduced G U3
                                       (M2:C group#(A->C->C))
                                       (act2:K->C->C))))),
                   SND(group_coinduced G U3 (M2:C group#(A->C->C))
                       (act2:K->C->C)))`;
                 `(group_coinduced_action G:K->(K->C)->(K->C))`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`;
                 `(group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M3:D group#(A->D->D))
                        (act3:K->D->D)))
                   (IMAGE (E3:(K->D)->(K->D))
                    (group_carrier(FST(group_coinduced G U3
                                       (M3:D group#(A->D->D))
                                       (act3:K->D->D))))),
                   SND(group_coinduced G U3 (M3:D group#(A->D->D))
                       (act3:K->D->D)))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `group_coinduced_embedding G (act2:K->C->C)`;
                 `E2:(K->C)->(K->C)`;
                 `group_coinduced_embedding G (act3:K->D->D)`;
                 `E3:(K->D)->(K->D)`;
                 `v:C->D`; `vi:(K->C)->(K->D)`; `vi:(K->C)->(K->D)`; `1`;
                 `w:((num->K)->(K->C))->bool`]
    GROUP_CONTINUOUS_CONNECTING_MAP_NATURAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`;
                 `(group_coinduced G U1 (M3:D group#(A->D->D)) (act3:K->D->D))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U1 (M3:D group#(A->D->D))
                        (act3:K->D->D)))
                   (IMAGE (E3:(K->D)->(K->D))
                    (group_carrier(FST(group_coinduced G U1
                                       (M3:D group#(A->D->D))
                                       (act3:K->D->D))))),
                   SND(group_coinduced G U1 (M3:D group#(A->D->D))
                       (act3:K->D->D)))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`;
                 `(group_coinduced G U3 (M3:D group#(A->D->D)) (act3:K->D->D))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `(subgroup_generated
                   (FST(group_coinduced G U3 (M3:D group#(A->D->D))
                        (act3:K->D->D)))
                   (IMAGE (E3:(K->D)->(K->D))
                    (group_carrier(FST(group_coinduced G U3
                                       (M3:D group#(A->D->D))
                                       (act3:K->D->D))))),
                   SND(group_coinduced G U3 (M3:D group#(A->D->D))
                       (act3:K->D->D)))`;
                 `(group_coinduced_action G:K->(K->D)->(K->D))`;
                 `group_coinduced_embedding G (act3:K->D->D)`;
                 `E3:(K->D)->(K->D)`;
                 `group_coinduced_embedding G (act3:K->D->D)`;
                 `E3:(K->D)->(K->D)`;
                 `\x:D. x`; `\f:K->D. f`; `\f:K->D. f`; `1`;
                 `y:((num->K)->(K->D))->bool`]
    GROUP_CONTINUOUS_CONNECTING_MAP_NATURAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_ID]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:((num->K)->D)->bool`)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `group_continuous_connecting_map G top
      (M2:C group#(A->C->C),
       (group_coinduced G U3 (M2:C group#(A->C->C)) (act2:K->C->C)))
      (act2:K->C->C,(group_coinduced_action G:K->(K->C)->(K->C)))
      (group_coinduced_embedding G act2,E2:(K->C)->(K->C)) 1
      (w:((num->K)->(K->C))->bool)` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_continuous_cohomology_map G top (M3:D group#(A->D->D))
        (act3:K->D->D) 2 (\x:D. x)
        (group_continuous_connecting_map G top
          (M3,(group_coinduced G U1 (M3:D group#(A->D->D)) (act3:K->D->D)))
            (act3,(group_coinduced_action G:K->(K->D)->(K->D)))
          (group_coinduced_embedding G act3,E3:(K->D)->(K->D)) 1
          (y:((num->K)->(K->D))->bool))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_ID THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && can (find_term ((=) `\x:D. x`)) (rhs(concl th))))
      THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M2:C group#(A->C->C)`; `act2:K->C->C`;
                   `(group_coinduced G U3 (M2:C group#(A->C->C))
                     (act2:K->C->C))`;
                   `(group_coinduced_action G:K->(K->C)->(K->C))`;
                   `(subgroup_generated
                     (FST(group_coinduced G U3 (M2:C group#(A->C->C))
                          (act2:K->C->C)))
                     (IMAGE (E2:(K->C)->(K->C))
                      (group_carrier(FST(group_coinduced G U3
                                         (M2:C group#(A->C->C))
                                         (act2:K->C->C))))),
                     SND(group_coinduced G U3 (M2:C group#(A->C->C))
                         (act2:K->C->C)))`;
                   `(group_coinduced_action G:K->(K->C)->(K->C))`;
                   `group_coinduced_embedding G (act2:K->C->C)`;
                   `E2:(K->C)->(K->C)`; `1`]
      GROUP_CONTINUOUS_CONNECTING_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:((num->K)->(K->C))->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1 o
      REWRITE_RULE[ARITH_RULE `SUC 1 = 2`]) THEN
    ASM_REWRITE_TAC[]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_2_LEVEL_KILL = prove
 (`!r G (top:K topology) (actp:K->A->A) p lev (M:B group#(A->B->B))
    (act:K->B->B) x.
        field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
        profinite_group G top /\
        discrete_group_module r G top (ring_module r) actp /\
        (!U. lev U ==> U normal_subgroup_of G /\ open_in top U) /\
        (?U0. lev U0) /\
        (!U V. lev U /\ lev V ==> ?W. lev W /\ W SUBSET U INTER V) /\
        (!W y. W subgroup_of G /\ open_in top W /\
               (!g a. g IN W /\ a IN ring_carrier r ==> actp g a = a) /\
               y IN group_carrier(FST(group_continuous_cohomology
                      (subgroup_generated G W) (subtopology top W)
                      (ring_module r) actp 2))
               ==> ?U. lev U /\
                       group_continuous_restriction (subgroup_generated G W)
                         (subtopology top W) (W INTER U) (ring_module r) actp 2
                         y =
                       group_id(FST(group_continuous_cohomology
                         (subgroup_generated G (W INTER U))
                         (subtopology top (W INTER U)) (ring_module r) actp
                         2))) /\
        discrete_group_module r G top M act /\ FINITE(group_carrier(FST M)) /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act 2))
        ==> ?U. lev U /\
                group_continuous_restriction G top U M act 2 x =
                group_id(FST(group_continuous_cohomology
                  (subgroup_generated G U) (subtopology top U) M act 2))`,
  let islev th =
    try let v,bod = dest_forall(concl th) in
        is_imp bod && rator(lhand bod) = `lev:(K->bool)->bool` &&
        is_conj(rand bod)
    with Failure _ -> false in
  let levf u =
    FIRST_ASSUM(MP_TAC o SPEC u o check islev) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  let nest_tac h u =
    SUBGOAL_THEN (subst [h,`HH:K->bool`; u,`UU:K->bool`]
     `subgroup_generated (subgroup_generated G HH) UU =
      subgroup_generated G (UU:K->bool) /\
      subtopology (subtopology top HH) UU = subtopology (top:K topology) UU /\
      UU subgroup_of subgroup_generated G HH /\
      open_in (subtopology top HH) UU`) STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBTOPOLOGY_SUBTOPOLOGY] THEN AP_TERM_TAC THEN
        MATCH_MP_TAC(SET_RULE `(u:K->bool) SUBSET h ==> h INTER u = u`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC u THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(SET_RULE `(u:K->bool) SUBSET h ==> u = u INTER h`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] in
  let inter_tac a b =
    SUBGOAL_THEN (subst [a,`AA:K->bool`; b,`BB:K->bool`]
     `(AA INTER BB) subgroup_of G /\ open_in (top:K topology) (AA INTER BB)`)
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_INTER; OPEN_IN_INTER;
                   NORMAL_SUBGROUP_IMP_SUBGROUP];
      ALL_TAC] in
  let sub_tac tm ths =
    SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun t -> UNDISCH_TAC t) ths THEN SET_TAC[]; ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\
    group_module r G (ring_module r) (actp:K->A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `actp:K->A->A`;
                 `p:num`] PROFINITE_GROUP_SYLOW_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:K->bool` (X_CHOOSE_THEN `nn:K->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(S:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s s' (l:B->A).
          group_submodule r (subgroup_generated G S) (M:B group#(A->B->B))
            (act:K->B->B) s /\
          group_submodule r (subgroup_generated G S) M act s' /\
          group_module_homomorphism r (subgroup_generated G S)
            ((subgroup_generated (FST(M:B group#(A->B->B))) s,SND M),
             (subgroup_generated (FST(M:B group#(A->B->B))) s',SND M)) (act,act)
              (\x:B. x) /\
          group_module_homomorphism r (subgroup_generated G S)
            ((subgroup_generated (FST(M:B group#(A->B->B))) s',SND M),
             ring_module r) (act,actp:K->A->A) l /\
          short_exact_module_sequence r
            ((subgroup_generated (FST(M:B group#(A->B->B))) s,SND M),
             (subgroup_generated (FST(M:B group#(A->B->B))) s',SND M),
             ring_module r) ((\x:B. x),l) /\
          (!(W:K->bool) (y:((num->K)->B)->bool).
           W subgroup_of G /\ open_in top W /\ W SUBSET S /\
           y IN group_carrier(FST(group_continuous_cohomology
                  (subgroup_generated G W) (subtopology top W)
                    (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
                  (act:K->B->B) 2))
           ==> ?U. lev U /\
                   group_continuous_restriction (subgroup_generated G W)
                     (subtopology top W) (W INTER U)
                       (subgroup_generated (FST(M:B group#(A->B->B))) s,
                        SND M) act 2 y =
                   group_id(FST(group_continuous_cohomology
                     (subgroup_generated G (W INTER U))
                     (subtopology top (W INTER U))
                       (subgroup_generated (FST(M:B group#(A->B->B))) s,
                        SND M) act 2)))
          ==> (!(W:K->bool) (y:((num->K)->B)->bool).
           W subgroup_of G /\ open_in top W /\ W SUBSET S /\
           y IN group_carrier(FST(group_continuous_cohomology
                  (subgroup_generated G W) (subtopology top W)
                    (subgroup_generated (FST(M:B group#(A->B->B))) s',SND M)
                  (act:K->B->B) 2))
           ==> ?U. lev U /\
                   group_continuous_restriction (subgroup_generated G W)
                     (subtopology top W) (W INTER U)
                       (subgroup_generated (FST(M:B group#(A->B->B))) s',
                        SND M) act 2 y =
                   group_id(FST(group_continuous_cohomology
                     (subgroup_generated G (W INTER U))
                     (subtopology top (W INTER U))
                       (subgroup_generated (FST(M:B group#(A->B->B))) s',
                        SND M) act 2)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!H. H subgroup_of G /\ open_in (top:K topology) H /\ H SUBSET S
           ==> profinite_group (subgroup_generated G H) (subtopology top H) /\
               discrete_group_module r (subgroup_generated G H)
                 (subtopology top H)
                   (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
                   (act:K->B->B) /\
               discrete_group_module r (subgroup_generated G H)
                 (subtopology top H)
                   (subgroup_generated (FST(M:B group#(A->B->B))) s',
                    SND M) act /\
               discrete_group_module r (subgroup_generated G H)
                 (subtopology top H) (ring_module r) (actp:K->A->A) /\
               group_module_homomorphism r (subgroup_generated G H)
                 ((subgroup_generated (FST(M:B group#(A->B->B))) s,SND M),
                  (subgroup_generated (FST(M:B group#(A->B->B))) s',SND M))
                   (act,act) (\x:B. x) /\
               group_module_homomorphism r (subgroup_generated G H)
                 ((subgroup_generated (FST(M:B group#(A->B->B))) s',SND M),
                  ring_module r) (act,actp) (l:B->A)`
    ASSUME_TAC THENL
     [X_GEN_TAC `H:K->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_submodule r (subgroup_generated G H) (M:B group#(A->B->B))
          (act:K->B->B) s /\
        group_submodule r (subgroup_generated G H) M act s'`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(H:K->bool) SUBSET S` THEN
        UNDISCH_TAC
         `group_submodule r (subgroup_generated G S) (M:B group#(A->B->B))
            (act:K->B->B) s` THEN
        UNDISCH_TAC
         `group_submodule r (subgroup_generated G S) (M:B group#(A->B->B))
            (act:K->B->B) s'` THEN
        ASM_SIMP_TAC[group_submodule; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `discrete_group_module r (subgroup_generated G H) (subtopology top H)
          (M:B group#(A->B->B)) (act:K->B->B)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP;
                   DISCRETE_GROUP_MODULE_SUBGROUP;
                   DISCRETE_GROUP_MODULE_GROUP_SUBMODULE] THEN
      SUBGOAL_THEN
       `subgroup_generated G (H:K->bool) =
        subgroup_generated (subgroup_generated G S) H`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`W:K->bool`; `y:((num->K)->B)->bool`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `W:K->bool` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_imp bod &&
            fst(dest_const(fst(strip_comb(lhand(rand bod))))) =
            "profinite_group"
        with Failure _ -> false)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC
     `ly = group_continuous_cohomology_map (subgroup_generated G W)
             (subtopology top W) (ring_module r) (actp:K->A->A) 2 (l:B->A)
             (y:((num->K)->B)->bool)` THEN
    SUBGOAL_THEN
     `ly IN group_carrier(FST(group_continuous_cohomology
              (subgroup_generated G W) (subtopology top W) (ring_module r)
              (actp:K->A->A) 2))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (W:K->bool)`;
                     `subtopology (top:K topology) W`;
                     `(subgroup_generated (FST(M:B group#(A->B->B))) s',SND M)`;
                     `act:K->B->B`; `ring_module(r:A ring)`; `actp:K->A->A`;
                     `l:B->A`; `2`] GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `y:((num->K)->B)->bool` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`W:K->bool`; `ly:((num->K)->A)->bool`] o
      check (fun th ->
        try snd(dest_var(el 1 (fst(strip_forall(concl th))))) =
            `:((num->K)->A)->bool`
        with Failure _ -> false)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(W:K->bool) SUBSET S` THEN
      FIRST_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_var(fst(dest_forall(concl th)))) = "g" &&
            can (find_term ((=) `actp:K->A->A`)) (concl th)
        with Failure _ -> false)) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `U1:K->bool` STRIP_ASSUME_TAC)] THEN
    levf `U1:K->bool` THEN
    inter_tac `W:K->bool` `U1:K->bool` THEN
    sub_tac `(W INTER U1:K->bool) SUBSET W /\ (W INTER U1:K->bool) SUBSET S`
      [`(W:K->bool) SUBSET S`] THEN
    FIRST_ASSUM(MP_TAC o SPEC `W INTER U1:K->bool` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_imp bod &&
            fst(dest_const(fst(strip_comb(lhand(rand bod))))) =
            "profinite_group"
        with Failure _ -> false)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    nest_tac `W:K->bool` `W INTER U1:K->bool` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) s',SND M)`;
                   `act:K->B->B`; `ring_module(r:A ring)`; `actp:K->A->A`;
                   `l:B->A`; `W:K->bool`; `W INTER U1:K->bool`; `2`;
                   `y:((num->K)->B)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP_GEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    ABBREV_TAC
     `y1 = group_continuous_restriction (subgroup_generated G W)
             (subtopology top W) (W INTER U1)
               (subgroup_generated (FST(M:B group#(A->B->B))) s',SND M)
               (act:K->B->B) 2
             (y:((num->K)->B)->bool)` THEN
    SUBGOAL_THEN
     `y1 IN group_carrier(FST(group_continuous_cohomology
              (subgroup_generated G (W INTER U1)) (subtopology top (W INTER U1))
              (subgroup_generated (FST(M:B group#(A->B->B))) s',SND M)
                (act:K->B->B) 2))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (W:K->bool)`;
                     `subtopology (top:K topology) W`;
                     `(subgroup_generated (FST(M:B group#(A->B->B))) s',SND M)`;
                     `act:K->B->B`; `W INTER U1:K->bool`; `2`]
        GROUP_CONTINUOUS_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `y:((num->K)->B)->bool` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (W INTER U1:K->bool)`;
                   `subtopology (top:K topology) (W INTER U1)`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
                   `act:K->B->B`; `(subgroup_generated
                                    (FST(M:B group#(A->B->B))) s',SND M)`;
                   `act:K->B->B`;
                   `ring_module(r:A ring)`; `actp:K->A->A`; `\x:B. x`;
                   `l:B->A`; `2`]
      GROUP_CONTINUOUS_COHOMOLOGY_EXACTNESS_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
    DISCH_THEN(MP_TAC o SPEC `y1:((num->K)->B)->bool` o
      REWRITE_RULE[group_image; group_kernel; IN_IMAGE; IN_ELIM_THM] o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y2:((num->K)->B)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`W INTER U1:K->bool`;
                                  `y2:((num->K)->B)->bool`] o
      check (fun th ->
        try snd(dest_var(el 1 (fst(strip_forall(concl th))))) =
            `:((num->K)->B)->bool`
        with Failure _ -> false)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `U2:K->bool` STRIP_ASSUME_TAC)] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`U1:K->bool`; `U2:K->bool`] o
      check (fun th ->
        try map (snd o dest_var) (fst(strip_forall(concl th))) =
            [`:K->bool`; `:K->bool`]
        with Failure _ -> false)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `U3:K->bool` STRIP_ASSUME_TAC)] THEN
    levf `U2:K->bool` THEN levf `U3:K->bool` THEN
    inter_tac `W:K->bool` `U3:K->bool` THEN
    inter_tac `W INTER U1:K->bool` `U2:K->bool` THEN
    sub_tac
     `(W INTER U3:K->bool) SUBSET W INTER U1 /\
      (W INTER U3:K->bool) SUBSET (W INTER U1) INTER U2 /\
      (W INTER U3:K->bool) SUBSET S /\
      ((W INTER U1) INTER U2:K->bool) SUBSET W INTER U1 /\
      ((W INTER U1) INTER U2:K->bool) SUBSET S`
     [`(W:K->bool) SUBSET S`; `(U3:K->bool) SUBSET U1 INTER U2`] THEN
    FIRST_ASSUM(MP_TAC o SPEC `W INTER U3:K->bool` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_imp bod &&
            fst(dest_const(fst(strip_comb(lhand(rand bod))))) =
            "profinite_group"
        with Failure _ -> false)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `(W INTER U1) INTER U2:K->bool` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_imp bod &&
            fst(dest_const(fst(strip_comb(lhand(rand bod))))) =
            "profinite_group"
        with Failure _ -> false)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    nest_tac `W INTER U1:K->bool` `W INTER U3:K->bool` THEN
    nest_tac `(W INTER U1) INTER U2:K->bool` `W INTER U3:K->bool` THEN
    EXISTS_TAC `U3:K->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) s',SND M)`;
                   `act:K->B->B`; `W:K->bool`; `W INTER U1:K->bool`;
                   `W INTER U3:K->bool`; `2`; `y:((num->K)->B)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_TRANS_GEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
                   `act:K->B->B`; `(subgroup_generated
                                    (FST(M:B group#(A->B->B))) s',SND M)`;
                   `act:K->B->B`; `\x:B. x`;
                   `W INTER U1:K->bool`; `W INTER U3:K->bool`; `2`;
                   `y2:((num->K)->B)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_COHOMOLOGY_MAP_GEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
                   `act:K->B->B`; `W INTER U1:K->bool`;
                   `(W INTER U1) INTER U2:K->bool`; `W INTER U3:K->bool`; `2`;
                   `y2:((num->K)->B)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_TRANS_GEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `subgroup_generated G ((W INTER U1) INTER U2:K->bool)`;
                   `subtopology (top:K topology) ((W INTER U1) INTER U2)`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
                   `act:K->B->B`; `W INTER U3:K->bool`; `2`]
      GROUP_CONTINUOUS_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (W INTER U3:K->bool)`;
                   `subtopology (top:K topology) (W INTER U3)`;
                   `(subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)`;
                   `act:K->B->B`; `(subgroup_generated
                                    (FST(M:B group#(A->B->B))) s',SND M)`;
                   `act:K->B->B`; `\x:B. x`; `2`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k s. group_submodule r (subgroup_generated G S) (M:B group#(A->B->B))
            (act:K->B->B) s /\
          CARD(group_carrier(FST M)) - CARD s = k /\
          (!(W:K->bool) (y:((num->K)->B)->bool).
           W subgroup_of G /\ open_in top W /\ W SUBSET S /\
           y IN group_carrier(FST(group_continuous_cohomology
                  (subgroup_generated G W) (subtopology top W)
                    (subgroup_generated (FST(M:B group#(A->B->B))) s,SND M)
                  (act:K->B->B) 2))
           ==> ?U. lev U /\
                   group_continuous_restriction (subgroup_generated G W)
                     (subtopology top W) (W INTER U)
                       (subgroup_generated (FST(M:B group#(A->B->B))) s,
                        SND M) act 2 y =
                   group_id(FST(group_continuous_cohomology
                     (subgroup_generated G (W INTER U))
                     (subtopology top (W INTER U))
                       (subgroup_generated (FST(M:B group#(A->B->B))) s,
                        SND M) act 2)))
          ==> (!(W:K->bool) (y:((num->K)->B)->bool).
           W subgroup_of G /\ open_in top W /\ W SUBSET S /\
           y IN group_carrier(FST(group_continuous_cohomology
                  (subgroup_generated G W) (subtopology top W)
                    (subgroup_generated (FST(M:B group#(A->B->B)))
                     (group_carrier(FST M)),SND M)
                  (act:K->B->B) 2))
           ==> ?U. lev U /\
                   group_continuous_restriction (subgroup_generated G W)
                     (subtopology top W) (W INTER U)
                       (subgroup_generated (FST(M:B group#(A->B->B)))
                        (group_carrier(FST M)),SND M) act 2 y =
                   group_id(FST(group_continuous_cohomology
                     (subgroup_generated G (W INTER U))
                     (subtopology top (W INTER U))
                       (subgroup_generated (FST(M:B group#(A->B->B)))
                        (group_carrier(FST M)),SND M) act 2)))`
  MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `s = group_carrier(FST(M:B group#(A->B->B)))` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `actp:K->A->A`;
                   `nn:K->bool`; `p:num`; `s:B->bool`]
      GROUP_SUBMODULE_PGROUP_LINE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (X_CHOOSE_THEN `l:B->A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `s SUBSET group_carrier(FST(M:B group#(A->B->B))) /\
      t SUBSET group_carrier(FST M)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      MATCH_MP_TAC GROUP_SUBMODULE_IMP_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `subgroup_generated G (S:K->bool)`; `act:K->B->B`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(s:B->bool) /\ FINITE(t:B->bool)` STRIP_ASSUME_TAC
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `CARD(group_carrier(FST(M:B group#(A->B->B)))) - CARD(t:B->bool)` o
      check (fun th -> try rand(fst(dest_imp(snd(dest_forall(concl th))))) =
                           `k:num` with Failure _ -> false)) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `CARD(s:B->bool) < CARD(t:B->bool) /\
        CARD t <= CARD(group_carrier(FST(M:B group#(A->B->B))))`
      MP_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC CARD_PSUBSET; MATCH_MP_TAC CARD_SUBSET]
        THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `CARD(group_carrier(FST(M:B group#(A->B->B)))) -
        CARD(s:B->bool) = k` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`s:B->bool`; `l:B->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule r (subgroup_generated G S) (M:B group#(A->B->B))
      (act:K->B->B) {group_id(FST M)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule; IN_SING] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
        check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
      SIMP_TAC[PAIR];
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o
        check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      SUBGOAL_THEN `(S:K->bool) SUBSET group_carrier G` MP_TAC THENL
       [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`CARD(group_carrier(FST(M:B group#(A->B->B)))) -
     CARD{group_id(FST(M:B group#(A->B->B)))}`;
    `{group_id(FST(M:B group#(A->B->B)))}`]) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`W:K->bool`; `y:((num->K)->B)->bool`] THEN
    STRIP_TAC THEN
    EXISTS_TAC `U0:K->bool` THEN ASM_REWRITE_TAC[] THEN
    levf `U0:K->bool` THEN inter_tac `W:K->bool` `U0:K->bool` THEN
    sub_tac `(W INTER U0:K->bool) SUBSET W` [] THEN
    nest_tac `W:K->bool` `W INTER U0:K->bool` THEN
    SUBGOAL_THEN
     `group_submodule r (subgroup_generated G W) (M:B group#(A->B->B))
        (act:K->B->B) {group_id(FST M)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_submodule; IN_SING] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                       `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
          check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
        SIMP_TAC[PAIR];
        FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o
          check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        SUBGOAL_THEN `(W:K->bool) SUBSET group_carrier G` MP_TAC THENL
         [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
        REWRITE_TAC[SUBSET] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `discrete_group_module r (subgroup_generated G W) (subtopology top W)
        (subgroup_generated (FST(M:B group#(A->B->B))) {group_id(FST M)},SND M)
          (act:K->B->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_GROUP_SUBMODULE THEN
      ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (W:K->bool)`;
                   `subtopology (top:K topology) W`;
                   `(subgroup_generated (FST(M:B group#(A->B->B)))
                     {group_id(FST M)},SND M)`; `act:K->B->B`; `2`]
      TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_MODULE) THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP;
                 TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL; FST;
                 SUBSET_REFL] THEN
    REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `y = group_id(FST(group_continuous_cohomology (subgroup_generated G W)
            (subtopology top W)
              (subgroup_generated (FST(M:B group#(A->B->B))) {group_id(FST M)},
               SND M) (act:K->B->B) 2))`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `y IN group_carrier(FST(group_continuous_cohomology
          (subgroup_generated G W) (subtopology top W)
          (subgroup_generated (FST(M:B group#(A->B->B))) {group_id(FST M)},
           SND M) (act:K->B->B) 2))` THEN
      ASM_REWRITE_TAC[IN_SING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (W:K->bool)`;
                   `subtopology (top:K topology) W`;
                   `(subgroup_generated (FST(M:B group#(A->B->B)))
                     {group_id(FST M)},SND M)`; `act:K->B->B`;
                   `W INTER U0:K->bool`; `2`]
      GROUP_CONTINUOUS_RESTRICTION) THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`S:K->bool`;
    `group_continuous_restriction G top S (M:B group#(A->B->B))
       (act:K->B->B) 2 x`] o
    check (fun th ->
      try snd(dest_var(el 1 (fst(strip_forall(concl th))))) =
          `:((num->K)->B)->bool`
      with Failure _ -> false)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `S:K->bool`; `2`]
      GROUP_CONTINUOUS_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `U:K->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `U:K->bool` THEN ASM_REWRITE_TAC[] THEN
  levf `U:K->bool` THEN inter_tac `S:K->bool` `U:K->bool` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> lhand(concl th) = `U:K->bool`)) THEN
  sub_tac `(S INTER U:K->bool) SUBSET S /\ (S INTER U:K->bool) SUBSET U` [] THEN
  nest_tac `S:K->bool` `S INTER U:K->bool` THEN
  nest_tac `U:K->bool` `S INTER U:K->bool` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `S:K->bool`;
                 `S INTER U:K->bool`; `2`; `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_RESTRICTION_TRANS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`;
                 `S INTER U:K->bool`; `2`; `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_RESTRICTION_TRANS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `subtopology (top:K topology) U`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `S INTER U:K->bool`; `2`]
    GROUP_CONTINUOUS_RESTRICTION_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP;
                 DISCRETE_GROUP_MODULE_SUBGROUP] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o SPEC `S INTER U:K->bool` o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [profinite_group] o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "profinite_group" &&
            rand(concl th) = `top:K topology`
        with Failure _ -> false)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_INTER] THEN CONJ_TAC THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `N:K->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`G:K group`; `S:K->bool`; `U:K->bool`; `N:K->bool`]
      CARD_LEFT_COSETS_INTER_NORMAL_DIVIDES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(N:K->bool) SUBSET S INTER U` THEN SET_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(N:K->bool) SUBSET S INTER U` THEN SET_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
        check (fun th -> lhand(concl th) = `N:K->bool`)) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      REWRITE_TAC[GSYM group_cosets] THEN
      MATCH_MP_TAC PROFINITE_GROUP_FINITE_INDEX THEN
      EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[left_coset; group_setmul; CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[GSYM group_setmul; GSYM left_coset] THEN
    UNDISCH_TAC
     `~(p divides CARD {left_coset G g (S:K->bool) |g| g IN group_carrier G})`
    THEN MESON_TAC[DIVIDES_TRANS];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_KERNEL_GEN] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `2`]
    GROUP_CONTINUOUS_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CONTINUOUS_COHOMOLOGY_2_RIGHT_EXACT_LEVELS = prove
 (`!r G (top:K topology) (actp:K->A->A) p z lev (X:B group#(A->B->B))
    (actx:K->B->B) (Y:C group#(A->C->C)) (acty:K->C->C) f.
        field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
        profinite_group G top /\
        discrete_group_module r G top (ring_module r) actp /\
        z IN group_carrier G /\
        (!U. lev U
             ==> U normal_subgroup_of G /\ open_in top U /\
                 !g. g IN group_carrier G
                     ==> ?k w. w IN U /\ g = group_mul G (group_pow G z k) w) /\
        (?U0. lev U0) /\
        (!U V. lev U /\ lev V ==> ?W. lev W /\ W SUBSET U INTER V) /\
        (!U. lev U
             ==> ?V n d m. lev V /\ V SUBSET U /\ ~(n = 0) /\
                           group_pow G z n IN V /\
                           (!i. 0 < i /\ i < n ==> ~(group_pow G z i IN V)) /\
                           group_pow G z d IN U /\ n = d * m /\
                           ring_of_num r m = ring_0 r) /\
        (!W y. W subgroup_of G /\ open_in top W /\
               (!g a. g IN W /\ a IN ring_carrier r ==> actp g a = a) /\
               y IN group_carrier(FST(group_continuous_cohomology
                      (subgroup_generated G W) (subtopology top W)
                      (ring_module r) actp 2))
               ==> ?U. lev U /\
                       group_continuous_restriction (subgroup_generated G W)
                         (subtopology top W) (W INTER U) (ring_module r) actp 2
                         y =
                       group_id(FST(group_continuous_cohomology
                         (subgroup_generated G (W INTER U))
                         (subtopology top (W INTER U)) (ring_module r) actp
                         2))) /\
        discrete_group_module r G top X actx /\
        discrete_group_module r G top Y acty /\
        FINITE(group_carrier(FST X)) /\
        group_module_homomorphism r G (X,Y) (actx,acty) f /\
        IMAGE f (group_carrier(FST X)) = group_carrier(FST Y)
        ==> IMAGE (group_continuous_cohomology_map G top Y acty 2 f)
                  (group_carrier(FST(group_continuous_cohomology G top
                                       X actx 2))) =
            group_carrier(FST(group_continuous_cohomology G top Y acty 2))`,
  let islev th =
    try let v,bod = dest_forall(concl th) in
        is_imp bod && rator(lhand bod) = `lev:(K->bool)->bool` &&
        is_conj(rand bod)
    with Failure _ -> false in
  let levf u =
    FIRST_ASSUM(MP_TAC o SPEC u o check islev) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  let nest_tac h u =
    SUBGOAL_THEN (subst [h,`HH:K->bool`; u,`UU:K->bool`]
     `subgroup_generated (subgroup_generated G HH) UU =
      subgroup_generated G (UU:K->bool) /\
      subtopology (subtopology top HH) UU = subtopology (top:K topology) UU /\
      UU subgroup_of subgroup_generated G HH /\
      open_in (subtopology top HH) UU`) STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBTOPOLOGY_SUBTOPOLOGY] THEN AP_TERM_TAC THEN
        MATCH_MP_TAC(SET_RULE `(u:K->bool) SUBSET h ==> h INTER u = u`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                     CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC u THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(SET_RULE `(u:K->bool) SUBSET h ==> u = u INTER h`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] in
  let inter_tac a b =
    SUBGOAL_THEN (subst [a,`AA:K->bool`; b,`BB:K->bool`]
     `(AA INTER BB) subgroup_of G /\ open_in (top:K topology) (AA INTER BB)`)
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_INTER; OPEN_IN_INTER;
                   NORMAL_SUBGROUP_IMP_SUBGROUP];
      ALL_TAC] in
  let sub_tac tm ths =
    SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun t -> UNDISCH_TAC t) ths THEN SET_TAC[]; ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `X:B group#(A->B->B)`; `actx:K->B->B`; `Y:C group#(A->C->C)`;
                 `acty:K->C->C`; `f:B->C`]
    DISCRETE_GROUP_MODULE_KERNEL_SEQUENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  ABBREV_TAC
   `KX = (subgroup_generated (FST(X:B group#(A->B->B)))
          (group_kernel (FST X,FST(Y:C group#(A->C->C))) f),SND X)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(KX:B group#(A->B->B)))) /\
    FINITE(group_carrier(FST(Y:C group#(A->C->C))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "KX" THEN REWRITE_TAC[FST] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(X:B group#(A->B->B)))` THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `KX:B group#(A->B->B)`; `actx:K->B->B`; `X:B group#(A->B->B)`;
                 `actx:K->B->B`; `Y:C group#(A->C->C)`; `acty:K->C->C`;
                 `\x:B. x`; `f:B->C`; `z:K`; `lev:(K->bool)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_2_CYCLIC_LEVELS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K)->C)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_2_LEVEL_KILL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `actp:K->A->A`; `p:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check islev) THEN MESON_TAC[];
      EXISTS_TAC `U0:K->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`U:K->bool`; `y:((num->K)->B)->bool`] THEN STRIP_TAC THEN
  levf `U:K->bool` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> lhand(concl th) = `U:K->bool`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `subtopology (top:K topology) U`; `actp:K->A->A`; `p:num`;
                 `\V:K->bool. lev V /\ V SUBSET U`; `KX:B group#(A->B->B)`;
                 `actx:K->B->B`; `y:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_2_LEVEL_KILL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP;
                 DISCRETE_GROUP_MODULE_SUBGROUP] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `V:K->bool` THEN STRIP_TAC THEN levf `V:K->bool` THEN
      ASM_SIMP_TAC[NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED] THEN
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC `V:K->bool` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `(u:K->bool) SUBSET h ==> u = u INTER h`) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o SPEC `U:K->bool` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_imp bod && rator(lhand bod) = `lev:(K->bool)->bool` &&
            is_exists(rand bod)
        with Failure _ -> false)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
      MAP_EVERY X_GEN_TAC [`V1:K->bool`; `V2:K->bool`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`V1:K->bool`; `V2:K->bool`] o
        check (fun th ->
          try map (snd o dest_var) (fst(strip_forall(concl th))) =
              [`:K->bool`; `:K->bool`]
          with Failure _ -> false)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `W0:K->bool` STRIP_ASSUME_TAC)] THEN
      EXISTS_TAC `W0:K->bool` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(W0:K->bool) SUBSET V1 INTER V2`; `(V1:K->bool) SUBSET U`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`W:K->bool`; `z1:((num->K)->A)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(W:K->bool) subgroup_of G /\ W SUBSET U /\ open_in top W`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(W:K->bool) subgroup_of subgroup_generated G U` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `open_in (subtopology top U) (W:K->bool)` THEN
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:K->bool` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[OPEN_IN_INTER];
      ALL_TAC] THEN
    nest_tac `U:K->bool` `W:K->bool` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "IN" &&
          lhand(concl th) = `z1:((num->K)->A)->bool`
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`W:K->bool`; `z1:((num->K)->A)->bool`] o
      check (fun th ->
        try snd(dest_var(el 1 (fst(strip_forall(concl th))))) =
            `:((num->K)->A)->bool`
        with Failure _ -> false)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `U1:K->bool` STRIP_ASSUME_TAC)] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`U1:K->bool`; `U:K->bool`] o
      check (fun th ->
        try map (snd o dest_var) (fst(strip_forall(concl th))) =
            [`:K->bool`; `:K->bool`]
        with Failure _ -> false)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `W0:K->bool` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `W0:K->bool` THEN
    levf `U1:K->bool` THEN levf `W0:K->bool` THEN
    inter_tac `W:K->bool` `U1:K->bool` THEN
    inter_tac `W:K->bool` `W0:K->bool` THEN
    sub_tac
     `(W0:K->bool) SUBSET U /\ (W INTER W0:K->bool) SUBSET W INTER U1 /\
      (W INTER U1:K->bool) SUBSET W /\ (W INTER W0:K->bool) SUBSET W /\
      (W INTER W0:K->bool) SUBSET U`
     [`(W0:K->bool) SUBSET U1 INTER U`; `(W:K->bool) SUBSET U`] THEN
    nest_tac `U:K->bool` `W INTER W0:K->bool` THEN
    nest_tac `W INTER U1:K->bool` `W INTER W0:K->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `ring_module(r:A ring)`; `actp:K->A->A`; `W:K->bool`;
                   `W INTER U1:K->bool`; `W INTER W0:K->bool`; `2`;
                   `z1:((num->K)->A)->bool`]
      GROUP_CONTINUOUS_RESTRICTION_TRANS_GEN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_SUBGROUP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `subgroup_generated G (W INTER U1:K->bool)`;
                   `subtopology (top:K topology) (W INTER U1)`;
                   `ring_module(r:A ring)`; `actp:K->A->A`;
                   `W INTER W0:K->bool`; `2`]
      GROUP_CONTINUOUS_RESTRICTION) THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP;
                 DISCRETE_GROUP_MODULE_SUBGROUP] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:K->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `V:K->bool` THEN ASM_REWRITE_TAC[] THEN
  levf `V:K->bool` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> lhand(concl th) = `V:K->bool`)) THEN
  nest_tac `U:K->bool` `V:K->bool` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
        "group_continuous_restriction" &&
        rand(concl th) <> `x:bool`
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[]);;
