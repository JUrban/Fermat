(* ========================================================================= *)
(* GR-ORTH of gsreciprocity.ml and GR-TAIL of gstail.ml restated in the Sha  *)
(* setting: a Qbar qb of characteristic 0, a finite set W of places (0 the   *)
(* real place, p IN W), SI the primes (q) for q IN W other than 0, Gv q the  *)
(* decomposition group of a valuation (V q,Mv q) over q with the subspace    *)
(* Krull topology, Gv 0 = <ccj> discrete, iv v the restriction to Q_S; k a   *)
(* finite field of characteristic p odd, M a finite discrete k[G_S]-module   *)
(* and Ms its dual under poitou_tate_gw_q's twisted action. No local data    *)
(* are given: they are chosen here.                                          *)
(*                                                                           *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DATA_EXISTS: GR-TAIL's local data   *)
(* at the places of W exist: an algebraic closure c q of Q_q, an embedding   *)
(* j q of qb into c q with place V q                                         *)
(* (VALUATION_LIES_OVER_PADIC_EMBEDDING_EXISTS), a root of unity rt of       *)
(* order p, and lgm q, invf q with invf q normalized by the local invariant  *)
(* (PADIC_CYCLOTOMIC_TWIST_INVARIANT_EXISTS).                                *)
(*                                                                           *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL_DIMENSION and _DUAL:     *)
(* identity (II) of POITOU_TATE_GW_Q_FROM_DIMENSIONS (poitoutate.ml) for M,  *)
(* h^0(G_S,Ms) + dim im(H^2(G_S,M) -> P^2(M)) = dim P^2(M), and for Ms with  *)
(* h^0(G_S,M), together with the forms nsum h^2_v + s^2 = h^2 + h^0 (Sha^2   *)
(* as the classes restricting to 0 at every v IN W). From GR-TAIL            *)
(* (gstail.ml, exactness at P^2 and F6 onto) and rank-nullity; P^2 is finite *)
(* by local duality at degree 2 (LOCAL_DUALITY_THETA) and the order-two real *)
(* place, H^2(G_S,M) by gseuler.ml; for Ms, the twisted double dual of M is  *)
(* M (contduality.ml's DUAL_TWIST_DUAL_MODULE_EVAL).                         *)
(*                                                                           *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_DIMENSION: local duality in *)
(* dimension form at the primes v of W, h^0_v(M) = h^2_v(Ms) and h^2_v(M) =  *)
(* h^0_v(Ms): gslocal's QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY at degrees 0  *)
(* and 2 with the data of GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DATA_EXISTS, *)
(* for M and for Ms.                                                         *)
(*                                                                           *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_PAIRING: under local finiteness of *)
(* H^1 at the places (a hypothesis; gslocalization.ml's                      *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_EULER_CHARACTERISTIC_DUAL_TWIST     *)
(* proves it), there are local pairings pa v and a global th with all the    *)
(* hypotheses of PERFECT_PAIRING_SELMER_COUNT (poitoutate.ml) except those   *)
(* on L and Ls: pa q is the local duality isomorphism H^1(Gv q,M) ~ dual     *)
(* H^1(Gv q,Ms) (gslocal's QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY at degree  *)
(* 1), pa 0 the zero map (H^1 of <ccj> vanishes), th the sum of the pa v on  *)
(* the products (PRODUCT_MODULE_PERFECT_PAIRING), and the images of the      *)
(* global H^1 are orthogonal (GR-ORTH at degree 1, gsreciprocity.ml).        *)
(*                                                                           *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_COUNT_EXTREME: identity (I) of     *)
(* POITOU_TATE_GW_Q_FROM_DIMENSIONS for the extreme families (L v, Ls v) =   *)
(* (0, all) or (all, 0), is in FLT/gsm4.ml, behind                           *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SHA_DIMENSION_EQUALITIES.                 *)
(*                                                                           *)
(* Section 1 holds the generic lemmas these use: isomorphisms onto a dual    *)
(* (MODULE_ISOMORPHISM_DUAL_RIGHT_KERNEL, MODULE_ISOMORPHISM_DUAL_TRIVIAL,   *)
(* MODULE_ISOMORPHISM_DUAL_DIMENSION), products of perfect pairings          *)
(* (PRODUCT_MODULE_PERFECT_PAIRING) and the vanishing of the higher          *)
(* cohomology at the real place                                              *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO).                          *)
(*                                                                           *)
(* Needs, one cited theorem per edge: gstail.ml (GR-TAIL), gsreciprocity.ml  *)
(* (GR-ORTH), gslocalization.ml (VALUATION_LIES_OVER_PADIC_EMBEDDING_EXISTS, *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS and                    *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST), gseuler.ml          *)
(* (FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) and poitoutate.ml     *)
(* (PERFECT_PAIRING_SELMER_COUNT). No constants.                             *)
(* ========================================================================= *)

needs "FLT/gstail.ml";;
needs "FLT/gsreciprocity.ml";;
needs "FLT/gslocalization.ml";;
needs "FLT/gseuler.ml";;
needs "FLT/poitoutate.ml";;

(* ========================================================================= *)
(* 1. Generic lemmas: duals, products of pairings, the real place.           *)
(* ========================================================================= *)

(* If pa is an isomorphism of X onto the dual of a finitely generated Y over *)
(* a field and every pa x kills y, then y = 0: a nonzero y has a functional  *)
(* with value 1 (MODULE_FUNCTIONAL_NONZERO), and it is some pa x.            *)

let MODULE_ISOMORPHISM_DUAL_RIGHT_KERNEL = prove
 (`!k (X:B group#(K->B->B)) (Y:C group#(K->C->C)) pa y.
        field k /\ module k Y /\ finitely_generated_module k Y /\
        module_isomorphism k (X,dual_module k Y) pa /\
        y IN group_carrier(FST Y) /\
        (!x. x IN group_carrier(FST X) ==> pa x y = ring_0 k)
        ==> y = group_id(FST Y)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `Y:C group#(K->C->C)`; `y:C`]
    MODULE_FUNCTIONAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:C->K` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
    `RESTRICTION (group_carrier(FST(Y:C group#(K->C->C)))) (m:C->K)`) THEN
  MP_TAC(ISPECL [`k:K ring`; `Y:C group#(K->C->C)`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
               MODULE_HOMOMORPHISM_RESTRICTION_GEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

(* Between trivial modules, the zero map into the dual is an isomorphism     *)
(* (the dual of a trivial module is trivial; GROUP_ISOMORPHISM_TRIVIAL).     *)

let MODULE_ISOMORPHISM_DUAL_TRIVIAL = prove
 (`!k (X:B group#(K->B->B)) (Y:C group#(K->C->C)).
        module k Y /\ trivial_group(FST X) /\ trivial_group(FST Y)
        ==> module_isomorphism k (X,dual_module k Y)
              (\x. group_id(FST(dual_module k Y)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM_TRIVIAL] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ZERO; MODULE_DUAL_MODULE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DUAL_MODULE) THEN
  REWRITE_TAC[trivial_group] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `f:C->K` THEN EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(Y:C group#(K->C->C)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    UNDISCH_TAC `trivial_group(FST(Y:C group#(K->C->C)))` THEN
    REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING; RESTRICTION] THEN X_GEN_TAC `y:C` THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION_GEN] THEN
    MP_TAC(ISPECL [`k:K ring`; `Y:C group#(K->C->C)`; `ring_module(k:K ring)`]
      MODULE_HOMOMORPHISM_ZERO) THEN
    REWRITE_TAC[MODULE_RING_MODULE; ring_module; FST; RING_ADDITIVE_GROUP]]);;

(* Local perfect pairings give a perfect pairing of the products: if each pa *)
(* v is an isomorphism of X v onto the dual of Y v (finitely generated, over *)
(* a field, v in a finite W), then y |-> (x |-> sum_v pa v (x v) (y v)) is   *)
(* an injective homomorphism of the product of the Y v into the dual of the  *)
(* product of the X v, and the two products have the same dimension. These   *)
(* are the pairing hypotheses of PERFECT_PAIRING_SELMER_COUNT                *)
(* (poitoutate.ml).                                                          *)

let PRODUCT_MODULE_PERFECT_PAIRING = prove
 (`!k (W:I->bool) (X:I->B group#(K->B->B)) (Y:I->C group#(K->C->C)) pa.
     field k /\ FINITE W /\
     (!v. v IN W
          ==> module k (X v) /\ module k (Y v) /\
              finitely_generated_module k (X v) /\
              finitely_generated_module k (Y v) /\
              module_isomorphism k (X v,dual_module k (Y v)) (pa v))
     ==> module_homomorphism k
           (product_module W Y,dual_module k (product_module W X))
           (\y. RESTRICTION (group_carrier(FST(product_module W X)))
                  (\x. ring_sum k W (\v. pa v (x v) (y v)))) /\
         (!y. y IN group_carrier(FST(product_module W Y)) /\
              RESTRICTION (group_carrier(FST(product_module W X)))
                (\x. ring_sum k W (\v. pa v (x v) (y v))) =
              group_id(FST(dual_module k (product_module W X)))
              ==> y = group_id(FST(product_module W Y))) /\
         module_dimension k (product_module W Y) =
         module_dimension k (product_module W X)`,
  let vl_has_head c th =
    try fst(dest_const(fst(strip_comb(concl th)))) = c with Failure _ -> false
      in
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hv")))) THEN
  (SUBGOAL_THEN
   `!v a. v IN W /\ a IN group_carrier(FST((X:I->B group#(K->B->B)) v))
          ==> module_homomorphism k ((Y:I->C group#(K->C->C)) v,ring_module k)
                ((pa:I->B->C->K) v a) /\
              pa v a IN EXTENSIONAL (group_carrier(FST(Y v)))`
  (LABEL_TAC "fun1") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "hv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:I) IN W`) o SPEC
      `v:I`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:B` o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `(Y:I->C group#(K->C->C)) v`] DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v b. v IN W /\ b IN group_carrier(FST((Y:I->C group#(K->C->C)) v))
          ==> module_homomorphism k ((X:I->B group#(K->B->B)) v,ring_module k)
                (\a. (pa:I->B->C->K) v a b)`
  (LABEL_TAC "fun2") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "hv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:I) IN W`) o SPEC
      `v:I`) THEN
    SUBGOAL_THEN
     `(\a. (pa:I->B->C->K) v a b) = (\f. f b) o pa v`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `dual_module k ((Y:I->C group#(K->C->C)) v)` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_HOMOMORPHISM_DUAL_EVAL];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `module k (product_module W (X:I->B group#(K->B->B))) /\
    module k (product_module W (Y:I->C group#(K->C->C)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    USE_THEN "hv" (MP_TAC o C MP (ASSUME `(v:I) IN W`) o SPEC `v:I`) THEN
    SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(!x v. x IN group_carrier(FST(product_module W (X:I->B group#(K->B->B)))) /\
           v IN W ==> x v IN group_carrier(FST(X v))) /\
    (!y v. y IN group_carrier(FST(product_module W (Y:I->C group#(K->C->C)))) /\
           v IN W ==> y v IN group_carrier(FST(Y v)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[product_module; PRODUCT_GROUP; FST; cartesian_product;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC]) THEN
  (MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `product_module W (Y:I->C group#(K->C->C))`;
                   `product_module W (X:I->B group#(K->B->B))`;
                   `\(y:I->C) (x:I->B). ring_sum k W
                      (\v. (pa:I->B->C->K) v (x v) (y v))`]
      MODULE_HOMOMORPHISM_INTO_DUAL_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:I->C` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RING_SUM_FUNCTIONALS THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `product_module W (X:I->B group#(K->B->B))`;
                     `(X:I->B group#(K->B->B)) v`; `ring_module (k:K ring)`;
                     `\x:I->B. x v`;
                     `\a. (pa:I->B->C->K) v a ((y:I->C) v)`]
        MODULE_HOMOMORPHISM_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
      USE_THEN "fun2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:I->B` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RING_SUM_FUNCTIONALS THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `product_module W (Y:I->C group#(K->C->C))`;
                     `(Y:I->C group#(K->C->C)) v`; `ring_module (k:K ring)`;
                     `\y:I->C. y v`;
                     `(pa:I->B->C->K) v ((x:I->B) v)`]
        MODULE_HOMOMORPHISM_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
      USE_THEN "fun1" (MP_TAC o SPECL [`v:I`; `(x:I->B) v`]) THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC]) THEN
  (CONJ_TAC THENL
   [X_GEN_TAC `y:I->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. w IN W ==> (y:I->C) w = group_id(FST((Y:I->C group#(K->C->C)) w))`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:I` THEN DISCH_TAC THEN
      USE_THEN "hv" (STRIP_ASSUME_TAC o C MP (ASSUME `(w:I) IN W`) o
        SPEC `w:I`) THEN
      MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_RIGHT_KERNEL THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `(X:I->B group#(K->B->B)) w`;
                            `(pa:I->B->C->K) w`] THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION W (\v. if v = w then (a:B)
                           else group_id(FST((X:I->B group#(K->B->B)) v))) IN
        group_carrier(FST(product_module W X))`
      ASSUME_TAC THENL
       [REWRITE_TAC[product_module; PRODUCT_GROUP; FST;
                    RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        X_GEN_TAC `v:I` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM
        `RESTRICTION W (\v. if v = w then (a:B)
                            else group_id(FST((X:I->B group#(K->B->B)) v)))` o
        check (fun th -> is_eq(concl th) &&
          can (find_term (fun t -> t = `y:I->C`)) (lhs(concl th)))) THEN
      MP_TAC(ISPECL [`k:K ring`; `product_module W (X:I->B group#(K->B->B))`]
        DUAL_MODULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k W (\v. if v = w then (pa:I->B->C->K) w a ((y:I->C) w)
                          else ring_0 k)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[RING_SUM_DELTA] THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(pa:I->B->C->K) w a ((y:I->C) w) IN ring_carrier k`
          (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "fun1" (fun th -> MP_TAC(CONJUNCT1(MP
          (SPECL [`w:I`; `a:B`] th)
          (CONJ (ASSUME `(w:I) IN W`)
            (ASSUME `(a:B) IN group_carrier(FST((X:I->B group#(K->B->B))
              w))`)))))
        THEN
        DISCH_THEN(MP_TAC o SPEC `(y:I->C) w` o
          MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[ring_module; FST; RING_ADDITIVE_GROUP];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[] THEN
        USE_THEN "hv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:I) IN W`) o
          SPEC `v:I`) THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
          MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
          MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
          check (fun th -> vl_has_head "module_isomorphism" th &&
                 can (find_term (fun t -> t = `v:I`)) (concl th))) THEN
        MP_TAC(ISPECL [`k:K ring`; `(Y:I->C group#(K->C->C)) v`]
          DUAL_MODULE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
      ALL_TAC] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `W:I->bool` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(y:I->C) IN group_carrier(FST(product_module W
        (Y:I->C group#(K->C->C))))` THEN
      REWRITE_TAC[product_module; PRODUCT_GROUP; FST; cartesian_product;
                  IN_ELIM_THM] THEN SIMP_TAC[IN];
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:K ring`; `W:I->bool`; `X:I->B group#(K->B->B)`]
    MODULE_DIMENSION_PRODUCT_MODULE) THEN
  MP_TAC(ISPECL [`k:K ring`; `W:I->bool`; `Y:I->C group#(K->C->C)`]
    MODULE_DIMENSION_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p' /\ q' ==> r)
                     ==> (p ==> p') ==> (q ==> q') ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    USE_THEN "hv" (MP_TAC o C MP (ASSUME `(v:I) IN W`) o SPEC `v:I`) THEN
    SIMP_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "hv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:I) IN W`) o SPEC
    `v:I`) THEN
  MP_TAC(ISPECL [`k:K ring`; `(Y:I->C group#(K->C->C)) v`]
    MODULE_DIMENSION_DUAL_MODULE) THEN
  MP_TAC(ISPECL [`k:K ring`; `(X:I->B group#(K->B->B)) v`;
                 `dual_module k ((Y:I->C group#(K->C->C)) v)`]
    MODULE_DIMENSION_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; ISOMORPHIC_MODULE_GEN] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]]));;

(* For a group of order 2 with the discrete topology and a finite module     *)
(* over a finite field of characteristic other than 2, H^n vanishes for n >  *)
(* 0 (GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO_ODD; the order of M is a power   *)
(* of an odd prime). The triviality form of gstail.ml's                      *)
(* FINITE_GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO.                             *)

let TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO = prove
 (`!r (G:K group) top (M:B group#(A->B->B)) (act:K->B->B) n.
        group_carrier G HAS_SIZE 2 /\
        top = discrete_topology(group_carrier G) /\
        discrete_group_module r G top M act /\
        field r /\ FINITE(ring_carrier r) /\ ~(ring_char r = 2) /\
        FINITE(group_carrier(FST M)) /\ ~(n = 0)
        ==> trivial_group(FST(group_continuous_cohomology G top M act n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO_ODD THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] CARD_MODULE_DIMENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPEC `r:A ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (SUBST1_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[ODD_EXP] THEN DISJ1_TAC THEN DISJ1_TAC THEN
  SUBGOAL_THEN `prime(ring_char(r:A ring))` MP_TAC THENL
   [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_MESON_TAC[PRIME_ODD]);;

(* If X is isomorphic to the dual of a finite Y over a finite field, then X  *)
(* is finite and has the dimension of Y                                      *)
(* (MODULE_ISOMORPHISM_FINITE_DIMENSION, MODULE_DIMENSION_DUAL_MODULE).      *)

let MODULE_ISOMORPHISM_DUAL_DIMENSION = prove
 (`!r (X:B group#(A->B->B)) (Y:C group#(A->C->C)) f.
        field r /\ FINITE(ring_carrier r) /\ module r X /\ module r Y /\
        FINITE(group_carrier(FST Y)) /\
        module_isomorphism r (X,dual_module r Y) f
        ==> FINITE(group_carrier(FST X)) /\
            module_dimension r X = module_dimension r Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `X:B group#(A->B->B)`;
                 `dual_module r (Y:C group#(A->C->C))`; `f:B->C->A`]
    MODULE_ISOMORPHISM_FINITE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; FINITE_DUAL_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[MODULE_DIMENSION_DUAL_MODULE;
               FINITE_IMP_FINITELY_GENERATED_MODULE]);;

(* ========================================================================= *)
(* 2. The local data at the places of W.                                     *)
(* ========================================================================= *)

(* GR-TAIL's local data exist at the places of W: a root of unity rt of      *)
(* order p in qb (ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY); at    *)
(* each prime q in W an algebraic closure c q of Q_q and an embedding j q of *)
(* qb with place V q (VALUATION_LIES_OVER_PADIC_EMBEDDING_EXISTS); lgm q and *)
(* invf q, invf q an isomorphism normalized by the local invariant           *)
(* (PADIC_CYCLOTOMIC_TWIST_INVARIANT_EXISTS). The conjuncts are those of     *)
(* GR-TAIL, GR-ORTH and LOCAL_DUALITY_THETA.                                 *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DATA_EXISTS = prove
 (`!p (qb:A ring) (W:num->bool) (V:num->A->bool) (Mv:num->A->bool)
   (r:K ring).
     prime p /\
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     (!q. q IN W /\ ~(q = 0)
          ==> prime q /\ valuation_lies_over qb (V q,Mv q) q) /\
     field r /\ FINITE(ring_carrier r) /\ ring_char r = p
     ==> ?(c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq
          (j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num))
          rt lgm invf.
        rt IN ring_carrier qb /\ ring_order qb rt = p /\
        (!q. q IN W /\ ~(q = 0)
             ==> algebraic_extension(padic_number_field q,c q) (hq q) /\
                 algebraically_closed_field (c q) /\
                 ring_monomorphism(qb,c q) (j q) /\
                 {x | x IN ring_carrier qb /\
                      integral_element (padic_integer_ring q,c q)
                        (hq q o padic_integer_inclusion q) (j q x)} = V q /\
                 group_homomorphism
                  (FST(kummer_roots (unit_group(c q),
                     \n x. group_zpow (unit_group(c q)) x n) p),
                   ring_additive_group r) (lgm q) /\
                 lgm q (j q rt) = ring_1 r /\
                 module_homomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q) /\
                 (!x. x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(padic_number_field q,c q) (hq q))
                         (krull_topology(padic_number_field q,c q) (hq q))
                         (kummer_roots (unit_group(c q),
                            \n x. group_zpow (unit_group(c q)) x n) p)
                         (\f x. f x) 2))
                      ==> invf q
                           (group_continuous_cohomology_map
                             (galois_group(padic_number_field q,c q) (hq q))
                             (krull_topology(padic_number_field q,c q)
                                (hq q))
                             (ring_additive_group r,ring_mul r)
                             (\g a. ring_mul r
                               (ring_of_int r
                                 (cyclotomic_character (c q) p g)) a)
                             2 (lgm q) x) =
                          ring_of_int r
                           ((@f.
                             group_isomorphism((FST(group_continuous_cohomology
                                         (galois_group((subfield_generated
                                               (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)),integer_mod_group p) f /\
                 (!N t s z.
                     0 < N /\ extension_degree((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb
                           {})))),(subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)}))) I = p
                            /\
                     t IN ring_carrier
                         (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) /\
                     maximal_ideal (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                            (ideal_generated
                            (subring_generated (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}) /\
                     s IN group_carrier
                         (quotient_group
                           (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) /\
                     (!g x. g IN s /\ x IN ring_carrier (c q) /\
                            ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)
                            ==> g x = ring_pow (c q) x
                                       (CARD(ring_carrier(quotient_ring
                                                 (subring_generated
                                                   (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x})
                                              (ideal_generated
                                                    (subring_generated
                                                      (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                  {x | integral_element
                        (padic_integer_ring q,(subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))))
                        (hq q o padic_integer_inclusion q) x}) {t}))))) /\
                     z IN group_carrier
                         (FST(group_continuous_cohomology
                             (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (kummer_roots
                       (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                       n) p) (\f x. f x) 2)) /\
                     group_continuous_cohomology_map
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (unit_group (c q),\n x. group_zpow (unit_group (c q))
                       x n) (\f x. f x) 2
                       (\x:(((num-> int-> bool)#(num-> int-> bool)->
                                 bool)#num). x) z =
                     group_continuous_inflation
                         (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (krull_topology((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I)
                       (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)) (unit_group (c q),\n x. group_zpow
                            (unit_group (c q)) x n) (\f x. f x) 2
                       (right_coset
                         (subgroup_generated
                               (FST(group_cochains
                                   (quotient_group
                                     (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) 2))
                           (group_cocycles
                                 (quotient_group
                                   (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                             (group_quotient_action (\f x. f x)) 2))
                         (group_coboundaries
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n)
                           (group_quotient_action (\f x. f x)) 2)
                         (group_carry_cocycle
                               (quotient_group
                                 (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I))) (subgroup_generated (unit_group (c q))
                    (group_invariants
                      (subgroup_generated
                            (galois_group((subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {})))),c q)
                       I) (group_carrier(galois_group((subfield_generated (c q)
                  (ring_carrier (subfield_generated (c q)
                  (IMAGE (hq q) (ring_carrier(padic_number_field q)) UNION
                   IMAGE (j q)
                       (ring_carrier(subfield_generated qb {}))))
                       UNION
                   {x | x IN ring_carrier (c q) /\
                        ring_pow (c q) x (q EXP N - 1) = ring_1 (c q)})),c q)
                            I)))
                      (unit_group (c q),\n x. group_zpow (unit_group (c q)) x
                            n) (\f x. f x)),
                  \n x. group_zpow (unit_group (c q)) x n) s t))
                     ==> f z = &1)) x))) /\
        (!q. q IN W /\ ~(q = 0)
             ==> module_isomorphism r
                  (group_continuous_cohomology
                     (galois_group(padic_number_field q,c q) (hq q))
                     (krull_topology(padic_number_field q,c q) (hq q))
                     (ring_additive_group r,ring_mul r)
                     (\g a. ring_mul r
                       (ring_of_int r (cyclotomic_character (c q) p g)) a) 2,
                   (ring_additive_group r,ring_mul r)) (invf q))`,
  let cv = `c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring`
  and hqv = `hq:num->((num->int->bool)#(num->int->bool)->bool)->
             (((num->int->bool)#(num->int->bool)->bool)#num)`
  and jv = `j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num)`
  and lgmv = `lgm:num->(((num->int->bool)#(num->int->bool)->bool)#num)->K`
  and invfv = `invf:num->((((num->(((num->int->bool)#(num->int->bool)->
                bool)#num)->(((num->int->bool)#(num->int->bool)->bool)#num))->
                K)->bool)->K)` in
  let INST_AT lab =
    USE_THEN lab (fun th -> STRIP_ASSUME_TAC
      (MP (SPEC `q:num` th) (ASSUME `(q:num) IN W /\ ~(q = 0)`))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rt:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!q. ?(c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq j.
        q IN W /\ ~(q = 0)
        ==> algebraic_extension(padic_number_field q,c) hq /\
            algebraically_closed_field c /\
            ring_monomorphism(qb:A ring,c) j /\
            {x | x IN ring_carrier qb /\
                 integral_element (padic_integer_ring q,c)
                   (hq o padic_integer_inclusion q) (j x)} =
            (V:num->A->bool) q`
  MP_TAC THENL
   [X_GEN_TAC `q:num` THEN
    ASM_CASES_TAC `(q:num) IN W /\ ~(q = 0)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VALUATION_LIES_OVER_PADIC_EMBEDDING_EXISTS THEN
    EXISTS_TAC `(Mv:num->A->bool) q` THEN ASM_MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [cv; hqv; jv] THEN DISCH_THEN(LABEL_TAC "cj") THEN
  W(fun (asl,w) ->
    let q = `q:num` in
    let th = ISPECL [`p:num`; q; mk_comb(cv,q); mk_comb(hqv,q); `qb:A ring`;
                     mk_comb(jv,q); `r:K ring`; `rt:A`]
               PADIC_CYCLOTOMIC_TWIST_INVARIANT_EXISTS in
    SUBGOAL_THEN (mk_forall(q,mk_imp(`(q:num) IN W /\ ~(q = 0)`,
                                     rand(concl th))))
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN MP_TAC th THEN ANTS_TAC THENL
       [INST_AT "cj" THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[]];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM]]) THEN
  MAP_EVERY X_GEN_TAC [lgmv; invfv] THEN DISCH_THEN(LABEL_TAC "li") THEN
  MAP_EVERY EXISTS_TAC [cv; hqv; jv; `rt:A`; lgmv; invfv] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  INST_AT "cj" THEN INST_AT "li" THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC)));;

(* ========================================================================= *)
(* 3. The tail (II), its dual form, local duality in dimensions.             *)
(* ========================================================================= *)

(* The tail (II) in the Sha setting: h^0(G_S,Ms) + dim im(H^2(G_S,M) ->      *)
(* P^2(M)) = dim P^2(M), identity (II) of POITOU_TATE_GW_Q_FROM_DIMENSIONS   *)
(* at S := W, and nsum W h^2_v(M) + s^2 = h^2 + h^0(G_S,Ms), Sha^2 the       *)
(* classes restricting to 0 at every v IN W. From                            *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DATA_EXISTS, GR-TAIL,               *)
(* MODULE_EXACTNESS_DIMENSION and rank-nullity; P^2                          *)
(* is finite by LOCAL_DUALITY_THETA and the real place, H^2(G_S,M) by        *)
(* gseuler.ml.                                                               *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL_DIMENSION = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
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
     FINITE(group_carrier(FST M))
     ==> module_dimension k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 0) +
     module_dimension k
      (subgroup_generated (FST(product_module W (\v.
        (group_continuous_cohomology (Gv v) (topv v) M
           (\g. act(iv v g)) 2))))
        (group_image (FST(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 2),
                      FST(product_module W (\v. (group_continuous_cohomology (Gv
                        v) (topv v) M
           (\g. act(iv v g)) 2))))
           (\x. RESTRICTION W (\v. (group_continuous_compatible_cohomology_map
             (Gv v) (topv v) M
           (\g. act(iv v g)) 2 (iv v) (\x. x)) x))),
       SND(product_module W (\v. (group_continuous_cohomology (Gv v) (topv v) M
           (\g. act(iv v g)) 2)))) =
     module_dimension k (product_module W (\v. (group_continuous_cohomology (Gv
       v) (topv v) M
           (\g. act(iv v g)) 2))) /\
     nsum W (\v. module_dimension k (group_continuous_cohomology (Gv v) (topv v)
       M
           (\g. act(iv v g)) 2)) +
     module_dimension k
      (subgroup_generated (FST(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 2))
        {x | x IN group_carrier(FST(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 2)) /\
             !v. v IN W
                 ==> (group_continuous_compatible_cohomology_map (Gv v) (topv v)
                   M
           (\g. act(iv v g)) 2 (iv v) (\x. x)) x =
                     group_id(FST(group_continuous_cohomology (Gv v) (topv v) M
           (\g. act(iv v g)) 2))},
       SND(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 2)) =
     module_dimension k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 2) +
     module_dimension k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 0)`,
  let vl_cv = `c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring` in
  let vl_hqv = `hq:num->((num->int->bool)#(num->int->bool)->bool)->
               (((num->int->bool)#(num->int->bool)->bool)#num)` in
  let vl_jv = `j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num)` in
  let vl_lgmv = `lgm:num->(((num->int->bool)#(num->int->bool)->bool)#num)->K` in
  let vl_invfv = `invf:num->((((num->(((num->int->bool)#(num->int->bool)->
                  bool)#num)->(((num->int->bool)#(num->int->bool)->bool)#num))->
                  K)->bool)->K)` in
  let vl_modt r m = list_mk_icomb "module" [r; m] in
  let vl_fint m = list_mk_icomb "FINITE"
    [list_mk_icomb "group_carrier" [list_mk_icomb "FST" [m]]] in
  let vl_grt_parts tm =
    let ex = fst(dest_conj tm) in
    let args = snd(strip_comb ex) in
    let trip = el 1 args and maps = el 2 args in
    let h2,rest = dest_pair trip in
    let pv,d = dest_pair rest in
    let res,f6 = dest_pair maps in
    (h2,pv,d,rand d,res,f6) in
  let vl_has_head c th =
    try fst(dest_const(fst(strip_comb(concl th)))) = c with Failure _ -> false
      in
  let VL_GRT f = USE_THEN "grt" (fun grt -> f (vl_grt_parts (concl grt))) in
  let vl_GS = `galois_group(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I` in
  let vl_TS = `krull_topology(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I` in
  let vl_SIth th = (try lhand(snd(dest_forall(concl th))) = `(P:A->bool) IN SI`
                    with Failure _ -> false) in
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ETA_AX]) THEN
  (SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC]) THEN
  (SUBGOAL_THEN `number_field(subfield_generated (qb:A ring) {})`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
      {})) {ring_of_num qb p} IN SI`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if vl_SIth th then REWRITE_TAC[th] else NO_TAC) THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(SI:(A->bool)->bool) /\
    (!s. s IN SI
         ==> prime_ideal (ring_of_integers(subfield_generated (qb:A ring)
                            {})) s /\
             ~(s = {ring_0 qb}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `SI = IMAGE (\q. ideal_generated (ring_of_integers(subfield_generated
               (qb:A ring) {})) {ring_of_num qb q})
                   {q | q IN W /\ ~(q = 0)}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE;
         IN_ELIM_THM] THEN
        FIRST_ASSUM(fun th -> if vl_SIth th then REWRITE_TAC[th] else
          NO_TAC) THEN
        MESON_TAC[];
        MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
        FIRST_ASSUM ACCEPT_TAC];
      X_GEN_TAC `s:A->bool` THEN
      FIRST_ASSUM(fun th -> if vl_SIth th then REWRITE_TAC[th] else NO_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`qb:A ring`; `s:A->bool`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      DISCH_THEN SUBST1_TAC] THEN
      EXISTS_TAC `q:num` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `W:num->bool`; `V:num->A->bool`;
                 `Mv:num->A->bool`; `k:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DATA_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [vl_cv; vl_hqv; vl_jv; `rt:A`; vl_lgmv; vl_invfv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ld") (LABEL_TAC "iso"))))) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `V:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`; `Gv:num->(A->A)group`;
    `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`; vl_cv; vl_hqv; vl_jv;
    `k:K ring`; `rt:A`; vl_lgmv; vl_invfv; `M:X group#(K->X->X)`;
    `act:(A->A)->X->X`] GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "grt")]) THEN
  (MP_TAC(ISPECL [`qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `V:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`; `Gv:num->(A->A)group`;
    `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "plc")]) THEN
  (MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `SI:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  REWRITE_TAC[ETA_AX] THEN DISCH_TAC]) THEN
  (SUBGOAL_THEN `module (k:K ring) (M:X group#(K->X->X))` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
      CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> vl_has_head "discrete_group_module" th &&
                       rand(concl th) = `act:(A->A)->X->X`));
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module (k:K ring) (M:X group#(K->X->X)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DUAL_MODULE THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `group_carrier((Gv:num->(A->A)group) 0) HAS_SIZE 2`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `(Gv:num->(A->A)group) 0` then REWRITE_TAC[th]
      else NO_TAC) THEN
    SUBGOAL_THEN
     `group_element_order (galois_group(subfield_generated (qb:A ring) {},qb) I) ccj = 2 /\
      FINITE(group_carrier(subgroup_generated (galois_group(subfield_generated
        (qb:A ring) {},qb) I) {ccj:A->A})) /\
      group_carrier(subgroup_generated (galois_group(subfield_generated (qb:A
        ring) {},qb) I) {ccj:A->A}) HAS_SIZE 2`
    (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] GROUP_ELEMENT_ORDER_EQ_2) THEN
      ASM_SIMP_TAC[GROUP_POW_2];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] FINITE_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v. v IN W
        ==> module (k:K ring)
             (group_continuous_cohomology ((Gv:num->(A->A)group) v) (topv v)
               (M:X group#(K->X->X))
               (\g. (act:(A->A)->X->X)((iv:num->(A->A)->A->A) v g)) 2) /\
            FINITE(group_carrier(FST(group_continuous_cohomology (Gv v)
               (topv v) M (\g. act(iv v g)) 2)))`
  (LABEL_TAC "h2v") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "plc" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    SUBGOAL_THEN `topological_group ((Gv:num->(A->A)group) v) (topv v)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group]
        o check (fun th -> concl th =
          `profinite_group ((Gv:num->(A->A)group) v) (topv v)`));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `discrete_group_module (k:K ring) ((Gv:num->(A->A)group) v) (topv v)
        (M:X group#(K->X->X))
        (\g. (act:(A->A)->X->X)((iv:num->(A->A)->A->A) v g))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [vl_GS; vl_TS] THEN REWRITE_TAC[ETA_AX] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC] THEN
    ASM_CASES_TAC `v = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO THEN
      EXISTS_TAC `k:K ring` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
      `V:num->A->bool`; `Mv:num->A->bool`; `Gv:num->(A->A)group`;
      `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`; vl_cv; vl_hqv; vl_jv;
      `k:K ring`; `rt:A`; vl_lgmv; vl_invfv; `M:X group#(K->X->X)`;
      `act:(A->A)->X->X`]
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_THETA) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(fun th -> if vl_has_head "module_isomorphism" th then
      let a = snd(strip_comb(concl th)) in
      let m,n = dest_pair(el 1 a) in
      let n0 = rand n in
      let ha = snd(strip_comb n0) in
      SUBGOAL_THEN (list_mk_icomb "discrete_group_module"
         [`k:K ring`; el 0 ha; el 1 ha; el 2 ha; el 3 ha])
      ASSUME_TAC THENL
       [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
        MAP_EVERY EXISTS_TAC [vl_GS; vl_TS] THEN REWRITE_TAC[ETA_AX] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN (vl_modt `k:K ring` n0) ASSUME_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; m; n; el 2 a]
        MODULE_ISOMORPHISM_FINITE_DIMENSION) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [MATCH_MP_TAC MODULE_DUAL_MODULE THEN FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC FINITE_DUAL_MODULE THEN
          REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
          EXISTS_TAC `k:K ring` THEN CONJ_TAC THENL
           [FIRST_ASSUM(MP_TAC o check (fun th ->
              vl_has_head "discrete_group_module" th &&
              el 3 (snd(strip_comb(concl th))) = el 2 ha &&
              el 1 (snd(strip_comb(concl th))) = el 0 ha)) THEN
            SIMP_TAC[discrete_group_module];
            FIRST_ASSUM ACCEPT_TAC]];
        SIMP_TAC[]]
      else NO_TAC);
    ALL_TAC]) THEN
  (VL_GRT (fun (h2,pv,d,h0,res,f6) ->
   SUBGOAL_THEN (mk_conj(vl_modt `k:K ring` pv, vl_fint pv))
     STRIP_ASSUME_TAC THENL
    [MATCH_MP_TAC MODULE_PRODUCT_MODULE_FINITE THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       X_GEN_TAC `v:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
       USE_THEN "h2v" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
     ALL_TAC] THEN
   SUBGOAL_THEN (vl_modt `k:K ring` h2) ASSUME_TAC THENL
    [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN (mk_conj(vl_modt `k:K ring` h0, vl_fint h0))
     STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
       EXISTS_TAC `k:K ring` THEN CONJ_TAC THENL
        [FIRST_ASSUM(MP_TAC o check (fun th ->
           vl_has_head "discrete_group_module" th &&
           el 3 (snd(strip_comb(concl th))) = el 2 (snd(strip_comb h0)) &&
           el 1 (snd(strip_comb(concl th))) = vl_GS)) THEN
         SIMP_TAC[discrete_group_module];
         FIRST_ASSUM ACCEPT_TAC]];
     ALL_TAC] THEN
   SUBGOAL_THEN (vl_modt `k:K ring` d) ASSUME_TAC THENL
    [MATCH_MP_TAC MODULE_DUAL_MODULE THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC])) THEN
  (VL_GRT (fun (h2,pv,d,h0,res,f6) ->
   MP_TAC(ISPECL [`k:K ring`; h2; pv; d; res; f6]
     MODULE_EXACTNESS_DIMENSION) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
      [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       USE_THEN "grt" (ACCEPT_TAC o CONJUNCT1)];
     ALL_TAC] THEN
   SUBGOAL_THEN (mk_eq(list_mk_icomb "group_image"
                    [mk_pair(list_mk_icomb "FST" [pv],list_mk_icomb "FST" [d]);
                      f6],
                  list_mk_icomb "group_carrier" [list_mk_icomb "FST" [d]]))
   (fun th -> REWRITE_TAC[th]) THENL
    [REWRITE_TAC[group_image] THEN USE_THEN "grt" (ACCEPT_TAC o CONJUNCT2);
     ALL_TAC] THEN
   REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dimpv"))) THEN
   MP_TAC(ISPECL [`k:K ring`; h0] MODULE_DIMENSION_DUAL_MODULE) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dimd"))])) THEN
  (CONJ_TAC THENL
   [USE_THEN "dimpv" MP_TAC THEN USE_THEN "dimd" MP_TAC THEN ARITH_TAC;
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
                    (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))]) THEN
  (VL_GRT (fun (h2,pv,d,h0,res,f6) ->
   MP_TAC(ISPECL [`k:K ring`; list_mk_icomb "FST" [h2]; list_mk_icomb "SND"
     [h2];
                  list_mk_icomb "FST" [pv]; list_mk_icomb "SND" [pv]; res]
     MODULE_DIMENSION_KERNEL_IMAGE) THEN
   REWRITE_TAC[PAIR] THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
      [USE_THEN "grt" (ACCEPT_TAC o CONJUNCT1 o
         GEN_REWRITE_RULE I [MODULE_EXACTNESS_GEN] o CONJUNCT1);
       MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ki")))] THEN
   MP_TAC(ISPECL [`k:K ring`; `W:num->bool`; rand pv]
     MODULE_DIMENSION_PRODUCT_MODULE) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     X_GEN_TAC `v:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
     USE_THEN "h2v" (MP_TAC o C MP (ASSUME `(v:num) IN W`) o SPEC `v:num`) THEN
     SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE];
     DISCH_THEN(LABEL_TAC "dimnsum" o BETA_RULE o CONJUNCT2)] THEN
   SUBGOAL_THEN
    (mk_eq(list_mk_icomb "group_kernel"
            [mk_pair(list_mk_icomb "FST" [h2],list_mk_icomb "FST" [pv]); res],
           `{x | x IN group_carrier(FST(group_continuous_cohomology
              (galois_group(subfield_generated (qb:A ring) {},
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I)
              (krull_topology(subfield_generated qb {},
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I SI)) I)
              (M:X group#(K->X->X)) act 2)) /\
                 !v. v IN W
                     ==> group_continuous_compatible_cohomology_map
                           ((Gv:num->(A->A)group) v) (topv v) M
                           (\g. act((iv:num->(A->A)->A->A) v g)) 2 (iv v)
                           (\x. x) x =
                         group_id(FST(group_continuous_cohomology (Gv v)
                           (topv v) M (\g. act(iv v g)) 2))}`))
   (LABEL_TAC "kerset") THENL
    [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; product_module;
                 PRODUCT_GROUP; FST; RESTRICTION_EXTENSION] THEN
     MESON_TAC[];
     ALL_TAC] THEN
   USE_THEN "kerset" (fun th -> REWRITE_TAC[GSYM th]) THEN
   USE_THEN "dimnsum" (fun th -> REWRITE_TAC[GSYM th]) THEN
   USE_THEN "ki" MP_TAC THEN USE_THEN "dimpv" MP_TAC THEN
   USE_THEN "dimd" MP_TAC THEN ARITH_TAC)));;

(* For Ms: the same two identities with h^0(G_S,M): the previous theorem at  *)
(* the twisted dual (discrete by                                             *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST), whose own twisted   *)
(* dual is M (DUAL_TWIST_DUAL_MODULE_EVAL,                                   *)
(* GROUP_CONTINUOUS_COHOMOLOGY_MODULE_ISOMORPHIC).                           *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL_DIMENSION_DUAL = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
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
     FINITE(group_carrier(FST M))
     ==> module_dimension k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 0) +
     module_dimension k
      (subgroup_generated (FST(product_module W (\v.
        (group_continuous_cohomology (Gv v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2))))
        (group_image (FST(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 2),
                      FST(product_module W (\v. (group_continuous_cohomology (Gv
                        v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2))))
           (\x. RESTRICTION W (\v. (group_continuous_compatible_cohomology_map
             (Gv v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2 (iv v) (\x. x)) x))),
       SND(product_module W (\v. (group_continuous_cohomology (Gv v) (topv v)
         (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2)))) =
     module_dimension k (product_module W (\v. (group_continuous_cohomology (Gv
       v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2))) /\
     nsum W (\v. module_dimension k (group_continuous_cohomology (Gv v) (topv v)
       (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2)) +
     module_dimension k
      (subgroup_generated (FST(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 2))
        {x | x IN group_carrier(FST(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 2)) /\
             !v. v IN W
                 ==> (group_continuous_compatible_cohomology_map (Gv v) (topv v)
                   (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2 (iv v) (\x. x)) x =
                     group_id(FST(group_continuous_cohomology (Gv v) (topv v)
                       (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2))},
       SND(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 2)) =
     module_dimension k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 2) +
     module_dimension k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 0)`,
  let vl_modt r m = list_mk_icomb "module" [r; m] in
  let vl_has_head c th =
    try fst(dest_const(fst(strip_comb(concl th)))) = c with Failure _ -> false
      in
  let vl_GS = `galois_group(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I` in
  let vl_TS = `krull_topology(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I` in
  let vl_SIth th = (try lhand(snd(dest_forall(concl th))) = `(P:A->bool) IN SI`
                    with Failure _ -> false) in
  let vl_ACTS = `hom_module_action
            (galois_group(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I)
            (M:X group#(K->X->X)) (act:(A->A)->X->X)
            (\g a. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character qb p
              g))
                   a)` in
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
      {})) {ring_of_num qb p} IN SI`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if vl_SIth th then REWRITE_TAC[th] else NO_TAC) THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC]) THEN
  (SUBGOAL_THEN `number_field(subfield_generated (qb:A ring) {})`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
  (SUBGOAL_THEN `module (k:K ring) (M:X group#(K->X->X))` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
      CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> vl_has_head "discrete_group_module" th &&
                       rand(concl th) = `act:(A->A)->X->X`));
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module (k:K ring) (M:X group#(K->X->X)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DUAL_MODULE THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `V:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`; `Gv:num->(A->A)group`;
    `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`; `k:K ring`;
    `dual_module (k:K ring) (M:X group#(K->X->X))`; vl_ACTS]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL_DIMENSION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `k:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))] THEN
  MP_TAC(ISPECL [`k:K ring`; vl_GS; `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
                 `\g. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring)
                        p g)`]
    DUAL_TWIST_DUAL_MODULE_EVAL) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [discrete_group_module] o check (fun th ->
          vl_has_head "discrete_group_module" th &&
          rand(concl th) = `act:(A->A)->X->X`));
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eqv") (LABEL_TAC "dde"))]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `dual_module (k:K ring) (M:X group#(K->X->X))`; vl_ACTS]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  REWRITE_TAC[ETA_AX] THEN DISCH_TAC]) THEN
  (MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `SI:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
  (USE_THEN "eqv" (fun eqv ->
   let a = snd(strip_comb(concl eqv)) in
   let mn = el 2 a and aa = el 3 a and f = el 4 a in
   let m,n = dest_pair mn and act,act' = dest_pair aa in
   let h0m = list_mk_icomb "group_continuous_cohomology"
               [vl_GS; vl_TS; m; act; `0`]
   and h0n = list_mk_icomb "group_continuous_cohomology"
               [vl_GS; vl_TS; n; act'; `0`] in
   MP_TAC(ISPECL [`k:K ring`; vl_GS; vl_TS; m; act; n; act'; f; `0`]
     GROUP_CONTINUOUS_COHOMOLOGY_MODULE_ISOMORPHIC) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     USE_THEN "eqv" (ACCEPT_TAC o CONJUNCT2 o
       GEN_REWRITE_RULE I [group_module_homomorphism]);
     DISCH_TAC] THEN
   SUBGOAL_THEN (mk_conj(vl_modt `k:K ring` h0m, vl_modt `k:K ring` h0n))
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
   MP_TAC(ISPECL [`k:K ring`; h0m; h0n] MODULE_DIMENSION_ISOMORPHIC) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
     CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
       EXISTS_TAC `k:K ring` THEN CONJ_TAC THENL
        [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
           [discrete_group_module] o check (fun th ->
             vl_has_head "discrete_group_module" th &&
             rand(concl th) = `act:(A->A)->X->X`));
         FIRST_ASSUM ACCEPT_TAC]];
     DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])])));;

(* Local duality in dimension form at the primes of W in the Sha setting:    *)
(* h^0_v(M) = h^2_v(Ms) and h^2_v(M) = h^0_v(Ms). From the data of           *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DATA_EXISTS,                        *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS and                    *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST (Ms and its twisted   *)
(* dual are discrete), QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY (gslocal.ml)   *)
(* at degrees 0 and 2 for M and for Ms, and                                  *)
(* MODULE_ISOMORPHISM_DUAL_DIMENSION.                                        *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DUALITY_DIMENSION = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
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
     FINITE(group_carrier(FST M))
     ==> !v. v IN W /\ ~(v = 0)
             ==> module_dimension k (group_continuous_cohomology (Gv v) (topv v)
               M
           (\g. act(iv v g)) 0) =
                 module_dimension k (group_continuous_cohomology (Gv v) (topv v)
                   (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 2) /\
                 module_dimension k (group_continuous_cohomology (Gv v) (topv v)
                   M
           (\g. act(iv v g)) 2) =
                 module_dimension k (group_continuous_cohomology (Gv v) (topv v)
                   (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 0)`,
  let vl_cv = `c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring` in
  let vl_hqv = `hq:num->((num->int->bool)#(num->int->bool)->bool)->
               (((num->int->bool)#(num->int->bool)->bool)#num)` in
  let vl_jv = `j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num)` in
  let vl_lgmv = `lgm:num->(((num->int->bool)#(num->int->bool)->bool)#num)->K` in
  let vl_invfv = `invf:num->((((num->(((num->int->bool)#(num->int->bool)->
                  bool)#num)->(((num->int->bool)#(num->int->bool)->bool)#num))->
                  K)->bool)->K)` in
  let vl_modt r m = list_mk_icomb "module" [r; m] in
  let vl_has_head c th =
    try fst(dest_const(fst(strip_comb(concl th)))) = c with Failure _ -> false
      in
  let VL_INST_AT lab q =
    USE_THEN lab (fun th -> STRIP_ASSUME_TAC
      (MP (SPEC q th) (ASSUME (mk_conj(mk_comb(mk_comb(`(IN):num->(num->bool)->
        bool`,q),
                                               `W:num->bool`),
                                       mk_neg(mk_eq(q,`0`))))))) in
  let vl_GS = `galois_group(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I` in
  let vl_TS = `krull_topology(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I` in
  let vl_SIth th = (try lhand(snd(dest_forall(concl th))) = `(P:A->bool) IN SI`
                    with Failure _ -> false) in
  let vl_ACTS = `hom_module_action
            (galois_group(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I)
            (M:X group#(K->X->X)) (act:(A->A)->X->X)
            (\g a. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character qb p
              g))
                   a)` in
  let vl_l' = `l':(A->A)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                  (((num->int->bool)#(num->int->bool)->bool)#num)` in
  let vl_ivth th = (try let v,b = dest_forall(concl th) in
                       is_eq b && lhs b = mk_comb(`iv:num->(A->A)->A->A`,v)
                    with Failure _ -> false) in
  let vl_ACTS_eta = `hom_module_action
            (galois_group(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I)
            (M:X group#(K->X->X)) (act:(A->A)->X->X)
            (\g. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character qb p
              g)))` in
  let vl_pullback_tac =
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    MAP_EVERY EXISTS_TAC [vl_GS; vl_TS] THEN REWRITE_TAC[ETA_AX] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC in
  let vl_qbar_inst_m q m actm =
    ISPECL [`qb:A ring`; q; mk_comb(`V:num->A->bool`,q);
            mk_comb(`Mv:num->A->bool`,q); mk_comb(`Gv:num->(A->A)group`,q);
            mk_comb(`topv:num->(A->A)topology`,q); vl_GS; vl_TS;
            mk_comb(`iv:num->(A->A)->A->A`,q); `k:K ring`; `p:num`; m; actm;
            `\g. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p g)`;
            mk_comb(vl_cv,q); mk_comb(vl_hqv,q);
            list_mk_icomb "local_galois_to_global"
              [mk_pair(`qb:A ring`,mk_comb(vl_cv,q)); mk_comb(vl_jv,q)];
            vl_l'; mk_comb(vl_invfv,q)]
      QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY in
  let VL_QBAR_TAC m actm lab =
    MP_TAC(vl_qbar_inst_m `q:num` m actm) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC lab)] in
  let VL_LDQ_TAC =
    SUBGOAL_THEN `prime q` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "valuation_lies_over")) (concl th) &&
        can (find_term (fun t -> t = `Gv:num->(A->A)group`)) (concl th)
      then STRIP_ASSUME_TAC(MATCH_MP th
             (ASSUME `q IN (W:num->bool) /\ ~(q = 0)`))
      else NO_TAC) THEN
    VL_INST_AT "ld" `q:num` THEN VL_INST_AT "iso" `q:num` THEN
    USE_THEN "plc" (STRIP_ASSUME_TAC o C MP
      (CONJUNCT1(ASSUME `q IN (W:num->bool) /\ ~(q = 0)`)) o SPEC `q:num`) THEN
    MP_TAC(ISPECL [`q:num`; mk_comb(vl_cv,`q:num`); mk_comb(vl_hqv,`q:num`);
                   `qb:A ring`; mk_comb(vl_jv,`q:num`); `(Mv:num->A->bool) q`]
      LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `valuation_lies_over (qb:A ring)
        ((V:num->A->bool) q,(Mv:num->A->bool) q) q` THEN
      SIMP_TAC[valuation_lies_over];
      ALL_TAC] THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC vl_l')) THEN
    SUBGOAL_THEN
     `!t n. t IN group_carrier(galois_group(padic_number_field q,c q) (hq q)) /\
         ~(n = 0)
            ==> cyclotomic_character (qb:A ring) n (local_galois_to_global (qb,c
                q) (j q) t) =
                cyclotomic_character ((c:num->(((num->int->bool)#(num->int->
                    bool)->bool)#num)ring) q) n t`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:(((num->int->bool)#(num->int->bool)->bool)#num)->
         (((num->int->bool)#(num->int->bool)->bool)#num)`; `n:num`] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC LOCAL_GALOIS_TO_GLOBAL_CYCLOTOMIC_CHARACTER THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
      UNDISCH_TAC `(t:(((num->int->bool)#(num->int->bool)->bool)#num)->(((num->
          int->bool)#(num->int->bool)->bool)#num)) IN
          group_carrier(galois_group(padic_number_field q,c q) (hq q))` THEN
      SIMP_TAC[IN_GALOIS_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `k:K ring`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `topological_group (galois_group(subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
        (krull_topology(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated qb
        {},qb) I SI)) I)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [profinite_group] o check (fun th ->
          name_of(fst(strip_comb(concl th))) = "profinite_group" &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "maximal_unramified_outside")) (concl th)));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier((Gv:num->(A->A)group) q)
          ==> ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p
                ((iv:num->(A->A)->A->A) q g)) =
              ring_of_int k (cyclotomic_character qb p g)`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      USE_THEN "ivdef" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM]
        th]) THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN
      ASM_REWRITE_TAC[EXP_1; ARITH_EQ];
      ALL_TAC] in
  let vl_iso_mods th =
    let a = snd(strip_comb(concl th)) in
    let x,dy = dest_pair(el 1 a) in (x, rand dy) in
  let VL_DIM_TAC lab =
    USE_THEN lab (fun th ->
      let x,y = vl_iso_mods th in
      let dm m = let a = snd(strip_comb m) in
                 list_mk_icomb "discrete_group_module"
                   [`k:K ring`; el 0 a; el 1 a; el 2 a; el 3 a] in
      SUBGOAL_THEN (mk_conj(dm x, dm y)) STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN vl_pullback_tac; ALL_TAC] THEN
      SUBGOAL_THEN (mk_conj(vl_modt `k:K ring` x, vl_modt `k:K ring` y))
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; x; y; rand(concl th)]
        MODULE_ISOMORPHISM_DUAL_DIMENSION) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
        EXISTS_TAC `k:K ring` THEN CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o check (fun t -> concl t = dm y)) THEN
          SIMP_TAC[discrete_group_module];
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC (lab ^ "d")))]) in
  (REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN STRIP_TAC) THEN
  (FIRST_X_ASSUM(LABEL_TAC "ivdef" o GEN_REWRITE_RULE I [GSYM I_THM] o
    check vl_ivth) THEN
  FIRST_X_ASSUM(LABEL_TAC "SIdef" o GEN_REWRITE_RULE I [GSYM I_THM] o
    check vl_SIth)) THEN
  (SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC]) THEN
  (SUBGOAL_THEN `number_field(subfield_generated (qb:A ring) {})`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
      {})) {ring_of_num qb p} IN SI`
  ASSUME_TAC THENL
   [USE_THEN "SIdef" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM] th]) THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(SI:(A->bool)->bool) /\
    (!s. s IN SI
         ==> prime_ideal (ring_of_integers(subfield_generated (qb:A ring)
                            {})) s /\
             ~(s = {ring_0 qb}))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "SIdef" (ASSUME_TAC o GEN_REWRITE_RULE I [I_THM]) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `SI = IMAGE (\q. ideal_generated (ring_of_integers(subfield_generated
               (qb:A ring) {})) {ring_of_num qb q})
                   {q | q IN W /\ ~(q = 0)}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE;
         IN_ELIM_THM] THEN
        FIRST_ASSUM(fun th -> if vl_SIth th then REWRITE_TAC[th] else
          NO_TAC) THEN
        MESON_TAC[];
        MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
        FIRST_ASSUM ACCEPT_TAC];
      X_GEN_TAC `s:A->bool` THEN
      FIRST_ASSUM(fun th -> if vl_SIth th then REWRITE_TAC[th] else NO_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`qb:A ring`; `s:A->bool`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      DISCH_THEN SUBST1_TAC] THEN
      EXISTS_TAC `q:num` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `W:num->bool`; `V:num->A->bool`;
                 `Mv:num->A->bool`; `k:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DATA_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [vl_cv; vl_hqv; vl_jv; `rt:A`; vl_lgmv; vl_invfv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ld") (LABEL_TAC "iso"))))) THEN
  (MP_TAC(ISPECL [`qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `V:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`; `Gv:num->(A->A)group`;
    `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "SIdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM]);
      USE_THEN "ivdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM])];
    DISCH_THEN(LABEL_TAC "plc")]) THEN
  (MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `SI:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  REWRITE_TAC[ETA_AX] THEN DISCH_TAC]) THEN
  (SUBGOAL_THEN `module (k:K ring) (M:X group#(K->X->X))` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
      CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> vl_has_head "discrete_group_module" th &&
                       rand(concl th) = `act:(A->A)->X->X`));
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module (k:K ring) (M:X group#(K->X->X)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DUAL_MODULE THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `dual_module (k:K ring) (M:X group#(K->X->X))`; vl_ACTS]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                   `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    REWRITE_TAC[ETA_AX] THEN DISCH_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module (k:K ring)
      (dual_module k (M:X group#(K->X->X))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DUAL_MODULE THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC MODULE_DUAL_MODULE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (X_GEN_TAC `q:num` THEN DISCH_TAC THEN VL_LDQ_TAC THEN
  VL_QBAR_TAC `M:X group#(K->X->X)` `act:(A->A)->X->X` "qm" THEN
  VL_QBAR_TAC `dual_module (k:K ring) (M:X group#(K->X->X))` vl_ACTS_eta
    "qs") THEN
  (USE_THEN "qm" (MP_TAC o SPEC `0`) THEN USE_THEN "qm" (MP_TAC o SPEC `2`) THEN
  USE_THEN "qs" (MP_TAC o SPEC `2`) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "s2") THEN DISCH_THEN(LABEL_TAC "m2") THEN
  DISCH_THEN(LABEL_TAC "m0")) THEN
  (USE_THEN "plc" (STRIP_ASSUME_TAC o C MP
    (CONJUNCT1(ASSUME `q IN (W:num->bool) /\ ~(q = 0)`)) o SPEC `q:num`) THEN
  SUBGOAL_THEN `topological_group ((Gv:num->(A->A)group) q) (topv q)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group]
      o check (fun th -> concl th =
        `profinite_group ((Gv:num->(A->A)group) q) (topv q)`));
    ALL_TAC] THEN
  VL_DIM_TAC "s2" THEN VL_DIM_TAC "m2") THEN
  (CONJ_TAC THENL
   [USE_THEN "m0" (fun th ->
      let x,y = vl_iso_mods th in
      SUBGOAL_THEN (vl_modt `k:K ring` x) ASSUME_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; x; y; rand(concl th)]
        MODULE_ISOMORPHISM_DUAL_DIMENSION) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    USE_THEN "m2d" ACCEPT_TAC]));;

(* ========================================================================= *)
(* 4. The Selmer pairing data.                                               *)
(* ========================================================================= *)

(* In the Sha setting, with H^1(Gv v,M) and H^1(Gv v,Ms) finite, there are   *)
(* pa and th with all the hypotheses of PERFECT_PAIRING_SELMER_COUNT except  *)
(* those on L and Ls: pa q is the local duality isomorphism at degree 1      *)
(* (QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY with the local data), pa 0 is the *)
(* zero map (H^1 of <ccj> vanishes), th is PRODUCT_MODULE_PERFECT_PAIRING's  *)
(* map, and the orthogonality of the global classes is GR-ORTH at degree 1.  *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_PAIRING = prove
 (`!p (qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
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
     (!v. v IN W
          ==> FINITE(group_carrier(FST(group_continuous_cohomology (Gv v) (topv
            v) M
           (\g. act(iv v g)) 1))) /\
              FINITE(group_carrier(FST(group_continuous_cohomology (Gv v) (topv
                v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1))))
     ==> ?pa th.
     module k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 1) /\ module k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 1) /\
     finitely_generated_module k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 1) /\
     finitely_generated_module k (group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 1) /\
     (!v. v IN W
          ==> module k (group_continuous_cohomology (Gv v) (topv v) M
           (\g. act(iv v g)) 1) /\
              module k (group_continuous_cohomology (Gv v) (topv v) (dual_module
                k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1) /\
              finitely_generated_module k (group_continuous_cohomology (Gv v)
                (topv v) M
           (\g. act(iv v g)) 1) /\
              finitely_generated_module k (group_continuous_cohomology (Gv v)
                (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1) /\
              module_isomorphism k ((group_continuous_cohomology (Gv v) (topv v)
                M
           (\g. act(iv v g)) 1),
                dual_module k (group_continuous_cohomology (Gv v) (topv v)
                  (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1)) (pa v) /\
              module_homomorphism k ((group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 1),(group_continuous_cohomology (Gv v) (topv v) M
           (\g. act(iv v g)) 1))
                (group_continuous_compatible_cohomology_map (Gv v) (topv v) M
           (\g. act(iv v g)) 1 (iv v) (\x. x)) /\
              module_homomorphism k ((group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 1),(group_continuous_cohomology (Gv v) (topv v) (dual_module k
            M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1))
                (group_continuous_compatible_cohomology_map (Gv v) (topv v)
                  (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1 (iv v) (\x. x))) /\
     module_homomorphism k ((product_module W (\v. (group_continuous_cohomology
       (Gv v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1))),dual_module k (product_module W (\v.
             (group_continuous_cohomology (Gv v) (topv v) M
           (\g. act(iv v g)) 1)))) th /\
     (!y. y IN group_carrier(FST(product_module W (\v.
       (group_continuous_cohomology (Gv v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1)))) /\
          th y = group_id(FST(dual_module k (product_module W (\v.
            (group_continuous_cohomology (Gv v) (topv v) M
           (\g. act(iv v g)) 1)))))
          ==> y = group_id(FST(product_module W (\v.
            (group_continuous_cohomology (Gv v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1))))) /\
     module_dimension k (product_module W (\v. (group_continuous_cohomology (Gv
       v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1))) =
     module_dimension k (product_module W (\v. (group_continuous_cohomology (Gv
       v) (topv v) M
           (\g. act(iv v g)) 1))) /\
     (!x y. x IN group_carrier(FST(product_module W (\v.
       (group_continuous_cohomology (Gv v) (topv v) M
           (\g. act(iv v g)) 1)))) /\
            y IN group_carrier(FST(product_module W (\v.
              (group_continuous_cohomology (Gv v) (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1))))
            ==> th y x = ring_sum k W (\v. pa v (x v) (y v))) /\
     (!x y. x IN group_carrier(FST(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         M act 1)) /\
            y IN group_carrier(FST(group_continuous_cohomology
         (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
         (dual_module k M) (hom_module_action
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
            a)) 1))
            ==> ring_sum k W
                 (\v. pa v ((group_continuous_compatible_cohomology_map (Gv v)
                   (topv v) M
           (\g. act(iv v g)) 1 (iv v) (\x. x)) x)
                          ((group_continuous_compatible_cohomology_map (Gv v)
                            (topv v) (dual_module k M)
           (\g. hom_module_action
           (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
           M act (\g a. ring_mul k (ring_of_int k (cyclotomic_character qb p g))
             a)
           (iv v g)) 1 (iv v) (\x. x)) y)) =
                ring_0 k)`,
  let vl_cv = `c:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring` in
  let vl_hqv = `hq:num->((num->int->bool)#(num->int->bool)->bool)->
               (((num->int->bool)#(num->int->bool)->bool)#num)` in
  let vl_jv = `j:num->A->(((num->int->bool)#(num->int->bool)->bool)#num)` in
  let vl_lgmv = `lgm:num->(((num->int->bool)#(num->int->bool)->bool)#num)->K` in
  let vl_invfv = `invf:num->((((num->(((num->int->bool)#(num->int->bool)->
                  bool)#num)->(((num->int->bool)#(num->int->bool)->bool)#num))->
                  K)->bool)->K)` in
  let vl_modt r m = list_mk_icomb "module" [r; m] in
  let vl_has_head c th =
    try fst(dest_const(fst(strip_comb(concl th)))) = c with Failure _ -> false
      in
  let VL_INST_AT lab q =
    USE_THEN lab (fun th -> STRIP_ASSUME_TAC
      (MP (SPEC q th) (ASSUME (mk_conj(mk_comb(mk_comb(`(IN):num->(num->bool)->
        bool`,q),
                                               `W:num->bool`),
                                       mk_neg(mk_eq(q,`0`))))))) in
  let VL_ANTS_TAC =
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "SIdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM]);
           USE_THEN "ivdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM])] in
  let vl_GS = `galois_group(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I` in
  let vl_TS = `krull_topology(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I` in
  let vl_SIth th = (try lhand(snd(dest_forall(concl th))) = `(P:A->bool) IN SI`
                    with Failure _ -> false) in
  let vl_l' = `l':(A->A)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                  (((num->int->bool)#(num->int->bool)->bool)#num)` in
  let vl_qbar_inst q =
    ISPECL [`qb:A ring`; q; mk_comb(`V:num->A->bool`,q);
            mk_comb(`Mv:num->A->bool`,q); mk_comb(`Gv:num->(A->A)group`,q);
            mk_comb(`topv:num->(A->A)topology`,q); vl_GS; vl_TS;
            mk_comb(`iv:num->(A->A)->A->A`,q); `k:K ring`; `p:num`;
            `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
            `\g. ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p g)`;
            mk_comb(vl_cv,q); mk_comb(vl_hqv,q);
            list_mk_icomb "local_galois_to_global"
              [mk_pair(`qb:A ring`,mk_comb(vl_cv,q)); mk_comb(vl_jv,q)];
            vl_l'; mk_comb(vl_invfv,q)]
      QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY in
  let vl_ld1_concl q =
    let c = rand(concl(vl_qbar_inst q)) in
    let th = CONV_RULE NUM_REDUCE_CONV (BETA_RULE (SPEC `1` (ASSUME c))) in
    if is_imp(concl th) then concl(MP th TRUTH) else concl th in
  let vl_ivth th = (try let v,b = dest_forall(concl th) in
                       is_eq b && lhs b = mk_comb(`iv:num->(A->A)->A->A`,v)
                    with Failure _ -> false) in
  let vl_ACTS_eta = `hom_module_action
            (galois_group(subfield_generated (qb:A ring) {},
            subfield_generated qb (maximal_unramified_outside
              (subfield_generated qb {},qb) I SI)) I)
            (M:X group#(K->X->X)) (act:(A->A)->X->X)
            (\g. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character qb p
              g)))` in
  let VL_LD1_TAC =
    SUBGOAL_THEN `prime q` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "valuation_lies_over")) (concl th) &&
        can (find_term (fun t -> t = `Gv:num->(A->A)group`)) (concl th)
      then STRIP_ASSUME_TAC(MATCH_MP th
             (ASSUME `q IN (W:num->bool) /\ ~(q = 0)`))
      else NO_TAC) THEN
    VL_INST_AT "ld" `q:num` THEN VL_INST_AT "iso" `q:num` THEN
    USE_THEN "plc" (STRIP_ASSUME_TAC o C MP
      (CONJUNCT1(ASSUME `q IN (W:num->bool) /\ ~(q = 0)`)) o SPEC `q:num`) THEN
    MP_TAC(ISPECL [`q:num`; mk_comb(vl_cv,`q:num`); mk_comb(vl_hqv,`q:num`);
                   `qb:A ring`; mk_comb(vl_jv,`q:num`); `(Mv:num->A->bool) q`]
      LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `valuation_lies_over (qb:A ring)
        ((V:num->A->bool) q,(Mv:num->A->bool) q) q` THEN
      SIMP_TAC[valuation_lies_over];
      ALL_TAC] THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC vl_l')) THEN
    SUBGOAL_THEN
     `!t n. t IN group_carrier(galois_group(padic_number_field q,c q) (hq q)) /\
         ~(n = 0)
            ==> cyclotomic_character (qb:A ring) n (local_galois_to_global (qb,c
                q) (j q) t) =
                cyclotomic_character ((c:num->(((num->int->bool)#(num->int->
                    bool)->bool)#num)ring) q) n t`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:(((num->int->bool)#(num->int->bool)->bool)#num)->
         (((num->int->bool)#(num->int->bool)->bool)#num)`; `n:num`] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC LOCAL_GALOIS_TO_GLOBAL_CYCLOTOMIC_CHARACTER THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
      UNDISCH_TAC `(t:(((num->int->bool)#(num->int->bool)->bool)#num)->(((num->
          int->bool)#(num->int->bool)->bool)#num)) IN
          group_carrier(galois_group(padic_number_field q,c q) (hq q))` THEN
      SIMP_TAC[IN_GALOIS_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `k:K ring`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `topological_group (galois_group(subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated qb {},qb) I SI)) I)
        (krull_topology(subfield_generated (qb:A ring) {},
        subfield_generated qb (maximal_unramified_outside (subfield_generated qb
        {},qb) I SI)) I)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [profinite_group] o check (fun th ->
          name_of(fst(strip_comb(concl th))) = "profinite_group" &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "maximal_unramified_outside")) (concl th)));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier((Gv:num->(A->A)group) q)
          ==> ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p
                ((iv:num->(A->A)->A->A) q g)) =
              ring_of_int k (cyclotomic_character qb p g)`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      USE_THEN "ivdef" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM]
        th]) THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC CYCLOTOMIC_CHARACTER_UNRAMIFIED_OUTSIDE_RESTRICTION THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN
      ASM_REWRITE_TAC[EXP_1; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(vl_qbar_inst `q:num`) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `1`) THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[]] in
  let vl_pa_term =
    let v = `v:num` in
    let c1 = vl_ld1_concl v in
    let a = snd(strip_comb c1) in
    let xv,dyv = dest_pair(el 1 a) and theta = el 2 a in
    let ty = fst(dest_fun_ty(type_of theta)) in
    let zero = mk_abs(mk_var("x",ty),
                      list_mk_icomb "group_id" [list_mk_icomb "FST" [dyv]]) in
    mk_abs(v, mk_cond(mk_eq(v,`0`), zero, theta)) in
  let vl_xy0 =
    let a = snd(strip_comb(vl_ld1_concl `0`)) in
    let x0,dy0 = dest_pair(el 1 a) in (x0, rand dy0) in
  let vl_pullback_tac =
    MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    MAP_EVERY EXISTS_TAC [vl_GS; vl_TS] THEN REWRITE_TAC[ETA_AX] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC in
  let VL_PV_TAC =
    USE_THEN "plc" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
      SPEC `v:num`) THEN
    SUBGOAL_THEN `topological_group ((Gv:num->(A->A)group) v) (topv v)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group]
        o check (fun th -> concl th =
          `profinite_group ((Gv:num->(A->A)group) v) (topv v)`));
      ALL_TAC] THEN
    let a = snd(strip_comb(vl_ld1_concl `v:num`)) in
    let xv,dyv = dest_pair(el 1 a) in
    let yv = rand dyv in
    let dm m = let a = snd(strip_comb m) in
               list_mk_icomb "discrete_group_module"
                 [`k:K ring`; el 0 a; el 1 a; el 2 a; el 3 a] in
    SUBGOAL_THEN (mk_conj(dm xv, dm yv)) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN vl_pullback_tac; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> t = xv)) (concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "FINITE"))
          (concl th)
      then STRIP_ASSUME_TAC(MP (SPEC `v:num` th) (ASSUME `(v:num) IN W`))
      else NO_TAC) THEN
    SUBGOAL_THEN (mk_conj(vl_modt `k:K ring` xv, vl_modt `k:K ring` yv))
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_CASES_TAC `v = 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_TRIVIAL THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ASSUME `~(v = 0)`] THEN
        USE_THEN "ld1" (fun th -> ACCEPT_TAC(MP (SPEC `v:num` th)
          (CONJ (ASSUME `(v:num) IN W`) (ASSUME `~(v = 0)`))))];
      MP_TAC(ISPECL [`k:K ring`; vl_GS; vl_TS; `(Gv:num->(A->A)group) v`;
                     `(topv:num->(A->A)topology) v`; `M:X group#(K->X->X)`;
                     `act:(A->A)->X->X`; `M:X group#(K->X->X)`;
                     `\g. (act:(A->A)->X->X)((iv:num->(A->A)->A->A) v g)`;
                     `(iv:num->(A->A)->A->A) v`; `\x:X. x`; `1`]
        GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`k:K ring`; vl_GS; vl_TS; `(Gv:num->(A->A)group) v`;
                     `(topv:num->(A->A)topology) v`;
                     `dual_module (k:K ring) (M:X group#(K->X->X))`;
                       vl_ACTS_eta;
                     `dual_module (k:K ring) (M:X group#(K->X->X))`;
                     mk_abs(`g:A->A`, mk_comb(vl_ACTS_eta,
                       `(iv:num->(A->A)->A->A) v g`));
                     `(iv:num->(A->A)->A->A) v`; `\x:X->K. x`; `1`]
        GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN SIMP_TAC[]] in
  let vl_be_hom v th =
    vl_has_head "module_homomorphism" th &&
    (let a = snd(strip_comb(concl th)) in
     length a = 3 &&
     can (find_term (fun t -> t = `dual_module (k:K ring) (M:X group#(K->X->
       X))`))
       (snd(dest_pair(el 1 a))) &&
     can (find_term (fun t -> t = v)) (el 2 a) &&
     can (find_term (fun t -> t = `topv:num->(A->A)topology`)) (el 2 a)) in
  let vl_dual_coh w = find_term (fun t -> try
      fst(dest_const(fst(strip_comb t))) = "dual_module" && is_comb(rand t) &&
      fst(dest_const(fst(strip_comb(rand t)))) = "group_continuous_cohomology"
    with Failure _ -> false) w in
  let VL_BEY_TAC v lab =
    FIRST_ASSUM(fun th -> if vl_be_hom v th then
      let a = snd(strip_comb(concl th)) in
      let h' = fst(dest_pair(el 1 a)) in
      LABEL_TAC lab (MP (SPEC `y:((num->A->A)->(X->K))->bool`
        (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))
        (ASSUME (list_mk_icomb "IN" [`y:((num->A->A)->(X->K))->bool`;
          list_mk_icomb "group_carrier" [list_mk_icomb "FST" [h']]])))
    else NO_TAC) in
  let VL_ORTHO_TAC =
    MAP_EVERY X_GEN_TAC [`x:((num->A->A)->X)->bool`;
                         `y:((num->A->A)->(X->K))->bool`] THEN STRIP_TAC THEN
    W(fun (_,w) ->
      let f = rand(lhs w) in
      TRANS_TAC EQ_TRANS (list_mk_icomb "ring_sum"
        [`k:K ring`; `{q | q IN W /\ ~(q = 0)}`; f]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
         [SET_TAC[];
          X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
          SUBGOAL_THEN `v = 0` SUBST_ALL_TAC THENL
           [ASM_SMT_TAC[]; ALL_TAC] THEN
          REWRITE_TAC[] THEN
          USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `0 IN (W:num->bool)`) o
            SPEC `0`) THEN
          VL_BEY_TAC `0` "be0y" THEN
          W(fun (_,w') ->
            let y0 = rand(vl_dual_coh w') in
            MP_TAC(ISPECL [`k:K ring`; y0] DUAL_MODULE) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
            USE_THEN "be0y" (fun th -> REWRITE_TAC[RESTRICTION; th]))];
        MP_TAC(ISPECL [`p:num`; `qb:A ring`; `W:num->bool`; `SI:(A->bool)->
          bool`;
          `V:num->A->bool`; `Mv:num->A->bool`; `Gv:num->(A->A)group`;
          `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`; vl_cv; vl_hqv;
          vl_jv; `k:K ring`; `rt:A`; vl_lgmv; vl_invfv; `M:X group#(K->X->X)`;
          `act:(A->A)->X->X`]
          GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_PAIRING_RECIPROCITY) THEN
        ANTS_TAC THENL [VL_ANTS_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`1`; `x:((num->A->A)->X)->bool`;
                                   `y:((num->A->A)->(X->K))->bool`]) THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        REWRITE_TAC[ASSUME `~(v = 0)`] THEN
        USE_THEN "pv" (STRIP_ASSUME_TAC o C MP (ASSUME `(v:num) IN W`) o
          SPEC `v:num`) THEN
        VL_BEY_TAC `v:num` "bevy" THEN
        USE_THEN "bevy" (fun th -> REWRITE_TAC[RESTRICTION; th])]) in
  (REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN STRIP_TAC) THEN
  (FIRST_X_ASSUM(LABEL_TAC "ivdef" o GEN_REWRITE_RULE I [GSYM I_THM] o
    check vl_ivth) THEN
  FIRST_X_ASSUM(LABEL_TAC "SIdef" o GEN_REWRITE_RULE I [GSYM I_THM] o
    check vl_SIth)) THEN
  (SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC]) THEN
  (SUBGOAL_THEN `number_field(subfield_generated (qb:A ring) {})`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
      {})) {ring_of_num qb p} IN SI`
  ASSUME_TAC THENL
   [USE_THEN "SIdef" (fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [I_THM] th]) THEN
    EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(SI:(A->bool)->bool) /\
    (!s. s IN SI
         ==> prime_ideal (ring_of_integers(subfield_generated (qb:A ring)
                            {})) s /\
             ~(s = {ring_0 qb}))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "SIdef" (ASSUME_TAC o GEN_REWRITE_RULE I [I_THM]) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `SI = IMAGE (\q. ideal_generated (ring_of_integers(subfield_generated
               (qb:A ring) {})) {ring_of_num qb q})
                   {q | q IN W /\ ~(q = 0)}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE;
         IN_ELIM_THM] THEN
        FIRST_ASSUM(fun th -> if vl_SIth th then REWRITE_TAC[th] else
          NO_TAC) THEN
        MESON_TAC[];
        MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
        FIRST_ASSUM ACCEPT_TAC];
      X_GEN_TAC `s:A->bool` THEN
      FIRST_ASSUM(fun th -> if vl_SIth th then REWRITE_TAC[th] else NO_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`qb:A ring`; `s:A->bool`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      DISCH_THEN SUBST1_TAC] THEN
      EXISTS_TAC `q:num` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `W:num->bool`; `V:num->A->bool`;
                 `Mv:num->A->bool`; `k:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LOCAL_DATA_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [vl_cv; vl_hqv; vl_jv; `rt:A`; vl_lgmv; vl_invfv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ld") (LABEL_TAC "iso"))))) THEN
  (MP_TAC(ISPECL [`qb:A ring`; `W:num->bool`; `SI:(A->bool)->bool`;
    `V:num->A->bool`; `Mv:num->A->bool`; `ccj:A->A`; `Gv:num->(A->A)group`;
    `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "SIdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM]);
      USE_THEN "ivdef" (ACCEPT_TAC o GEN_REWRITE_RULE I [I_THM])];
    DISCH_THEN(LABEL_TAC "plc")]) THEN
  (MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `SI:(A->bool)->bool`]
    PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  REWRITE_TAC[ETA_AX] THEN DISCH_TAC]) THEN
  (SUBGOAL_THEN `module (k:K ring) (M:X group#(K->X->X))` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
      CONJUNCT1 o GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> vl_has_head "discrete_group_module" th &&
                       rand(concl th) = `act:(A->A)->X->X`));
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE(group_carrier(FST(dual_module (k:K ring) (M:X group#(K->X->X)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DUAL_MODULE THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `group_carrier((Gv:num->(A->A)group) 0) HAS_SIZE 2`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `(Gv:num->(A->A)group) 0` then REWRITE_TAC[th]
      else NO_TAC) THEN
    SUBGOAL_THEN
     `group_element_order (galois_group(subfield_generated (qb:A ring) {},qb) I) ccj = 2 /\
      FINITE(group_carrier(subgroup_generated (galois_group(subfield_generated
        (qb:A ring) {},qb) I) {ccj:A->A})) /\
      group_carrier(subgroup_generated (galois_group(subfield_generated (qb:A
        ring) {},qb) I) {ccj:A->A}) HAS_SIZE 2`
    (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] GROUP_ELEMENT_ORDER_EQ_2) THEN
      ASM_SIMP_TAC[GROUP_POW_2];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] FINITE_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated (qb:A ring) {},qb) I`; `ccj:A->A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `M:X group#(K->X->X)`; `act:(A->A)->X->X`]
    FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
                    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))] THEN
  MP_TAC(ISPECL [`p:num`; `qb:A ring`; `SI:(A->bool)->bool`; `k:K ring`;
                 `dual_module (k:K ring) (M:X group#(K->X->X))`; vl_ACTS_eta]
    FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
                    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))]) THEN
  (W(fun (asl,w) ->
   SUBGOAL_THEN (mk_forall(`q:num`, mk_imp(`(q:num) IN W /\ ~(q = 0)`,
                                           vl_ld1_concl `q:num`)))
   (LABEL_TAC "ld1") THENL
    [X_GEN_TAC `q:num` THEN DISCH_TAC THEN VL_LD1_TAC; ALL_TAC])) THEN
  (USE_THEN "plc" (STRIP_ASSUME_TAC o C MP (ASSUME `0 IN (W:num->bool)`) o
    SPEC `0`) THEN
  SUBGOAL_THEN `topological_group ((Gv:num->(A->A)group) 0) (topv 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group]
      o check (fun th -> concl th =
        `profinite_group ((Gv:num->(A->A)group) 0) (topv 0)`));
    ALL_TAC] THEN
  let x0,y0 = vl_xy0 in
  let dm m = let a = snd(strip_comb m) in
             list_mk_icomb "discrete_group_module"
               [`k:K ring`; el 0 a; el 1 a; el 2 a; el 3 a] in
  SUBGOAL_THEN (mk_conj(dm x0, dm y0)) STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN vl_pullback_tac; ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(list_mk_icomb "trivial_group" [list_mk_icomb "FST"
    [x0]],
                        list_mk_icomb "trivial_group" [list_mk_icomb "FST"
                          [y0]]))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC
     TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_ORDER_TWO THEN
    EXISTS_TAC `k:K ring` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM
      ACCEPT_TAC) THEN
    ASM_SMT_TAC[ARITH_RULE `~(1 = 0)`];
    ALL_TAC]) THEN
  (EXISTS_TAC vl_pa_term THEN
  W(fun (asl,w) ->
    let cs = conjuncts(snd(dest_exists w)) in
    let fm = find (fun c -> try
        let xs,b = strip_forall c in
        length xs = 2 && is_imp b && is_eq(rand b) &&
        is_var(rator(rator(lhs(rand b))))
      with Failure _ -> false) cs in
    let xs,b = strip_forall fm in
    let x = el 0 xs and y = el 1 xs in
    let carr = rand(lhand(lhand b)) in
    let rhs = rand(rand b) in
    EXISTS_TAC (mk_abs(y, list_mk_icomb "RESTRICTION" [carr; mk_abs(x, rhs)])))
  THEN BETA_TAC) THEN
  (W(fun (asl,w) ->
    let pvt = find (fun c -> is_forall c &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_isomorphism")) c) (conjuncts w) in
    SUBGOAL_THEN pvt (LABEL_TAC "pv") THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN VL_PV_TAC; ALL_TAC])) THEN
  (W(fun (asl,w) ->
   let hh = find_term (fun t -> try
       let f,a = strip_comb t in fst(dest_const f) =
         "group_continuous_cohomology"
       && length a = 5 && el 0 a = vl_GS && el 4 a = `1` &&
       el 2 a = `M:X group#(K->X->X)` with Failure _ -> false) w
   and hd = find_term (fun t -> try
       let f,a = strip_comb t in fst(dest_const f) =
         "group_continuous_cohomology"
       && length a = 5 && el 0 a = vl_GS && el 4 a = `1` &&
       el 2 a = `dual_module (k:K ring) (M:X group#(K->X->X))`
       with Failure _ -> false) w in
   SUBGOAL_THEN (mk_conj(vl_modt `k:K ring` hh, vl_modt `k:K ring` hd))
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
     CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC])) THEN
  (let a = snd(strip_comb(vl_ld1_concl `v:num`)) in
  let xv,dyv = dest_pair(el 1 a) in
  let yv = rand dyv in
  MP_TAC(BETA_RULE(ISPECL [`k:K ring`; `W:num->bool`; mk_abs(`v:num`,xv);
                           mk_abs(`v:num`,yv); vl_pa_term]
    PRODUCT_MODULE_PERFECT_PAIRING)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "pv" (MP_TAC o C MP (ASSUME `(v:num) IN W`) o SPEC `v:num`) THEN
    SIMP_TAC[];
    STRIP_TAC]) THEN
  (REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)) THENL
  [(MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
   (MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
   (REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THENL [REWRITE_TAC[]; ASM_SMT_TAC[]]);
   (VL_ORTHO_TAC)]);;
