(* ========================================================================= *)
(* Deformation conditions, the relative theory. For a property Q of lifts    *)
(* with the closure axioms of defcondbase.ml (Gouvea's Park City lectures,   *)
(* Lecture 6, Definition 6.1; Mazur's chapter in Cornell-Silverman-Stevens,  *)
(* Section 23), the universal ring of D_Q is a quotient of that of D         *)
(* (Gouvea, Theorem 6.1, p. 303): for a class x over S/b, with S = l[[x_s]], *)
(* the ideals j containing b for which the image of x over S/j has property  *)
(* Q have a least element (condition_kernel, CONDITION_KERNEL). Applied      *)
(* levelwise to a pro-couple for D, this gives a pro-couple for D_Q with     *)
(* larger ideals (DEFORMATION_CONDITION_PROCOUPLE), hence a hull for D_Q     *)
(* when H^1(G,ad rb) is finite-dimensional (DEFORMATION_CONDITION_HULL). The *)
(* tangent space D_Q(k[eps]) is the subspace H^1_Q of H^1(G,ad rb) given by  *)
(* the cocycles c whose first-order lift (1 + eps c) rb has property Q       *)
(* (condition_cocycles, DEFORMATION_CONDITION_TANGENT; Gouvea, Definition    *)
(* 6.3, p. 304).                                                             *)
(*                                                                           *)
(* The idiom for relative representability: a HOL term cannot quantify over  *)
(* types, so Q is a predicate at one ring type. The theorems need the        *)
(* condition at two types only, the quotients S/j where the universal ring   *)
(* is built and the target ring b, so they take one predicate variable for   *)
(* each, Q and QB, with the axioms that relate them (lift_condition_joint Q  *)
(* QB QB, lift_condition_pushforward Q QB); a polymorphic definition, such   *)
(* as a fixed determinant, supplies both instances.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 21 theorems of this file are kept.   *)

needs "FLT/schlessinger.ml";;
needs "Library/representations.ml";;
needs "FLT/defcondbase.ml";;

(* ------------------------------------------------------------------------- *)
(* The tangent space of D_Q (Gouvea, Definition 6.3, p. 304; Mazur, Section  *)
(* 23, pp. 290-291). Through DEFORMATIONS_DUAL_NUMBERS_CROSSED, D(k[eps]) is *)
(* Z^1(G,ad rb)/B^1(G,ad rb), a cocycle c giving the class of tangent_lift   *)
(* c, the lift (1 + eps c) rb. The cocycles c for which tangent_lift c has   *)
(* property Q are condition_cocycles. The first-order ring k[eps_0,eps_1] =  *)
(* first_order_ring k {0,1} is an Artinian local l-algebra                   *)
(* (ARTINIAN_LOCAL_ALGEBRA_FIRST_ORDER). For cocycles c1, c2 with property   *)
(* Q, the lift first_order_lift of (c1,c2) over it has property Q' (a        *)
(* condition at the type of the first-order rings) by the joint axiom along  *)
(* the two projections to k[eps], and its pushforward along eps_0 |-> a1     *)
(* eps, eps_1 |-> a2 eps agrees on the carrier with tangent_lift (a1 c1 + a2 *)
(* c2) (FIRST_ORDER_LIFT_PUSHFORWARD, TANGENT_COMBINATION_PAIR). So a1 c1 +  *)
(* a2 c2 has property Q (CONDITION_COCYCLES_PAIR), since property Q passes   *)
(* between lifts that agree on the carrier (TANGENT_LIFT_CONDITION_AGREE).   *)
(*                                                                           *)
(* The cocycles of a conjunction of two conditions are the intersection of   *)
(* their cocycles (CONDITION_COCYCLES_CONJ).                                 *)
(* ------------------------------------------------------------------------- *)

let ARTINIAN_LOCAL_ALGEBRA_FIRST_ORDER = prove
 (`!l k (pl:L->K) (s:V->bool).
        residue_map (l,k) pl /\ FINITE s
        ==> artinian_local_algebra (l,k,pl)
              (first_order_ring k s,
               (\c. pl c,group_id(FST(free_module k s))),FST)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `s:V->bool` o
    MATCH_MP FIRST_ORDER_RING) THEN
  REWRITE_TAC[artinian_local_algebra] THEN ASM_REWRITE_TAC[FST] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RESIDUE_MAP_EQ_FIELD; ring_epimorphism] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; FST; IN_CROSS] THEN
      MESON_TAC[GROUP_ID];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST] THEN
      MAP_EVERY X_GEN_TAC [`x:K`; `m:V->K`] THEN STRIP_TAC THEN
      REWRITE_TAC[first_order_ring] THEN
      MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) (s:V->bool)`;
                     `x:K`; `m:V->K`] RING_UNIT_TRIVIAL_EXTENSION) THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT]];
    REWRITE_TAC[first_order_ring] THEN
    MATCH_MP_TAC TRIVIAL_EXTENSION_ARTINIAN THEN
    ASM_SIMP_TAC[FIELD_IMP_ARTINIAN_RING; MODULE_FREE_MODULE] THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) (s:V->bool)`;
                   `{ring_0 k:K}`] MODULE_MAXIMAL_IDEAL_FINITE_LENGTH) THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) (s:V->bool)`]
      NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MAXIMAL_IDEAL_0; IN_SING;
                 FIELD_IMP_NOETHERIAN_RING; FINITELY_GENERATED_FREE_MODULE] THEN
    SUBGOAL_THEN `noetherian_module k (free_module (k:K ring) (s:V->bool))`
     (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) (s:V->bool)`]
        NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; FIELD_IMP_NOETHERIAN_RING;
                   FINITELY_GENERATED_FREE_MODULE];
      ALL_TAC] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) (s:V->bool))`;
                   `SND(free_module (k:K ring) (s:V->bool))`]
      MODULE_0_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN MESON_TAC[]]);;

let condition_cocycles = new_definition
 `condition_cocycles (G:H group) n (k:K ring) rb (pl:L->K)
                     (Q:(K#K)ring#(L->K#K)#(K#K->K)->
                        (H->(num->K#K)->num->K#K)->bool) =
        {c | c IN crossed_homomorphisms G
                    (hom_module k (free_module k {i:num | i < n},
                                   free_module k {i | i < n}))
                    (hom_module_action G (free_module k {i | i < n}) rb rb) /\
             Q (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
               (tangent_lift n k rb c)}`;;

let CONDITION_COCYCLES_CONJ = prove
 (`!(G:H group) n (k:K ring) rb (pl:L->K)
    (Q1:(K#K)ring#(L->K#K)#(K#K->K)->(H->(num->K#K)->num->K#K)->bool) Q2.
        condition_cocycles G n k rb pl (\x rho. Q1 x rho /\ Q2 x rho) =
        condition_cocycles G n k rb pl Q1 INTER
        condition_cocycles G n k rb pl Q2`,
  REWRITE_TAC[condition_cocycles; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let TANGENT_LIFT_CONDITION_AGREE = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) Q rho c.
        residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        lift_condition_strict G n k rb (l,pl) Q /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb) /\
        deformation_lift G n k rb (dual_numbers_ring k) FST rho /\
        (!g z. g IN group_carrier G /\
               z IN group_carrier(FST(free_module (dual_numbers_ring k)
                                        {i | i < n}))
               ==> rho g z = tangent_lift n k rb c g z)
        ==> (Q (dual_numbers_ring k,(\x. pl x,ring_0 k),FST) rho <=>
             Q (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
               (tangent_lift n k rb c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lift_condition_strict]) THEN
  DISCH_THEN(fun th -> EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC th) THENL
   [EXISTS_TAC `rho:H->(num->K#K)->num->K#K`;
    EXISTS_TAC `tangent_lift n (k:K ring) (rb:H->(num->K)->num->K) c`] THEN
  ASM_SIMP_TAC[ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS;
               TANGENT_LIFT_DEFORMATION_LIFT] THEN
  MATCH_MP_TAC STRICTLY_EQUIVALENT_LIFTS_AGREE THEN ASM_SIMP_TAC[]);;

let TANGENT_COMBINATION_PAIR = prove
 (`!(G:H group) n (k:K ring) rb c1 c2 b.
        group_module k G (free_module k {i:num | i < n}) rb /\
        c1 IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb) /\
        c2 IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb) /\
        b 0 IN ring_carrier k /\ b 1 IN ring_carrier k
        ==> tangent_combination n k G {0,1} (\v. if v = 0 then c1 else c2) b =
            group_mul (FST(product_module (group_carrier G)
                            (\g. hom_module k (free_module k {i | i < n},
                                               free_module k {i | i < n}))))
              (SND(product_module (group_carrier G)
                    (\g. hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n})))
                 (b 0) c1)
              (SND(product_module (group_carrier G)
                    (\g. hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n})))
                 (b 1) c2) /\
            tangent_combination n k G {0,1} (\v. if v = 0 then c1 else c2) b
            IN crossed_homomorphisms G
                 (hom_module k (free_module k {i | i < n},
                                free_module k {i | i < n}))
                 (hom_module_action G (free_module k {i | i < n}) rb rb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `{0,1}:num->bool`;
                 `\v:num. if v = 0 then (c1:H->(num->K)->num->K) else c2`;
                 `b:num->K`] TANGENT_COMBINATION_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                    NOT_IN_EMPTY; ARITH_EQ];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOM_MODULE o W CONJ) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:K ring`; `group_carrier(G:H group)`;
                 `\g:H. hom_module (k:K ring) (free_module k {i:num | i < n},
                                               free_module k {i | i < n})`]
    MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x a. x IN crossed_homomorphisms (G:H group)
                 (hom_module (k:K ring) (free_module k {i:num | i < n},
                                free_module k {i | i < n}))
                 (hom_module_action G (free_module k {i | i < n})
                    (rb:H->(num->K)->num->K) rb) /\
          a IN ring_carrier k
          ==> SND(product_module (group_carrier G)
                   (\g. hom_module k (free_module k {i | i < n},
                                      free_module k {i | i < n}))) a x IN
              group_carrier(FST(product_module (group_carrier G)
                   (\g. hom_module k (free_module k {i | i < n},
                                      free_module k {i | i < n}))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `FST(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`;
                   `SND(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `FST(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`;
                   `SND(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`;
                   `crossed_homomorphisms (G:H group)
                      (hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n}))
                      (hom_module_action G (free_module k {i | i < n})
                         (rb:H->(num->K)->num->K) rb)`]
      SUBMODULE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{0,1} = {0} UNION {1:num}` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_SING; DISJOINT_SING; IN_SING; IN_UNION; ARITH_EQ] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`;
                     `FST(product_module (group_carrier(G:H group))
                       (\g. hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n})))`;
                     `SND(product_module (group_carrier(G:H group))
                       (\g. hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n})))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[ARITH_EQ]];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_SUM_SING; ARITH_EQ]]);;

let CONDITION_COCYCLES_PAIR = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) Q
    (Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
        (H->(num->K#(num->K))->num->K#(num->K))->bool) c1 c2 a1 a2.
        residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        lift_condition_strict G n k rb (l,pl) Q /\
        lift_condition_joint G n k rb (l,pl) Q' Q Q /\
        lift_condition_pushforward G n k rb (l,pl) Q' Q /\
        c1 IN condition_cocycles G n k rb pl Q /\
        c2 IN condition_cocycles G n k rb pl Q /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k
        ==> group_mul (FST(product_module (group_carrier G)
                            (\g. hom_module k (free_module k {i | i < n},
                                               free_module k {i | i < n}))))
              (SND(product_module (group_carrier G)
                    (\g. hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))) a1 c1)
              (SND(product_module (group_carrier G)
                    (\g. hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))) a2 c2) IN
            condition_cocycles G n k rb pl Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[condition_cocycles; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. b 0 IN ring_carrier k /\ b 1 IN ring_carrier k
        ==> tangent_combination n k (G:H group) {0,1}
              (\v. if v = 0 then c1 else c2) b IN
            crossed_homomorphisms G
              (hom_module k (free_module k {i:num | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n})
                 (rb:H->(num->K)->num->K) rb) /\
            ((Q:(K#K)ring#(L->K#K)#(K#K->K)->
                (H->(num->K#K)->num->K#K)->bool)
               (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
               (pushforward_lift n (first_order_ring k {0,1})
                  (dual_numbers_ring k) (first_order_tangent k {0,1} b)
                  (first_order_lift n k {0,1} rb
                     (\v. if v = 0 then c1 else c2))) <=>
             Q (dual_numbers_ring k,(\x. (pl:L->K) x,ring_0 k),FST)
               (tangent_lift n k rb
                  (tangent_combination n k G {0,1}
                     (\v. if v = 0 then c1 else c2) b)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!v. v IN {0,1}
          ==> (if v = 0 then (c1:H->(num->K)->num->K) else c2) IN
              crossed_homomorphisms (G:H group)
                (hom_module k (free_module k {i:num | i < n},
                               free_module k {i | i < n}))
                (hom_module_action G (free_module k {i | i < n})
                   (rb:H->(num->K)->num->K) rb) /\
              (b:num->K) v IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `c1:H->(num->K)->num->K`;
                   `c2:H->(num->K)->num->K`; `b:num->K`]
      TANGENT_COMBINATION_PAIR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
      ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `{0,1}:num->bool`]
      FIRST_ORDER_RING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `{0,1}:num->bool`;
                   `b:num->K`] FIRST_ORDER_TANGENT) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY] THEN STRIP_TAC THEN
    MATCH_MP_TAC TANGENT_LIFT_CONDITION_AGREE THEN
    MAP_EVERY EXISTS_TAC [`G:H group`; `l:L ring`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DEFORMATION_LIFT_PUSHFORWARD THEN
      EXISTS_TAC `FST:K#(num->K)->K` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIRST_ORDER_LIFT_DEFORMATION_LIFT THEN
      ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FIRST_ORDER_LIFT_PUSHFORWARD THEN
      MAP_EVERY EXISTS_TAC [`l:L ring`; `pl:L->K`] THEN
      ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `c1:H->(num->K)->num->K`; `c2:H->(num->K)->num->K`;
                 `\v:num. if v = 0 then (a1:K) else a2`]
    TANGENT_COMBINATION_PAIR) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `\v:num. if v = 0 then (a1:K) else a2` o
    check (fun th -> is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "b")) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
    ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `{0,1}:num->bool`]
    ARTINIAN_LOCAL_ALGEBRA_FIRST_ORDER) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!v. v IN {0,1}
        ==> (if v = 0 then (c1:H->(num->K)->num->K) else c2) IN
            crossed_homomorphisms (G:H group)
              (hom_module k (free_module k {i:num | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n})
                 (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `deformation_lift (G:H group) n (k:K ring) rb (first_order_ring k {0,1})
      FST (first_order_lift n k {0,1} rb
            (\v. if v = 0 then (c1:H->(num->K)->num->K) else c2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIRST_ORDER_LIFT_DEFORMATION_LIFT THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [lift_condition_pushforward] o
    check (fun th -> is_comb(concl th) &&
      is_const(fst(strip_comb(concl th))) &&
      fst(dest_const(fst(strip_comb(concl th)))) =
      "lift_condition_pushforward")) THEN
  MAP_EVERY EXISTS_TAC
   [`\c. (pl:L->K) c,group_id(FST(free_module (k:K ring) {0,1}))`;
    `FST:K#(num->K)->K`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `{0,1}:num->bool`;
                 `\v:num. if v = 0 then (a1:K) else a2`]
    FIRST_ORDER_TANGENT) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
               ARITH_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [lift_condition_joint] o
    check (fun th -> is_comb(concl th) &&
      is_const(fst(strip_comb(concl th))) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "lift_condition_joint")) THEN
  MAP_EVERY EXISTS_TAC
   [`dual_numbers_ring(k:K ring)`; `\x. (pl:L->K) x,ring_0(k:K ring)`;
    `FST:K#K->K`;
    `dual_numbers_ring(k:K ring)`; `\x. (pl:L->K) x,ring_0(k:K ring)`;
    `FST:K#K->K`;
    `first_order_tangent (k:K ring) {0,1}
       (\v:num. if v = 0 then ring_1 k else ring_0 k)`;
    `first_order_tangent (k:K ring) {0,1}
       (\v:num. if v = 0 then ring_0 k else ring_1 k)`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `{0,1}:num->bool`; t]
      FIRST_ORDER_TANGENT) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
                 ARITH_EQ; RING_0; RING_1] THEN
    STRIP_TAC)
   [`\v:num. if v = 0 then ring_1 k else ring_0(k:K ring)`;
    `\v:num. if v = 0 then ring_0 k else ring_1(k:K ring)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN crossed_homomorphisms (G:H group)
               (hom_module k (free_module k {i:num | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n})
                  (rb:H->(num->K)->num->K) rb)
        ==> SND(product_module (group_carrier G)
                 (\g. hom_module k (free_module k {i | i < n},
                                    free_module k {i | i < n})))
              (ring_1 k) x = x /\
            SND(product_module (group_carrier G)
                 (\g. hom_module k (free_module k {i | i < n},
                                    free_module k {i | i < n})))
              (ring_0 k) x =
            group_id(FST(product_module (group_carrier G)
                 (\g. hom_module k (free_module k {i | i < n},
                                    free_module k {i | i < n})))) /\
            group_mul (FST(product_module (group_carrier G)
                 (\g. hom_module k (free_module k {i | i < n},
                                    free_module k {i | i < n})))) x
              (group_id(FST(product_module (group_carrier G)
                 (\g. hom_module k (free_module k {i | i < n},
                                    free_module k {i | i < n}))))) = x /\
            group_mul (FST(product_module (group_carrier G)
                 (\g. hom_module k (free_module k {i | i < n},
                                    free_module k {i | i < n}))))
              (group_id(FST(product_module (group_carrier G)
                 (\g. hom_module k (free_module k {i | i < n},
                                    free_module k {i | i < n}))))) x = x`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOM_MODULE o W CONJ o
      check (fun th -> aconv (concl th)
        `group_module (k:K ring) (G:H group) (free_module k {i:num | i < n})
                      (rb:H->(num->K)->num->K)`)) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                   `free_module (k:K ring) {i:num | i < n}`]
      HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:K ring`; `group_carrier(G:H group)`;
                   `\g:H. hom_module (k:K ring) (free_module k {i:num | i < n},
                                                 free_module k {i | i < n})`]
      MODULE_PRODUCT_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `FST(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`;
                   `SND(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`;
                   `crossed_homomorphisms (G:H group)
                      (hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n}))
                      (hom_module_action G (free_module k {i | i < n})
                         (rb:H->(num->K)->num->K) rb)`]
      SUBMODULE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `x:H->(num->K)->num->K`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY (fun th ->
      MP_TAC(ISPECL [`k:K ring`;
                     `FST(product_module (group_carrier(G:H group))
                       (\g. hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n})))`;
                     `SND(product_module (group_carrier(G:H group))
                       (\g. hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n})))`] th))
     [MODULE_1_SMUL; MODULE_0_SMUL] THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `!z:num->K. z 0 IN ring_carrier k /\ z 1 IN ring_carrier k
          ==> ring_sum k {0,1}
                (\v. ring_mul k (if v = 0 then ring_1 k else ring_0 k)
                       (z v)) = z 0 /\
              ring_sum k {0,1}
                (\v. ring_mul k (if v = 0 then ring_0 k else ring_1 k)
                       (z v)) = z 1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY;
                   RING_SUM_SING; IN_SING; ARITH_EQ; RING_MUL_LID;
                   RING_MUL_LZERO; RING_0; RING_1; RING_ADD_RZERO;
                   RING_ADD_LZERO];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FIRST_ORDER_RING_CARRIER; IN_CROSS;
                CARRIER_FREE_MODULE; IN_ELIM_THM; first_order_tangent;
                PAIR_EQ; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`x0:K`; `x:num->K`; `y0:K`; `y:num->K`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `EXTENSIONAL {0,1} (x:num->K)` THEN
    UNDISCH_TAC `EXTENSIONAL {0,1} (y:num->K)` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_sum")) (concl th)))) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT DISCH_TAC THEN X_GEN_TAC `v:num` THEN
    ASM_CASES_TAC `v = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `v = 1` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`;
                   `c1:H->(num->K)->num->K`; `c2:H->(num->K)->num->K`;
                   `\v:num. if v = 0 then ring_1 k else ring_0(k:K ring)`]
      TANGENT_COMBINATION_PAIR) THEN
    ASM_REWRITE_TAC[ARITH_EQ; RING_0; RING_1] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`;
                   `c1:H->(num->K)->num->K`; `c2:H->(num->K)->num->K`;
                   `\v:num. if v = 0 then ring_0 k else ring_1(k:K ring)`]
      TANGENT_COMBINATION_PAIR) THEN
    ASM_REWRITE_TAC[ARITH_EQ; RING_0; RING_1] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tangent space theorem. The zero cocycle has property Q, from the lift *)
(* over first_order_ring k {}, a copy of k, by the residue field axiom       *)
(* (CONDITION_COCYCLES_ZERO). So condition_cocycles is a k-submodule of      *)
(* Z^1(G,ad rb) containing B^1(G,ad rb), and D_Q(k[eps]) consists of the     *)
(* classes of the lifts tangent_lift c for c in it                           *)
(* (DEFORMATION_CONDITION_TANGENT): H^1_Q = condition_cocycles/B^1 is a      *)
(* subspace of H^1(G,ad rb). The theorem takes the condition at the two      *)
(* types of k[eps] (Q) and of the first-order rings (Q').                    *)
(*                                                                           *)
(* Strictness alone already describes D_Q(k[eps]): it consists of the        *)
(* classes of the tangent lifts of the cocycles in condition_cocycles        *)
(* (DEFORMATIONS_COND_DUAL_NUMBERS), without the submodule structure or the  *)
(* other axioms.                                                             *)
(* ------------------------------------------------------------------------- *)

let CONDITION_COCYCLES_ZERO = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) Q
    (Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
        (H->(num->K#(num->K))->num->K#(num->K))->bool).
        residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        lift_condition_strict G n k rb (l,pl) Q /\
        lift_condition_residue_field G n k rb (l,pl) Q' /\
        lift_condition_pushforward G n k rb (l,pl) Q' Q
        ==> group_id(FST(product_module (group_carrier G)
                          (\g. hom_module k (free_module k {i | i < n},
                                             free_module k {i | i < n})))) IN
            condition_cocycles G n k rb pl Q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `{}:num->bool`; `\v:num g:H y:num->K. y`;
                 `\v:num. ring_0(k:K ring)`] TANGENT_COMBINATION_PRODUCT) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
  REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[condition_cocycles; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
    ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `{}:num->bool`]
    ARTINIAN_LOCAL_ALGEBRA_FIRST_ORDER) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `{}:num->bool`;
                 `\v:num. ring_0(k:K ring)`] FIRST_ORDER_TANGENT) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `deformation_lift (G:H group) n (k:K ring) rb (first_order_ring k {})
      FST (first_order_lift n k ({}:num->bool) rb
            (\v:num g:H y:num->K. y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIRST_ORDER_LIFT_DEFORMATION_LIFT THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `l:L ring`; `pl:L->K`;
                 `Q:(K#K)ring#(L->K#K)#(K#K->K)->
                    (H->(num->K#K)->num->K#K)->bool`;
                 `pushforward_lift n (first_order_ring (k:K ring) {})
                    (dual_numbers_ring k)
                    (first_order_tangent k ({}:num->bool)
                       (\v:num. ring_0 k))
                    (first_order_lift n k {} (rb:H->(num->K)->num->K)
                       (\v:num g:H y:num->K. y))`;
                 `tangent_combination n (k:K ring) (G:H group)
                    ({}:num->bool) (\v:num g:H y:num->K. y)
                    (\v:num. ring_0 k)`]
    TANGENT_LIFT_CONDITION_AGREE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DEFORMATION_LIFT_PUSHFORWARD THEN
      EXISTS_TAC `FST:K#(num->K)->K` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `{}:num->bool`]
        FIRST_ORDER_RING) THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS o
        check (fun th -> can (find_term ((=) `dual_numbers_ring(k:K ring)`))
                           (concl th))) THEN
      SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FIRST_ORDER_LIFT_PUSHFORWARD THEN
      MAP_EVERY EXISTS_TAC [`l:L ring`; `pl:L->K`] THEN
      ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [lift_condition_pushforward] o
    check (fun th -> is_comb(concl th) &&
      is_const(fst(strip_comb(concl th))) &&
      fst(dest_const(fst(strip_comb(concl th)))) =
      "lift_condition_pushforward")) THEN
  MAP_EVERY EXISTS_TAC
   [`\c. (pl:L->K) c,group_id(FST(free_module (k:K ring) ({}:num->bool)))`;
    `FST:K#(num->K)->K`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [lift_condition_residue_field] o
    check (fun th -> is_comb(concl th) &&
      is_const(fst(strip_comb(concl th))) &&
      fst(dest_const(fst(strip_comb(concl th)))) =
      "lift_condition_residue_field")) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FIRST_ORDER_RING_CARRIER; IN_CROSS;
              CARRIER_FREE_MODULE; IN_ELIM_THM; PAIR_EQ; EXTENSIONAL;
              NOT_IN_EMPTY; FUN_EQ_THM] THEN
  MESON_TAC[]);;

let DEFORMATIONS_COND_DUAL_NUMBERS = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) Q.
        residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        lift_condition_strict G n k rb (l,pl) Q
        ==> !d. d IN deformations_cond G n k rb
                       (dual_numbers_ring k,(\x. pl x,ring_0 k),FST) Q <=>
                ?c. c IN condition_cocycles G n k rb pl Q /\
                    d = deformation_class G n k rb (dual_numbers_ring k) FST
                          (tangent_lift n k rb c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
    ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`]
    DEFORMATIONS_DUAL_NUMBERS_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN crossed_homomorphisms (G:H group)
               (hom_module k (free_module k {i:num | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n})
                  (rb:H->(num->K)->num->K) rb)
        ==> (deformation_class G n k rb (dual_numbers_ring k) FST
               (tangent_lift n k rb c) IN
             deformations_cond G n k rb
               (dual_numbers_ring k,(\x. (pl:L->K) x,ring_0 k),FST) Q <=>
             c IN condition_cocycles G n k rb pl Q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[condition_cocycles; IN_ELIM_THM] THEN
    MATCH_MP_TAC IN_DEFORMATIONS_COND THEN
    MAP_EVERY EXISTS_TAC [`l:L ring`; `pl:L->K`] THEN
    ASM_SIMP_TAC[TANGENT_LIFT_DEFORMATION_LIFT];
    ALL_TAC] THEN
  X_GEN_TAC `d:(H->(num->K#K)->num->K#K)->bool` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:(H->(num->K#K)->num->K#K)->bool` o
      check (fun th -> is_forall(concl th) &&
        fst(dest_var(fst(dest_forall(concl th)))) = "d")) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[DEFORMATIONS_COND_SUBSET; SUBSET]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:H->(num->K)->num->K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:H->(num->K)->num->K` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:H->(num->K)->num->K` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(c:H->(num->K)->num->K) IN crossed_homomorphisms G
        (hom_module k (free_module k {i:num | i < n},
                       free_module k {i | i < n}))
        (hom_module_action G (free_module k {i | i < n})
           (rb:H->(num->K)->num->K) rb)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(c:H->(num->K)->num->K) IN
        condition_cocycles G n k rb (pl:L->K) Q` THEN
      SIMP_TAC[condition_cocycles; IN_ELIM_THM];
      ASM_SMT_TAC[]]]);;

let DEFORMATION_CONDITION_TANGENT = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) Q
    (Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
        (H->(num->K#(num->K))->num->K#(num->K))->bool).
        residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        lift_condition_strict G n k rb (l,pl) Q /\
        lift_condition_residue_field G n k rb (l,pl) Q' /\
        lift_condition_joint G n k rb (l,pl) Q' Q Q /\
        lift_condition_pushforward G n k rb (l,pl) Q' Q
        ==> submodule k (product_module (group_carrier G)
                          (\g. hom_module k (free_module k {i | i < n},
                                             free_module k {i | i < n})))
                        (condition_cocycles G n k rb pl Q) /\
            principal_crossed_homomorphisms G
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb)
            SUBSET condition_cocycles G n k rb pl Q /\
            condition_cocycles G n k rb pl Q SUBSET
            crossed_homomorphisms G
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb) /\
            !d. d IN deformations_cond G n k rb
                       (dual_numbers_ring k,(\x. pl x,ring_0 k),FST) Q <=>
                ?c. c IN condition_cocycles G n k rb pl Q /\
                    d = deformation_class G n k rb (dual_numbers_ring k) FST
                          (tangent_lift n k rb c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOM_MODULE o W CONJ) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:K ring`; `group_carrier(G:H group)`;
                 `\g:H. hom_module (k:K ring) (free_module k {i:num | i < n},
                                               free_module k {i | i < n})`]
    MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `FST(product_module (group_carrier(G:H group))
                   (\g. hom_module (k:K ring)
                     (free_module k {i:num | i < n},
                      free_module k {i | i < n})))`;
                 `SND(product_module (group_carrier(G:H group))
                   (\g. hom_module (k:K ring)
                     (free_module k {i:num | i < n},
                      free_module k {i | i < n})))`;
                 `crossed_homomorphisms (G:H group)
                    (hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n}))
                    (hom_module_action G (free_module k {i | i < n})
                       (rb:H->(num->K)->num->K) rb)`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`k:K ring`;
                   `FST(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`;
                   `SND(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`] th))
   [MODULE_1_SMUL; MODULE_0_SMUL; MODULE_NEG_SMUL] THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `condition_cocycles (G:H group) n (k:K ring) rb (pl:L->K) Q SUBSET
    crossed_homomorphisms G
      (hom_module k (free_module k {i:num | i < n},
                     free_module k {i | i < n}))
      (hom_module_action G (free_module k {i | i < n})
         (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [SIMP_TAC[condition_cocycles; SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN condition_cocycles (G:H group) n (k:K ring) rb (pl:L->K) Q
        ==> x IN group_carrier(FST(product_module (group_carrier G)
                   (\g. hom_module k (free_module k {i:num | i < n},
                                      free_module k {i | i < n}))))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`FST(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`;
                   `k:K ring`;
                   `SND(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))`;
                   `condition_cocycles (G:H group) n (k:K ring) rb (pl:L->K)
                      Q`] submodule) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET];
      MATCH_MP_TAC CONDITION_COCYCLES_ZERO THEN
      MAP_EVERY EXISTS_TAC
       [`l:L ring`;
        `Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
            (H->(num->K#(num->K))->num->K#(num->K))->bool`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:H->(num->K)->num->K` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_inv (FST(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))) x =
        group_mul (FST(product_module (group_carrier G)
                     (\g. hom_module k
                       (free_module k {i | i < n},
                        free_module k {i | i < n}))))
          (SND(product_module (group_carrier G)
                (\g. hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n})))
             (ring_neg k (ring_1 k)) x)
          (SND(product_module (group_carrier G)
                (\g. hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n})))
             (ring_0 k) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_1; GROUP_INV; GROUP_MUL_RID];
        MATCH_MP_TAC CONDITION_COCYCLES_PAIR THEN
        MAP_EVERY EXISTS_TAC
         [`l:L ring`;
          `Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
              (H->(num->K#(num->K))->num->K#(num->K))->bool`] THEN
        ASM_SIMP_TAC[RING_NEG; RING_1; RING_0]];
      MAP_EVERY X_GEN_TAC
       [`x:H->(num->K)->num->K`; `y:H->(num->K)->num->K`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (FST(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n})))) x y =
        group_mul (FST(product_module (group_carrier G)
                     (\g. hom_module k
                       (free_module k {i | i < n},
                        free_module k {i | i < n}))))
          (SND(product_module (group_carrier G)
                (\g. hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n})))
             (ring_1 k) x)
          (SND(product_module (group_carrier G)
                (\g. hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n})))
             (ring_1 k) y)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC CONDITION_COCYCLES_PAIR THEN
        MAP_EVERY EXISTS_TAC
         [`l:L ring`;
          `Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
              (H->(num->K#(num->K))->num->K#(num->K))->bool`] THEN
        ASM_SIMP_TAC[RING_1]];
      MAP_EVERY X_GEN_TAC [`a:K`; `x:H->(num->K)->num->K`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `SND(product_module (group_carrier(G:H group))
              (\g. hom_module (k:K ring) (free_module k {i:num | i < n},
                                         free_module k {i | i < n}))) a x =
        group_mul (FST(product_module (group_carrier G)
                     (\g. hom_module k
                       (free_module k {i | i < n},
                        free_module k {i | i < n}))))
          (SND(product_module (group_carrier G)
                (\g. hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n}))) a x)
          (SND(product_module (group_carrier G)
                (\g. hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n})))
             (ring_0 k) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_RID] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC GROUP_MUL_RID THEN ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[SUBSET];
        MATCH_MP_TAC CONDITION_COCYCLES_PAIR THEN
        MAP_EVERY EXISTS_TAC
         [`l:L ring`;
          `Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
              (H->(num->K#(num->K))->num->K#(num->K))->bool`] THEN
        ASM_SIMP_TAC[RING_0]]];
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
      ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`]
      DEFORMATIONS_DUAL_NUMBERS_CROSSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. c IN crossed_homomorphisms (G:H group)
                 (hom_module k (free_module k {i:num | i < n},
                                free_module k {i | i < n}))
                 (hom_module_action G (free_module k {i | i < n})
                    (rb:H->(num->K)->num->K) rb)
          ==> (deformation_class G n k rb (dual_numbers_ring k) FST
                 (tangent_lift n k rb c) IN
               deformations_cond G n k rb
                 (dual_numbers_ring k,(\x. (pl:L->K) x,ring_0 k),FST) Q <=>
               c IN condition_cocycles G n k rb pl Q)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[condition_cocycles; IN_ELIM_THM] THEN
      MATCH_MP_TAC IN_DEFORMATIONS_COND THEN
      MAP_EVERY EXISTS_TAC [`l:L ring`; `pl:L->K`] THEN
      ASM_SIMP_TAC[TANGENT_LIFT_DEFORMATION_LIFT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_id(FST(product_module (group_carrier(G:H group))
                    (\g. hom_module (k:K ring)
                           (free_module k {i:num | i < n},
                            free_module k {i | i < n})))) IN
      condition_cocycles G n k rb (pl:L->K) Q`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONDITION_COCYCLES_ZERO THEN
      MAP_EVERY EXISTS_TAC
       [`l:L ring`;
        `Q':(K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
            (H->(num->K#(num->K))->num->K#(num->K))->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `c:H->(num->K)->num->K` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(c:H->(num->K)->num->K) IN crossed_homomorphisms (G:H group)
          (hom_module k (free_module k {i:num | i < n},
                         free_module k {i | i < n}))
          (hom_module_action G (free_module k {i | i < n})
             (rb:H->(num->K)->num->K) rb)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET; SUBSET];
        ALL_TAC] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(c:H->(num->K)->num->K) IN crossed_homomorphisms (G:H group)
          (hom_module k (free_module k {i:num | i < n},
                         free_module k {i | i < n}))
          (hom_module_action G (free_module k {i | i < n})
             (rb:H->(num->K)->num->K) rb)`))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "condition_cocycles")) (concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "deformations_cond")) (concl th))) THEN
      SUBGOAL_THEN
       `deformation_class (G:H group) n (k:K ring) rb (dual_numbers_ring k) FST
          (tangent_lift n k rb (c:H->(num->K)->num->K)) =
        deformation_class G n k rb (dual_numbers_ring k) FST
          (tangent_lift n k rb
             (group_id(FST(product_module (group_carrier G)
                      (\g. hom_module k (free_module k {i:num | i < n},
                                         free_module k {i | i < n}))))))`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL
           [`c:H->(num->K)->num->K`;
            `group_id(FST(product_module (group_carrier(G:H group))
                        (\g. hom_module (k:K ring)
                               (free_module k {i:num | i < n},
                                free_module k {i | i < n}))))`] o
           check (fun th -> length(fst(strip_forall(concl th))) = 2 &&
             can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "principal_crossed_homomorphisms"))
               (concl th))) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          REWRITE_TAC[group_div] THEN ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID];
        FIRST_ASSUM(MP_TAC o SPEC
           `group_id(FST(product_module (group_carrier(G:H group))
                        (\g. hom_module (k:K ring)
                               (free_module k {i:num | i < n},
                                free_module k {i | i < n}))))` o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "condition_cocycles")) (concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "deformations_cond")) (concl th))) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]];
      X_GEN_TAC `d:(H->(num->K#K)->num->K#K)->bool` THEN EQ_TAC THENL
       [DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `d:(H->(num->K#K)->num->K#K)->bool` o
          check (fun th -> is_forall(concl th) &&
            fst(dest_var(fst(dest_forall(concl th)))) = "d" &&
            is_imp(snd(dest_forall(concl th))) &&
            is_exists(rand(snd(dest_forall(concl th)))))) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[DEFORMATIONS_COND_SUBSET; SUBSET]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:H->(num->K)->num->K` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `c:H->(num->K)->num->K` THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `c:H->(num->K)->num->K` o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "condition_cocycles")) (concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "deformations_cond")) (concl th))) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[]];
        DISCH_THEN(X_CHOOSE_THEN `c:H->(num->K)->num->K` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `c:H->(num->K)->num->K` o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "condition_cocycles")) (concl th) &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "deformations_cond")) (concl th))) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[SUBSET];
          DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]]]);;
