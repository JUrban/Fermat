(* ========================================================================= *)
(* Group cohomology of products, directed unions and support decompositions. *)
(* Generic tools for the local coordinates of the idele cohomology           *)
(* (FLT/ideleclass_reciprocity.ml).                                          *)
(*                                                                           *)
(* A family of module isomorphisms f i : M i -> N i gives the componentwise  *)
(* isomorphism of the product modules (MODULE_ISOMORPHISM_PRODUCT_MODULE).   *)
(* For G-modules M i (i in k, any index set) with the componentwise action,  *)
(* the projections induce an isomorphism from H^n(G, prod M i) onto the      *)
(* product of the H^n(G, M i) (GROUP_COHOMOLOGY_PRODUCT_MODULE; the          *)
(* continuous version for a finite power of one module is                    *)
(* GROUP_CONTINUOUS_COHOMOLOGY_PRODUCT_MODULE in FLT/contduality.ml): a      *)
(* family of cochains glues to a cochain of the product, and a cochain of    *)
(* the product is a coboundary when all its components are. For G finite and *)
(* a directed family of G-submodules A i covering M, every class of H^n(G,   *)
(* M) comes from some H^n(G, A i) (GROUP_COHOMOLOGY_DIRECTED_UNION): a       *)
(* cochain has finitely many values, since it depends only on the first n    *)
(* entries of a tuple, so it takes values in one A i, and it is a cocycle    *)
(* there because the coboundary commutes with the inclusion.                 *)
(*                                                                           *)
(* Support decompositions. Let G act on a set X by b, and let e x (x in X)   *)
(* be module endomorphisms of a G-module M with g(e x m) = e (b g x) (g m),  *)
(* such that m is determined by the e x m and any family u x in the images   *)
(* of the e x comes from one m; let R be a set of representatives of the     *)
(* orbits. GROUP_MODULE_DECOMPOSITION_COINDUCED (Library) makes M the        *)
(* product over x0 in R of the modules coinduced from the stabilizers of x0  *)
(* to M_x0 = e x0 (M). With the product theorem and Shapiro's lemma          *)
(* (GROUP_SHAPIRO_ALL, FLT/contcohomology.ml), H^n(G, M) is then the         *)
(* product of the H^n(G_x0, M_x0), the coordinate at x0 being the            *)
(* compatible map along G_x0 -> G with e x0 (GROUP_COHOMOLOGY_DECOMPOSITION; *)
(* the coordinates of ideles at places). For actions a1 on s and a2 on t,    *)
(* the action on the disjoint union IMAGE INL s UNION IMAGE INR t is an      *)
(* action (GROUP_ACTION_SUM), and orbit representatives on the two parts     *)
(* give representatives on the union (GROUP_ORBIT_REPRESENTATIVES_SUM).      *)
(*                                                                           *)
(* The file loads FLT/contcohomology.ml.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

needs "FLT/contcohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Products of modules and of G-modules. Semilocal injectivity in any        *)
(* degree: if e is a G-module isomorphism of M onto the product of the       *)
(* co-induced modules Coind_(h i)^G X i, a class of H^n(G,M) whose           *)
(* restriction to every h i, pushed to X i by the Shapiro evaluation m |-> e *)
(* m i 1, vanishes is trivial (GROUP_COHOMOLOGY_SEMILOCAL_INJECTIVE).        *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_PRODUCT_MODULE = prove
 (`!r G k (M:J->B group#(A->B->B)) (act:J->K->B->B) n.
        (!i. i IN k ==> group_module r G (M i) (act i))
        ==> module_isomorphism r
             (group_cohomology G (product_module k M)
                (\g x. RESTRICTION k (\i. act i g (x i))) n,
              product_module k (\i. group_cohomology G (M i) (act i) n))
             (\x. RESTRICTION k
                   (\i. group_cohomology_map G (M i) (act i) n (\y. y i) x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `P = product_module (k:J->bool) (M:J->B group#(A->B->B))` THEN
  ABBREV_TAC
   `actP = \g (x:J->B). RESTRICTION (k:J->bool)
                         (\i. (act:J->K->B->B) i g (x i))` THEN
  SUBGOAL_THEN
   `group_module r (G:K group) (P:(J->B)group#(A->(J->B)->(J->B))) actP`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "actP"] THEN
    MATCH_MP_TAC GROUP_MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN k ==> module r ((M:J->B group#(A->B->B)) i)) /\
    module r (P:(J->B)group#(A->(J->B)->(J->B)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(P:(J->B)group#(A->(J->B)->(J->B)))) =
    cartesian_product k
      (\i:J. group_carrier(FST((M:J->B group#(A->B->B)) i))) /\
    group_id(FST P) = RESTRICTION k (\i:J. group_id(FST(M i)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[product_module; PRODUCT_GROUP; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> group_module_homomorphism r (G:K group)
             (P:(J->B)group#(A->(J->B)->(J->B)),
              (M:J->B group#(A->B->B)) i)
             (actP,(act:J->K->B->B) i) (\y:J->B. y i)`
  (LABEL_TAC "proj") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN
      MP_TAC(ISPECL [`r:A ring`; `k:J->bool`;
                     `M:J->B group#(A->B->B)`; `i:J`]
        MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "actP" THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d i. i IN k
          ==> group_cochain_map (G:K group) d (\y:J->B. y i)
                (group_id(FST(group_cochains G
                   (P:(J->B)group#(A->(J->B)->(J->B))) d))) =
              group_id(FST(group_cochains G
                ((M:J->B group#(A->B->B)) i) d))`
  (LABEL_TAC "projid") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `module (r:A ring) ((M:J->B group#(A->B->B)) i)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP GROUP_COCHAINS (ASSUME
      `module (r:A ring) (P:(J->B)group#(A->(J->B)->(J->B)))`)] THEN
    REWRITE_TAC[MATCH_MP GROUP_COCHAINS (ASSUME
      `module (r:A ring) ((M:J->B group#(A->B->B)) i)`)] THEN
    ASM_REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d a b. a IN group_carrier(FST(group_cochains (G:K group)
                (P:(J->B)group#(A->(J->B)->(J->B))) d)) /\
            b IN group_carrier(FST(group_cochains G P d)) /\
            (!i. i IN k
                 ==> group_cochain_map G d (\y:J->B. y i) a =
                     group_cochain_map G d (\y:J->B. y i) b)
            ==> a = b`
  (LABEL_TAC "projeq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `P:(J->B)group#(A->(J->B)->(J->B))`; `d:num`;
                   `a:(num->K)->J->B`; `b:(num->K)->J->B`]
      GROUP_COCHAINS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`k:J->bool`;
      `\i:J. group_carrier(FST((M:J->B group#(A->B->B)) i))`] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `(a:(num->K)->J->B) IN group_carrier(FST(group_cochains G
           (P:(J->B)group#(A->(J->B)->(J->B))) d))` THEN
      REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
        `module (r:A ring) (P:(J->B)group#(A->(J->B)->(J->B)))`)] THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC
       `(b:(num->K)->J->B) IN group_carrier(FST(group_cochains G
           (P:(J->B)group#(A->(J->B)->(J->B))) d))` THEN
      REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
        `module (r:A ring) (P:(J->B)group#(A->(J->B)->(J->B)))`)] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:J`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM `t:num->K`) THEN
      ASM_SIMP_TAC[group_cochain_map; RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d (bq:J->(num->K)->B).
        (!i. i IN k ==> bq i IN group_carrier(FST(group_cochains G
                                 ((M:J->B group#(A->B->B)) i) d)))
        ==> RESTRICTION (group_tuples G d)
              (\t. RESTRICTION k (\i. bq i t)) IN
            group_carrier(FST(group_cochains G
              (P:(J->B)group#(A->(J->B)->(J->B))) d)) /\
            !i. i IN k
                ==> group_cochain_map G d (\y:J->B. y i)
                      (RESTRICTION (group_tuples G d)
                         (\t. RESTRICTION k (\i. bq i t))) = bq i`
  (LABEL_TAC "tuple") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. i IN k
          ==> (bq:J->(num->K)->B) i IN EXTENSIONAL (group_tuples G d) /\
              (!t. t IN group_tuples G d
                   ==> bq i t IN
                       group_carrier(FST((M:J->B group#(A->B->B)) i))) /\
              (!x y. (!j. j < d ==> x j = y j) ==> bq i x = bq i y)`
    (LABEL_TAC "bbc") THENL
     [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term ((=) `bq:J->(num->K)->B`))
                             (concl th))) THEN
      SUBGOAL_THEN `module (r:A ring) ((M:J->B group#(A->B->B)) i)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
        `module (r:A ring) ((M:J->B group#(A->B->B)) i)`)] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
        `module (r:A ring) (P:(J->B)group#(A->(J->B)->(J->B)))`)] THEN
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
        X_GEN_TAC `i:J` THEN DISCH_TAC THEN
        USE_THEN "bbc" (MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J`) THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      USE_THEN "bbc" (MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J`) THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[group_cochain_map; FUN_EQ_THM] THEN
      X_GEN_TAC `t:num->K` THEN REWRITE_TAC[RESTRICTION] THEN BETA_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d c. c IN group_carrier(FST(group_cochains (G:K group)
                (P:(J->B)group#(A->(J->B)->(J->B))) d)) /\
          (!i. i IN k
               ==> group_cochain_map G d (\y:J->B. y i) c IN
                   group_coboundaries G ((M:J->B group#(A->B->B)) i)
                     ((act:J->K->B->B) i) d)
          ==> c IN group_coboundaries G P actP d`
  (LABEL_TAC "kern") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[group_coboundaries; IN_SING] THEN
      REPEAT STRIP_TAC THEN
      USE_THEN "projeq" (MATCH_MP_TAC o SPEC `0`) THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      USE_THEN "projid" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    REWRITE_TAC[group_coboundaries; group_image; IN_IMAGE] THEN
    X_GEN_TAC `c:(num->K)->J->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `bq:J->(num->K)->B` (LABEL_TAC "bq") o
       REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
    USE_THEN "tuple" (MP_TAC o SPECL [`d:num`; `bq:J->(num->K)->B`]) THEN
    ANTS_TAC THENL [USE_THEN "bq" (fun th -> MESON_TAC[th]); STRIP_TAC] THEN
    EXISTS_TAC `RESTRICTION (group_tuples G d)
                  (\t. RESTRICTION k (\i. (bq:J->(num->K)->B) i t))` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "projeq" (MATCH_MP_TAC o SPEC `SUC d`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      USE_THEN "bq" (MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J`) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                     `P:(J->B)group#(A->(J->B)->(J->B))`;
                     `actP:K->(J->B)->(J->B)`;
                     `(M:J->B group#(A->B->B)) i`;
                     `(act:J->K->B->B) i`; `\y:J->B. y i`; `d:num`;
                     `RESTRICTION (group_tuples G d)
                       (\t. RESTRICTION k
                             (\i. (bq:J->(num->K)->B) i t))`]
        GROUP_COBOUNDARY_COCHAIN_MAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (group_cohomology (G:K group)
        (P:(J->B)group#(A->(J->B)->(J->B))) (actP:K->(J->B)->(J->B)) n,
      product_module k (\i:J. group_cohomology G
                                ((M:J->B group#(A->B->B)) i)
                                ((act:J->K->B->B) i) n))
     (\x. RESTRICTION k (\i. group_cohomology_map G (M i) (act i) n
                               (\y:J->B. y i) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
       `group_cohomology (G:K group)
          (P:(J->B)group#(A->(J->B)->(J->B))) (actP:K->(J->B)->(J->B)) n`;
       `\i:J. group_cohomology (G:K group)
               ((M:J->B group#(A->B->B)) i) ((act:J->K->B->B) i) n`;
       `\i:J. group_cohomology_map (G:K group)
                ((M:J->B group#(A->B->B)) i) ((act:J->K->B->B) i) n
                (\y:J->B. y i)`;
       `k:J->bool`] MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
       `P:(J->B)group#(A->(J->B)->(J->B))`; `actP:K->(J->B)->(J->B)`;
       `(M:J->B group#(A->B->B)) i`; `(act:J->K->B->B) i`;
       `\y:J->B. y i`; `n:num`]
      GROUP_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GSYM
                  GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT; group_epimorphism] THEN
  FIRST_ASSUM(ASSUME_TAC o
              MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K)->J->B)->bool` THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `P:(J->B)group#(A->(J->B)->(J->B))`;
                   `actP:K->(J->B)->(J->B)`; `n:num`]
      CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> LABEL_TAC "k0" (CONJUNCT2 th) THEN
                         MP_TAC(CONJUNCT1 th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->J->B`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `P:(J->B)group#(A->(J->B)->(J->B))`;
                   `actP:K->(J->B)->(J->B)`; `n:num`]
      GROUP_COHOMOLOGY_CLASS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))] THEN
      REWRITE_TAC[MATCH_MP (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))
        (ASSUME `(c:(num->K)->J->B) IN group_cocycles G
                   (P:(J->B)group#(A->(J->B)->(J->B))) actP n`)]) THEN
    USE_THEN "kern" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(c:(num->K)->J->B) IN group_cocycles G
                     (P:(J->B)group#(A->(J->B)->(J->B))) actP n` THEN
      REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_module r (G:K group) ((M:J->B group#(A->B->B)) i)
                   ((act:J->K->B->B) i)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_cochain_map (G:K group) n (\y:J->B. y i) c IN
      group_cocycles G ((M:J->B group#(A->B->B)) i) ((act:J->K->B->B) i) n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_COCHAIN_MAP_COCYCLES THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `P:(J->B)group#(A->(J->B)->(J->B))`;
        `actP:K->(J->B)->(J->B)`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "k0" (MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J`) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
       `P:(J->B)group#(A->(J->B)->(J->B))`; `actP:K->(J->B)->(J->B)`;
       `(M:J->B group#(A->B->B)) i`; `(act:J->K->B->B) i`;
       `\y:J->B. y i`; `n:num`]
      GROUP_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c:(num->K)->J->B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
       `(M:J->B group#(A->B->B)) i`; `(act:J->K->B->B) i`; `n:num`]
      GROUP_COHOMOLOGY_CLASS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))] THEN
      REWRITE_TAC[MATCH_MP (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))
        (ASSUME `group_cochain_map (G:K group) n (\y:J->B. y i) c IN
                 group_cocycles G ((M:J->B group#(A->B->B)) i)
                   ((act:J->K->B->B) i) n`)]);
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "group_homomorphism")) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; product_module; PRODUCT_GROUP; FST; IN_IMAGE] THEN
  X_GEN_TAC `y:J->((num->K)->B)->bool` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yext") (LABEL_TAC "ycomp")) THEN
  SUBGOAL_THEN
   `?cq. !i. i IN k
             ==> (cq:J->(num->K)->B) i IN
                 group_cocycles G ((M:J->B group#(A->B->B)) i)
                   ((act:J->K->B->B) i) n /\
                 (y:J->((num->K)->B)->bool) i =
                 right_coset
                  (subgroup_generated (FST(group_cochains G (M i) n))
                     (group_cocycles G (M i) (act i) n))
                  (group_coboundaries G (M i) (act i) n)
                  (cq i)`
  (X_CHOOSE_THEN `cq:J->(num->K)->B` (LABEL_TAC "cq")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    USE_THEN "ycomp" (MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J`) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `(M:J->B group#(A->B->B)) i`; `(act:J->K->B->B) i`;
                   `n:num`]
      CARRIER_GROUP_COHOMOLOGY) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "tuple" (MP_TAC o SPECL [`n:num`; `cq:J->(num->K)->B`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    USE_THEN "cq" (MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J`) THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tupi"))] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples G n)
      (\t. RESTRICTION k (\i. (cq:J->(num->K)->B) i t)) IN
    group_cocycles G (P:(J->B)group#(A->(J->B)->(J->B))) actP n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
    USE_THEN "projeq" (MATCH_MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `P:(J->B)group#(A->(J->B)->(J->B))`;
                   `actP:K->(J->B)->(J->B)`; `(M:J->B group#(A->B->B)) i`;
                   `(act:J->K->B->B) i`; `\y:J->B. y i`; `n:num`;
                   `RESTRICTION (group_tuples G n)
                     (\t. RESTRICTION k (\i. (cq:J->(num->K)->B) i t))`]
      GROUP_COBOUNDARY_COCHAIN_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "tupi" (fun th ->
                     REWRITE_TAC[MATCH_MP th (ASSUME `(i:J) IN k`)]) THEN
    USE_THEN "projid" (fun th ->
                     REWRITE_TAC[MATCH_MP th (ASSUME `(i:J) IN k`)]) THEN
    USE_THEN "cq" (MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J`) THEN
    REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> group_cohomology_map G ((M:J->B group#(A->B->B)) i)
              ((act:J->K->B->B) i) n (\y:J->B. y i)
              (right_coset (subgroup_generated (FST(group_cochains G
                   (P:(J->B)group#(A->(J->B)->(J->B))) n))
                  (group_cocycles G P actP n))
               (group_coboundaries G P actP n)
               (RESTRICTION (group_tuples G n)
                  (\t. RESTRICTION k (\i. (cq:J->(num->K)->B) i t)))) =
            (y:J->((num->K)->B)->bool) i`
  (LABEL_TAC "comp") THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    USE_THEN "cq" (MP_TAC o C MP (ASSUME `(i:J) IN k`) o SPEC `i:J`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
       `P:(J->B)group#(A->(J->B)->(J->B))`; `actP:K->(J->B)->(J->B)`;
       `(M:J->B group#(A->B->B)) i`; `(act:J->K->B->B) i`;
       `\y:J->B. y i`; `n:num`]
      GROUP_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `RESTRICTION (group_tuples G n)
        (\t. RESTRICTION k (\i. (cq:J->(num->K)->B) i t))` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "tupi" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(i:J) IN k`)]);
    ALL_TAC] THEN
  EXISTS_TAC
   `right_coset (subgroup_generated (FST(group_cochains G
                   (P:(J->B)group#(A->(J->B)->(J->B))) n))
                  (group_cocycles G P actP n))
               (group_coboundaries G P actP n)
               (RESTRICTION (group_tuples G n)
                  (\t. RESTRICTION k (\i. (cq:J->(num->K)->B) i t)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`k:J->bool`;
      `\i:J. group_carrier(FST(group_cohomology (G:K group)
                ((M:J->B group#(A->B->B)) i) ((act:J->K->B->B) i) n))`] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    USE_THEN "comp" (fun th -> SIMP_TAC[th; RESTRICTION]) THEN
    USE_THEN "ycomp" (fun th -> SIMP_TAC[th]);
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `P:(J->B)group#(A->(J->B)->(J->B))`;
                   `actP:K->(J->B)->(J->B)`; `n:num`]
      CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `RESTRICTION (group_tuples G n)
                  (\t. RESTRICTION k (\i. (cq:J->(num->K)->B) i t))` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Directed unions of submodules, for a finite group.                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_DIRECTED_UNION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (s:I->bool) (A:I->B->bool) n z.
        group_module r G M act /\ FINITE(group_carrier G) /\ ~(s = {}) /\
        (!i. i IN s ==> group_submodule r G M act (A i)) /\
        (!i j. i IN s /\ j IN s
               ==> ?l. l IN s /\ A i SUBSET A l /\ A j SUBSET A l) /\
        group_carrier(FST M) SUBSET UNIONS (IMAGE A s) /\
        z IN group_carrier(FST(group_cohomology G M act n))
        ==> ?i y. i IN s /\
                  y IN group_carrier(FST(group_cohomology G
                         (subgroup_generated (FST M) (A i),SND M) act n)) /\
                  group_cohomology_map G M act n (\x. x) y = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dir") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uni") ASSUME_TAC) THEN
  SUBGOAL_THEN `module (r:A ring) (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!V. FINITE V
        ==> V SUBSET group_carrier(FST(M:B group#(A->B->B)))
            ==> ?i. i IN s /\ V SUBSET (A:I->B->bool) i`
  (LABEL_TAC "fin") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[EMPTY_SUBSET] THEN ASM_MESON_TAC[MEMBER_NOT_EMPTY];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:B`; `V:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)) THEN
    DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC(MP ih (ASSUME
      `(V:B->bool) SUBSET group_carrier(FST(M:B group#(A->B->B)))`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:I` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?j. j IN s /\ (v:B) IN (A:I->B->bool) j`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "uni" MP_TAC THEN
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "dir" (MP_TAC o C MP (CONJ (ASSUME `(i:I) IN s`)
      (ASSUME `(j:I) IN s`)) o SPECL [`i:I`; `j:I`]) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:I` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `l:I` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(A:I->B->bool) j SUBSET A l`; `(v:B) IN (A:I->B->bool) j`] THEN
      SET_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`(A:I->B->bool) i SUBSET A l`;
        `(V:B->bool) SUBSET (A:I->B->bool) i`] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `z IN group_carrier(FST(group_cohomology G (M:B group#(A->B->B))
                            (act:K->B->B) n))` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN
    group_carrier(FST(group_cochains G (M:B group#(A->B->B)) n))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:(num->K)->B) IN group_cocycles G (M:B group#(A->B->B))
                           (act:K->B->B) n` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[MATCH_MP IN_GROUP_COCHAINS (ASSUME
    `module (r:A ring) (M:B group#(A->B->B))`)] (ASSUME
    `(c:(num->K)->B) IN
     group_carrier(FST(group_cochains G (M:B group#(A->B->B)) n))`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "agree"))) THEN
  SUBGOAL_THEN
   `FINITE {(c:(num->K)->B) t | t IN group_tuples G n} /\
    {c t | t IN group_tuples G n} SUBSET
    group_carrier(FST(M:B group#(A->B->B)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (c:(num->K)->B)
        {t:num->K | (!i. (i:num) < n ==> t i IN group_carrier G) /\
                    (!i. ~((i:num) < n) ==> t i = ARB)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      MP_TAC(INST [`ARB:K`,`d:K`]
       (ISPECL [`{i:num | i < n}`; `group_carrier(G:K group)`]
               FINITE_FUNSPACE)) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:num. if i < n then (t:num->K) i else ARB` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "agree" MATCH_MP_TAC THEN SIMP_TAC[];
      UNDISCH_TAC `(t:num->K) IN group_tuples G n` THEN
      SIMP_TAC[IN_GROUP_TUPLES]];
    ALL_TAC] THEN
  USE_THEN "fin"
   (MP_TAC o C MP (ASSUME
      `{(c:(num->K)->B) t | t IN group_tuples G n} SUBSET
       group_carrier(FST(M:B group#(A->B->B)))`) o
    C MP (ASSUME `FINITE {(c:(num->K)->B) t | t IN group_tuples G n}`) o
    SPEC `{(c:(num->K)->B) t | t IN group_tuples G n}`) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:I` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:I` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_submodule r (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                    ((A:I->B->bool) i)`
  ASSUME_TAC THENL [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `(A:I->B->bool) i`]
    GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `N = (subgroup_generated (FST(M:B group#(A->B->B))) ((A:I->B->bool) i),
         SND M)` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(funpow 3 CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(funpow 4 CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `module (r:A ring) (N:B group#(A->B->B)) /\
    group_carrier(FST N) = (A:I->B->bool) i /\
    group_id(FST N) = group_id(FST(M:B group#(A->B->B)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[group_module];
      EXPAND_TAC "N" THEN REWRITE_TAC[FST] THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP];
      EXPAND_TAC "N" THEN REWRITE_TAC[FST; SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN
    group_carrier(FST(group_cochains G (N:B group#(A->B->B)) n))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS (ASSUME
      `module (r:A ring) (N:B group#(A->B->B))`)] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `{(c:(num->K)->B) t | t IN group_tuples G n} SUBSET
      (A:I->B->bool) i` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN group_cocycles G (N:B group#(A->B->B))
                         (act:K->B->B) n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:B group#(A->B->B)`;
                   `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `\x:B. x`; `n:num`; `c:(num->K)->B`]
      GROUP_COBOUNDARY_COCHAIN_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `n:num`; `c:(num->K)->B`] GROUP_COCHAIN_MAP_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:B group#(A->B->B)`;
                   `SUC n`;
                   `group_coboundary G (N:B group#(A->B->B))
                      (act:K->B->B) n c`] GROUP_COCHAIN_MAP_ID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `(c:(num->K)->B) IN group_cocycles G (M:B group#(A->B->B))
                           (act:K->B->B) n` THEN
    REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MATCH_MP GROUP_COCHAINS (ASSUME
      `module (r:A ring) (M:B group#(A->B->B))`)] THEN
    REWRITE_TAC[MATCH_MP GROUP_COCHAINS (ASSUME
      `module (r:A ring) (N:B group#(A->B->B))`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `right_coset (subgroup_generated
                  (FST(group_cochains G (N:B group#(A->B->B)) n))
                  (group_cocycles G N (act:K->B->B) n))
                (group_coboundaries G N act n) (c:(num->K)->B)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:B group#(A->B->B)`;
                   `act:K->B->B`; `n:num`] CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `c:(num->K)->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:B group#(A->B->B)`;
                 `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x:B. x`; `n:num`] GROUP_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `n:num`; `c:(num->K)->B`] GROUP_COCHAIN_MAP_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Support decompositions: the cohomology as a product over orbits.          *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_DECOMPOSITION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) X (b:K->Z->Z) e R n.
        group_module r G M act /\ group_action G X b /\
        (!x. x IN X ==> module_homomorphism r (M,M) (e x)) /\
        (!g x m. g IN group_carrier G /\ x IN X /\ m IN group_carrier(FST M)
                 ==> act g (e x m) = e (b g x) (act g m)) /\
        (!m m'. m IN group_carrier(FST M) /\ m' IN group_carrier(FST M) /\
                (!x. x IN X ==> e x m = e x m') ==> m = m') /\
        (!u. (!x. x IN X ==> u x IN IMAGE (e x) (group_carrier(FST M)))
             ==> ?m. m IN group_carrier(FST M) /\
                     !x. x IN X ==> e x m = u x) /\
        R SUBSET X /\
        (!x. x IN X ==> ?!x0. x0 IN R /\ group_orbit G X b x x0)
        ==> module_isomorphism r
             (group_cohomology G M act n,
              product_module R
               (\x0. group_cohomology
                      (subgroup_generated G (group_stabilizer G b x0))
                      (subgroup_generated (FST M)
                         (IMAGE (e x0) (group_carrier(FST M))),SND M)
                      act n))
             (\x. RESTRICTION R
                   (\x0. group_compatible_cohomology_map
                          (subgroup_generated G (group_stabilizer G b x0))
                          (subgroup_generated (FST M)
                             (IMAGE (e x0) (group_carrier(FST M))),SND M)
                          act n (\g. g) (e x0) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
   `group_module r (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x0. x0 IN R
         ==> group_stabilizer G (b:K->Z->Z) x0 subgroup_of (G:K group) /\
             group_module r (subgroup_generated G (group_stabilizer G b x0))
              (subgroup_generated (FST(M:B group#(A->B->B)))
                 (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
              (act:K->B->B)`
  (LABEL_TAC "fac") THENL
   [X_GEN_TAC `x0:Z` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_MODULE_DECOMPOSITION_FACTOR THEN
    EXISTS_TAC `X:Z->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0. x0 IN R
         ==> group_module r (G:K group)
              (group_coinduced G (group_stabilizer G (b:K->Z->Z) x0)
                 (subgroup_generated (FST(M:B group#(A->B->B)))
                    (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
                 (act:K->B->B))
              (group_coinduced_action G)`
  (LABEL_TAC "cmod") THENL
   [X_GEN_TAC `x0:Z` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
    USE_THEN "fac" (MATCH_ACCEPT_TAC o C MP (ASSUME `(x0:Z) IN R`) o
                    SPEC `x0:Z`);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `X:Z->bool`; `b:K->Z->Z`; `e:Z->B->B`;
                 `R:Z->bool`] GROUP_MODULE_DECOMPOSITION_COINDUCED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `P = product_module (R:Z->bool)
          (\x0. group_coinduced (G:K group)
                 (group_stabilizer G (b:K->Z->Z) x0)
                 (subgroup_generated (FST(M:B group#(A->B->B)))
                    (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
                 (act:K->B->B))` THEN
  ABBREV_TAC
   `actP = \g (z:Z->K->B). RESTRICTION (R:Z->bool)
             (\x0. group_coinduced_action (G:K group) g (z x0))` THEN
  ABBREV_TAC
   `dph = \m:B. RESTRICTION (R:Z->bool)
            (\x0. RESTRICTION (group_carrier(G:K group))
                    (\y. (e:Z->B->B) x0 ((act:K->B->B) y m)))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_module_homomorphism] o
    check (fun th ->
      name_of(fst(strip_comb(concl th))) = "group_module_homomorphism")) THEN
  SUBGOAL_THEN
   `!m m'. m IN group_carrier(FST(M:B group#(A->B->B))) /\
           m' IN group_carrier(FST M) /\
           (dph:B->Z->K->B) m = dph m' ==> m = m'`
  (LABEL_TAC "inj") THENL
   [EXPAND_TAC "dph" THEN REWRITE_TAC[] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (G:K group)
      (P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))) actP`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "actP"] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `R:Z->bool`;
      `\x0. group_coinduced (G:K group)
             (group_stabilizer G (b:K->Z->Z) x0)
             (subgroup_generated (FST(M:B group#(A->B->B)))
                (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
             (act:K->B->B)`;
      `\x0:Z. (group_coinduced_action (G:K group):K->(K->B)->(K->B))`]
     GROUP_MODULE_PRODUCT_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "cmod" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (r:A ring) (P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism r
      (M:B group#(A->B->B),P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))) dph`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))`;
                 `dph:B->Z->K->B`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dps:(Z->K->B)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))))
        ==> (dps:(Z->K->B)->B) y IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\
          y IN group_carrier(FST(P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))))
          ==> (actP:K->(Z->K->B)->(Z->K->B)) g y IN group_carrier(FST P)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
     `group_module r (G:K group)
        (P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))) actP`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism r (G:K group)
     (P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B)),M:B group#(A->B->B))
     (actP,act:K->B->B) dps`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `y:Z->K->B`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`;
                 `P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))`;
                 `actP:K->(Z->K->B)->(Z->K->B)`;
                 `dph:B->Z->K->B`; `dps:(Z->K->B)->B`; `n:num`]
    GROUP_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "iso1")] THEN
  MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `G:K group`; `R:Z->bool`;
      `\x0. group_coinduced (G:K group)
             (group_stabilizer G (b:K->Z->Z) x0)
             (subgroup_generated (FST(M:B group#(A->B->B)))
                (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
             (act:K->B->B)`;
      `\x0:Z. (group_coinduced_action (G:K group):K->(K->B)->(K->B))`; `n:num`]
     GROUP_COHOMOLOGY_PRODUCT_MODULE)) THEN
  ANTS_TAC THENL [USE_THEN "cmod" ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "iso2") THEN
  MP_TAC(ISPECL [`r:A ring`; `R:Z->bool`;
      `\x0. group_cohomology (G:K group)
              (group_coinduced G (group_stabilizer G (b:K->Z->Z) x0)
                 (subgroup_generated (FST(M:B group#(A->B->B)))
                    (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
                 (act:K->B->B))
              (group_coinduced_action G) n`;
      `\x0. group_cohomology
              (subgroup_generated (G:K group)
                 (group_stabilizer G (b:K->Z->Z) x0))
              (subgroup_generated (FST(M:B group#(A->B->B)))
                 (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
              (act:K->B->B) n`;
      `\x0. group_shapiro_map (G:K group)
              (group_stabilizer G (b:K->Z->Z) x0)
              (subgroup_generated (FST(M:B group#(A->B->B)))
                 (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
              (act:K->B->B) n`]
    MODULE_ISOMORPHISM_PRODUCT_MODULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x0:Z` THEN DISCH_TAC THEN
    USE_THEN "fac" (STRIP_ASSUME_TAC o C MP (ASSUME `(x0:Z) IN R`) o
                    SPEC `x0:Z`) THEN
    USE_THEN "cmod" (ASSUME_TAC o C MP (ASSUME `(x0:Z) IN R`) o
                     SPEC `x0:Z`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_COHOMOLOGY THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MODULE_GROUP_COHOMOLOGY THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_SHAPIRO_ALL THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "iso3")] THEN
  USE_THEN "iso1" (fun th1 -> USE_THEN "iso2" (fun th2 ->
    USE_THEN "iso3" (fun th3 ->
      MP_TAC(MATCH_MP MODULE_ISOMORPHISM_COMPOSE
        (CONJ (MATCH_MP MODULE_ISOMORPHISM_COMPOSE (CONJ th1 th2))
              th3))))) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_EQ_GEN THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN ASSUME_TAC th) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x0:Z` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "fac" (STRIP_ASSUME_TAC o C MP (ASSUME `(x0:Z) IN R`) o
                  SPEC `x0:Z`) THEN
  USE_THEN "cmod" (ASSUME_TAC o C MP (ASSUME `(x0:Z) IN R`) o
                   SPEC `x0:Z`) THEN
  SUBGOAL_THEN `(x0:Z) IN X` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (dph:B->Z->K->B) m x0 (group_id G) = (e:Z->B->B) x0 m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:B` THEN DISCH_TAC THEN EXPAND_TAC "dph" THEN
    ASM_REWRITE_TAC[RESTRICTION; GROUP_ID] THEN AP_TERM_TAC THEN
    MP_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
     `group_module r (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g m. g IN group_carrier(G:K group) /\
          m IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (dph:B->Z->K->B) ((act:K->B->B) g m) x0 =
              group_coinduced_action G g (dph m x0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "actP" THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (M:B group#(A->B->B),
      group_coinduced (G:K group) (group_stabilizer G (b:K->Z->Z) x0)
       (subgroup_generated (FST M)
          (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
       (act:K->B->B))
     (\m. (dph:B->Z->K->B) m x0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                   `P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))`;
                   `group_coinduced (G:K group)
                      (group_stabilizer G (b:K->Z->Z) x0)
                      (subgroup_generated (FST(M:B group#(A->B->B)))
                         (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),
                       SND M)
                      (act:K->B->B)`;
                   `dph:B->Z->K->B`; `\y:Z->K->B. y x0`]
      MODULE_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `R:Z->bool`;
      `\x0. group_coinduced (G:K group)
             (group_stabilizer G (b:K->Z->Z) x0)
             (subgroup_generated (FST(M:B group#(A->B->B)))
                (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
             (act:K->B->B)`; `x0:Z`]
     MODULE_HOMOMORPHISM_PRODUCT_PROJECTION)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_stabilizer G (b:K->Z->Z) x0 SUBSET group_carrier(G:K group) /\
    (!g. g IN group_stabilizer G b x0 ==> b g x0 = x0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_stabilizer; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `G:K group`; `P:(Z->K->B)group#(A->(Z->K->B)->(Z->K->B))`;
    `actP:K->(Z->K->B)->(Z->K->B)`;
    `G:K group`;
    `group_coinduced (G:K group) (group_stabilizer G (b:K->Z->Z) x0)
       (subgroup_generated (FST(M:B group#(A->B->B)))
          (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
       (act:K->B->B)`;
    `group_coinduced_action (G:K group):K->(K->B)->(K->B)`;
    `\x:K. x`; `dph:B->Z->K->B`; `\x:K. x`; `\y:Z->K->B. y x0`;
    `n:num`; `x:((num->K)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN
      MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`; `R:Z->bool`;
        `\x0. group_coinduced (G:K group)
               (group_stabilizer G (b:K->Z->Z) x0)
               (subgroup_generated (FST(M:B group#(A->B->B)))
                  (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
               (act:K->B->B)`; `x0:Z`]
       MODULE_HOMOMORPHISM_PRODUCT_PROJECTION)) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "actP" THEN ASM_SIMP_TAC[RESTRICTION]];
    REWRITE_TAC[GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  UNDISCH_THEN
   `!m m'. m IN group_carrier(FST(M:B group#(A->B->B))) /\
           m' IN group_carrier(FST M) /\
           (!x. x IN X ==> (e:Z->B->B) x m = e x m') ==> m = m'`
   (K ALL_TAC) THEN
  UNDISCH_THEN
   `!m m'. m IN group_carrier(FST(M:B group#(A->B->B))) /\
           m' IN group_carrier(FST M) /\
           RESTRICTION (R:Z->bool)
            (\x0. RESTRICTION (group_carrier(G:K group))
                    (\y. (e:Z->B->B) x0 ((act:K->B->B) y m))) =
           RESTRICTION R
            (\x0. RESTRICTION (group_carrier G) (\y. e x0 (act y m')))
           ==> m = m'`
   (K ALL_TAC) THEN
  REWRITE_TAC[group_shapiro_map; o_DEF] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `G:K group`;
    `group_coinduced (G:K group) (group_stabilizer G (b:K->Z->Z) x0)
       (subgroup_generated (FST(M:B group#(A->B->B)))
          (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)
       (act:K->B->B)`;
    `group_coinduced_action (G:K group):K->(K->B)->(K->B)`;
    `subgroup_generated (G:K group) (group_stabilizer G (b:K->Z->Z) x0)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
        (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)`;
    `act:K->B->B`;
    `\x:K. x`; `\m:B. (dph:B->Z->K->B) m x0`; `\x:K. x`;
    `\f:K->B. f(group_id G)`;
    `n:num`; `x:((num->K)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; GROUP_HOMOMORPHISM_INCLUSION] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `(subgroup_generated (FST(M:B group#(A->B->B)))
                       (IMAGE ((e:Z->B->B) x0) (group_carrier(FST M))),SND M)`;
                   `act:K->B->B`; `group_stabilizer G (b:K->Z->Z) x0`]
      MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_SIMP_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `y:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`g:K`; `x0:Z`; `y:B`] o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
    can (find_term ((=) `b:K->Z->Z`)) (concl th))) THEN
  SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Actions on a disjoint union and their orbit representatives.              *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_SUM = prove
 (`!G s t (a1:A->X->X) (a2:A->Y->Y) (b:A->X+Y->X+Y).
        group_action G s a1 /\ group_action G t a2 /\
        (!g x. b g (INL x) = INL(a1 g x)) /\
        (!g y. b g (INR y) = INR(a2 g y))
        ==> group_action G (IMAGE INL s UNION IMAGE INR t) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_UNION;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[IN_UNION; IN_IMAGE; sum_INJECTIVE; sum_DISTINCT;
                  GSYM sum_DISTINCT] THEN
  ASM_MESON_TAC[]);;

let GROUP_ORBIT_REPRESENTATIVES_SUM = prove
 (`!G s t (a1:A->X->X) (a2:A->Y->Y) (b:A->X+Y->X+Y) R1 R2.
        (!g x. b g (INL x) = INL(a1 g x)) /\
        (!g y. b g (INR y) = INR(a2 g y)) /\
        R1 SUBSET s /\ R2 SUBSET t /\
        (!x. x IN s ==> ?!x0. x0 IN R1 /\ group_orbit G s a1 x x0) /\
        (!y. y IN t ==> ?!y0. y0 IN R2 /\ group_orbit G t a2 y y0)
        ==> IMAGE INL R1 UNION IMAGE INR R2 SUBSET
            IMAGE INL s UNION IMAGE INR t /\
            !z. z IN IMAGE INL s UNION IMAGE INR t
                ==> ?!z0. z0 IN IMAGE INL R1 UNION IMAGE INR R2 /\
                          group_orbit G (IMAGE INL s UNION IMAGE INR t) b
                                      z z0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(R1:X->bool) SUBSET s`; `(R2:Y->bool) SUBSET t`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z0. z0 IN IMAGE INL R1 UNION IMAGE INR R2 /\
           group_orbit G (IMAGE INL s UNION IMAGE INR t) (b:A->X+Y->X+Y)
                       (INL x) z0 <=>
           ?x0. z0 = INL x0 /\ x0 IN R1 /\ group_orbit G s (a1:A->X->X) x x0`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `z0:X+Y` THEN
      REWRITE_TAC[group_orbit; IN_UNION; IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN
      EQ_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT; GSYM sum_DISTINCT] THEN
      ASM_SMT_TAC[SUBSET; sum_INJECTIVE; sum_DISTINCT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:X) IN s`) o check (fun th ->
      can (find_term ((=) `R1:X->bool`)) (concl th) &&
      is_forall(concl th))) THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN SMT_TAC[sum_INJECTIVE];
    X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z0. z0 IN IMAGE INL R1 UNION IMAGE INR R2 /\
           group_orbit G (IMAGE INL s UNION IMAGE INR t) (b:A->X+Y->X+Y)
                       (INR y) z0 <=>
           ?y0. z0 = INR y0 /\ y0 IN R2 /\ group_orbit G t (a2:A->Y->Y) y y0`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `z0:X+Y` THEN
      REWRITE_TAC[group_orbit; IN_UNION; IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN
      EQ_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT; GSYM sum_DISTINCT] THEN
      ASM_SMT_TAC[SUBSET; sum_INJECTIVE; sum_DISTINCT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(y:Y) IN t`) o check (fun th ->
      can (find_term ((=) `R2:Y->bool`)) (concl th) &&
      is_forall(concl th))) THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN SMT_TAC[sum_INJECTIVE]]);;
