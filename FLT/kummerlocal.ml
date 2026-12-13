(* ========================================================================= *)
(* Local Kummer theory at p for cyclotomic lines (the bound by Kummer theory *)
(* for the strict ordinary p-term of the tangent space;                      *)
(* Serre, Local Fields, Chap. X, section 3 b), Kummer theory, pp. 154-155).  *)
(* Let qb be an algebraically closed field of characteristic 0, Galois over  *)
(* its prime field (Qbar of FLT/qbar.ml), p an odd prime and (v,m) a place   *)
(* of qb over p, in the form of QBAR_DECOMPOSITION_LOCAL_DATA: v a valuation *)
(* subring with maximal ideal m and ring_of_int qb n IN m exactly when p     *)
(* divides n. Let D_V be the decomposition group of m INTER O_qb with the    *)
(* subspace Krull topology. For a finite field k of characteristic p and a   *)
(* finite discrete D_V-module M over k with module_dimension k M = 1, on     *)
(* whose carrier D_V acts through the mod-p cyclotomic character (act g x =  *)
(* SND M (ring_of_int k (cyclotomic_character qb p g)) x), H^1_cont(D_V,M)   *)
(* has |k|^2 elements                                                        *)
(* (QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD), so its            *)
(* k-dimension is at most 2                                                  *)
(* (QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1). The finiteness of M is *)
(* a hypothesis because module_dimension is a choice term, which does not    *)
(* see infinite bases. The proof has four steps. First, for an algebraic     *)
(* closure c of Q_p, H^1_cont(Gal(c/Q_p),mu_p) is Q_p^x/(Q_p^x)^p            *)
(* (kummer.ml's GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_ROOTS), which    *)
(* has p^2 elements by PADIC_NUMBER_FIELD_UNITS_MOD_PTH_POWERS_IMAGE         *)
(* (PADIC_KUMMER_ROOTS_COHOMOLOGY_1). Second, an embedding e: qb -> c makes  *)
(* local_galois_to_global a topological isomorphism of Gal(c/Q_p) onto the   *)
(* decomposition group of the place of e                                     *)
(* (LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM, by Krasner's lemma),   *)
(* and continuous cohomology is invariant under compatible isomorphisms of   *)
(* groups and modules (GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM), so          *)
(* H^1_cont(D_V,mu_p(qb)) has p^2 elements                                   *)
(* (DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1); every place over p is the      *)
(* place of some e o f with f in the Galois group                            *)
(* (QBAR_VALUATION_SUBRING_TRANSITIVE;                                       *)
(* QBAR_DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1). Third, mu_p and the        *)
(* additive group of F_p = integer_mod_ring p are cyclic of order p, and     *)
(* every group isomorphism between them carries the Galois action to         *)
(* multiplication by the cyclotomic character                                *)
(* (KUMMER_ROOTS_INTEGER_MOD_RING_COHOMOLOGY). Fourth, M is an F_p-vector    *)
(* space through ring_of_int k with a basis s of d elements, |k| = p^d, so M *)
(* is F_p(eps)^s as a module with action, and H^1 of a finite product of     *)
(* copies of a discrete module has |H^1|^|s| elements                        *)
(* (CARD_GROUP_CONTINUOUS_COHOMOLOGY_1_PRODUCT_MODULE); so |H^1(D_V,M)| =    *)
(* (p^2)^d = |k|^2 (CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD).                      *)
(*                                                                           *)
(* The generic lemmas of sections 1 and 2 are in contcohomology.ml, and      *)
(* section 3's isomorphism in localfield_l2g.ml.                             *)
(* ========================================================================= *)

needs "Library/vectorspaces.ml";;
needs "FLT/kummer.ml";;
needs "FLT/localfield_units.ml";;
needs "FLT/localfield_l2g.ml";;

(* ------------------------------------------------------------------------- *)
(* Counting H^1. For a finite discrete M, |Z^1| = |H^1| |B^1| for the        *)
(* continuous crossed homomorphisms Z^1 and the principal ones B^1,          *)
(* finiteness of Z^1 and H^1 being equivalent                                *)
(* (CARD_GROUP_CONTINUOUS_COHOMOLOGY_1). A finite product of copies of a     *)
(* discrete module, with the action coordinatewise, is discrete              *)
(* (DISCRETE_GROUP_MODULE_PRODUCT_MODULE); its crossed homomorphisms and     *)
(* principal ones are the tuples of those of M, by the coordinates           *)
(* RESTRICTION s (\i. RESTRICTION G (\g. z g i))                             *)
(* (HAS_SIZE_CARTESIAN_PRODUCT_CONST), so H^1 of the product has             *)
(* |H^1(G,M)|^|s| elements                                                   *)
(* (CARD_GROUP_CONTINUOUS_COHOMOLOGY_1_PRODUCT_MODULE).                      *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_CARTESIAN_PRODUCT_CONST = prove
 (`!(s:I->bool) (t:A->bool) m n.
        s HAS_SIZE m /\ t HAS_SIZE n
        ==> cartesian_product s (\i. t) HAS_SIZE n EXP m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ARB:A`; `n:num`; `t:A->bool`; `m:num`; `s:I->bool`]
    HAS_SIZE_FUNSPACE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN MESON_TAC[]);;

let CARD_GROUP_CONTINUOUS_COHOMOLOGY_1_PRODUCT_MODULE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) (s:I->bool) n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        FINITE(group_carrier(FST M)) /\ FINITE s /\
        group_carrier(FST(group_continuous_cohomology G top M act 1))
        HAS_SIZE n
        ==> group_carrier(FST(group_continuous_cohomology G top
              (product_module s (\i. M))
              (\g x. RESTRICTION s (\i. act g (x i))) 1)) HAS_SIZE
            n EXP CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group (G:K group) top` ASSUME_TAC THENL
   [ASM_MESON_TAC[profinite_group]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                      `M:B group#(A->B->B)`; `act:K->B->B`; `s:I->bool`]
    DISCRETE_GROUP_MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    CARD_GROUP_CONTINUOUS_COHOMOLOGY_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
    PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `product_module (s:I->bool) (\i. M:B group#(A->B->B))`;
                 `\g x. RESTRICTION (s:I->bool) (\i. (act:K->B->B) g (x i))`]
    PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN continuous_crossed_homomorphisms G top
                  (product_module s (\i. M:B group#(A->B->B)))
                  (\g x. RESTRICTION (s:I->bool) (\i. (act:K->B->B) g (x i)))
          <=> z IN EXTENSIONAL (group_carrier G) /\
              (!g. g IN group_carrier G
                   ==> z g IN
                       cartesian_product s (\i. group_carrier(FST M))) /\
              (!g h. g IN group_carrier G /\ h IN group_carrier G
                     ==> z(group_mul G g h) =
                         RESTRICTION s (\i. group_mul (FST M) (z g i)
                           (RESTRICTION s (\i. act g (z h i)) i))) /\
              (!g. g IN group_carrier G
                   ==> ?v. open_in top v /\ g IN v /\
                           !h. h IN v ==> z h = z g)`
  (LABEL_TAC "inZP") THENL
   [X_GEN_TAC `z:K->I->B` THEN
    ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; product_module;
                PRODUCT_GROUP; FST; CONJ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN continuous_crossed_homomorphisms G top
                   (M:B group#(A->B->B)) act
          <=> u IN EXTENSIONAL (group_carrier G) /\
              (!g. g IN group_carrier G ==> u g IN group_carrier(FST M)) /\
              (!g h. g IN group_carrier G /\ h IN group_carrier G
                     ==> u(group_mul G g h) =
                         group_mul (FST M) (u g) ((act:K->B->B) g (u h))) /\
              (!g. g IN group_carrier G
                   ==> ?v. open_in top v /\ g IN v /\
                           !h. h IN v ==> u h = u g)`
  (LABEL_TAC "inZ") THENL
   [X_GEN_TAC `u:K->B` THEN
    ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; CONJ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z1 z2. z1 IN continuous_crossed_homomorphisms G top
                    (product_module s (\i. M:B group#(A->B->B)))
                    (\g x. RESTRICTION (s:I->bool)
                             (\i. (act:K->B->B) g (x i))) /\
            z2 IN continuous_crossed_homomorphisms G top
                    (product_module s (\i. M))
                    (\g x. RESTRICTION s (\i. act g (x i))) /\
            RESTRICTION s (\i. RESTRICTION (group_carrier G) (\g. z1 g i)) =
            RESTRICTION s (\i. RESTRICTION (group_carrier G) (\g. z2 g i))
            ==> z1 = z2`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`z1:K->I->B`; `z2:K->I->B`] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    USE_THEN "inZP" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(G:K group)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`s:I->bool`; `\i:I. group_carrier(FST(M:B group#(A->B->B)))`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\z. RESTRICTION (s:I->bool)
                (\i. RESTRICTION (group_carrier G) (\g. (z:K->I->B) g i)))
          (continuous_crossed_homomorphisms G top
             (product_module s (\i. M:B group#(A->B->B)))
             (\g x. RESTRICTION s (\i. (act:K->B->B) g (x i)))) =
    cartesian_product s (\i. continuous_crossed_homomorphisms G top M act)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:K->I->B` THEN
      USE_THEN "inZP" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lc")))) THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      USE_THEN "inZ" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      REMOVE_THEN "lc" (MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:K->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
      AP_THM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `w:I->K->B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION (group_carrier G)
                 (\g. RESTRICTION s (\i. (w:I->K->B) i g))` THEN
    SUBGOAL_THEN
     `!i. i IN s ==> (w:I->K->B) i IN
                     continuous_crossed_homomorphisms G top
                       (M:B group#(A->B->B)) act`
    MP_TAC THENL
     [UNDISCH_TAC
       `(w:I->K->B) IN cartesian_product s
          (\i. continuous_crossed_homomorphisms G top
                 (M:B group#(A->B->B)) act)` THEN
      SIMP_TAC[IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    USE_THEN "inZ" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `(w:I->K->B) IN cartesian_product s
            (\i. continuous_crossed_homomorphisms G top
                   (M:B group#(A->B->B)) act)` THEN
        SIMP_TAC[IN_CARTESIAN_PRODUCT];
        X_GEN_TAC `i:I` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM_SMT_TAC[IN]; ASM_SIMP_TAC[RESTRICTION]]];
      ALL_TAC] THEN
    REMOVE_THEN "inj" (K ALL_TAC) THEN
    USE_THEN "inZP" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION; RESTRICTION_IN_CARTESIAN_PRODUCT];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. ?v. i IN s
              ==> open_in top v /\ (g:K) IN v /\
                  !h. h IN v ==> (w:I->K->B) i h = w i g`
    MP_TAC THENL
     [X_GEN_TAC `i:I` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:I->K->bool` (LABEL_TAC "V")) THEN
    EXISTS_TAC `INTERS(group_carrier G INSERT IMAGE (V:I->K->bool) s)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTERS THEN
      REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; FORALL_IN_INSERT;
                  FORALL_IN_IMAGE] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && is_comb(lhand(concl th)) &&
          name_of(rator(lhand(concl th))) = "topspace")) THEN
        REWRITE_TAC[OPEN_IN_TOPSPACE];
        ASM_SMT_TAC[]];
      REWRITE_TAC[INTERS_INSERT; INTERS_IMAGE; IN_INTER; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[INTERS_INSERT; INTERS_IMAGE; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `h:K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\z. RESTRICTION (s:I->bool)
                (\i. RESTRICTION (group_carrier G) (\g. (z:K->I->B) g i)))
          (principal_crossed_homomorphisms G
             (product_module s (\i. M:B group#(A->B->B)))
             (\g x. RESTRICTION s (\i. (act:K->B->B) g (x i)))) =
    cartesian_product s (\i. principal_crossed_homomorphisms G M act)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `IMAGE (\x. RESTRICTION (s:I->bool)
                  (\i. RESTRICTION (group_carrier G)
                        (\g. group_mul (FST M) ((act:K->B->B) g (x i))
                                (group_inv (FST(M:B group#(A->B->B))) (x i)))))
            (cartesian_product s (\i. group_carrier(FST M)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[principal_crossed_homomorphisms; GSYM IMAGE_o] THEN
      REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:C. x IN s ==> (f:C->D) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      X_GEN_TAC `x:I->B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[principal_crossed_homomorphisms] THEN
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:I->B` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      STRIP_TAC THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(x:I->B) i` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:I->K->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\i:I x:B. (y:I->K->B) i =
                  RESTRICTION (group_carrier G)
                   (\g. group_mul (FST M) ((act:K->B->B) g x)
                          (group_inv (FST(M:B group#(A->B->B))) x))`;
      `s:I->bool`; `\i:I. group_carrier(FST(M:B group#(A->B->B)))`]
     EXISTS_CARTESIAN_PRODUCT_ELEMENT) THEN
    REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
        can (term_match [] `(y:I->K->B) IN cartesian_product s t`)
            (concl th))) THEN
      ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `i:I` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:I->B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:I->B` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`s:I->bool`;
      `\i:I. IMAGE (\x. RESTRICTION (group_carrier G)
                     (\g. group_mul (FST M) ((act:K->B->B) g x)
                            (group_inv (FST(M:B group#(A->B->B))) x)))
               (group_carrier(FST M))`] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(principal_crossed_homomorphisms G (M:B group#(A->B->B))
             (act:K->B->B)) /\
    ~(CARD(principal_crossed_homomorphisms G M act) = 0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; SIMP_TAC[CARD_EQ_0]] THEN
    REWRITE_TAC[principal_crossed_homomorphisms; IMAGE_EQ_EMPTY;
                GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_crossed_homomorphisms G top
      (product_module s (\i. M:B group#(A->B->B)))
      (\g x. RESTRICTION (s:I->bool) (\i. (act:K->B->B) g (x i))) HAS_SIZE
    CARD(continuous_crossed_homomorphisms G top M act) EXP CARD s /\
    principal_crossed_homomorphisms G (product_module s (\i. M))
      (\g x. RESTRICTION s (\i. act g (x i))) HAS_SIZE
    CARD(principal_crossed_homomorphisms G M act) EXP CARD s /\
    group_carrier(FST(product_module s (\i. M))) HAS_SIZE
    CARD(group_carrier(FST M)) EXP CARD s`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\z. RESTRICTION (s:I->bool)
               (\i. RESTRICTION (group_carrier G) (\g. (z:K->I->B) g i))`;
        `continuous_crossed_homomorphisms G top
           (product_module s (\i. M:B group#(A->B->B)))
           (\g x. RESTRICTION (s:I->bool) (\i. (act:K->B->B) g (x i)))`;
        `CARD(continuous_crossed_homomorphisms G (top:K topology)
                (M:B group#(A->B->B)) (act:K->B->B)) EXP CARD(s:I->bool)`]
       HAS_SIZE_IMAGE_INJ_EQ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN USE_THEN "inj" MATCH_ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_SIZE_CARTESIAN_PRODUCT_CONST THEN
      ASM_REWRITE_TAC[HAS_SIZE];
      MP_TAC(ISPECL
       [`\z. RESTRICTION (s:I->bool)
               (\i. RESTRICTION (group_carrier G) (\g. (z:K->I->B) g i))`;
        `principal_crossed_homomorphisms G
           (product_module s (\i. M:B group#(A->B->B)))
           (\g x. RESTRICTION (s:I->bool) (\i. (act:K->B->B) g (x i)))`;
        `CARD(principal_crossed_homomorphisms (G:K group)
                (M:B group#(A->B->B)) (act:K->B->B)) EXP CARD(s:I->bool)`]
       HAS_SIZE_IMAGE_INJ_EQ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        USE_THEN "inj" MATCH_MP_TAC THEN ASM SET_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_SIZE_CARTESIAN_PRODUCT_CONST THEN
      ASM_REWRITE_TAC[HAS_SIZE];
      REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
      MATCH_MP_TAC HAS_SIZE_CARTESIAN_PRODUCT_CONST THEN
      ASM_REWRITE_TAC[HAS_SIZE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
     `product_module (s:I->bool) (\i. M:B group#(A->B->B))`;
     `\g x. RESTRICTION (s:I->bool) (\i. (act:K->B->B) g ((x:I->B) i))`]
    CARD_GROUP_CONTINUOUS_COHOMOLOGY_1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[MULT_EXP; HAS_SIZE] THEN
  REWRITE_TAC[EQ_MULT_RCANCEL; EXP_EQ_0] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kummer theory at p. In a field, kummer_roots of the unit group is the set *)
(* of n-th roots of unity with multiplication and group_zpow                 *)
(* (KUMMER_ROOTS_UNIT_GROUP); a homomorphism lgm from these roots to the     *)
(* additive group of r with lgm(z) = 1, for z^p = 1, has lgm(z^m) = m in r   *)
(* for every m (KUMMER_ROOTS_LOG_POW). For p odd, H^1_cont(Gal(c/Q_p),mu_p)  *)
(* has p^2 elements (PADIC_KUMMER_ROOTS_COHOMOLOGY_1). The map e: mu_p(k) -> *)
(* mu_p(c) is a module isomorphism over the integers, compatible with        *)
(* local_galois_to_global, so the decomposition group of the place of e is   *)
(* profinite, mu_p(k) is a discrete module for it and its H^1 has p^2        *)
(* elements (DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1). An embedding e exists *)
(* (PADIC_EMBEDDING_EXISTS, with c from ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH), *)
(* and for f in the Galois group with f(v) the place of e                    *)
(* (QBAR_VALUATION_SUBRING_TRANSITIVE) the place of e o f is v, so the same  *)
(* holds at every place over p                                               *)
(* (QBAR_DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1).                           *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOTS_UNIT_GROUP = prove
 (`!(l:B ring) n.
        field l /\ ~(n = 0)
        ==> group_carrier(FST(kummer_roots
                (unit_group l,\j x. group_zpow (unit_group l) x j) n)) =
            {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l} /\
            group_mul(FST(kummer_roots
                (unit_group l,\j x. group_zpow (unit_group l) x j) n)) =
            ring_mul l /\
            SND(kummer_roots
                (unit_group l,\j x. group_zpow (unit_group l) x j) n) =
            (\j x. group_zpow (unit_group l) x j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[kummer_roots] THEN
  SUBGOAL_THEN
   `group_kernel (unit_group (l:B ring),unit_group l)
      (\x. group_pow (unit_group l) x n) subgroup_of unit_group l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
    REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  REWRITE_TAC[UNIT_GROUP; group_kernel; UNIT_GROUP_POW; EXTENSION;
              IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [MESON_TAC[RING_UNIT_IN_CARRIER]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ring_unit] THEN
  EXISTS_TAC `ring_pow l (x:B) (n - 1)` THEN
  ASM_SIMP_TAC[RING_POW; GSYM(CONJUNCT2 ring_pow)] THEN
  SUBGOAL_THEN `SUC(n - 1) = n` (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let KUMMER_ROOTS_LOG_POW = prove
 (`!(l:C ring) p z (r:A ring) lgm.
        field l /\ ~(p = 0) /\ z IN ring_carrier l /\
        ring_pow l z p = ring_1 l /\
        group_homomorphism
         (FST(kummer_roots
              (unit_group l,\n x. group_zpow (unit_group l) x n) p),
          ring_additive_group r) lgm /\
        lgm z = ring_1 r
        ==> !m. lgm(ring_pow l z m) = ring_of_num r m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:C ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ring_pow l (z:C) m IN ring_carrier l /\
        ring_pow l (ring_pow l z m) p = ring_1 l`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; ring_of_num] THEN
    UNDISCH_TAC
     `group_homomorphism
       (FST(kummer_roots (unit_group l,\n x. group_zpow (unit_group l) x n) p),
        ring_additive_group r) (lgm:C->A)` THEN
    REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[kummer_roots; SUBGROUP_GENERATED; UNIT_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow; ring_of_num] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "group_homomorphism")) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(MP_TAC o SPECL [`z:C`; `ring_pow l (z:C) m`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD_SYM THEN
  REWRITE_TAC[RING_1; RING_OF_NUM]);;

let PADIC_KUMMER_ROOTS_COHOMOLOGY_1 = prove
 (`!p (c:C ring) h.
        prime p /\ ODD p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h
        ==> group_carrier(FST(group_continuous_cohomology
              (galois_group(padic_number_field p,c) h)
              (krull_topology(padic_number_field p,c) h)
              (kummer_roots
                (unit_group c,\j x. group_zpow (unit_group c) x j) p)
              (\f x. f x) 1)) HAS_SIZE p EXP 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    ring_monomorphism(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    REWRITE_TAC[galois_extension] THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `p:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN; MODULE_ISOMORPHISM_GEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((num->(C->C))->C)->bool)->C->bool`
    (MP_TAC o MATCH_MP CARD_EQ_GROUP_ISOMORPHIC_IMAGE o CONJUNCT2)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th]) THEN
  MATCH_MP_TAC PADIC_NUMBER_FIELD_UNITS_MOD_PTH_POWERS_IMAGE THEN
  ASM_REWRITE_TAC[]);;

let DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1 = prove
 (`!p (c:C ring) h (k:A ring) e m.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ODD p /\ algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        maximal_ideal
         (subring_generated k
           {x | x IN ring_carrier k /\
                integral_element (padic_integer_ring p,c)
                 (h o padic_integer_inclusion p) (e x)}) m
        ==> profinite_group
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
              (subtopology (krull_topology(subfield_generated k {},k) I)
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k))))) /\
            discrete_group_module integer_ring
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
              (subtopology (krull_topology(subfield_generated k {},k) I)
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k)))))
              (kummer_roots
                (unit_group k,\j x. group_zpow (unit_group k) x j) p)
              (\f x. f x) /\
            group_carrier(FST(group_continuous_cohomology
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
              (subtopology (krull_topology(subfield_generated k {},k) I)
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k)))))
              (kummer_roots
                (unit_group k,\j x. group_zpow (unit_group k) x j) p)
              (\f x. f x) 1)) HAS_SIZE p EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`; `m:A->bool`]
    LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `D = decomposition_group(subfield_generated k {},k) I
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `q:(A->A)->C->C`)) THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(c:C ring) /\
    topspace(krull_topology(padic_number_field p,c:C ring) h) =
    group_carrier(galois_group(padic_number_field p,c) h) /\
    topspace(subtopology (krull_topology(subfield_generated k {},k) I)
               (group_carrier D)) = group_carrier (D:(A->A)group) /\
    group_carrier D SUBSET
    group_carrier(galois_group(subfield_generated k {},k:A ring) I)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY;
                TOPSPACE_SUBTOPOLOGY] THEN
    SUBGOAL_THEN
     `group_carrier (D:(A->A)group) SUBSET
      group_carrier(galois_group(subfield_generated k {},k:A ring) I)`
    MP_TAC THENL
     [EXPAND_TAC "D" THEN
      REWRITE_TAC[decomposition_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism (D,galois_group(padic_number_field p,c:C ring) h)
      (q:(A->A)->C->C) /\
    homeomorphic_map
     (subtopology (krull_topology(subfield_generated k {},k:A ring) I)
        (group_carrier D),
      krull_topology(padic_number_field p,c) h) q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC `local_galois_to_global (k,c) (e:A->C)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [homeomorphic_maps] o check (fun th ->
          can (term_match [] `homeomorphic_maps (a,b) (f:A->B,g)`)
              (concl th))) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP] o
        check (fun th -> can (term_match []
          `homeomorphic_maps (a,b) (f:A->B,g)`) (concl th))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(padic_number_field p,c:C ring) h)
      (krull_topology(padic_number_field p,c) h) /\
    profinite_group (D:(A->A)group)
      (subtopology (krull_topology(subfield_generated k {},k) I)
        (group_carrier D))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
      DISCH_TAC THEN
      MATCH_MP_TAC(INST_TYPE [`:C->C`,`:B`]
        PROFINITE_GROUP_HOMEOMORPHIC_ISOMORPHISM) THEN
      MAP_EVERY EXISTS_TAC
       [`galois_group(padic_number_field p,c:C ring) h`;
        `krull_topology(padic_number_field p,c:C ring) h`;
        `q:(A->A)->C->C`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ring_char(c:C ring) = 0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "carc") (LABEL_TAC "opc")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cark") (LABEL_TAC "opk")) THEN
  SUBGOAL_THEN
   `group_carrier D subgroup_of
      galois_group (subfield_generated k {},k) (I:A->A) /\
    subgroup_generated (galois_group (subfield_generated k {},k) I)
      (group_carrier D) = D`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[decomposition_group] THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MESON_TAC[SUBGROUP_GENERATED_IDEMPOT_GEN;
              SUBGROUP_GENERATED_GROUP_CARRIER; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring D
      (subtopology (krull_topology (subfield_generated k {},k) I)
                   (group_carrier D))
      (kummer_roots (unit_group k,(\j x. group_zpow (unit_group k) x j)) p)
      (\f x. (f:A->A) x) /\
    discrete_group_module integer_ring
      (galois_group (padic_number_field p,c) h)
      (krull_topology (padic_number_field p,c) h)
      (kummer_roots (unit_group c,(\j x. group_zpow (unit_group c) x j)) p)
      (\f x. (f:C->C) x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      SIMP_TAC[KUMMER_DISCRETE_GROUP_MODULE;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]] THEN
    MP_TAC(ISPECL
     [`integer_ring`;
      `galois_group (subfield_generated k {},k) (I:A->A)`;
      `krull_topology (subfield_generated k {},k) (I:A->A)`;
      `kummer_roots (unit_group k,(\j x. group_zpow (unit_group k) (x:A) j)) p`;
      `\f (x:A). (f:A->A) x`; `group_carrier(D:(A->A) group)`]
     DISCRETE_GROUP_MODULE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[KUMMER_DISCRETE_GROUP_MODULE;
             DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
      (kummer_roots
        (unit_group k,(\j x. group_zpow (unit_group k) (x:A) j)) p) /\
    module integer_ring
      (kummer_roots (unit_group c,(\j x. group_zpow (unit_group c) (x:C) j)) p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET
    group_carrier(unit_group(k:A ring))`
  (LABEL_TAC "unitk" o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THENL
   [USE_THEN "cark" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[kummer_roots; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ (e:A->C) x = e y
           ==> x = y) /\
    IMAGE (e:A->C) {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} =
    {x | x IN ring_carrier c /\ ring_pow c x p = ring_1 c}`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_SIZE];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow c ((e:A->C) x) p = e(ring_pow k x p)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
        ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `p:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC
         `CARD {x | x IN ring_carrier (k:A ring) /\
                    ring_pow k x p = ring_1 k}` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
           [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
            ASM_SMT_TAC[HAS_SIZE]];
          ASM_SMT_TAC[HAS_SIZE]];
        ASM_SMT_TAC[HAS_SIZE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism integer_ring
      (kummer_roots (unit_group k,(\j x. group_zpow (unit_group k) (x:A) j)) p,
       kummer_roots (unit_group c,(\j x. group_zpow (unit_group c) (x:C) j)) p)
      (e:A->C)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
                GROUP_ISOMORPHISM] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM] THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      MAP_EVERY X_GEN_TAC [`a:int`; `x:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_homomorphism (unit_group k,unit_group c) (e:A->C)`
      MP_TAC THENL
       [ASM_SMT_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
      USE_THEN "unitk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`;
     `kummer_roots (unit_group k,(\j x. group_zpow (unit_group k) (x:A) j)) p`;
     `kummer_roots (unit_group c,(\j x. group_zpow (unit_group c) (x:C) j)) p`;
     `e:A->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier D
         ==> local_galois_to_global (k,c) (e:A->C) (q x) = x) /\
    (!y. y IN group_carrier(galois_group (padic_number_field p,c) h)
         ==> q(local_galois_to_global (k,c) (e:A->C) y) = y) /\
    continuous_map
     (krull_topology (padic_number_field p,c) h,
      subtopology (krull_topology (subfield_generated k {},k) I)
       (group_carrier D))
     (local_galois_to_global (k,c) (e:A->C)) /\
    continuous_map
     (subtopology (krull_topology (subfield_generated k {},k) I)
       (group_carrier D),
      krull_topology (padic_number_field p,c) h)
     (q:(A->A)->C->C)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps] o
      check (fun th -> name_of(fst(strip_comb(concl th))) =
                       "homeomorphic_maps")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier(galois_group (padic_number_field p,c) h) /\
          x IN ring_carrier k
          ==> (e:A->C)(local_galois_to_global (k,c) e t x) = t(e x)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:C->C`; `x:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
      LOCAL_GALOIS_TO_GLOBAL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `D:(A->A)group`;
     `subtopology (krull_topology (subfield_generated k {},k) I)
        (group_carrier(D:(A->A)group))`;
     `galois_group (padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
     `krull_topology (padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
     `kummer_roots (unit_group k,(\j x. group_zpow (unit_group k) (x:A) j)) p`;
     `\f (x:A). (f:A->A) x`;
     `kummer_roots (unit_group c,(\j x. group_zpow (unit_group c) (x:C) j)) p`;
     `\f (x:C). (f:C->C) x`;
     `local_galois_to_global (k,c) (e:A->C)`; `q:(A->A)->C->C`;
     `e:A->C`; `g:C->A`; `1`] GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o
             GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(fun th ->
    let eqn = CONJUNCT1(CONJUNCT2 th) in
    let m = rand(rator(lhand(concl eqn))) in
    GEN_REWRITE_TAC I
     [GSYM(MATCH_MP (ISPEC m HAS_SIZE_IMAGE_INJ_EQ)
                    (CONJUNCT2(CONJUNCT2 th)))] THEN
    REWRITE_TAC[eqn]) THEN
  MATCH_MP_TAC PADIC_KUMMER_ROOTS_COHOMOLOGY_1 THEN ASM_REWRITE_TAC[]);;

let QBAR_DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1 = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ODD p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> profinite_group
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
              (subtopology (krull_topology(subfield_generated k {},k) I)
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k))))) /\
            discrete_group_module integer_ring
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
              (subtopology (krull_topology(subfield_generated k {},k) I)
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k)))))
              (kummer_roots
                (unit_group k,\j x. group_zpow (unit_group k) x j) p)
              (\f x. f x) /\
            group_carrier(FST(group_continuous_cohomology
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
              (subtopology (krull_topology(subfield_generated k {},k) I)
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k)))))
              (kummer_roots
                (unit_group k,\j x. group_zpow (unit_group k) x j) p)
              (\f x. f x) 1)) HAS_SIZE p EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(padic_number_field p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
     `h:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`; `k:A ring`]
   PADIC_EMBEDDING_EXISTS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `e:A->((num->int->bool)#(num->int->bool)->bool)#num`) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`; `k:A ring`;
    `e:A->((num->int->bool)#(num->int->bool)->bool)#num`]
   PADIC_EMBEDDING_PLACE) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  ABBREV_TAC
   `ve = {x | x IN ring_carrier k /\
              integral_element (padic_integer_ring p,c)
               (h o padic_integer_inclusion p)
               ((e:A->((num->int->bool)#(num->int->bool)->bool)#num) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `me:A->bool`) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `ve:A->bool`; `me:A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_monomorphism(k,c)
     ((e:A->((num->int->bool)#(num->int->bool)->bool)#num) o (f:A->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    REWRITE_TAC[GSYM ring_automorphism] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o check
     (fun th -> can (term_match [] `(f:A->A) IN group_carrier G`) (concl th)))
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier k /\
         integral_element (padic_integer_ring p,c)
          (h o padic_integer_inclusion p)
          (((e:A->((num->int->bool)#(num->int->bool)->bool)#num) o
            (f:A->A)) x)} = v`
  ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN `(f:A->A) permutes ring_carrier k /\ v SUBSET ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o check
           (fun th -> can (term_match [] `(f:A->A) IN group_carrier G`)
                          (concl th))) THEN SIMP_TAC[];
          UNDISCH_TAC `valuation_subring (k:A ring) v` THEN
          SIMP_TAC[valuation_subring; subring_of]];
        ALL_TAC] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      TRANS_TAC EQ_TRANS `(x:A) IN ring_carrier k /\ (f:A->A) x IN ve` THEN
      CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ve:A->bool` &&
        is_comb(lhand(concl th)) &&
        name_of(rator(lhand(concl th))) = "GSPEC")) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`f:A->A`; `ring_carrier(k:A ring)`; `x:A`]
        PERMUTES_IN_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ve:A->bool` &&
        is_comb(lhand(concl th)) &&
        name_of(fst(strip_comb(lhand(concl th)))) = "IMAGE")) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      MP_TAC(ISPECL [`f:A->A`; `ring_carrier(k:A ring)`]
        PERMUTES_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[UNWIND_THM1] THEN
      UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`; `k:A ring`;
    `(e:A->((num->int->bool)#(num->int->bool)->bool)#num) o (f:A->A)`;
    `m:A->bool`]
   DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lines with the cyclotomic action. Let G act on a field l by ring          *)
(* automorphisms, with mu_p(l) of order p. The additive group of             *)
(* integer_mod_ring p with multiplication by cyclotomic_character l p g is a *)
(* discrete module over the integers whose H^n has the size of H^n(G,mu_p)   *)
(* (KUMMER_ROOTS_INTEGER_MOD_RING_COHOMOLOGY): a group isomorphism of F_p    *)
(* onto mu_p exists as both are cyclic of order p                            *)
(* (ISOMORPHIC_FINITE_CYCLIC_GROUPS), and it carries c y to g(f y) because g *)
(* x = x^c on mu_p (CYCLOTOMIC_CHARACTER). For a finite field k with |k| =   *)
(* p^d and a 1-dimensional M over k with the cyclotomic action, M is an      *)
(* F_p-module through ring_of_int k with a basis s of d elements,            *)
(* free_module (integer_mod_ring p) s is isomorphic to M                     *)
(* (MODULE_ISOMORPHISM_FREE_MODULE_BASIS) by a map carrying the              *)
(* coordinatewise action to act, and the free module is the product of d     *)
(* copies of F_p(eps), so H^1(G,M) has |H^1(G,mu_p)|^d elements              *)
(* (CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD). At a place of qb over p this is      *)
(* (p^2)^d = |k|^2 (QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD),   *)
(* so the dimension of H^1 over k is at most 2, indeed 2                     *)
(* (QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1, CARD_MODULE_DIMENSION). *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOTS_INTEGER_MOD_RING_COHOMOLOGY = prove
 (`!(l:A ring) p G (top:(A->A) topology) n m.
        field l /\ prime p /\
        (?z. z IN ring_carrier l /\ ring_order l z = p) /\
        profinite_group G top /\
        (!g. g IN group_carrier G ==> ring_automorphism l g) /\
        discrete_group_module integer_ring G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x)
        ==> discrete_group_module integer_ring G top
              (ring_additive_group(integer_mod_ring p),
               \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)
              (\g. ring_mul (integer_mod_ring p)
                     (cyclotomic_character l p g)) /\
            (group_carrier(FST(group_continuous_cohomology G top
               (ring_additive_group(integer_mod_ring p),
                \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)
               (\g. ring_mul (integer_mod_ring p)
                      (cyclotomic_character l p g)) n))
             HAS_SIZE m <=>
             group_carrier(FST(group_continuous_cohomology G top
               (kummer_roots
                 (unit_group l,\j x. group_zpow (unit_group l) x j) p)
               (\f x. f x) n)) HAS_SIZE m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`] KUMMER_ROOTS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "snd"))) THEN
  SUBGOAL_THEN
   `?f. group_isomorphism
          (ring_additive_group(integer_mod_ring p),
           FST(kummer_roots
                (unit_group l,\j x. group_zpow (unit_group l) x j) p))
          (f:int->A)`
  (X_CHOOSE_TAC `f:int->A`) THENL
   [REWRITE_TAC[GSYM isomorphic_group] THEN
    MATCH_MP_TAC ISOMORPHIC_FINITE_CYCLIC_GROUPS THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING] THEN
    CONJ_TAC THEN MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; FINITE_INTEGER_MOD_RING;
                 CARD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
      (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p) /\
    module integer_ring
      (ring_additive_group(integer_mod_ring p),
       \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[discrete_group_module; group_module];
      MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
      REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism integer_ring
     ((ring_additive_group(integer_mod_ring p),
       \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j),
      kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)
     (f:int->A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:int`; `y:int`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_additive_group(integer_mod_ring p)`;
      `FST(kummer_roots
            (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p)`;
      `f:int->A`] GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:int`; `a:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[kummer_roots; GROUP_ZPOW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(integer_mod_ring p)
        ==> (f:int->A) y IN ring_carrier l /\ ring_pow l (f y) p = ring_1 l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
      check (fun th -> name_of(fst(strip_comb(concl th))) =
                       "group_isomorphism")) THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y n. y IN ring_carrier(integer_mod_ring p)
          ==> (f:int->A)(group_pow (ring_additive_group(integer_mod_ring p))
                           y n) =
              ring_pow l (f y) n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`y:int`; `n:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW o
      MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> name_of(fst(strip_comb(concl th))) =
                       "group_isomorphism")) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[kummer_roots; GROUP_POW_SUBGROUP_GENERATED; UNIT_GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\ y IN ring_carrier(integer_mod_ring p)
          ==> ring_mul (integer_mod_ring p) (cyclotomic_character l p g) y IN
              ring_carrier(integer_mod_ring p) /\
              (f:int->A)(ring_mul (integer_mod_ring p)
                           (cyclotomic_character l p g) y) = g(f y)`
  (LABEL_TAC "compat") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `y:int`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `p:num`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; UNIT_GROUP_INTEGER_MOD_RING] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)
      (MP_TAC o SPEC `(f:int->A) y`)) THEN
    ASM_SIMP_TAC[NUM_OF_INT_OF_NUM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `&a:int = ring_of_num (integer_mod_ring p) a` SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_OF_NUM_REM] THEN
      ASM_SIMP_TAC[MOD_LT];
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`; `y:int`] (MATCH_MP MODULE_OF_NUM_SMUL
      (REWRITE_RULE[ring_module]
        (ISPEC `integer_mod_ring p` MODULE_RING_MODULE)))) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM(CONJUNCT1 RING_ADDITIVE_GROUP)] THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module integer_ring (G:(A->A)group) (top:(A->A)topology)
      (ring_additive_group(integer_mod_ring p),
       \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)
      (\g. ring_mul (integer_mod_ring p)
             (cyclotomic_character (l:A ring) p g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:int`,`:A`; `:A`,`:B`]
      DISCRETE_GROUP_MODULE_TRANSPORT) THEN
    MAP_EVERY EXISTS_TAC
     [`kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
      `\f (x:A). (f:A->A) x`; `f:int->A`] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`;
     `(ring_additive_group(integer_mod_ring p),
       \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)`;
     `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
     `f:int->A`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':A->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
     `G:(A->A)group`; `top:(A->A)topology`;
     `(ring_additive_group(integer_mod_ring p),
       \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)`;
     `\g. ring_mul (integer_mod_ring p) (cyclotomic_character l p (g:A->A))`;
     `kummer_roots (unit_group l,\j x. group_zpow (unit_group l) (x:A) j) p`;
     `\f (x:A). (f:A->A) x`;
     `\x:A->A. x`; `\x:A->A. x`; `f:int->A`; `f':A->int`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                    RING_ADDITIVE_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
      REWRITE_TAC[GSYM(CONJUNCT1 RING_ADDITIVE_GROUP)] THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o
             GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(fun th ->
    let eqn = CONJUNCT1(CONJUNCT2 th) in
    let m = rand(rator(lhand(concl eqn))) in
    REWRITE_TAC[GSYM eqn] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(ISPEC m HAS_SIZE_IMAGE_INJ_EQ) THEN
    ACCEPT_TAC(CONJUNCT2(CONJUNCT2 th))));;

let CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD = prove
 (`!(l:A ring) p G (top:(A->A) topology) N (k:K ring)
    (M:B group#(K->B->B)) act d.
        field l /\ prime p /\
        (?z. z IN ring_carrier l /\ ring_order l z = p) /\
        profinite_group G top /\
        (!g. g IN group_carrier G ==> ring_automorphism l g) /\
        discrete_group_module integer_ring G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) /\
        group_carrier(FST(group_continuous_cohomology G top
          (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) p)
          (\f x. f x) 1)) HAS_SIZE N /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        CARD(ring_carrier k) = p EXP d /\
        discrete_group_module k G top M act /\
        FINITE(group_carrier(FST M)) /\ module_dimension k M = 1 /\
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x =
                   SND M (ring_of_int k (cyclotomic_character l p g)) x)
        ==> group_carrier(FST(group_continuous_cohomology G top M act 1))
            HAS_SIZE N EXP d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`; `G:(A->A)group`; `top:(A->A)topology`;
                 `1`; `N:num`] KUMMER_ROOTS_INTEGER_MOD_RING_COHOMOLOGY) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_mod_ring p,k) (ring_of_int (k:K ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `k:K ring`; `ring_of_int(k:K ring)`;
                 `G:(A->A)group`; `top:(A->A)topology`;
                 `M:B group#(K->B->B)`; `act:(A->A)->B->B`]
    DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module (integer_mod_ring p)
      (FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a)) /\
    module (k:K ring) M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `FST(M:B group#(K->B->B))`;
                 `\a. SND(M:B group#(K->B->B)) (ring_of_int (k:K ring) a)`]
    MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:B->bool`) THEN
  SUBGOAL_THEN `FINITE(s:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(K->B->B)))` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`;
                 `(FST(M:B group#(K->B->B)),
                   \a. SND M (ring_of_int (k:K ring) a))`;
                 `s:B->bool`] MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD(s:B->bool) = d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `CARD(s:B->bool)`; `d:num`] EQ_EXP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `CARD(group_carrier(FST(free_module (integer_mod_ring p) (s:B->bool))))`
    THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CARD_FREE_MODULE; FINITE_INTEGER_MOD_RING;
                   CARD_INTEGER_MOD_RING];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `CARD(group_carrier(FST(M:B group#(K->B->B))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o check (fun th ->
          name_of(fst(strip_comb(concl th))) = "module_isomorphism")) THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP CARD_EQ_GROUP_ISOMORPHIC_IMAGE);
      MP_TAC(ISPECL [`k:K ring`; `M:B group#(K->B->B)`]
        CARD_MODULE_DIMENSION) THEN
      ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE; EXP_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(G:(A->A)group)
        ==> cyclotomic_character (l:A ring) p g IN
            ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `p:num`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g c. g IN group_carrier(G:(A->A)group) /\
          c IN group_carrier(FST(free_module (integer_mod_ring p) (s:B->bool)))
          ==> RESTRICTION s
               (\i. ring_mul (integer_mod_ring p)
                     (cyclotomic_character (l:A ring) p g) (c i)) IN
              group_carrier(FST(free_module (integer_mod_ring p) s)) /\
              group_sum (FST(M:B group#(K->B->B))) s
               (\x. SND M (ring_of_int (k:K ring)
                    (RESTRICTION s (\i. ring_mul (integer_mod_ring p)
                       (cyclotomic_character l p g) (c i)) x)) x) =
              (act:(A->A)->B->B) g
               (group_sum (FST M) s (\x. SND M (ring_of_int k (c x)) x))`
  (LABEL_TAC "compat") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `c:B->int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION s (\i. ring_mul (integer_mod_ring p)
                     (cyclotomic_character (l:A ring) p (g:A->A))
                     ((c:B->int) i)) =
      SND(free_module (integer_mod_ring p) (s:B->bool))
       (cyclotomic_character l p g) c`
    SUBST1_TAC THENL [REWRITE_TAC[FREE_MODULE]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th ->
        name_of(fst(strip_comb(concl th))) = "module_isomorphism")) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th) THEN
      MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th))) THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN
        (ISPECL [`integer_mod_ring p`; `s:B->bool`] MODULE_FREE_MODULE)) THEN
      ASM_SIMP_TAC[];
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module (integer_mod_ring p) G top
      (free_module (integer_mod_ring p) (s:B->bool))
      (\g x. RESTRICTION s
               (\i. ring_mul (integer_mod_ring p)
                     (cyclotomic_character (l:A ring) p g) ((x:B->int) i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRANSPORT THEN
    MAP_EVERY EXISTS_TAC
     [`(FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a))`;
      `act:(A->A)->B->B`;
      `\c. group_sum (FST(M:B group#(K->B->B))) (s:B->bool)
             (\x. SND M (ring_of_int (k:K ring) (c x)) x)`] THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`;
     `free_module (integer_mod_ring p) (s:B->bool)`;
     `(FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a))`;
     `\c. group_sum (FST(M:B group#(K->B->B))) (s:B->bool)
            (\x. SND M (ring_of_int (k:K ring) (c x)) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `finv:B->B->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `G:(A->A)group`; `top:(A->A)topology`;
     `G:(A->A)group`; `top:(A->A)topology`;
     `free_module (integer_mod_ring p) (s:B->bool)`;
     `\g x. RESTRICTION (s:B->bool)
              (\i. ring_mul (integer_mod_ring p)
                    (cyclotomic_character (l:A ring) p g) ((x:B->int) i))`;
     `(FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a))`;
     `act:(A->A)->B->B`;
     `\x:A->A. x`; `\x:A->A. x`;
     `\c. group_sum (FST(M:B group#(K->B->B))) (s:B->bool)
            (\x. SND M (ring_of_int (k:K ring) (c x)) x)`;
     `finv:B->B->int`; `1`]
    GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM);
      MAP_EVERY X_GEN_TAC [`h:A->A`; `y:B->int`] THEN STRIP_TAC THEN
      REMOVE_THEN "compat" (MP_TAC o SPECL [`h:A->A`; `y:B->int`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o
             GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(fun th ->
    let eqn = CONJUNCT1(CONJUNCT2 th) in
    let m = rand(rator(lhand(concl eqn))) in
    ASSUME_TAC(MATCH_MP (ISPEC m HAS_SIZE_IMAGE_INJ_EQ)
                        (CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC eqn) THEN
  MP_TAC(ISPECL [`G:(A->A)group`; `top:(A->A)topology`; `M:B group#(K->B->B)`;
     `(FST(M:B group#(K->B->B)),\a. SND M (ring_of_int (k:K ring) a))`;
     `act:(A->A)->B->B`; `1`] GROUP_CONTINUOUS_COHOMOLOGY_SCALARS) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    name_of(fst(strip_comb(lhand(concl th)))) = "IMAGE")) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`G:(A->A)group`; `top:(A->A)topology`;
     `product_module (s:B->bool)
        (\i. ring_additive_group(integer_mod_ring p),
             \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)`;
     `free_module (integer_mod_ring p) (s:B->bool)`;
     `\g x. RESTRICTION (s:B->bool)
              (\i. ring_mul (integer_mod_ring p)
                    (cyclotomic_character (l:A ring) p g) ((x:B->int) i))`;
     `1`] GROUP_CONTINUOUS_COHOMOLOGY_SCALARS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE; product_module; SUM_GROUP_EQ_PRODUCT_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(A->A)group`; `top:(A->A)topology`;
     `(ring_additive_group(integer_mod_ring p),
       \j x. group_zpow (ring_additive_group(integer_mod_ring p)) x j)`;
     `\g. ring_mul (integer_mod_ring p) (cyclotomic_character (l:A ring) p g)`;
     `s:B->bool`; `N:num`]
    CARD_GROUP_CONTINUOUS_COHOMOLOGY_1_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; FINITE_INTEGER_MOD_RING]);;

let QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD = prove
 (`!(qb:A ring) p v m (k:K ring) (M:B group#(K->B->B)) act.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ ODD p /\
        valuation_subring qb v /\ maximal_ideal (subring_generated qb v) m /\
        (!n. ring_of_int qb n IN m <=> &p divides n) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k
          (decomposition_group(subfield_generated qb {},qb) I
             (m INTER ring_carrier(ring_of_integers qb)))
          (subtopology (krull_topology(subfield_generated qb {},qb) I)
             (group_carrier
               (decomposition_group(subfield_generated qb {},qb) I
                  (m INTER ring_carrier(ring_of_integers qb)))))
          M act /\
        FINITE(group_carrier(FST M)) /\ module_dimension k M = 1 /\
        (!g x. g IN group_carrier
                     (decomposition_group
                       (subfield_generated qb {},qb) I
                       (m INTER ring_carrier(ring_of_integers qb))) /\
               x IN group_carrier(FST M)
               ==> act g x =
                   SND M (ring_of_int k (cyclotomic_character qb p g)) x)
        ==> group_carrier(FST(group_continuous_cohomology
              (decomposition_group(subfield_generated qb {},qb) I
                 (m INTER ring_carrier(ring_of_integers qb)))
              (subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier
                  (decomposition_group(subfield_generated qb {},qb) I
                     (m INTER ring_carrier(ring_of_integers qb)))))
              M act 1)) HAS_SIZE CARD(ring_carrier k) EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `p:num`;
    `decomposition_group(subfield_generated qb {},qb) I
       (m INTER ring_carrier(ring_of_integers (qb:A ring)))`;
    `subtopology (krull_topology(subfield_generated qb {},qb) I)
       (group_carrier
         (decomposition_group(subfield_generated qb {},qb) I
            (m INTER ring_carrier(ring_of_integers (qb:A ring)))))`;
    `p EXP 2`; `k:K ring`; `M:B group#(K->B->B)`; `act:(A->A)->B->B`;
    `d:num`] CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `g:A->A` THEN REWRITE_TAC[decomposition_group] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    REWRITE_TAC[EXP_EXP] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ARITH_TAC]);;

let QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1 = prove
 (`!(qb:A ring) p v m (k:K ring) (M:B group#(K->B->B)) act.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ ODD p /\
        valuation_subring qb v /\ maximal_ideal (subring_generated qb v) m /\
        (!n. ring_of_int qb n IN m <=> &p divides n) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k
          (decomposition_group(subfield_generated qb {},qb) I
             (m INTER ring_carrier(ring_of_integers qb)))
          (subtopology (krull_topology(subfield_generated qb {},qb) I)
             (group_carrier
               (decomposition_group(subfield_generated qb {},qb) I
                  (m INTER ring_carrier(ring_of_integers qb)))))
          M act /\
        FINITE(group_carrier(FST M)) /\ module_dimension k M = 1 /\
        (!g x. g IN group_carrier
                     (decomposition_group
                       (subfield_generated qb {},qb) I
                       (m INTER ring_carrier(ring_of_integers qb))) /\
               x IN group_carrier(FST M)
               ==> act g x =
                   SND M (ring_of_int k (cyclotomic_character qb p g)) x)
        ==> module_dimension k
             (group_continuous_cohomology
               (decomposition_group(subfield_generated qb {},qb) I
                  (m INTER ring_carrier(ring_of_integers qb)))
               (subtopology
                 (krull_topology(subfield_generated qb {},qb) I)
                 (group_carrier
                   (decomposition_group(subfield_generated qb {},qb) I
                      (m INTER ring_carrier(ring_of_integers qb)))))
               M act 1) <= 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `k:K ring`; `M:B group#(K->B->B)`; `act:(A->A)->B->B`]
    QBAR_DECOMPOSITION_CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`;
     `group_continuous_cohomology
        (decomposition_group(subfield_generated qb {},qb) I
           (m INTER ring_carrier(ring_of_integers (qb:A ring))))
        (subtopology (krull_topology(subfield_generated qb {},qb) I)
           (group_carrier
             (decomposition_group(subfield_generated qb {},qb) I
                (m INTER ring_carrier(ring_of_integers qb)))))
        (M:B group#(K->B->B)) (act:(A->A)->B->B) 1`] CARD_MODULE_DIMENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EQ_EXP] THEN
  MP_TAC(ISPEC `k:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[EXP_EQ_0; EXP_EQ_1] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_1]; ASM_REWRITE_TAC[]] THEN
  ARITH_TAC);;
