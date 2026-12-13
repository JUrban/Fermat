(* ========================================================================= *)
(* Fundamental domains of subgroup actions and integrals over them.          *)
(*                                                                           *)
(* EXISTS_MEASURABLESET_ISFUNDAMENTALDOMAIN_OP_OF_DISCRETETOPOLOGY (a        *)
(* discrete subgroup has a Borel fundamental domain),                        *)
(* FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ     *)
(* (integrals over a union of translates of a fundamental domain) and        *)
(* INTEGRAL_MUL_EQ_INTEGRAL_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE (two   *)
(* weights with unit integrals over the subgroup translates give the same    *)
(* integral). No new constants; the helpers of each theorem are local (let   *)
(* ... in).                                                                  *)
(*                                                                           *)
(* INTEGRABLE_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE (F w is integrable)  *)
(* and                                                                       *)
(* INTEGRABLE_INTEGRAL_MUL_MUL_EQ_OF_SUBGROUP_TRANSLATE_EQ_ONE_CONTINUOUS (F *)
(* W w1 is integrable with the integral of F W w2, W continuous).            *)
(*                                                                           *)
(* FUNDAMENTAL_DOMAIN_HAAR_MODULUS_EQ_1 after                                *)
(* FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ (a topological automorphism preserving  *)
(* a countable subgroup with a fundamental domain of finite Haar measure has *)
(* modulus 1 and preserves the Haar measure).                                *)
(*                                                                           *)
(* LINTEGRAL_MUL_EQ_LINTEGRAL_MUL_OF_FORALL_LINTEGRAL_SUBGROUP_MUL_EQ_ONE    *)
(* (the integrals of F w1 and F w2 agree, F >= 0 not bounded) and            *)
(* INTEGRABLE_INTEGRAL_WITHDENSITY_EQ_OF_FORALL_LINTEGRAL_SUBGROUP_MUL_      *)
(* EQ_ONE (the same for a vector-valued f against the density measures of    *)
(* w1 and w2).                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 22 theorems of this file are kept.  *)

needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/haarquotient.ml";;
needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* A discrete subgroup has a Borel fundamental domain.                       *)
(* ------------------------------------------------------------------------- *)


(* Under a group action preserving m, translates of measurable sets are      *)
(* measurable (used by FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL and                *)
(* FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ).   *)
let MEASURE_PRESERVING_GROUP_ACTION_IMAGE_MEASURABLE = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (g:B).
     group_action G (measure_carrier m) act /\
     (!z. z IN group_carrier G
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     s IN measure_sets m /\ g IN group_carrier G
     ==> IMAGE (act (group_inv G g)) s IN measure_sets m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga")
   (CONJUNCTS_THEN2 (LABEL_TAC "pf") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN measure_carrier m ==> act (g:B) x IN
    measure_carrier m`
  ASSUME_TAC THENL
   [USE_THEN "ga" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_action]) THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE ((act:B->A->A) (group_inv G g)) s =
                {x | x IN measure_carrier m /\ act g x IN s}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
       THEN
      SUBGOAL_THEN `(y:A) IN measure_carrier m` ASSUME_TAC THENL
       [UNDISCH_TAC `(s:A->bool) SUBSET measure_carrier m` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "ga" (MATCH_MP_TAC o CONJUNCT1 o REWRITE_RULE[group_action])
         THEN
        ASM_SIMP_TAC[GROUP_INV];
        MP_TAC(ISPECL [`G:B group`; `measure_carrier(m:A measure_space)`;
                       `act:B->A->A`; `g:B`; `y:A`] GROUP_ACTION_RINV) THEN
        ASM_SIMP_TAC[]];
      STRIP_TAC THEN EXISTS_TAC `(act:B->A->A) g x` THEN
      MP_TAC(ISPECL [`G:B group`; `measure_carrier(m:A measure_space)`;
                     `act:B->A->A`; `g:B`; `x:A`] GROUP_ACTION_LINV) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->bool) IN
     measure_sets(pushforward_measure ((act:B->A->A) g) (measure_carrier m)
       m)`
  MP_TAC THENL
   [USE_THEN "pf" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
  MP_TAC(ISPECL [`(act:B->A->A) g`; `measure_carrier(m:A measure_space)`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A fundamental domain s of a group action is carried by a measure          *)
(* preserving bijection e (with an isomorphism of the acting groups) to a    *)
(* fundamental domain IMAGE e s.                                             *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_IMAGE_GROUP_ISOMORPHISM = prove
 (`!(G:A group) (G':B group) (e:A->B) (h:A->bool) (h':B->bool)
     (m:A measure_space) (d:A->bool).
       group_isomorphism (G,G') e /\ h subgroup_of G /\ h' subgroup_of G' /\
       (!x. x IN group_carrier G ==> (e x IN h' <=> x IN h)) /\
       measure_carrier m = group_carrier G /\
       fundamental_domain h (\z x. group_mul G x z) m d
       ==> fundamental_domain h' (\z y. group_mul G' y z)
             (pushforward_measure e (group_carrier G') m) (IMAGE e d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_isomorphism; group_isomorphisms; group_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->A` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x:A. x IN measure_carrier m ==> (e:A->B) x IN group_carrier G'`
   (fun th -> STRIP_ASSUME_TAC(MATCH_MP PUSHFORWARD_MEASURE th)) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!N. N SUBSET group_carrier G
                ==> {x | x IN group_carrier G /\ (e:A->B) x IN IMAGE e N} =
                    N`
   ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. N SUBSET group_carrier G /\ measure_null m N
        ==> measure_null (pushforward_measure (e:A->B) (group_carrier G') m)
                         (IMAGE e N)`
   (LABEL_TAC "nullt") THENL
   [GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `IMAGE (e:A->B) N SUBSET group_carrier G'` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[measure_null; IN_ELIM_THM];
    ALL_TAC] THEN
  UNDISCH_TAC
   `fundamental_domain h (\z x. group_mul G x z) (m:A measure_space) d` THEN
  REWRITE_TAC[fundamental_domain; measure_ae] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `n:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov")))
    (LABEL_TAC "dis"))) THEN
  SUBGOAL_THEN `(d:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM] THEN ASM SET_TAC[];
    EXISTS_TAC `IMAGE (e:A->B) n` THEN CONJ_TAC THENL
     [USE_THEN "nullt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER; MEASURE_NULL_IMP_FINITE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC `(g:B->A) y`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ (g:B->A) y IN group_carrier G`
     STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET; IN_IMAGE]; ALL_TAC] THEN
    EXISTS_TAC `(e:A->B) z` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_mul G ((g:B->A) y) z` THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:B) IN group_carrier G' /\ (w:B) IN group_carrier G'`
     STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:B->A) z IN group_carrier G /\ (g:B->A) w IN group_carrier G`
     STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "dis" (MP_TAC o SPECL [`(g:B->A) z`; `(g:B->A) w`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `!u:B. u IN group_carrier G'
            ==> IMAGE (\y. group_mul G' y u) (IMAGE (e:A->B) d) =
                IMAGE e (IMAGE (\x. group_mul G x ((g:B->A) u)) d)`
     (fun th -> ASM_SIMP_TAC[th]) THENL
     [X_GEN_TAC `u:B` THEN DISCH_TAC THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> (f:A->B) x = k x) ==> IMAGE f s = IMAGE k s`) THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G /\ (g:B->A) u IN group_carrier G`
       STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\x. group_mul G x ((g:B->A) z)) d SUBSET group_carrier G /\
      IMAGE (\x. group_mul G x ((g:B->A) w)) d SUBSET group_carrier G`
     STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[GROUP_MUL; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. a SUBSET group_carrier G /\ b SUBSET group_carrier G
            ==> IMAGE (e:A->B) a INTER IMAGE e b = IMAGE e (a INTER b)`
     (fun th -> ASM_SIMP_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "nullt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The translates of a fundamental domain by coset representatives.          *)
(* ------------------------------------------------------------------------- *)

(* For a group action preserving m, countable subgroups H2 <= H1, a          *)
(* fundamental domain D of H1 and representatives R i (i in k) of the left   *)
(* cosets of H2 in H1: the union of the translates (R i)^-1 D is a           *)
(* fundamental domain of H2.                                                 *)
let FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL =
  let FD3_PAIR_NULL = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B) (z:B) (w:B) (i:num) (j:num).
       H1 subgroup_of G /\ H2 subgroup_of G /\ H2 SUBSET H1 /\
       fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
       (!z. z IN H1
            ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2) /\
       z IN H2 /\ w IN H2 /\ ~(z = w) /\ i IN k /\ j IN k
       ==> measure_null m
             (IMAGE (act (group_mul G z (group_inv G (R i)))) D INTER
              IMAGE (act (group_mul G w (group_inv G (R j)))) D)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2
     (LABEL_TAC "s2") (CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
     (LABEL_TAC "fd") (CONJUNCTS_THEN2 (LABEL_TAC "r") (CONJUNCTS_THEN2
     (LABEL_TAC "u") STRIP_ASSUME_TAC)))))) THEN
    SUBGOAL_THEN `(R:num->B) i IN H1 /\ (R:num->B) j IN H1 /\ (z:B) IN H1 /\
                  (w:B) IN H1` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    USE_THEN "fd" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
      REWRITE_RULE[fundamental_domain]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "s1" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "e") THEN
    SUBGOAL_THEN `i:num = j` SUBST_ALL_TAC THENL
     [USE_THEN "s2" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
      SUBGOAL_THEN `group_mul G (group_inv G ((R:num->B) j)) (R i) IN H2`
      ASSUME_TAC THENL
       [REMOVE_THEN "e" MP_TAC THEN
        ASM_SIMP_TAC[GROUP_RULE
         `group_mul (G:B group) z (group_inv G a) =
          group_mul G w (group_inv G b) <=>
          group_mul G (group_inv G b) a = group_mul G (group_inv G w) z`];
        ALL_TAC] THEN
      USE_THEN "u" (MP_TAC o SPEC `(R:num->B) i`) THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV];
      ALL_TAC] THEN
    REMOVE_THEN "e" MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_INV]) in
  let FD3_UNION_MEASURABLE = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B).
       group_action G (measure_carrier m) act /\
       (!z. z IN group_carrier G
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       H1 subgroup_of G /\ fundamental_domain H1 act m D /\
       (!i. i IN k ==> R i IN H1)
       ==> UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k} IN
             measure_sets m`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(D:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
      MESON_TAC[NUM_COUNTABLE; COUNTABLE_SUBSET; SUBSET_UNIV];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_PRESERVING_GROUP_ACTION_IMAGE_MEASURABLE THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[subgroup_of; SUBSET]]) in
  let FD3_UNION_AE = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B).
       group_action G (measure_carrier m) act /\ H1 subgroup_of G /\
       fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
       (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
       ==> measure_ae m
             (\x. ?z. z IN H2 /\
                      act z x IN
                      UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k})`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga") (CONJUNCTS_THEN2
     (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
     (LABEL_TAC "r") (LABEL_TAC "u"))))) THEN
    USE_THEN "fd" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [fundamental_domain]) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO) th)) THEN
    REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "u" (MP_TAC o SPEC `g:B`) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    EXISTS_TAC `group_mul G (group_inv G ((R:num->B) i)) g` THEN
    ASM_REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(act:B->A->A) g x` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ga" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_action]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "s1" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
    ASM_SIMP_TAC[GROUP_INV]) in
  let FD3_UNION_NULL_INTER = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B) (z:B) (w:B).
       group_action G (measure_carrier m) act /\
       H1 subgroup_of G /\ H2 subgroup_of G /\ H2 SUBSET H1 /\
       fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
       (!z. z IN H1
            ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2) /\
       z IN H2 /\ w IN H2 /\ ~(z = w)
       ==> measure_null m
             (IMAGE (act z)
                (UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k}) INTER
              IMAGE (act w)
                (UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k}))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga") (CONJUNCTS_THEN2
     (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "s2") (CONJUNCTS_THEN2
     (LABEL_TAC "sub") (CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
     (LABEL_TAC "r") (CONJUNCTS_THEN2 (LABEL_TAC "u")
     STRIP_ASSUME_TAC))))))) THEN
    SUBGOAL_THEN
     `measure_ae m
       (\x:A. !i j. i IN k /\ j IN k
                    ==> ~(x IN IMAGE (act (group_mul G z
                                       (group_inv G ((R:num->B) i))))
                                       (D:A->bool) INTER
                               IMAGE (act (group_mul G w
                                       (group_inv G (R j)))) D))`
    MP_TAC THENL
     [REWRITE_TAC[MEASURE_AE_COUNTABLE] THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[] THEN
      REWRITE_TAC[MEASURE_AE_COUNTABLE] THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[] THEN
      ASM_CASES_TAC `(i:num) IN k` THEN ASM_CASES_TAC `(j:num) IN k` THEN
      ASM_REWRITE_TAC[] THEN
      TRY(MATCH_MP_TAC MEASURE_AE_NULL THEN MATCH_MP_TAC FD3_PAIR_NULL THEN
          MAP_EVERY EXISTS_TAC [`H1:B->bool`; `H2:B->bool`; `k:num->bool`] THEN
          ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[measure_ae] THEN MESON_TAC[MEASURE_NULL_EMPTY];
      ALL_TAC] THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "n"))) THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `n:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN
    SUBGOAL_THEN `!x:A. x IN D ==> x IN measure_carrier m` ASSUME_TAC THENL
     [USE_THEN "fd" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [fundamental_domain]) THEN
      MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET];
      ALL_TAC] THEN
    USE_THEN "s1" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
    USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
    SUBGOAL_THEN `(z:B) IN H1 /\ (w:B) IN H1` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_INTER; IN_IMAGE; UNIONS_GSPEC; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y1:A` (CONJUNCTS_THEN2 (LABEL_TAC "x1")
       (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `d1:A` (CONJUNCTS_THEN2 (LABEL_TAC "y1")
           ASSUME_TAC))))))
     (X_CHOOSE_THEN `y2:A` (CONJUNCTS_THEN2 (LABEL_TAC "x2")
       (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `d2:A` (CONJUNCTS_THEN2 (LABEL_TAC "y2")
           ASSUME_TAC))))))) THEN
    SUBGOAL_THEN `(R:num->B) i IN H1 /\ (R:num->B) j IN H1`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:A) IN measure_carrier m /\
      x IN IMAGE (act (group_mul G z (group_inv G ((R:num->B) i))))
                  (D:A->bool) /\
      x IN IMAGE (act (group_mul G w (group_inv G ((R:num->B) j)))) D`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "x1" SUBST1_TAC THEN USE_THEN "y1" SUBST1_TAC THEN
        ASM_SMT_TAC[GROUP_INV];
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `d1:A` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
        USE_THEN "x1" SUBST1_TAC THEN USE_THEN "y1" SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN
        USE_THEN "ga" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_action]) THEN
        ASM_SMT_TAC[GROUP_INV];
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `d2:A` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
        USE_THEN "x2" SUBST1_TAC THEN USE_THEN "y2" SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN
        USE_THEN "ga" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_action]) THEN
        ASM_SMT_TAC[GROUP_INV]];
      ALL_TAC] THEN
    REMOVE_THEN "x1" (K ALL_TAC) THEN REMOVE_THEN "x2" (K ALL_TAC) THEN
    ASM_CASES_TAC `(x:A) IN n` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "n" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[IN_INTER]) in
  prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
   (D:A->bool) (k:num->bool) (R:num->B).
        group_action G (measure_carrier m) act /\
        (!z. z IN group_carrier G
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        H1 subgroup_of G /\ H2 subgroup_of G /\ H2 SUBSET H1 /\ COUNTABLE H1 /\
        fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
        (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
        ==> fundamental_domain H2 act m
             (UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[fundamental_domain] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FD3_UNION_MEASURABLE THEN EXISTS_TAC `H1:B->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FD3_UNION_AE THEN EXISTS_TAC `H1:B->bool` THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FD3_UNION_NULL_INTER THEN
      MAP_EVERY EXISTS_TAC [`H1:B->bool`; `H2:B->bool`] THEN
      ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Integrals over a union of translates of a fundamental domain.             *)
(* ------------------------------------------------------------------------- *)

(* For a group action preserving m, countable subgroups H2 <= H1, a          *)
(* fundamental domain F of H1 and representatives R i (i in I) of the cosets *)
(* of H2 in H1: integrability on the union of the translates (R i)^-1 F is   *)
(* equivalent to integrability on F of the sum over I of the translates of   *)
(* the integrand, and the two integrals are equal.                           *)
let FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ =
  let FD6_R_INJECTIVE = prove
   (`!(G:B group) (H1:B->bool) (H2:B->bool) (I:num->bool) (R:num->B).
       H1 subgroup_of G /\ H2 subgroup_of G /\ (!i. i IN I ==> R i IN H1) /\
       (!z. z IN H1 ==> ?!i. i IN I /\ group_mul G (group_inv G (R i)) z IN H2)
       ==> !i j. i IN I /\ j IN I /\ R i = R j ==> i = j`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
     (CONJUNCTS_THEN2 (LABEL_TAC "s2") (CONJUNCTS_THEN2 (LABEL_TAC "r")
       (LABEL_TAC "u")))) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(R:num->B) j IN H1` ASSUME_TAC THENL
     [USE_THEN "r" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(R:num->B) j IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "s1" (MP_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_id (G:B group) IN H2` ASSUME_TAC THENL
     [USE_THEN "s2" (MP_TAC o REWRITE_RULE[subgroup_of]) THEN SIMP_TAC[];
       ALL_TAC] THEN
    USE_THEN "u" (MP_TAC o SPEC `(R:num->B) j`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LINV]) in
  let FD6_TRANSLATE_MEASURABLE =
    MEASURE_PRESERVING_GROUP_ACTION_IMAGE_MEASURABLE in
  let FD6_TRANSLATES_NULL_INTER = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (F:A->bool)
     (a:B) (b:B).
       H1 subgroup_of G /\ fundamental_domain H1 act m F /\
       a IN H1 /\ b IN H1 /\ ~(a = b)
       ==> measure_null m
             (IMAGE (act (group_inv G a)) F INTER IMAGE (act (group_inv G b))
               F)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sg")
     (CONJUNCTS_THEN2 (LABEL_TAC "fd") STRIP_ASSUME_TAC)) THEN
    USE_THEN "fd" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
      REWRITE_RULE[fundamental_domain]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "sg" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `group_inv (G:B group)`) THEN
    ASM_SIMP_TAC[GROUP_INV_INV]) in
  let FD6_TRANSLATE_INTEGRAL = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (g:B)
     (f:A->real).
       group_action G (measure_carrier m) act /\
       (!z. z IN group_carrier G
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       s IN measure_sets m /\ g IN group_carrier G
       ==> (measure_real_integrable (restrict_measure m (IMAGE (act (group_inv G
         g)) s)) f <=>
            measure_real_integrable (restrict_measure m s) (\x. f (act
              (group_inv G g) x))) /\
           measure_real_integral (restrict_measure m (IMAGE (act (group_inv G
             g)) s)) f =
           measure_real_integral (restrict_measure m s) (\x. f (act (group_inv G
             g) x))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`; `s:A->bool`;
      `g:B`]
      FD6_TRANSLATE_MEASURABLE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga")
     (CONJUNCTS_THEN2 (LABEL_TAC "pf") STRIP_ASSUME_TAC)) THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_inv G (g:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:A. y IN s ==> y IN measure_carrier m` (LABEL_TAC "sc")
      THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER];
       ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `IMAGE ((act:B->A->A) (group_inv G g))
      s`;
                   `f:A->real`] MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
      THEN
    MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`;
                   `\x:A. (f:A->real) (act (group_inv G (g:B)) x)`]
      MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
      THEN
    SUBGOAL_THEN `pushforward_measure ((act:B->A->A) (group_inv G g))
      (measure_carrier m) m = m`
    (LABEL_TAC "eq") THENL
     [USE_THEN "pf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(act:B->A->A) (group_inv G g)`; `measure_carrier(m:A
      measure_space)`;
                   `m:A measure_space`;
                   `\x:A. if x IN IMAGE ((act:B->A->A) (group_inv G g)) s then
                     (f:A->real) x else &0`]
      MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [USE_THEN "ga" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_action]) THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "eq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(act:B->A->A) (group_inv G g) x IN IMAGE (act (group_inv G g))
      s <=> x IN s`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
        DISCH_THEN(MP_TAC o AP_TERM `(act:B->A->A) g`) THEN
        SUBGOAL_THEN `(y:A) IN measure_carrier m` ASSUME_TAC THENL
         [USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`G:B group`; `measure_carrier(m:A measure_space)`;
                       `act:B->A->A`; `g:B`; `x:A`] GROUP_ACTION_RINV) THEN
        MP_TAC(ISPECL [`G:B group`; `measure_carrier(m:A measure_space)`;
                       `act:B->A->A`; `g:B`; `y:A`] GROUP_ACTION_RINV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC
          THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[]]) in
  let FD6_SERIES_POS_AE = prove
   (`!(m:A measure_space) (g:num->A->real).
       (!n. measure_real_integrable m (g n)) /\
       (!n x. x IN measure_carrier m ==> &0 <= g n x) /\
       real_summable (from 0) (\n. measure_real_integral m (g n))
       ==> measure_ae m (\x. real_summable (from 0) (\n. g n x)) /\
           measure_real_integrable m (\x. real_infsum (from 0) (\n. g n x)) /\
           measure_real_integral m (\x. real_infsum (from 0) (\n. g n x)) =
           real_infsum (from 0) (\n. measure_real_integral m (g n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. from 0 INTER (0..n) = 0..n` (LABEL_TAC "fi") THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_FROM; IN_NUMSEG; LE_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m (\x:A. sum(0..n) (\i. (g:num->A->real) i x))
       /\
          measure_real_integral m (\x:A. sum(0..n) (\i. g i x)) =
          sum(0..n) (\i. measure_real_integral m (g i))` (LABEL_TAC "is") THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_SUM THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\k (x:A). sum(0..k) (\i.
      (g:num->A->real) i x)`;
                   `real_infsum (from 0) (\n. measure_real_integral m
                     ((g:num->A->real) n))`]
      MEASURE_MONOTONE_CONVERGENCE_POS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THENL
         [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_SIMP_TAC[];
          REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR] THEN
            ASM_SIMP_TAC[]];
        GEN_TAC THEN
        MP_TAC(ISPECL [`\n. measure_real_integral m ((g:num->A->real) n)`; `from
          0`; `n:num`]
          REAL_PARTIAL_SUMS_LE_INFSUM) THEN
        USE_THEN "fi" (fun th -> REWRITE_TAC[th; IN_FROM; LE_0]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC
           MEASURE_REAL_INTEGRAL_POS_LE THEN
          ASM_SIMP_TAC[];
          REWRITE_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    REWRITE_TAC[measure_ae] THEN DISCH_THEN(X_CHOOSE_THEN `z:A->bool`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!x:A. x IN measure_carrier m /\ ~(x IN z)
                        ==> ((\n. (g:num->A->real) n x) real_sums q x) (from 0)`
    (LABEL_TAC "rs") THENL
     [USE_THEN "fi" (fun th -> REWRITE_TAC[real_sums; th]) THEN FIRST_ASSUM
       ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `z:A->bool` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC] THEN
      REWRITE_TAC[real_summable] THEN REPEAT STRIP_TAC THEN
      EXISTS_TAC `(q:A->real) x` THEN USE_THEN "rs" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `q:A->real`;
                   `\x:A. real_infsum (from 0) (\n. (g:num->A->real) n x)`]
      MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[measure_ae] THEN EXISTS_TAC `z:A->bool` THEN
       ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
        REAL_INFSUM_UNIQUE THEN
      USE_THEN "rs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN ASM_REWRITE_TAC[]
      THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    USE_THEN "fi" (fun th -> REWRITE_TAC[real_sums; th]) THEN
    USE_THEN "is" (fun th -> REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL th))]) THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let FD6_SERIES_POS_AE_CONV = prove
   (`!(m:A measure_space) (g:num->A->real).
       (!n. measure_measurable m (lift o g n)) /\
       (!n x. x IN measure_carrier m ==> &0 <= g n x) /\
       measure_ae m (\x. real_summable (from 0) (\n. g n x)) /\
       measure_real_integrable m (\x. real_infsum (from 0) (\n. g n x))
       ==> (!n. measure_real_integrable m (g n)) /\
           real_summable (from 0) (\n. measure_real_integral m (g n))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    REWRITE_TAC[measure_ae] THEN DISCH_THEN(X_CHOOSE_THEN `z:A->bool`
      STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `e = measure_carrier m DIFF (z:A->bool)` THEN
    SUBGOAL_THEN `(e:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN MATCH_MP_TAC MEASURE_SETS_COMPL THEN
      ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS]; ALL_TAC] THEN
    SUBGOAL_THEN `!k x. x IN e ==> sum(0..k) (\i. (g:num->A->real) i x) <=
                                   real_infsum (from 0) (\n. g n x)` (LABEL_TAC
                                     "le") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`\n. (g:num->A->real) n x`; `from 0`; `k:num`]
        REAL_PARTIAL_SUMS_LE_INFSUM) THEN
      SUBGOAL_THEN `from 0 INTER (0..k) = 0..k` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_FROM; IN_NUMSEG; LE_0]; ALL_TAC]
         THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(x:A) IN e` THEN EXPAND_TAC "e" THEN REWRITE_TAC[IN_DIFF]
        THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m
       (\x:A. if x IN e then real_infsum (from 0) (\n. (g:num->A->real) n x)
         else &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
                     `\x:A. real_infsum (from 0) (\n. (g:num->A->real) n x)`;
                     `\x:A. if x IN e then real_infsum (from 0) (\n.
                       (g:num->A->real) n x)
                            else &0`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[measure_ae] THEN EXISTS_TAC `z:A->bool` THEN
         ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "e" THEN SIMP_TAC[IN_DIFF];
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. measure_real_integrable m ((g:num->A->real) n)` (LABEL_TAC
      "gi") THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. if x IN e then (g:num->A->real)
        n x else &0`;
                     `(g:num->A->real) n`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`m:A measure_space`;
                         `\x:A. if x IN e then (g:num->A->real) n x else &0`;
                         `\x:A. if x IN e then real_infsum (from 0) (\n.
                           (g:num->A->real) n x)
                                else &0`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
          MATCH_MP_TAC(TAUT `a ==> (a ==> x /\ y) ==> x`) THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
             ASM_REWRITE_TAC[ETA_AX];
            FIRST_ASSUM ACCEPT_TAC;
            X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
            COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
             [ASM_SIMP_TAC[]; ALL_TAC] THEN
            MATCH_MP_TAC REAL_LE_TRANS THEN
            EXISTS_TAC `sum(0..n) (\i. (g:num->A->real) i x)` THEN CONJ_TAC
              THENL
             [STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
              REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_REFL; REAL_LE_ADDL]
                THEN
              MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_SIMP_TAC[];
              USE_THEN "le" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
          REWRITE_TAC[measure_ae] THEN EXISTS_TAC `z:A->bool` THEN
            ASM_REWRITE_TAC[] THEN
          EXPAND_TAC "e" THEN SIMP_TAC[IN_DIFF]];
        SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\n. measure_real_integral m ((g:num->A->real) n)`; `0`;
                   `measure_real_integral m (\x:A. real_infsum (from 0) (\n.
                     (g:num->A->real) n x))`]
      REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
         ASM_SIMP_TAC[];
        X_GEN_TAC `k:num` THEN
        MP_TAC(ISPECL [`m:A measure_space`; `g:num->A->real`; `0..k`]
          MEASURE_REAL_INTEGRAL_SUM) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
          ASM_REWRITE_TAC[measure_ae] THEN
        EXISTS_TAC `z:A->bool` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        USE_THEN "le" MATCH_MP_TAC THEN EXPAND_TAC "e" THEN
          ASM_REWRITE_TAC[IN_DIFF]];
      SIMP_TAC[]]) in
  let FD6_SERIES_POS_AE_IDX = prove
   (`!(m:A measure_space) (g:num->A->real) (k:num->bool).
       (!n. n IN k ==> measure_real_integrable m (g n)) /\
       (!n x. n IN k /\ x IN measure_carrier m ==> &0 <= g n x) /\
       real_summable k (\n. measure_real_integral m (g n))
       ==> measure_ae m (\x. real_summable k (\n. g n x)) /\
           measure_real_integrable m (\x. real_infsum k (\n. g n x)) /\
           measure_real_integral m (\x. real_infsum k (\n. g n x)) =
           real_infsum k (\n. measure_real_integral m (g n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\n. if n IN k then (g:num->A->real) n else (\x:A. &0)`]
           FD6_SERIES_POS_AE) THEN
    REWRITE_TAC[FROM_0; COND_RATOR; COND_RAND; MEASURE_REAL_INTEGRAL_ZERO;
                REAL_SUMMABLE_RESTRICT; REAL_INFSUM_RESTRICT] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      SIMP_TAC[]]) in
  let FD6_SERIES_POS_AE_CONV_IDX = prove
   (`!(m:A measure_space) (g:num->A->real) (k:num->bool).
       (!n. n IN k ==> measure_measurable m (lift o g n)) /\
       (!n x. n IN k /\ x IN measure_carrier m ==> &0 <= g n x) /\
       measure_ae m (\x. real_summable k (\n. g n x)) /\
       measure_real_integrable m (\x. real_infsum k (\n. g n x))
       ==> (!n. n IN k ==> measure_real_integrable m (g n)) /\
           real_summable k (\n. measure_real_integral m (g n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x:A. &0))` ASSUME_TAC THENL
     [REWRITE_TAC[o_DEF; MEASURE_MEASURABLE_CONST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\n. if n IN k then (g:num->A->real) n else (\x:A. &0)`]
           FD6_SERIES_POS_AE_CONV) THEN
    REWRITE_TAC[FROM_0; COND_RATOR; COND_RAND; MEASURE_REAL_INTEGRAL_ZERO;
                REAL_SUMMABLE_RESTRICT; REAL_INFSUM_RESTRICT] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]]) in
  let FD6_TRANSLATES_UNION_AE = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B).
       group_action G (measure_carrier m) act /\
       (!z. z IN group_carrier G
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       H1 subgroup_of G /\ H2 subgroup_of G /\
       fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
       (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
       ==> (!i. i IN k ==> IMAGE (act (group_inv G (R i))) D IN measure_sets m)
         /\
           UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R i))) D) k) IN
             measure_sets m /\
           ?N. measure_null m N /\
               !x (f:A->real). x IN measure_carrier m /\ ~(x IN N)
                   ==> ((\i. if x IN IMAGE (act (group_inv G (R i))) D then f x
                     else &0)
                        real_sums
                        (if x IN UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
                          i))) D) k)
                         then f x else &0)) k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `H1:B->bool`; `H2:B->bool`; `k:num->bool`;
      `R:num->B`]
           FD6_R_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inj") THEN
    SUBGOAL_THEN `(D:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
       SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN k ==> (R:num->B) i IN group_carrier G` ASSUME_TAC
      THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:B group`; `H1:B->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_SIMP_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN k ==> IMAGE ((act:B->A->A) (group_inv G ((R:num->B)
      i))) D IN measure_sets m`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FD6_TRANSLATE_MEASURABLE THEN
       ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
      ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_SUBSET_NUM; SUBSET;
        FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:num->A->bool. (!n. measure_null m (a n))
                     ==> measure_null m (UNIONS (IMAGE a (:num)))` (LABEL_TAC
                       "nu") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SIMPLE_IMAGE] THEN
      MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `N = UNIONS (IMAGE (\i. UNIONS (IMAGE (\j. if i IN k /\ j IN k /\ ~(i = j)
            then IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D INTER
                 IMAGE (act (group_inv G (R j))) D
            else {}) (:num))) (:num))` THEN
    EXISTS_TAC `N:A->bool` THEN CONJ_TAC THENL
     [EXPAND_TAC "N" THEN USE_THEN "nu" MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN
      BETA_TAC THEN USE_THEN "nu" MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN
      BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[MEASURE_NULL_EMPTY] THEN
      FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
      MATCH_MP_TAC FD6_TRANSLATES_NULL_INTER THEN EXISTS_TAC `H1:B->bool` THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN UNDISCH_TAC `~(i:num = j)` THEN
      REWRITE_TAC[] THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN X_GEN_TAC `f:A->real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j. i IN k /\ j IN k /\ (x:A) IN IMAGE ((act:B->A->A) (group_inv G
       ((R:num->B) i))) D /\
            x IN IMAGE (act (group_inv G (R j))) D ==> i = j`
     (LABEL_TAC "one") THENL
     [X_GEN_TAC `i:num` THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((x:A) IN N)` THEN EXPAND_TAC "N" THEN
      REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
      EXISTS_TAC `i:num` THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[IN_INTER];
      ALL_TAC] THEN
    ASM_CASES_TAC `?i. i IN k /\ (x:A) IN IMAGE ((act:B->A->A) (group_inv G
      ((R:num->B) i))) D` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(x:A) IN UNIONS (IMAGE (\i. IMAGE ((act:B->A->A) (group_inv
        G ((R:num->B) i))) D) k)`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN EXISTS_TAC `i0:num` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_SUMS_EQ THEN
      EXISTS_TAC `\i:num. if i = i0 then (f:A->real) x else &0` THEN CONJ_TAC
        THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
        ASM_CASES_TAC `i:num = i0` THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `~(i:num = i0)` THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)
          THEN
        USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`\i:num. if i = i0 then (f:A->real) x else &0`;
          `{i0:num}`;
                       `k:num->bool`] REAL_SERIES_FINITE_SUPPORT) THEN
        SUBGOAL_THEN `{i0:num} INTER k = {i0}` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING] THEN X_GEN_TAC `i:num` THEN
          ASM_CASES_TAC `i:num = i0` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[FINITE_SING; SUM_SING; IN_SING] THEN SIMP_TAC[]];
      FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q)
        <=> p ==> ~q`]) THEN
      SUBGOAL_THEN `~((x:A) IN UNIONS (IMAGE (\i. IMAGE ((act:B->A->A)
        (group_inv G ((R:num->B) i))) D) k))`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; NOT_EXISTS_THM;
                    TAUT `~(p /\ q) <=> p ==> ~q`] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC `\i:num. (&0:real)` THEN
      REWRITE_TAC[REAL_SERIES_0] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[]]) in
  let FD6_TRANSLATE_PIECE = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (D:A->bool) (g:B)
     (f:A->real).
       group_action G (measure_carrier m) act /\
       (!z. z IN group_carrier G
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       D IN measure_sets m /\ g IN group_carrier G /\
       measure_measurable m (lift o f) /\ (!x. x IN measure_carrier m ==> &0 <=
         f x)
       ==> measure_measurable m
             (lift o (\x. if x IN IMAGE (act (group_inv G g)) D then f x else
               &0)) /\
           measure_measurable (restrict_measure m D) (lift o (\x. f (act
             (group_inv G g) x))) /\
           (!x. x IN measure_carrier (restrict_measure m D) ==> &0 <= f (act
             (group_inv G g) x)) /\
           (measure_real_integrable m
              (\x. if x IN IMAGE (act (group_inv G g)) D then f x else &0) <=>
            measure_real_integrable (restrict_measure m D) (\x. f (act
              (group_inv G g) x))) /\
           measure_real_integral m (\x. if x IN IMAGE (act (group_inv G g)) D
             then f x else &0) =
           measure_real_integral (restrict_measure m D) (\x. f (act (group_inv G
             g) x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_inv G (g:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE ((act:B->A->A) (group_inv G g)) D IN measure_sets m`
      ASSUME_TAC THENL
     [MATCH_MP_TAC FD6_TRANSLATE_MEASURABLE THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    SUBGOAL_THEN `!x:A. x IN measure_carrier m
                        ==> (act:B->A->A) (group_inv G g) x IN measure_carrier
                          m`
     ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_action]) THEN
       ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x. (f:A->real) ((act:B->A->A)
      (group_inv G g) x)))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(act:B->A->A) (group_inv G g)`; `measure_carrier (m:A
       measure_space)`;
                     `m:A measure_space`; `lift o (f:A->real)`]
                       MEASURE_MEASURABLE_PUSHFORWARD) THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
       ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `D:A->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      ASM_SIMP_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `IMAGE ((act:B->A->A) (group_inv G g))
      D`; `f:A->real`]
           MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`; `D:A->bool`;
      `g:B`;
                   `f:A->real`] FD6_TRANSLATE_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[]) in
  let FD6_SERIES_TRANSFER = prove
   (`!(m:A measure_space) (m':A measure_space) (kk:num->A->real)
     (hh:num->A->real)
      (k:num->bool).
       (!i. i IN k
            ==> measure_measurable m (lift o kk i) /\
                measure_measurable m' (lift o hh i) /\
                (!x. x IN measure_carrier m' ==> &0 <= hh i x) /\
                (measure_real_integrable m (kk i) <=> measure_real_integrable m'
                  (hh i)) /\
                measure_real_integral m (kk i) = measure_real_integral m' (hh
                  i)) /\
       (!i x. i IN k /\ x IN measure_carrier m ==> &0 <= kk i x) /\
       measure_ae m (\x. real_summable k (\i. kk i x))
       ==> (measure_real_integrable m (\x. real_infsum k (\i. kk i x)) <=>
            measure_ae m' (\x. real_summable k (\i. hh i x)) /\
            measure_real_integrable m' (\x. real_infsum k (\i. hh i x))) /\
           (measure_real_integrable m (\x. real_infsum k (\i. kk i x))
            ==> measure_real_integral m (\x. real_infsum k (\i. kk i x)) =
                measure_real_integral m' (\x. real_infsum k (\i. hh i x)))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[TAUT `(a ==> b /\ c /\ d /\ e /\ f) <=>
                      (a ==> b) /\ (a ==> c) /\ (a ==> d) /\ (a ==> e) /\ (a ==>
                        f)`;
                FORALL_AND_THM; GSYM CONJ_ASSOC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2 (LABEL_TAC
      "a2")
     (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2 (LABEL_TAC "a4")
     (CONJUNCTS_THEN2 (LABEL_TAC "a5") (CONJUNCTS_THEN2 (LABEL_TAC "a6")
       (LABEL_TAC "a7"))))))) THEN
    MATCH_MP_TAC(TAUT `(a ==> b /\ c) /\ (b ==> a) ==> (a <=> b) /\ (a ==> c)`)
      THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `kk:num->A->real`; `k:num->bool`]
             FD6_SERIES_POS_AE_CONV_IDX) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THEN
      SUBGOAL_THEN `!n. n IN k ==> measure_real_integrable m' ((hh:num->A->real)
        n)`
       (LABEL_TAC "b3") THENL
       [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        USE_THEN "b1" (MP_TAC o SPEC `n:num`) THEN USE_THEN "a4" (MP_TAC o SPEC
          `n:num`) THEN
        UNDISCH_TAC `(n:num) IN k` THEN CONV_TAC TAUT;
        ALL_TAC] THEN
      SUBGOAL_THEN `real_summable k (\n. measure_real_integral m'
        ((hh:num->A->real) n))`
       (LABEL_TAC "b4") THENL
       [MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
        EXISTS_TAC `\n. measure_real_integral m ((kk:num->A->real) n)` THEN
          CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN BETA_TAC THEN USE_THEN "a5" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          USE_THEN "b2" ACCEPT_TAC];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m':A measure_space`; `hh:num->A->real`; `k:num->bool`]
             FD6_SERIES_POS_AE_IDX) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      MP_TAC(ISPECL [`m:A measure_space`; `kk:num->A->real`; `k:num->bool`]
             FD6_SERIES_POS_AE_IDX) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INFSUM_EQ THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`m':A measure_space`; `hh:num->A->real`; `k:num->bool`]
             FD6_SERIES_POS_AE_CONV_IDX) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
      SUBGOAL_THEN `real_summable k (\n. measure_real_integral m
        ((kk:num->A->real) n))`
       (LABEL_TAC "e4") THENL
       [MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
        EXISTS_TAC `\n. measure_real_integral m' ((hh:num->A->real) n)` THEN
          CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
          USE_THEN "a5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "e2" ACCEPT_TAC];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `kk:num->A->real`; `k:num->bool`]
             FD6_SERIES_POS_AE_IDX) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]]) in
  let FD6_PART_A = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B) (f:A->real).
       group_action G (measure_carrier m) act /\
       (!z. z IN group_carrier G
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       H1 subgroup_of G /\ H2 subgroup_of G /\
       fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
       (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
         /\
       measure_measurable m (lift o f) /\ (!x. x IN measure_carrier m ==> &0 <=
         f x)
       ==> (measure_real_integrable
              (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
                i))) D) k))) f <=>
            measure_ae (restrict_measure m D)
              (\x. real_summable k (\i. f (act (group_inv G (R i)) x))) /\
            measure_real_integrable (restrict_measure m D)
              (\x. real_infsum k (\i. f (act (group_inv G (R i)) x)))) /\
           (measure_real_integrable
              (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
                i))) D) k))) f
            ==> measure_real_integral
                  (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv
                    G (R i))) D) k))) f =
                measure_real_integral (restrict_measure m D)
                  (\x. real_infsum k (\i. f (act (group_inv G (R i)) x))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`; `H2:B->bool`;
                   `D:A->bool`; `k:num->bool`; `R:num->B`]
                     FD6_TRANSLATES_UNION_AE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `N:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
       "sums"))))) THEN
    SUBGOAL_THEN `(D:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
       SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN k ==> (R:num->B) i IN group_carrier G` ASSUME_TAC
      THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:B group`; `H1:B->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_SIMP_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `UNIONS (IMAGE (\i. IMAGE ((act:B->A->A) (group_inv G
                     ((R:num->B) i))) D) k)`;
                   `f:A->real`] MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`m:A measure_space`;
       `\x. if x IN UNIONS (IMAGE (\i. IMAGE ((act:B->A->A) (group_inv G
         ((R:num->B) i))) D) k)
            then (f:A->real) x else &0`;
       `\x. real_infsum k (\i. if x IN IMAGE ((act:B->A->A) (group_inv G
         ((R:num->B) i))) D
                               then (f:A->real) x else &0)`]
       MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[measure_ae] THEN EXISTS_TAC `N:A->bool` THEN ASM_REWRITE_TAC[]
       THEN
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
        REAL_INFSUM_UNIQUE THEN
      USE_THEN "sums" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `restrict_measure m (D:A->bool)`;
       `\i x. if x IN IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D
              then (f:A->real) x else &0`;
       `\i x. (f:A->real) ((act:B->A->A) (group_inv G ((R:num->B) i)) x)`;
       `k:num->bool`] FD6_SERIES_TRANSFER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC FD6_TRANSLATE_PIECE THEN ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[REAL_LE_REFL];
        REWRITE_TAC[measure_ae] THEN EXISTS_TAC `N:A->bool` THEN
          ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[real_summable] THEN
        EXISTS_TAC `if (x:A) IN UNIONS (IMAGE (\i. IMAGE ((act:B->A->A)
                      (group_inv G ((R:num->B) i))) D) k) then (f:A->real) x
                        else &0` THEN
        USE_THEN "sums" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[] THEN SIMP_TAC[]]) in
  let FD6_BOUNDED_PARTIAL_SUMS = prove
   (`!(m:A measure_space) (g:num->A->real) (k:num->bool) (c:real).
       (!i x. i IN k /\ x IN measure_carrier m ==> &0 <= g i x) /\
       (!J. FINITE J /\ J SUBSET k
            ==> measure_real_integrable m (\x. sum J (\i. g i x)) /\
                measure_real_integral m (\x. sum J (\i. g i x)) <= c)
       ==> (!i. i IN k ==> measure_real_integrable m (g i)) /\
           real_summable k (\i. measure_real_integral m (g i))`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))
      THEN
    SUBGOAL_THEN `!i. i IN k ==> measure_real_integrable m ((g:num->A->real) i)`
      ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "bd" (MP_TAC o SPEC `{i:num}`) THEN
      REWRITE_TAC[FINITE_SING; SING_SUBSET; SUM_SING; ETA_AX] THEN
        ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM REAL_SUMMABLE_RESTRICT] THEN REWRITE_TAC[GSYM FROM_0]
      THEN
    MP_TAC(ISPECL [`\i. if i IN k then measure_real_integral m ((g:num->A->real)
      i) else &0`;
                   `0`; `c:real`] REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE
        THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM SUM_RESTRICT_SET; GSYM INTER] THEN
    SUBGOAL_THEN `FINITE((0..n) INTER k)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..n` THEN
      REWRITE_TAC[FINITE_NUMSEG; INTER_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `g:num->A->real`; `(0..n) INTER k`]
           MEASURE_REAL_INTEGRAL_SUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_INTER]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "bd" (MP_TAC o SPEC `(0..n) INTER k`) THEN
    REWRITE_TAC[INTER_SUBSET] THEN ASM_SIMP_TAC[]) in
  let FD6_PART_B_NORM = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B) (h:A->real^N) (c:real).
       group_action G (measure_carrier m) act /\
       (!z. z IN group_carrier G
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       H1 subgroup_of G /\ H2 subgroup_of G /\
       fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
       (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
         /\
       measure_measurable m h /\
       (!J. FINITE J /\ J SUBSET k
            ==> measure_real_integrable (restrict_measure m D)
                  (\x. sum J (\i. norm (h (act (group_inv G (R i)) x)))) /\
                measure_real_integral (restrict_measure m D)
                  (\x. sum J (\i. norm (h (act (group_inv G (R i)) x)))) <= c)
       ==> measure_integrable
             (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
               i))) D) k))) h /\
           measure_ae (restrict_measure m D)
             (\x. real_summable k (\i. norm (h (act (group_inv G (R i)) x)))) /\
           measure_real_integrable (restrict_measure m D)
             (\x. real_infsum k (\i. norm (h (act (group_inv G (R i)) x))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(D:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
       SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`; `H2:B->bool`;
                   `D:A->bool`; `k:num->bool`; `R:num->B`]
                     FD6_TRANSLATES_UNION_AE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K
      ALL_TAC))) THEN
    SUBGOAL_THEN `!e j. e IN measure_sets m /\ 1 <= j /\ j <= dimindex(:N)
                        ==> measure_measurable (restrict_measure m e) (lift o
                          (\x. (h:A->real^N) x$j))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `measure_measurable (restrict_measure m e) (h:A->real^N)`
        MP_TAC THENL
       [MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`] RESTRICT_MEASURE) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[measure_measurable; IN_ELIM_THM] THEN
        X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
        CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
        SUBGOAL_THEN `{x:A | x IN e /\ (h:A->real^N) x IN u} =
                      e INTER {x | x IN measure_carrier m /\ h x IN u}`
                        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`]
           MEASURE_SETS_SUBSET_CARRIER) THEN
          ASM_REWRITE_TAC[] THEN SET_TAC[];
          MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `measure_measurable m (h:A->real^N)` THEN
          REWRITE_TAC[measure_measurable] THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
      DISCH_TAC THEN X_GEN_TAC `jj:num` THEN X_GEN_TAC `r:real` THEN
      DISCH_TAC THEN SUBGOAL_THEN `jj = 1` SUBST1_TAC THENL
       [UNDISCH_TAC `1 <= jj /\ jj <= 1` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[o_THM; LIFT_COMPONENT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure m (D:A->bool)`;
                   `\i x. norm((h:A->real^N) (act (group_inv G ((R:num->B) i))
                     (x:A)))`;
                   `k:num->bool`; `c:real`] FD6_BOUNDED_PARTIAL_SUMS) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`restrict_measure m (D:A->bool)`;
                   `\i x. norm((h:A->real^N) (act (group_inv G ((R:num->B) i))
                     (x:A)))`;
                   `k:num->bool`] FD6_SERIES_POS_AE_IDX) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`; `H2:B->bool`;
                   `D:A->bool`; `k:num->bool`; `R:num->B`; `\x:A.
                     norm((h:A->real^N) x)`] FD6_PART_A) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[NORM_POS_LE] THEN
      SUBGOAL_THEN `lift o (\x:A. norm((h:A->real^N) x)) = (\y. lift(norm y)) o
        h` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
        THEN
      GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
        REWRITE_TAC[CONTINUOUS_AT_ID];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `j:num` THEN STRIP_TAC
      THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN ASM_SIMP_TAC[]) in
  let FD6_SERIES_COMPONENT_POSNEG = prove
   (`!(a:num->real^N) (k:num->bool) j.
       real_summable k (\i. norm (a i)) /\ 1 <= j /\ j <= dimindex(:N)
       ==> real_summable k (\i. max (a i$j) (&0)) /\
           real_summable k (\i. max (--(a i$j)) (&0)) /\
           infsum k a$j =
           real_infsum k (\i. max (a i$j) (&0)) - real_infsum k (\i. max (--(a
             i$j)) (&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `real_summable k (\i. max ((a:num->real^N) i$j) (&0)) /\
                  real_summable k (\i. max (--((a:num->real^N) i$j)) (&0))`
                    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC `\i. norm((a:num->real^N) i)` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`(a:num->real^N) n`; `j:num`] COMPONENT_LE_NORM) THEN
        REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_infsum k (\i. (a:num->real^N)
      i$j)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
      REWRITE_TAC[REAL_SUMS; o_DEF] THEN
      MATCH_MP_TAC SERIES_COMPONENT THEN ASM_REWRITE_TAC[SUMS_INFSUM] THEN
      MATCH_MP_TAC SERIES_NORMCONV_IMP_CONV THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM REAL_INFSUM_SUB] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC]) in
  let FD6_PART_B_COMP = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B) (h:A->real^N) (c:real) j.
       group_action G (measure_carrier m) act /\
       (!z. z IN group_carrier G
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       H1 subgroup_of G /\ H2 subgroup_of G /\
       fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
       (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
         /\
       measure_measurable m h /\
       (!J. FINITE J /\ J SUBSET k
            ==> measure_real_integrable (restrict_measure m D)
                  (\x. sum J (\i. norm (h (act (group_inv G (R i)) x)))) /\
                measure_real_integral (restrict_measure m D)
                  (\x. sum J (\i. norm (h (act (group_inv G (R i)) x)))) <= c)
                    /\
       1 <= j /\ j <= dimindex(:N)
       ==> measure_real_integrable (restrict_measure m D)
             (\x. infsum k (\i. h (act (group_inv G (R i)) x))$j) /\
           measure_real_integral
             (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
               i))) D) k)))
             (\x. h x$j) =
           measure_real_integral (restrict_measure m D)
             (\x. infsum k (\i. h (act (group_inv G (R i)) x))$j)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(D:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
       SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`; `H2:B->bool`;
                   `D:A->bool`; `k:num->bool`; `R:num->B`; `h:A->real^N`;
                     `c:real`]
           FD6_PART_B_NORM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x. (h:A->real^N) x$j))`
      ASSUME_TAC THENL
     [MP_TAC(ASSUME `measure_measurable m (h:A->real^N)`) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
      DISCH_TAC THEN X_GEN_TAC `jj:num` THEN X_GEN_TAC `r:real` THEN
      DISCH_TAC THEN SUBGOAL_THEN `jj = 1` SUBST1_TAC THENL
       [UNDISCH_TAC `1 <= jj /\ jj <= 1` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[o_THM; LIFT_COMPONENT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o GEN_REWRITE_RULE I
      [measure_integrable]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o MATCH_MP
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`; `H2:B->bool`;
                   `D:A->bool`; `k:num->bool`; `R:num->B`; `\x:A. max
                     ((h:A->real^N) x$j) (&0)`]
           FD6_PART_A) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MAX THEN
        ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL_CONST];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`; `H2:B->bool`;
                   `D:A->bool`; `k:num->bool`; `R:num->B`; `\x:A. max
                     (--((h:A->real^N) x$j)) (&0)`]
           FD6_PART_A) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MAX THEN
        REWRITE_TAC[MEASURE_MEASURABLE_REAL_CONST] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_REAL_NEG THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`restrict_measure m (D:A->bool)`;
       `\x:A. real_infsum k (\i. max ((h:A->real^N) (act (group_inv G
         ((R:num->B) i)) x)$j) (&0))`;
       `\x:A. real_infsum k (\i. max (--((h:A->real^N) (act (group_inv G
         ((R:num->B) i)) x)$j)) (&0))`]
       MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`restrict_measure m (D:A->bool)`;
       `\x:A. real_infsum k (\i. max ((h:A->real^N) (act (group_inv G
         ((R:num->B) i)) x)$j) (&0)) -
              real_infsum k (\i. max (--((h:A->real^N) (act (group_inv G
                ((R:num->B) i)) x)$j)) (&0))`;
       `\x:A. infsum k (\i. (h:A->real^N) (act (group_inv G ((R:num->B) i))
         x))$j`]
       MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. real_summable k (\i. norm((h:A->real^N) (act (group_inv
        G ((R:num->B) i)) x)))` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`\i. (h:A->real^N) (act (group_inv G ((R:num->B) i))
        (x:A))`; `k:num->bool`; `j:num`]
             FD6_SERIES_COMPONENT_POSNEG) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in
  let FD6_PART_B = prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
      (D:A->bool) (k:num->bool) (R:num->B) (h:A->real^N) (c:real).
       group_action G (measure_carrier m) act /\
       (!z. z IN group_carrier G
            ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
       H1 subgroup_of G /\ H2 subgroup_of G /\
       fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
       (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
         /\
       measure_measurable m h /\
       (!J. FINITE J /\ J SUBSET k
            ==> measure_real_integrable (restrict_measure m D)
                  (\x. sum J (\i. norm (h (act (group_inv G (R i)) x)))) /\
                measure_real_integral (restrict_measure m D)
                  (\x. sum J (\i. norm (h (act (group_inv G (R i)) x)))) <= c)
       ==> measure_integrable
             (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
               i))) D) k))) h /\
           measure_ae (restrict_measure m D)
             (\x. real_summable k (\i. norm (h (act (group_inv G (R i)) x)))) /\
           measure_integral
             (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
               i))) D) k))) h =
           measure_integral (restrict_measure m D)
             (\x. infsum k (\i. h (act (group_inv G (R i)) x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`; `H2:B->bool`;
                   `D:A->bool`; `k:num->bool`; `R:num->B`; `h:A->real^N`;
                     `c:real`]
           FD6_PART_B_NORM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `measure_integrable (restrict_measure m (D:A->bool))
                    (\x:A. infsum k (\i. (h:A->real^N) (act (group_inv G
                      ((R:num->B) i)) x)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
        `H1:B->bool`; `H2:B->bool`;
                     `D:A->bool`; `k:num->bool`; `R:num->B`; `h:A->real^N`;
                       `c:real`; `j:num`]
             FD6_PART_B_COMP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS] THEN X_GEN_TAC `j:num` THEN
      STRIP_TAC THEN
    MP_TAC(ISPECL [`restrict_measure m (D:A->bool)`;
                   `\x:A. infsum k (\i. (h:A->real^N) (act (group_inv G
                     ((R:num->B) i)) x))`; `j:num`]
           MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`; `H2:B->bool`;
                   `D:A->bool`; `k:num->bool`; `R:num->B`; `h:A->real^N`;
                     `c:real`; `j:num`]
           FD6_PART_B_COMP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in
  prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
     (F:A->bool)
     (I:num->bool) (R:num->B).
        group_action G (measure_carrier m) act /\
        (!z. z IN group_carrier G
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        H1 subgroup_of G /\ H2 subgroup_of G /\ H2 SUBSET H1 /\ COUNTABLE H1 /\
        fundamental_domain H1 act m F /\ (!i. i IN I ==> R i IN H1) /\
        (!z. z IN H1 ==> ?!i. i IN I /\ group_mul G (group_inv G (R i)) z IN H2)
        ==> (!f:A->real.
               measure_measurable m (lift o f) /\ (!x. x IN measure_carrier m
                 ==> &0 <= f x)
               ==> (measure_real_integrable
                      (restrict_measure m (UNIONS {IMAGE (act (group_inv G (R
                        i))) F | i IN I})) f <=>
                    measure_ae (restrict_measure m F)
                      (\x. real_summable I (\i. f (act (group_inv G (R i)) x)))
                        /\
                    measure_real_integrable (restrict_measure m F)
                      (\x. real_infsum I (\i. f (act (group_inv G (R i)) x))))
                        /\
                   (measure_real_integrable
                      (restrict_measure m (UNIONS {IMAGE (act (group_inv G (R
                        i))) F | i IN I})) f
                    ==> measure_real_integral
                          (restrict_measure m (UNIONS {IMAGE (act (group_inv G
                            (R i))) F | i IN I})) f =
                        measure_real_integral (restrict_measure m F)
                          (\x. real_infsum I (\i. f (act (group_inv G (R i))
                            x))))) /\
            (!h:A->real^N.
               measure_measurable m h /\
               (?c:real. !J. FINITE J /\ J SUBSET I
                    ==> measure_real_integrable (restrict_measure m F)
                          (\x. sum J (\i. norm (h (act (group_inv G (R i)) x))))
                            /\
                        measure_real_integral (restrict_measure m F)
                          (\x. sum J (\i. norm (h (act (group_inv G (R i)) x))))
                            <= c)
               ==> measure_integrable
                     (restrict_measure m (UNIONS {IMAGE (act (group_inv G (R
                       i))) F | i IN I})) h /\
                   measure_ae (restrict_measure m F)
                     (\x. real_summable I (\i. norm (h (act (group_inv G (R i))
                       x)))) /\
                   measure_integral
                     (restrict_measure m (UNIONS {IMAGE (act (group_inv G (R
                       i))) F | i IN I})) h =
                   measure_integral (restrict_measure m F)
                     (\x. infsum I (\i. h (act (group_inv G (R i)) x))))`,
    REWRITE_TAC[SIMPLE_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`G:B group`; `act:B->A->A`; `m:A measure_space`;
      `H1:B->bool`;
                         `H2:B->bool`; `D:A->bool`; `k:num->bool`; `R:num->B`]
                           THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `f:A->real` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
        `H1:B->bool`; `H2:B->bool`;
                     `D:A->bool`; `k:num->bool`; `R:num->B`; `f:A->real`]
                       FD6_PART_A) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `h:A->real^N` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c:real`)) THEN
      MP_TAC(ISPECL [`G:B group`; `act:B->A->A`; `m:A measure_space`;
        `H1:B->bool`; `H2:B->bool`;
                     `D:A->bool`; `k:num->bool`; `R:num->B`; `h:A->real^N`;
                       `c:real`] FD6_PART_B) THEN
      ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Two weights with unit integrals over the subgroup translates give the     *)
(* same integral.                                                            *)
(* ------------------------------------------------------------------------- *)

(* For a Haar measure mu on G, a measure nu on a subgroup H that is          *)
(* invariant under inversion, an H-invariant nonnegative Borel p and         *)
(* nonnegative Borel weights w1, w2 whose integrals over nu of               *)
(* t |-> wi(t x) are 1 wherever p x is nonzero, p w1 and p w2 have           *)
(* the same integrability and integral over mu (Tonelli argument).           *)
let LINTEGRAL_MUL_EQ_LINTEGRAL_MUL_OF_FORALL_LINTEGRAL_SUBGROUP_MUL_EQ_ONE =
  let FD9_PROD_MEASURABLE =
    let measurable_real_mul = prove
     (`!(m:A measure_space) (f:A->real) (g:A->real).
          measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
          ==> measure_measurable m (lift o (\x. f x * g x))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
        `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
          ASM_REWRITE_TAC[ETA_AX];
          GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
          MATCH_MP_TAC CONTINUOUS_MUL THEN
          REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
          SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
        REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
    let bridge = prove
     (`!(top:B topology) (m:B measure_space) (f:B->real).
          measure_carrier m = topspace top /\
          (!s. borel_in top s ==> s IN measure_sets m) /\
          borel_measurable_map (top,euclideanreal) f
          ==> measure_measurable m (lift o f)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      X_GEN_TAC `t:real` THEN
      SUBGOAL_THEN `borel_in top {x:B | x IN topspace top /\ f x IN {y |
        (t:real) < y}}`
       MP_TAC THENL
       [UNDISCH_TAC `borel_measurable_map (top,euclideanreal) (f:B->real)` THEN
        REWRITE_TAC[borel_measurable_map] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
        REWRITE_TAC[GSYM REAL_OPEN_IN; REWRITE_RULE[real_gt]
          REAL_OPEN_HALFSPACE_GT];
        ASM_SIMP_TAC[IN_ELIM_THM]]) in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v
          ==> measure_measurable (prod_measure mu nu)
               (lift o (\z. p (FST z) * u (FST z) *
                            v (group_mul G (SND z) (FST z))))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `sigma_finite_measure (mu:A measure_space) /\
                    sigma_finite_measure (nu:A measure_space)`
       STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
         [MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`];
          MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                                `subtopology top (H:A->bool)`]] THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
        ALL_TAC] THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN (fun th ->
        let th' = REWRITE_RULE[radon_measure] th in
        ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))))
          THEN
      SUBGOAL_THEN
       `measure_carrier (prod_measure (mu:A measure_space) (nu:A measure_space))
         =
        topspace (prod_topology top (subtopology top (H:A->bool))) /\
        (!s. borel_in (prod_topology top (subtopology top H)) s
             ==> s IN measure_sets (prod_measure mu nu))`
       STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `subtopology top (H:A->bool)`]
          THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; OPEN_IMP_BOREL_IN];
        ALL_TAC] THEN
      MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC] THEN
      MATCH_MP_TAC bridge THEN
      EXISTS_TAC `prod_topology top (subtopology top (H:A->bool))` THEN
      ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `(\z:A#A. (p:A->real) (FST z)) = p o FST` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_FST];
        SUBGOAL_THEN `(\z:A#A. (u:A->real) (FST z)) = u o FST` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_FST];
        SUBGOAL_THEN `(\z:A#A. (v:A->real) (group_mul G (SND z) (FST z))) =
                      v o (\z. group_mul G (SND z) (FST z))` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP
          THEN
        REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        SUBGOAL_THEN `(\z:A#A. group_mul G (SND z) (FST z)) =
                      (\z. group_mul G (FST z) (SND z)) o (\z. SND z,FST z)`
         SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_FST;
          CONTINUOUS_MAP_SND] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        SIMP_TAC[topological_group]]) in
  let FD9_POS_ONE_SIDE =
    let junk = prove
     (`!m (f:B->real). ~measure_real_integrable m f
                       ==> measure_real_integral m f = &0`,
      SIMP_TAC[measure_real_integral]) in
    let logic = prove
     (`!a b1 b2 c d (j:real) j1 j2 jd.
          b1 /\ (b2 <=> d) /\ j1 = jd /\ (~a ==> j = &0) /\ (~d ==> jd = &0)
          ==> ((a <=> b1 /\ b2) /\ (a <=> c)) /\ (a ==> j = j1 /\ j = j2)
              ==> (a <=> d) /\ j = jd`,
      MESON_TAC[]) in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\ H subgroup_of G /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v /\
          (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= u x /\ &0 <= v x) /\
          (!x. x IN group_carrier G /\ ~(p x = &0)
               ==> measure_real_integral nu (\t. v (group_mul G t x)) = &1)
          ==> (measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z)))
                   <=>
               measure_real_integrable mu (\x. p x * u x)) /\
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z))) =
              measure_real_integral mu (\x. p x * u x)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o CONJUNCT1 o
        REWRITE_RULE[radon_measure])) THEN
      SUBGOAL_THEN `topspace top = group_carrier (G:A group) /\
                    topspace (subtopology top (H:A->bool)) = H`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
          THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t
          INTER s = s`) THEN
        MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        REPEAT DISCH_TAC] THEN
      SUBGOAL_THEN
       `!x. x IN group_carrier G
            ==> measure_real_integrable nu
                  (\y. (p:A->real) x * u x * v (group_mul G y x)) /\
                measure_real_integral nu
                  (\y. (p:A->real) x * u x * v (group_mul G y x)) = p x * u x`
       ASSUME_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        ASM_CASES_TAC `(p:A->real) x = &0` THEN
        ASM_REWRITE_TAC[REAL_MUL_LZERO; MEASURE_REAL_INTEGRAL_ZERO] THEN
        SUBGOAL_THEN `measure_real_integral nu (\t. (v:A->real) (group_mul G t
          x)) = &1`
         ASSUME_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `measure_real_integrable nu (\t. (v:A->real) (group_mul G t
          x))`
         ASSUME_TAC THENL
         [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
          DISCH_THEN(MP_TAC o MATCH_MP junk) THEN
          ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`nu:A measure_space`; `\t. (v:A->real) (group_mul G t
          x)`;
                       `(p:A->real) x * u x`] MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[REAL_MUL_ASSOC; REAL_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_ae mu (\x. measure_real_integrable nu
                            (\y. (p:A->real) x * u x * v (group_mul G y x)))`
       ASSUME_TAC THENL
       [REWRITE_TAC[measure_ae] THEN EXISTS_TAC `{}:A->bool` THEN
        ASM_SIMP_TAC[MEASURE_NULL_EMPTY; NOT_IN_EMPTY];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(measure_real_integrable mu
          (\x. measure_real_integral nu
                (\y. (p:A->real) x * u x * v (group_mul G y x))) <=>
         measure_real_integrable mu (\x. p x * u x)) /\
        measure_real_integral mu
          (\x. measure_real_integral nu
                (\y. (p:A->real) x * u x * v (group_mul G y x))) =
        measure_real_integral mu (\x. p x * u x)`
       STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]; ALL_TAC]
         THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * u (FST z) * v (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
          MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
            ASM_REWRITE_TAC[];
          MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
          MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                                `subtopology top (H:A->bool)`] THEN
          ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
          MATCH_MP_TAC FD9_PROD_MEASURABLE THEN
          MAP_EVERY EXISTS_TAC [`top:A topology`; `H:A->bool`] THEN
            ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
            SND] THEN
          MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
          SUBGOAL_THEN `group_mul G (t:A) x IN group_carrier (G:A group)`
            ASSUME_TAC THENL
           [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
            FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
            REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[REAL_LE_MUL]]];
        ALL_TAC] THEN
      REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC logic THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[junk]) in
  let FD9_POS_SWAP =
    let junk = prove
     (`!m (f:B->real). ~measure_real_integrable m f
                       ==> measure_real_integral m f = &0`,
      SIMP_TAC[measure_real_integral]) in
    let aecong = prove
     (`!m (P:B->bool) Q. (!x. x IN measure_carrier m ==> (P x <=> Q x))
                        ==> (measure_ae m P <=> measure_ae m Q)`,
      REWRITE_TAC[measure_ae] THEN MESON_TAC[]) in
    let chain = prove
     (`!a b c (i:real) j k. ((a <=> b) /\ i = j) ==> ((b <=> c) /\ j = k)
                            ==> (a <=> c) /\ i = k`,
      MESON_TAC[]) in
    let logic = prove
     (`!a1 a2 b1 b2 c1 c2 x1 x2 y1 y2 (j1:real) j2 i1 i2 k1 k2.
         (b1 <=> b2) /\ (c1 <=> c2) /\ k1 = k2 /\ (~a1 ==> j1 = &0) /\
         (~a2 ==> j2 = &0)
         ==> ((a1 <=> x1 /\ y1) /\ (a1 <=> b1 /\ c1)) /\ (a1 ==> j1 = i1 /\ j1 =
           k1)
         ==> ((a2 <=> x2 /\ y2) /\ (a2 <=> b2 /\ c2)) /\ (a2 ==> j2 = i2 /\ j2 =
           k2)
         ==> (a1 <=> a2) /\ j1 = j2`,
      SMT_TAC[]) in
    let ants =
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
          ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                              `subtopology top (H:A->bool)`] THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
        MATCH_MP_TAC FD9_PROD_MEASURABLE THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `H:A->bool`] THEN
          ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
          SND] THEN
        MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G (t:A) x IN group_carrier (G:A group)`
          ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
           ASM_SIMP_TAC[REAL_LE_MUL]]] in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\ H subgroup_of G /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v /\
          (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= u x /\ &0 <= v x) /\
          (!t x. t IN H /\ x IN group_carrier G ==> p (group_mul G t x) = p x)
            /\
          pushforward_measure (group_inv G) H nu = nu
          ==> (measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z)))
                   <=>
               measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * v (FST z) * u (group_mul G (SND z) (FST z))))
                   /\
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z))) =
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * v (FST z) * u (group_mul G (SND z) (FST z)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `left_invariant_measure G (mu:A measure_space)` ASSUME_TAC
        THENL
       [UNDISCH_TAC `haar_measure G top (mu:A measure_space)` THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o CONJUNCT1 o
        REWRITE_RULE[radon_measure])) THEN
      SUBGOAL_THEN `topspace top = group_carrier (G:A group) /\
                    topspace (subtopology top (H:A->bool)) = H`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
          THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t
          INTER s = s`) THEN
        MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        REPEAT DISCH_TAC] THEN
      SUBGOAL_THEN `!y:A. y IN H ==> y IN group_carrier G /\ group_inv G y IN H`
       ASSUME_TAC THENL
       [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!y. y IN H
            ==> (measure_real_integrable mu
                   (\x. (p:A->real) x * u x * v (group_mul G y x)) <=>
                 measure_real_integrable mu
                   (\x. p x * v x * u (group_mul G (group_inv G y) x))) /\
                measure_real_integral mu
                   (\x. (p:A->real) x * u x * v (group_mul G y x)) =
                measure_real_integral mu
                   (\x. p x * v x * u (group_mul G (group_inv G y) x))`
       ASSUME_TAC THENL
       [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:A) IN group_carrier G /\ group_inv G y IN H`
         STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `y:A`;
          `\x. (p:A->real) x * v x * u (group_mul G (group_inv G y) x)`]
          LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC chain THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]
          THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_ae nu (\y. measure_real_integrable mu
                           (\x. (p:A->real) x * u x * v (group_mul G y x))) <=>
        measure_ae nu (\y. measure_real_integrable mu
                           (\x. (p:A->real) x * v x * u (group_mul G y x)))`
       ASSUME_TAC THENL
       [MP_TAC(ISPECL [`group_inv (G:A group)`; `H:A->bool`; `nu:A
         measure_space`;
          `\y. measure_real_integrable mu
                 (\x. (p:A->real) x * v x * u (group_mul G y x))`]
          MEASURE_AE_PUSHFORWARD) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC aecong THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(measure_real_integrable nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * u x * v (group_mul G y x))) <=>
         measure_real_integrable nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * v x * u (group_mul G y x)))) /\
        measure_real_integral nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * u x * v (group_mul G y x))) =
        measure_real_integral nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * v x * u (group_mul G y x)))`
       STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`group_inv (G:A group)`; `H:A->bool`; `nu:A
         measure_space`;
          `\y. measure_real_integral mu
                 (\x. (p:A->real) x * v x * u (group_mul G y x))`]
          MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[o_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * v (FST z) * u (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL [ants; ALL_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * u (FST z) * v (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL [ants; ALL_TAC] THEN
      REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC logic THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[junk]) in
  prove
   (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
      (nu:A measure_space) (p:A->real) (w1:A->real) (w2:A->real).
        topological_group G top /\ second_countable top /\ H subgroup_of G /\
        haar_measure G top mu /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        borel_measurable_map (top,euclideanreal) p /\
        borel_measurable_map (top,euclideanreal) w1 /\
        borel_measurable_map (top,euclideanreal) w2 /\
        (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= w1 x /\ &0 <= w2 x) /\
        (!t x. t IN H /\ x IN group_carrier G ==> p (group_mul G t x) = p x) /\
        pushforward_measure (group_inv G) H nu = nu /\
        (!x. x IN group_carrier G /\ ~(p x = &0)
             ==> measure_real_integral nu (\t. w1 (group_mul G t x)) = &1) /\
        (!x. x IN group_carrier G /\ ~(p x = &0)
             ==> measure_real_integral nu (\t. w2 (group_mul G t x)) = &1)
        ==> (measure_real_integrable mu (\x. p x * w1 x) <=>
             measure_real_integrable mu (\x. p x * w2 x)) /\
            measure_real_integral mu (\x. p x * w1 x) =
            measure_real_integral mu (\x. p x * w2 x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `mu:A
      measure_space`;
      `nu:A measure_space`; `p:A->real`; `w1:A->real`; `w2:A->real`]
      FD9_POS_ONE_SIDE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `mu:A
      measure_space`;
      `nu:A measure_space`; `p:A->real`; `w2:A->real`; `w1:A->real`]
      FD9_POS_ONE_SIDE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC FD9_POS_SWAP THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `H:A->bool`] THEN ASM_SIMP_TAC[]);;

(* For a Haar measure mu on G, a measure nu on a subgroup that is invariant  *)
(* under inversion, a bounded Borel F invariant under the subgroup and       *)
(* nonnegative Borel weights w1, w2 whose integrals over nu of t |-> wi(t x) *)
(* are 1 wherever F x is nonzero, the integral of F w1 over mu equals that   *)
(* of F w2 (the Fubini argument).                                            *)
let INTEGRAL_MUL_EQ_INTEGRAL_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE =
  let FD9_COMPLEX_FROM_COMPONENTS = prove
   (`!(mu:A measure_space) (g:A->complex) (w1:A->real) (w2:A->real).
       (!i. 1 <= i /\ i <= 2
            ==> (measure_real_integrable mu (\x. g x$i * w1 x) <=>
                 measure_real_integrable mu (\x. g x$i * w2 x)) /\
                measure_real_integral mu (\x. g x$i * w1 x) =
                measure_real_integral mu (\x. g x$i * w2 x))
       ==> measure_integral mu (\x. g x * Cx(w1 x)) = measure_integral mu (\x. g
         x * Cx(w2 x))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!(w:A->real) i. (\x. ((g:A->complex) x * Cx(w x))$i) = (\x. g
      x$i * w x)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
      REWRITE_TAC[GSYM COMPLEX_CMUL; VECTOR_MUL_COMPONENT] THEN
        REWRITE_TAC[REAL_MUL_SYM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral; measure_integrable; DIMINDEX_2] THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN ASM_SIMP_TAC[]) in
  let FD9_POSNEG_TRANSFER =
    let lemma = prove
     (`!(mu:A measure_space) (f:A->real).
         measure_real_integrable mu f <=>
         measure_real_integrable mu (\x. max (f x) (&0)) /\
         measure_real_integrable mu (\x. max (--(f x)) (&0))`,
      REPEAT GEN_TAC THEN EQ_TAC THENL
       [SIMP_TAC[MEASURE_REAL_INTEGRAL_POSNEG];
        STRIP_TAC THEN
        MP_TAC(ISPECL [`mu:A measure_space`; `\x. max ((f:A->real) x) (&0)`;
                       `\x. max (--((f:A->real) x)) (&0)`]
                         MEASURE_REAL_INTEGRAL_SUB) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a /\ c ==> b`)
          THEN
        AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC]) in
    prove
     (`!(mu:A measure_space) (f1:A->real) (f2:A->real).
         (measure_real_integrable mu (\x. max (f1 x) (&0)) <=>
          measure_real_integrable mu (\x. max (f2 x) (&0))) /\
         measure_real_integral mu (\x. max (f1 x) (&0)) =
         measure_real_integral mu (\x. max (f2 x) (&0)) /\
         (measure_real_integrable mu (\x. max (--(f1 x)) (&0)) <=>
          measure_real_integrable mu (\x. max (--(f2 x)) (&0))) /\
         measure_real_integral mu (\x. max (--(f1 x)) (&0)) =
         measure_real_integral mu (\x. max (--(f2 x)) (&0))
         ==> (measure_real_integrable mu f1 <=> measure_real_integrable mu f2)
           /\
             measure_real_integral mu f1 = measure_real_integral mu f2`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `measure_real_integrable mu (f1:A->real) <=>
        measure_real_integrable mu (f2:A->real)`
      ASSUME_TAC THENL [ONCE_REWRITE_TAC[lemma] THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `measure_real_integrable mu (f2:A->real)` THENL
       [SUBGOAL_THEN `measure_real_integrable mu (f1:A->real)` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MP_TAC(MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG
          (ASSUME `measure_real_integrable mu (f1:A->real)`)) THEN
        MP_TAC(MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG
          (ASSUME `measure_real_integrable mu (f2:A->real)`)) THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[measure_real_integral] THEN ASM_REWRITE_TAC[]]) in
  let FD9_PROD_MEASURABLE =
    let measurable_real_mul = prove
     (`!(m:A measure_space) (f:A->real) (g:A->real).
          measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
          ==> measure_measurable m (lift o (\x. f x * g x))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
        `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
          ASM_REWRITE_TAC[ETA_AX];
          GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
          MATCH_MP_TAC CONTINUOUS_MUL THEN
          REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
          SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
        REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
    let bridge = prove
     (`!(top:B topology) (m:B measure_space) (f:B->real).
          measure_carrier m = topspace top /\
          (!s. borel_in top s ==> s IN measure_sets m) /\
          borel_measurable_map (top,euclideanreal) f
          ==> measure_measurable m (lift o f)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      X_GEN_TAC `t:real` THEN
      SUBGOAL_THEN `borel_in top {x:B | x IN topspace top /\ f x IN {y |
        (t:real) < y}}`
       MP_TAC THENL
       [UNDISCH_TAC `borel_measurable_map (top,euclideanreal) (f:B->real)` THEN
        REWRITE_TAC[borel_measurable_map] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
        REWRITE_TAC[GSYM REAL_OPEN_IN; REWRITE_RULE[real_gt]
          REAL_OPEN_HALFSPACE_GT];
        ASM_SIMP_TAC[IN_ELIM_THM]]) in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v
          ==> measure_measurable (prod_measure mu nu)
               (lift o (\z. p (FST z) * u (FST z) *
                            v (group_mul G (SND z) (FST z))))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `sigma_finite_measure (mu:A measure_space) /\
                    sigma_finite_measure (nu:A measure_space)`
       STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
         [MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`];
          MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                                `subtopology top (H:A->bool)`]] THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
        ALL_TAC] THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN (fun th ->
        let th' = REWRITE_RULE[radon_measure] th in
        ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))))
          THEN
      SUBGOAL_THEN
       `measure_carrier (prod_measure (mu:A measure_space) (nu:A measure_space))
         =
        topspace (prod_topology top (subtopology top (H:A->bool))) /\
        (!s. borel_in (prod_topology top (subtopology top H)) s
             ==> s IN measure_sets (prod_measure mu nu))`
       STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `subtopology top (H:A->bool)`]
          THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; OPEN_IMP_BOREL_IN];
        ALL_TAC] THEN
      MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC] THEN
      MATCH_MP_TAC bridge THEN
      EXISTS_TAC `prod_topology top (subtopology top (H:A->bool))` THEN
      ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `(\z:A#A. (p:A->real) (FST z)) = p o FST` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_FST];
        SUBGOAL_THEN `(\z:A#A. (u:A->real) (FST z)) = u o FST` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_FST];
        SUBGOAL_THEN `(\z:A#A. (v:A->real) (group_mul G (SND z) (FST z))) =
                      v o (\z. group_mul G (SND z) (FST z))` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP
          THEN
        REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        SUBGOAL_THEN `(\z:A#A. group_mul G (SND z) (FST z)) =
                      (\z. group_mul G (FST z) (SND z)) o (\z. SND z,FST z)`
         SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_FST;
          CONTINUOUS_MAP_SND] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        SIMP_TAC[topological_group]]) in
  let FD9_POS_ONE_SIDE =
    let junk = prove
     (`!m (f:B->real). ~measure_real_integrable m f
                       ==> measure_real_integral m f = &0`,
      SIMP_TAC[measure_real_integral]) in
    let logic = prove
     (`!a b1 b2 c d (j:real) j1 j2 jd.
          b1 /\ (b2 <=> d) /\ j1 = jd /\ (~a ==> j = &0) /\ (~d ==> jd = &0)
          ==> ((a <=> b1 /\ b2) /\ (a <=> c)) /\ (a ==> j = j1 /\ j = j2)
              ==> (a <=> d) /\ j = jd`,
      MESON_TAC[]) in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\ H subgroup_of G /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v /\
          (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= u x /\ &0 <= v x) /\
          (!x. x IN group_carrier G /\ ~(p x = &0)
               ==> measure_real_integral nu (\t. v (group_mul G t x)) = &1)
          ==> (measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z)))
                   <=>
               measure_real_integrable mu (\x. p x * u x)) /\
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z))) =
              measure_real_integral mu (\x. p x * u x)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o CONJUNCT1 o
        REWRITE_RULE[radon_measure])) THEN
      SUBGOAL_THEN `topspace top = group_carrier (G:A group) /\
                    topspace (subtopology top (H:A->bool)) = H`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
          THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t
          INTER s = s`) THEN
        MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        REPEAT DISCH_TAC] THEN
      SUBGOAL_THEN
       `!x. x IN group_carrier G
            ==> measure_real_integrable nu
                  (\y. (p:A->real) x * u x * v (group_mul G y x)) /\
                measure_real_integral nu
                  (\y. (p:A->real) x * u x * v (group_mul G y x)) = p x * u x`
       ASSUME_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        ASM_CASES_TAC `(p:A->real) x = &0` THEN
        ASM_REWRITE_TAC[REAL_MUL_LZERO; MEASURE_REAL_INTEGRAL_ZERO] THEN
        SUBGOAL_THEN `measure_real_integral nu (\t. (v:A->real) (group_mul G t
          x)) = &1`
         ASSUME_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `measure_real_integrable nu (\t. (v:A->real) (group_mul G t
          x))`
         ASSUME_TAC THENL
         [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
          DISCH_THEN(MP_TAC o MATCH_MP junk) THEN
          ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`nu:A measure_space`; `\t. (v:A->real) (group_mul G t
          x)`;
                       `(p:A->real) x * u x`] MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[REAL_MUL_ASSOC; REAL_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_ae mu (\x. measure_real_integrable nu
                            (\y. (p:A->real) x * u x * v (group_mul G y x)))`
       ASSUME_TAC THENL
       [REWRITE_TAC[measure_ae] THEN EXISTS_TAC `{}:A->bool` THEN
        ASM_SIMP_TAC[MEASURE_NULL_EMPTY; NOT_IN_EMPTY];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(measure_real_integrable mu
          (\x. measure_real_integral nu
                (\y. (p:A->real) x * u x * v (group_mul G y x))) <=>
         measure_real_integrable mu (\x. p x * u x)) /\
        measure_real_integral mu
          (\x. measure_real_integral nu
                (\y. (p:A->real) x * u x * v (group_mul G y x))) =
        measure_real_integral mu (\x. p x * u x)`
       STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]; ALL_TAC]
         THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * u (FST z) * v (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
          MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
            ASM_REWRITE_TAC[];
          MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
          MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                                `subtopology top (H:A->bool)`] THEN
          ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
          MATCH_MP_TAC FD9_PROD_MEASURABLE THEN
          MAP_EVERY EXISTS_TAC [`top:A topology`; `H:A->bool`] THEN
            ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
            SND] THEN
          MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
          SUBGOAL_THEN `group_mul G (t:A) x IN group_carrier (G:A group)`
            ASSUME_TAC THENL
           [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
            FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
            REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[REAL_LE_MUL]]];
        ALL_TAC] THEN
      REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC logic THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[junk]) in
  let FD9_POS_SWAP =
    let junk = prove
     (`!m (f:B->real). ~measure_real_integrable m f
                       ==> measure_real_integral m f = &0`,
      SIMP_TAC[measure_real_integral]) in
    let aecong = prove
     (`!m (P:B->bool) Q. (!x. x IN measure_carrier m ==> (P x <=> Q x))
                        ==> (measure_ae m P <=> measure_ae m Q)`,
      REWRITE_TAC[measure_ae] THEN MESON_TAC[]) in
    let chain = prove
     (`!a b c (i:real) j k. ((a <=> b) /\ i = j) ==> ((b <=> c) /\ j = k)
                            ==> (a <=> c) /\ i = k`,
      MESON_TAC[]) in
    let logic = prove
     (`!a1 a2 b1 b2 c1 c2 x1 x2 y1 y2 (j1:real) j2 i1 i2 k1 k2.
         (b1 <=> b2) /\ (c1 <=> c2) /\ k1 = k2 /\ (~a1 ==> j1 = &0) /\
         (~a2 ==> j2 = &0)
         ==> ((a1 <=> x1 /\ y1) /\ (a1 <=> b1 /\ c1)) /\ (a1 ==> j1 = i1 /\ j1 =
           k1)
         ==> ((a2 <=> x2 /\ y2) /\ (a2 <=> b2 /\ c2)) /\ (a2 ==> j2 = i2 /\ j2 =
           k2)
         ==> (a1 <=> a2) /\ j1 = j2`,
      SMT_TAC[]) in
    let ants =
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
          ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                              `subtopology top (H:A->bool)`] THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
        MATCH_MP_TAC FD9_PROD_MEASURABLE THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `H:A->bool`] THEN
          ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
          SND] THEN
        MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G (t:A) x IN group_carrier (G:A group)`
          ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
           ASM_SIMP_TAC[REAL_LE_MUL]]] in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\ H subgroup_of G /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v /\
          (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= u x /\ &0 <= v x) /\
          (!t x. t IN H /\ x IN group_carrier G ==> p (group_mul G t x) = p x)
            /\
          pushforward_measure (group_inv G) H nu = nu
          ==> (measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z)))
                   <=>
               measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * v (FST z) * u (group_mul G (SND z) (FST z))))
                   /\
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z))) =
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * v (FST z) * u (group_mul G (SND z) (FST z)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `left_invariant_measure G (mu:A measure_space)` ASSUME_TAC
        THENL
       [UNDISCH_TAC `haar_measure G top (mu:A measure_space)` THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o CONJUNCT1 o
        REWRITE_RULE[radon_measure])) THEN
      SUBGOAL_THEN `topspace top = group_carrier (G:A group) /\
                    topspace (subtopology top (H:A->bool)) = H`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
          THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t
          INTER s = s`) THEN
        MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        REPEAT DISCH_TAC] THEN
      SUBGOAL_THEN `!y:A. y IN H ==> y IN group_carrier G /\ group_inv G y IN H`
       ASSUME_TAC THENL
       [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!y. y IN H
            ==> (measure_real_integrable mu
                   (\x. (p:A->real) x * u x * v (group_mul G y x)) <=>
                 measure_real_integrable mu
                   (\x. p x * v x * u (group_mul G (group_inv G y) x))) /\
                measure_real_integral mu
                   (\x. (p:A->real) x * u x * v (group_mul G y x)) =
                measure_real_integral mu
                   (\x. p x * v x * u (group_mul G (group_inv G y) x))`
       ASSUME_TAC THENL
       [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:A) IN group_carrier G /\ group_inv G y IN H`
         STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `y:A`;
          `\x. (p:A->real) x * v x * u (group_mul G (group_inv G y) x)`]
          LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC chain THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]
          THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_ae nu (\y. measure_real_integrable mu
                           (\x. (p:A->real) x * u x * v (group_mul G y x))) <=>
        measure_ae nu (\y. measure_real_integrable mu
                           (\x. (p:A->real) x * v x * u (group_mul G y x)))`
       ASSUME_TAC THENL
       [MP_TAC(ISPECL [`group_inv (G:A group)`; `H:A->bool`; `nu:A
         measure_space`;
          `\y. measure_real_integrable mu
                 (\x. (p:A->real) x * v x * u (group_mul G y x))`]
          MEASURE_AE_PUSHFORWARD) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC aecong THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(measure_real_integrable nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * u x * v (group_mul G y x))) <=>
         measure_real_integrable nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * v x * u (group_mul G y x)))) /\
        measure_real_integral nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * u x * v (group_mul G y x))) =
        measure_real_integral nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * v x * u (group_mul G y x)))`
       STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`group_inv (G:A group)`; `H:A->bool`; `nu:A
         measure_space`;
          `\y. measure_real_integral mu
                 (\x. (p:A->real) x * v x * u (group_mul G y x))`]
          MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[o_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * v (FST z) * u (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL [ants; ALL_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * u (FST z) * v (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL [ants; ALL_TAC] THEN
      REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC logic THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[junk]) in
  let FD9_POS = prove
   (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
      (nu:A measure_space) (p:A->real) (w1:A->real) (w2:A->real).
        topological_group G top /\ second_countable top /\ H subgroup_of G /\
        haar_measure G top mu /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        borel_measurable_map (top,euclideanreal) p /\
        borel_measurable_map (top,euclideanreal) w1 /\
        borel_measurable_map (top,euclideanreal) w2 /\
        (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= w1 x /\ &0 <= w2 x) /\
        (!t x. t IN H /\ x IN group_carrier G ==> p (group_mul G t x) = p x) /\
        pushforward_measure (group_inv G) H nu = nu /\
        (!x. x IN group_carrier G /\ ~(p x = &0)
             ==> measure_real_integral nu (\t. w1 (group_mul G t x)) = &1) /\
        (!x. x IN group_carrier G /\ ~(p x = &0)
             ==> measure_real_integral nu (\t. w2 (group_mul G t x)) = &1)
        ==> (measure_real_integrable mu (\x. p x * w1 x) <=>
             measure_real_integrable mu (\x. p x * w2 x)) /\
            measure_real_integral mu (\x. p x * w1 x) =
            measure_real_integral mu (\x. p x * w2 x)`,
    (* FLT/fundomain.ml *)
    ACCEPT_TAC
     LINTEGRAL_MUL_EQ_LINTEGRAL_MUL_OF_FORALL_LINTEGRAL_SUBGROUP_MUL_EQ_ONE) in
    let maxrules = map REAL_ARITH
     [`!x:real. &0 <= x ==> max x (&0) = x`; `!x:real. &0 <= --x ==> max x (&0)
       = &0`;
      `!x:real. &0 <= x ==> max (--x) (&0) = &0`; `!x:real. &0 <= --x ==> max
        (--x) (&0) = --x`] in
    let maxmul = prove
     (`!(a:real) (w:real). &0 <= w ==> max (a * w) (&0) = max a (&0) * w /\
                         max (--(a * w)) (&0) = max (--a) (&0) * w`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      DISJ_CASES_TAC(REAL_ARITH `&0 <= (a:real) \/ &0 <= --a`) THENL
       [SUBGOAL_THEN `&0 <= (a:real) * w` ASSUME_TAC THENL
         [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC];
        SUBGOAL_THEN `&0 <= --((a:real) * w)` ASSUME_TAC THENL
         [REWRITE_TAC[GSYM REAL_MUL_LNEG] THEN ASM_SIMP_TAC[REAL_LE_MUL];
           ALL_TAC]] THEN
      ASM_SIMP_TAC(maxrules @ [REAL_MUL_LZERO; REAL_MUL_LNEG])) in
    prove
     (`!(G:A group) (top:A topology) (T:A->bool) (mu:A measure_space) (nu:A
       measure_space)
     (F:A->complex) (w1:A->real) (w2:A->real).
        topological_group G top /\ locally_compact_space top /\ second_countable
          top /\
        T subgroup_of G /\ closed_in top T /\
        haar_measure G top mu /\
        haar_measure (subgroup_generated G T) (subtopology top T) nu /\
        pushforward_measure (group_inv G) T nu = nu /\
        borel_measurable_map (top,euclidean) F /\
        (?C:real. !x. x IN group_carrier G ==> norm (F x) <= C) /\
        (!t x. t IN T /\ x IN group_carrier G ==> F (group_mul G t x) = F x) /\
        (!x. x IN group_carrier G ==> &0 <= w1 x) /\ borel_measurable_map
          (top,euclideanreal) w1 /\
        (?k. compact_in top k /\ !x. x IN group_carrier G /\ ~(x IN k) ==> w1 x
          = &0) /\
        (!x. x IN group_carrier G /\ ~(F x = Cx(&0))
             ==> measure_real_integral nu (\t. w1 (group_mul G t x)) = &1) /\
        (!x. x IN group_carrier G ==> &0 <= w2 x) /\ borel_measurable_map
          (top,euclideanreal) w2 /\
        (?k. compact_in top k /\ !x. x IN group_carrier G /\ ~(x IN k) ==> w2 x
          = &0) /\
        (!x. x IN group_carrier G /\ ~(F x = Cx(&0))
             ==> measure_real_integral nu (\t. w2 (group_mul G t x)) = &1)
        ==> measure_integral mu (\x. F x * Cx(w1 x)) = measure_integral mu (\x.
          F x * Cx(w2 x))`,
      MAP_EVERY X_GEN_TAC [`G:A group`; `top:A topology`; `H:A->bool`;
        `mu:A measure_space`; `nu:A measure_space`; `g:A->complex`;
        `w1:A->real`; `w2:A->real`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space)` MP_TAC THENL
       [UNDISCH_TAC `haar_measure G top (mu:A measure_space)` THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[radon_measure]) THEN
      SUBGOAL_THEN `topspace top = group_carrier (G:A group)` SUBST1_TAC THENL
       [UNDISCH_TAC `topological_group (G:A group) top` THEN
        REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
          THEN
        REWRITE_TAC[];
        DISCH_TAC] THEN
      SUBGOAL_THEN
       `!h:complex->real. continuous_map (euclidean,euclideanreal) h
            ==> borel_measurable_map (top,euclideanreal) (\x. h ((g:A->complex)
              x))`
       (LABEL_TAC "bor") THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(\x. (h:complex->real) ((g:A->complex) x)) = h o g`
          SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
        EXISTS_TAC `euclidean:complex topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!p:A->real.
          borel_measurable_map (top,euclideanreal) p /\
          (!x. x IN group_carrier G ==> &0 <= p x) /\
          (!t x. t IN H /\ x IN group_carrier G ==> p (group_mul G t x) = p x)
            /\
          (!x. x IN group_carrier G /\ ~(p x = &0) ==> ~((g:A->complex) x =
            Cx(&0)))
          ==> (measure_real_integrable mu (\x. p x * w1 x) <=>
               measure_real_integrable mu (\x. p x * w2 x)) /\
              measure_real_integral mu (\x. p x * w1 x) =
              measure_real_integral mu (\x. p x * w2 x)`
       (LABEL_TAC "part") THENL
       [GEN_TAC THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `mu:A
          measure_space`;
          `nu:A measure_space`; `p:A->real`; `w1:A->real`; `w2:A->real`]
            FD9_POS) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC FD9_COMPLEX_FROM_COMPONENTS THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC FD9_POSNEG_TRANSFER THEN BETA_TAC THEN
      SUBGOAL_THEN
       `!w:A->real. (!x. x IN group_carrier G ==> &0 <= w x)
          ==> ((measure_real_integrable mu (\x. max ((g:A->complex) x$i * w x)
            (&0)) <=>
                measure_real_integrable mu (\x. max (g x$i) (&0) * w x)) /\
               measure_real_integral mu (\x. max (g x$i * w x) (&0)) =
               measure_real_integral mu (\x. max (g x$i) (&0) * w x)) /\
              ((measure_real_integrable mu (\x. max (--(g x$i * w x)) (&0)) <=>
                measure_real_integrable mu (\x. max (--(g x$i)) (&0) * w x)) /\
               measure_real_integral mu (\x. max (--(g x$i * w x)) (&0)) =
               measure_real_integral mu (\x. max (--(g x$i)) (&0) * w x))`
       (fun th -> MP_TAC(SPEC `w1:A->real` th) THEN MP_TAC(SPEC `w2:A->real`
         th)) THENL
       [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        ASM_SIMP_TAC[maxmul];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "part" (MP_TAC o SPEC `\x. max ((g:A->complex) x$i) (&0)`) THEN
      USE_THEN "part" (MP_TAC o SPEC `\x. max (--((g:A->complex) x$i)) (&0)`)
        THEN
      BETA_TAC THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "bor" (MP_TAC o SPEC `\y:complex. max (--(y$i)) (&0)`) THEN
          BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN CONJ_TAC THENL
           [MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG THEN
            MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
            REWRITE_TAC[CONTINUOUS_MAP_ID];
            REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]];
          SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`];
          ASM_SIMP_TAC[];
          X_GEN_TAC `x:A` THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
          ASM_CASES_TAC `(g:A->complex) x = vec 0` THEN
          ASM_REWRITE_TAC[VEC_COMPONENT; REAL_NEG_0; REAL_ARITH `max (&0:real)
            (&0) = &0`]];
        STRIP_TAC] THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "bor" (MP_TAC o SPEC `\y:complex. max (y$i) (&0)`) THEN
          BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
          MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN CONJ_TAC THENL
           [MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
            REWRITE_TAC[CONTINUOUS_MAP_ID];
            REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]];
          SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`];
          ASM_SIMP_TAC[];
          X_GEN_TAC `x:A` THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
          ASM_CASES_TAC `(g:A->complex) x = vec 0` THEN
          ASM_REWRITE_TAC[VEC_COMPONENT; REAL_ARITH `max (&0:real) (&0) = &0`]];
        STRIP_TAC] THEN
      ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* F w is integrable for a bounded Borel F invariant under the subgroup and  *)
(* a nonnegative Borel weight w of compact support whose integrals over nu   *)
(* of t |-> w(t x) are 1 wherever F x is nonzero (the hypotheses of          *)
(* INTEGRAL_MUL_EQ_INTEGRAL_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE for    *)
(* one weight).                                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRABLE_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE =
  let FD9_PROD_MEASURABLE =
    let measurable_real_mul = prove
     (`!(m:A measure_space) (f:A->real) (g:A->real).
          measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
          ==> measure_measurable m (lift o (\x. f x * g x))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
        `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
          ASM_REWRITE_TAC[ETA_AX];
          GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
          MATCH_MP_TAC CONTINUOUS_MUL THEN
          REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
          SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
        REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
    let bridge = prove
     (`!(top:B topology) (m:B measure_space) (f:B->real).
          measure_carrier m = topspace top /\
          (!s. borel_in top s ==> s IN measure_sets m) /\
          borel_measurable_map (top,euclideanreal) f
          ==> measure_measurable m (lift o f)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      X_GEN_TAC `t:real` THEN
      SUBGOAL_THEN `borel_in top {x:B | x IN topspace top /\ f x IN {y |
        (t:real) < y}}`
       MP_TAC THENL
       [UNDISCH_TAC `borel_measurable_map (top,euclideanreal) (f:B->real)` THEN
        REWRITE_TAC[borel_measurable_map] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
        REWRITE_TAC[GSYM REAL_OPEN_IN; REWRITE_RULE[real_gt]
          REAL_OPEN_HALFSPACE_GT];
        ASM_SIMP_TAC[IN_ELIM_THM]]) in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v
          ==> measure_measurable (prod_measure mu nu)
               (lift o (\z. p (FST z) * u (FST z) *
                            v (group_mul G (SND z) (FST z))))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `sigma_finite_measure (mu:A measure_space) /\
                    sigma_finite_measure (nu:A measure_space)`
       STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
         [MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`];
          MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                                `subtopology top (H:A->bool)`]] THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
        ALL_TAC] THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN (fun th ->
        let th' = REWRITE_RULE[radon_measure] th in
        ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))))
          THEN
      SUBGOAL_THEN
       `measure_carrier (prod_measure (mu:A measure_space) (nu:A measure_space))
         =
        topspace (prod_topology top (subtopology top (H:A->bool))) /\
        (!s. borel_in (prod_topology top (subtopology top H)) s
             ==> s IN measure_sets (prod_measure mu nu))`
       STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `subtopology top (H:A->bool)`]
          THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; OPEN_IMP_BOREL_IN];
        ALL_TAC] THEN
      MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC] THEN
      MATCH_MP_TAC bridge THEN
      EXISTS_TAC `prod_topology top (subtopology top (H:A->bool))` THEN
      ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `(\z:A#A. (p:A->real) (FST z)) = p o FST` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_FST];
        SUBGOAL_THEN `(\z:A#A. (u:A->real) (FST z)) = u o FST` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_FST];
        SUBGOAL_THEN `(\z:A#A. (v:A->real) (group_mul G (SND z) (FST z))) =
                      v o (\z. group_mul G (SND z) (FST z))` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
          topology` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP
          THEN
        REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        SUBGOAL_THEN `(\z:A#A. group_mul G (SND z) (FST z)) =
                      (\z. group_mul G (FST z) (SND z)) o (\z. SND z,FST z)`
         SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_FST;
          CONTINUOUS_MAP_SND] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        SIMP_TAC[topological_group]]) in
  let FD9_POS_ONE_SIDE =
    let junk = prove
     (`!m (f:B->real). ~measure_real_integrable m f
                       ==> measure_real_integral m f = &0`,
      SIMP_TAC[measure_real_integral]) in
    let logic = prove
     (`!a b1 b2 c d (j:real) j1 j2 jd.
          b1 /\ (b2 <=> d) /\ j1 = jd /\ (~a ==> j = &0) /\ (~d ==> jd = &0)
          ==> ((a <=> b1 /\ b2) /\ (a <=> c)) /\ (a ==> j = j1 /\ j = j2)
              ==> (a <=> d) /\ j = jd`,
      MESON_TAC[]) in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\ H subgroup_of G /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v /\
          (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= u x /\ &0 <= v x) /\
          (!x. x IN group_carrier G /\ ~(p x = &0)
               ==> measure_real_integral nu (\t. v (group_mul G t x)) = &1)
          ==> (measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z)))
                   <=>
               measure_real_integrable mu (\x. p x * u x)) /\
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z))) =
              measure_real_integral mu (\x. p x * u x)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o CONJUNCT1 o
        REWRITE_RULE[radon_measure])) THEN
      SUBGOAL_THEN `topspace top = group_carrier (G:A group) /\
                    topspace (subtopology top (H:A->bool)) = H`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
          THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t
          INTER s = s`) THEN
        MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        REPEAT DISCH_TAC] THEN
      SUBGOAL_THEN
       `!x. x IN group_carrier G
            ==> measure_real_integrable nu
                  (\y. (p:A->real) x * u x * v (group_mul G y x)) /\
                measure_real_integral nu
                  (\y. (p:A->real) x * u x * v (group_mul G y x)) = p x * u x`
       ASSUME_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        ASM_CASES_TAC `(p:A->real) x = &0` THEN
        ASM_REWRITE_TAC[REAL_MUL_LZERO; MEASURE_REAL_INTEGRAL_ZERO] THEN
        SUBGOAL_THEN `measure_real_integral nu (\t. (v:A->real) (group_mul G t
          x)) = &1`
         ASSUME_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `measure_real_integrable nu (\t. (v:A->real) (group_mul G t
          x))`
         ASSUME_TAC THENL
         [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
          DISCH_THEN(MP_TAC o MATCH_MP junk) THEN
          ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`nu:A measure_space`; `\t. (v:A->real) (group_mul G t
          x)`;
                       `(p:A->real) x * u x`] MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[REAL_MUL_ASSOC; REAL_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_ae mu (\x. measure_real_integrable nu
                            (\y. (p:A->real) x * u x * v (group_mul G y x)))`
       ASSUME_TAC THENL
       [REWRITE_TAC[measure_ae] THEN EXISTS_TAC `{}:A->bool` THEN
        ASM_SIMP_TAC[MEASURE_NULL_EMPTY; NOT_IN_EMPTY];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(measure_real_integrable mu
          (\x. measure_real_integral nu
                (\y. (p:A->real) x * u x * v (group_mul G y x))) <=>
         measure_real_integrable mu (\x. p x * u x)) /\
        measure_real_integral mu
          (\x. measure_real_integral nu
                (\y. (p:A->real) x * u x * v (group_mul G y x))) =
        measure_real_integral mu (\x. p x * u x)`
       STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]; ALL_TAC]
         THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * u (FST z) * v (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
          MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
            ASM_REWRITE_TAC[];
          MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
          MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                                `subtopology top (H:A->bool)`] THEN
          ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
          MATCH_MP_TAC FD9_PROD_MEASURABLE THEN
          MAP_EVERY EXISTS_TAC [`top:A topology`; `H:A->bool`] THEN
            ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
            SND] THEN
          MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
          SUBGOAL_THEN `group_mul G (t:A) x IN group_carrier (G:A group)`
            ASSUME_TAC THENL
           [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
            FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
            REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[REAL_LE_MUL]]];
        ALL_TAC] THEN
      REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC logic THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[junk]) in
  let FD9_POS_SWAP =
    let junk = prove
     (`!m (f:B->real). ~measure_real_integrable m f
                       ==> measure_real_integral m f = &0`,
      SIMP_TAC[measure_real_integral]) in
    let aecong = prove
     (`!m (P:B->bool) Q. (!x. x IN measure_carrier m ==> (P x <=> Q x))
                        ==> (measure_ae m P <=> measure_ae m Q)`,
      REWRITE_TAC[measure_ae] THEN MESON_TAC[]) in
    let chain = prove
     (`!a b c (i:real) j k. ((a <=> b) /\ i = j) ==> ((b <=> c) /\ j = k)
                            ==> (a <=> c) /\ i = k`,
      MESON_TAC[]) in
    let logic = prove
     (`!a1 a2 b1 b2 c1 c2 x1 x2 y1 y2 (j1:real) j2 i1 i2 k1 k2.
         (b1 <=> b2) /\ (c1 <=> c2) /\ k1 = k2 /\ (~a1 ==> j1 = &0) /\
         (~a2 ==> j2 = &0)
         ==> ((a1 <=> x1 /\ y1) /\ (a1 <=> b1 /\ c1)) /\ (a1 ==> j1 = i1 /\ j1 =
           k1)
         ==> ((a2 <=> x2 /\ y2) /\ (a2 <=> b2 /\ c2)) /\ (a2 ==> j2 = i2 /\ j2 =
           k2)
         ==> (a1 <=> a2) /\ j1 = j2`,
      SMT_TAC[]) in
    let ants =
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
          ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                              `subtopology top (H:A->bool)`] THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
        MATCH_MP_TAC FD9_PROD_MEASURABLE THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `H:A->bool`] THEN
          ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
          SND] THEN
        MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G (t:A) x IN group_carrier (G:A group)`
          ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
           ASM_SIMP_TAC[REAL_LE_MUL]]] in
    prove
     (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
        (nu:A measure_space) (p:A->real) (u:A->real) (v:A->real).
          topological_group G top /\ second_countable top /\ H subgroup_of G /\
          haar_measure G top mu /\
          haar_measure (subgroup_generated G H) (subtopology top H) nu /\
          borel_measurable_map (top,euclideanreal) p /\
          borel_measurable_map (top,euclideanreal) u /\
          borel_measurable_map (top,euclideanreal) v /\
          (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= u x /\ &0 <= v x) /\
          (!t x. t IN H /\ x IN group_carrier G ==> p (group_mul G t x) = p x)
            /\
          pushforward_measure (group_inv G) H nu = nu
          ==> (measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z)))
                   <=>
               measure_real_integrable (prod_measure mu nu)
                 (\z. p (FST z) * v (FST z) * u (group_mul G (SND z) (FST z))))
                   /\
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * u (FST z) * v (group_mul G (SND z) (FST z))) =
              measure_real_integral (prod_measure mu nu)
                 (\z. p (FST z) * v (FST z) * u (group_mul G (SND z) (FST z)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `left_invariant_measure G (mu:A measure_space)` ASSUME_TAC
        THENL
       [UNDISCH_TAC `haar_measure G top (mu:A measure_space)` THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                    radon_measure (subtopology top (H:A->bool)) (nu:A
                      measure_space)`
       MP_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
          UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                         (subtopology top H) (nu:A measure_space)`] THEN
        SIMP_TAC[haar_measure];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o CONJUNCT1 o
        REWRITE_RULE[radon_measure])) THEN
      SUBGOAL_THEN `topspace top = group_carrier (G:A group) /\
                    topspace (subtopology top (H:A->bool)) = H`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
          THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t
          INTER s = s`) THEN
        MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        REPEAT DISCH_TAC] THEN
      SUBGOAL_THEN `!y:A. y IN H ==> y IN group_carrier G /\ group_inv G y IN H`
       ASSUME_TAC THENL
       [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!y. y IN H
            ==> (measure_real_integrable mu
                   (\x. (p:A->real) x * u x * v (group_mul G y x)) <=>
                 measure_real_integrable mu
                   (\x. p x * v x * u (group_mul G (group_inv G y) x))) /\
                measure_real_integral mu
                   (\x. (p:A->real) x * u x * v (group_mul G y x)) =
                measure_real_integral mu
                   (\x. p x * v x * u (group_mul G (group_inv G y) x))`
       ASSUME_TAC THENL
       [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:A) IN group_carrier G /\ group_inv G y IN H`
         STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`; `y:A`;
          `\x. (p:A->real) x * v x * u (group_mul G (group_inv G y) x)`]
          LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC chain THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]
          THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_ae nu (\y. measure_real_integrable mu
                           (\x. (p:A->real) x * u x * v (group_mul G y x))) <=>
        measure_ae nu (\y. measure_real_integrable mu
                           (\x. (p:A->real) x * v x * u (group_mul G y x)))`
       ASSUME_TAC THENL
       [MP_TAC(ISPECL [`group_inv (G:A group)`; `H:A->bool`; `nu:A
         measure_space`;
          `\y. measure_real_integrable mu
                 (\x. (p:A->real) x * v x * u (group_mul G y x))`]
          MEASURE_AE_PUSHFORWARD) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC aecong THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(measure_real_integrable nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * u x * v (group_mul G y x))) <=>
         measure_real_integrable nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * v x * u (group_mul G y x)))) /\
        measure_real_integral nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * u x * v (group_mul G y x))) =
        measure_real_integral nu
          (\y. measure_real_integral mu
                (\x. (p:A->real) x * v x * u (group_mul G y x)))`
       STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`group_inv (G:A group)`; `H:A->bool`; `nu:A
         measure_space`;
          `\y. measure_real_integral mu
                 (\x. (p:A->real) x * v x * u (group_mul G y x))`]
          MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[o_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * v (FST z) * u (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL [ants; ALL_TAC] THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
        `\z:A#A. (p:A->real) (FST z) * u (FST z) * v (group_mul G (SND z) (FST
          z))`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL [ants; ALL_TAC] THEN
      REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC logic THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[junk]) in
  let AUT1D1_L297_A = prove
   (`!(G:A group) (top:A topology) (k:A->bool).
        topological_group G top /\ locally_compact_space top /\ compact_in top k
        ==> ?v k0. open_in top v /\ group_id G IN v /\ v SUBSET k0 /\
                   compact_in top k0 /\
                   compact_in top
                    (IMAGE (\z. group_mul G (FST z) (SND z)) (k0 CROSS k))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
      REWRITE_RULE[locally_compact_space]) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[topological_group; GROUP_ID]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k0:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    ASM_MESON_TAC[topological_group]) in
  let AUT1D1_L297_SEC = prove
   (`!(G:A group) (top:A topology) (H:A->bool) (K:A->bool) (x:A).
        topological_group G top /\ H subgroup_of G /\ closed_in top H /\
        compact_in top K /\ x IN group_carrier G
        ==> compact_in (subtopology top H)
              {t | t IN H /\ group_mul G t x IN K}`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    SUBGOAL_THEN `(K:A->bool) SUBSET group_carrier G /\
                  (H:A->bool) SUBSET group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; topological_group;
                    SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `{t | t IN H /\ group_mul G t x IN K} =
                  H INTER IMAGE (\s:A. group_mul G s (group_inv G x)) K`
     SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_IMAGE] THEN
      X_GEN_TAC `t:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `group_mul G t (x:A)` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:A`
          (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(s:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID]];
      MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      ASM_MESON_TAC[topological_group; GROUP_INV]]) in
  let AUT1D1_L297_B = prove
   (`!(G:A group) (top:A topology) (mu:A measure_space) (p:A->real)
      (K:A->bool) (C:real).
        haar_measure G top mu /\ compact_in top K /\
        borel_measurable_map (top,euclideanreal) p /\
        (!x. x IN group_carrier G ==> &0 <= p x /\ p x <= C)
        ==> borel_measurable_map (top,euclideanreal)
              (\x. if x IN K then &1 else &0) /\
            measure_real_integrable mu (\x. p x * (if x IN K then &1 else &0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `borel_in top (K:A->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `haar_measure G top (mu:A measure_space)` THEN
      SIMP_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN K ==> x IN topspace top` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[COMPACT_IN_SUBSET_TOPSPACE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[borel_measurable_map; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
      X_GEN_TAC `c:real->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `{x | x IN topspace top /\ (if x IN K then &1 else &0) IN c} =
        (if &1 IN c then K else {}) UNION
        (if &0 IN c then topspace top DIFF K else {}):A->bool`
       SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN X_GEN_TAC `x:A` THEN
        MAP_EVERY ASM_CASES_TAC
         [`(x:A) IN K`; `&1 IN (c:real->bool)`; `&0 IN (c:real->bool)`] THEN
        ASM_SIMP_TAC[NOT_IN_EMPTY; IN_DIFF];
        REPEAT COND_CASES_TAC THEN
        ASM_SIMP_TAC[BOREL_IN_UNION; BOREL_IN_DIFF; BOREL_IN_TOPSPACE;
                     BOREL_IN_EMPTY]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier mu = topspace (top:A topology) /\
                  (!s. borel_in top s ==> s IN measure_sets mu) /\
                  (K:A->bool) IN measure_finite mu /\
                  (!x:A. x IN topspace top ==> x IN group_carrier G)`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure G top (mu:A measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(\x. p x * (if x IN K then &1 else &0)) =
                  (\x:A. if x IN K then p x else &0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `\x:A. if x IN K then p x else &0`;
      `\x:A. if x IN K then C else &0`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a ==> b) ==> c`) THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_BOREL_CASES THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `t:real` THEN
      UNDISCH_TAC `borel_measurable_map (top,euclideanreal) (p:A->real)` THEN
      REWRITE_TAC[borel_measurable_map] THEN
      DISCH_THEN(MP_TAC o SPEC `{y:real | t < y}` o CONJUNCT2) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      REWRITE_TAC[GSYM REAL_OPEN_IN; REWRITE_RULE[real_gt]
        REAL_OPEN_HALFSPACE_GT];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST];
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_REFL]]) in
  let AUT1D1_L297_C = prove
   (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
      (nu:A measure_space) (p:A->real) (u:A->real) (w:A->real).
        topological_group G top /\ second_countable top /\ H subgroup_of G /\
        haar_measure G top mu /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        borel_measurable_map (top,euclideanreal) p /\
        borel_measurable_map (top,euclideanreal) u /\
        borel_measurable_map (top,euclideanreal) w /\
        (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= u x /\ &0 <= w x) /\
        (!t x. t IN H /\ x IN group_carrier G ==> p (group_mul G t x) = p x) /\
        pushforward_measure (group_inv G) H nu = nu /\
        (!x. x IN group_carrier G /\ ~(p x = &0)
             ==> measure_real_integral nu (\t. w (group_mul G t x)) = &1) /\
        measure_real_integrable mu (\x. p x * u x)
        ==> measure_real_integrable (prod_measure mu nu)
             (\z. p (FST z) * w (FST z) * u (group_mul G (SND z) (FST z)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`;
      `mu:A measure_space`; `nu:A measure_space`; `p:A->real`; `u:A->real`;
      `w:A->real`] FD9_POS_ONE_SIDE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`;
      `mu:A measure_space`; `nu:A measure_space`; `p:A->real`; `u:A->real`;
      `w:A->real`] FD9_POS_SWAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]) in
  let AUT1D1_L297_D = prove
   (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
      (nu:A measure_space) (p:A->real) (u:A->real) (w:A->real).
        topological_group G top /\ second_countable top /\ H subgroup_of G /\
        haar_measure G top mu /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        borel_measurable_map (top,euclideanreal) p /\
        borel_measurable_map (top,euclideanreal) u /\
        borel_measurable_map (top,euclideanreal) w /\
        (!x. x IN group_carrier G ==> &0 <= p x /\ &0 <= u x /\ &0 <= w x) /\
        measure_real_integrable (prod_measure mu nu)
         (\z. p (FST z) * w (FST z) * u (group_mul G (SND z) (FST z)))
        ==> measure_real_integrable mu
             (\x. measure_real_integral nu
                   (\t. p x * w x * u (group_mul G t x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `radon_measure top (mu:A measure_space) /\
                  radon_measure (subtopology top (H:A->bool)) (nu:A
                    measure_space)`
     MP_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `haar_measure G top (mu:A measure_space)`;
        UNDISCH_TAC `haar_measure (subgroup_generated G (H:A->bool))
                       (subtopology top H) (nu:A measure_space)`] THEN
      SIMP_TAC[haar_measure];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[radon_measure])) THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group) /\
                  topspace (subtopology top (H:A->bool)) = H`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
      UNDISCH_TAC `topological_group (G:A group) top` THEN
      REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
        THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t
        INTER s = s`) THEN
      MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      REPEAT DISCH_TAC] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `nu:A measure_space`;
      `\z:A#A. (p:A->real) (FST z) * w (FST z) *
               u (group_mul G (SND z) (FST z))`]
      PROD_TONELLI_IFF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
          ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                              `subtopology top (H:A->bool)`] THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
        MATCH_MP_TAC FD9_PROD_MEASURABLE THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `H:A->bool`] THEN
          ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST;
          SND] THEN
        MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G (t:A) x IN group_carrier (G:A group)`
          ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[REAL_LE_MUL]]];
      ALL_TAC] THEN
    REWRITE_TAC[FST; SND] THEN ASM_SMT_TAC[]) in
  let AUT1D1_L297_E = prove
   (`!(G:A group) (top:A topology) (H:A->bool) (nu:A measure_space)
      (K:A->bool) (x:A) (c:real).
        topological_group G top /\ H subgroup_of G /\ closed_in top H /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        compact_in top K /\ x IN group_carrier G
        ==> {t | t IN H /\ group_mul G t x IN K} IN measure_finite nu /\
            measure_real_integral nu
             (\t. c * (if group_mul G t x IN K then &1 else &0)) =
            c * measure_value nu {t | t IN H /\ group_mul G t x IN K}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `{t | t IN H /\ group_mul G t x IN K} IN measure_finite nu /\
                  measure_carrier nu = (H:A->bool)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (subgroup_generated G H) (subtopology top H)
                     (nu:A measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure; TOPSPACE_SUBTOPOLOGY] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC AUT1D1_L297_SEC THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        REWRITE_TAC[topological_group] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1)
        THEN MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t INTER s = s`)
        THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`nu:A measure_space`;
      `\t:A. c * (if group_mul G t x IN K then &1 else &0)`;
      `\t:A. if t IN {t | t IN H /\ group_mul G t x IN K} then c else &0`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST]) in
  let AUT1D1_L297_F = prove
   (`!(G:A group) (top:A topology) (H:A->bool) (nu:A measure_space)
      (v:A->bool) (k0:A->bool).
        topological_group G top /\ H subgroup_of G /\ closed_in top H /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        open_in top v /\ group_id G IN v /\ v SUBSET k0 /\ compact_in top k0
        ==> H INTER k0 IN measure_finite nu /\
            &0 < measure_value nu (H INTER k0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `compact_in (subtopology top H) (H INTER k0:A->bool) /\
                  open_in (subtopology top H) (H INTER v:A->bool) /\
                  H INTER v SUBSET H INTER k0 /\
                  group_id G IN (H INTER v:A->bool) /\ group_id G IN H /\
                  (!y:A. y IN H ==> y IN group_carrier G)`
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
        MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC `v:A->bool` THEN
        ASM_REWRITE_TAC[INTER_COMM];
        ASM SET_TAC[];
        ASM_REWRITE_TAC[IN_INTER] THEN
        UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN SIMP_TAC[subgroup_of];
        UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN SIMP_TAC[subgroup_of];
        FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`;
      `subtopology top (H:A->bool)`; `nu:A measure_space`;
      `H INTER k0:A->bool`; `H INTER v:A->bool`; `group_id G:A`]
      HAAR_MEASURE_RIGHT_SECTION_POS) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    SUBGOAL_THEN `{y:A | y IN H /\ group_mul G y (group_id G) IN H INTER k0} =
                  H INTER k0` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
    ASM_CASES_TAC `(y:A) IN H` THEN ASM_SIMP_TAC[GROUP_MUL_RID; IN_INTER]) in
  let measurable_real_mul = prove
   (`!(m:A measure_space) (f:A->real) (g:A->real).
        measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. f x * g x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
      `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
        ASM_REWRITE_TAC[ETA_AX];
        GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
        MATCH_MP_TAC CONTINUOUS_MUL THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
        SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
      REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
  let bridge = prove
   (`!(top:B topology) (m:B measure_space) (f:B->real).
        measure_carrier m = topspace top /\
        (!s. borel_in top s ==> s IN measure_sets m) /\
        borel_measurable_map (top,euclideanreal) f
        ==> measure_measurable m (lift o f)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN `borel_in top {x:B | x IN topspace top /\ f x IN {y |
      (t:real) < y}}`
     MP_TAC THENL
     [UNDISCH_TAC `borel_measurable_map (top,euclideanreal) (f:B->real)` THEN
      REWRITE_TAC[borel_measurable_map] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      REWRITE_TAC[GSYM REAL_OPEN_IN; REWRITE_RULE[real_gt]
        REAL_OPEN_HALFSPACE_GT];
      ASM_SIMP_TAC[IN_ELIM_THM]]) in
  let rarith = prove
   (`!(a:real) (b:real) (m:real) (s:real).
        &0 <= a * b /\ &0 < m /\ m <= s ==> a * b <= inv m * a * b * s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `inv m * a * b * (s:real) = inv m * ((a * b) * s)` SUBST1_TAC
    THENL [REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(m:real) * ((a * b) * m)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_FIELD
        `&0 < (m:real) ==> inv m * ((c:real) * m) = c`; REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(G:A group) (top:A topology) (T:A->bool) (mu:A measure_space)
     (nu:A measure_space) (F:A->complex) (w:A->real).
       topological_group G top /\ locally_compact_space top /\
       second_countable top /\ T subgroup_of G /\ closed_in top T /\
       haar_measure G top mu /\
       haar_measure (subgroup_generated G T) (subtopology top T) nu /\
       pushforward_measure (group_inv G) T nu = nu /\
       borel_measurable_map (top,euclidean) F /\
       (?C:real. !x. x IN group_carrier G ==> norm (F x) <= C) /\
       (!t x. t IN T /\ x IN group_carrier G ==> F (group_mul G t x) = F x) /\
       (!x. x IN group_carrier G ==> &0 <= w x) /\
       borel_measurable_map (top,euclideanreal) w /\
       (?k. compact_in top k /\
            !x. x IN group_carrier G /\ ~(x IN k) ==> w x = &0) /\
       (!x. x IN group_carrier G /\ ~(F x = Cx(&0))
            ==> measure_real_integral nu (\t. w (group_mul G t x)) = &1)
       ==> measure_integrable mu (\x. F x * Cx(w x))`,
  MAP_EVERY X_GEN_TAC [`G:A group`; `top:A topology`; `H:A->bool`;
    `mu:A measure_space`; `nu:A measure_space`; `g:A->complex`; `w:A->real`]
  THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier mu = topspace (top:A topology) /\
                (!s. borel_in top s ==> s IN measure_sets mu) /\
                topspace top = group_carrier (G:A group)` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `haar_measure G top (mu:A measure_space)` THEN
    REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
    SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:complex->real. continuous_map (euclidean,euclideanreal) h
        ==> borel_measurable_map (top,euclideanreal) (\x. h ((g:A->complex) x))`
   (LABEL_TAC "bor") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x. (h:complex->real) ((g:A->complex) x)) = h o g`
     SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:complex topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `borel_measurable_map (top,euclideanreal)
                  (\x. norm((g:A->complex) x))` ASSUME_TAC THENL
   [USE_THEN "bor" (MP_TAC o SPEC `\z:complex. norm z`) THEN BETA_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G
                      ==> &0 <= norm((g:A->complex) x) /\ norm(g x) <= C`
   ASSUME_TAC THENL [ASM_SIMP_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!t x:A. t IN H /\ x IN group_carrier G
                  ==> norm((g:A->complex)(group_mul G t x)) = norm(g x)`
   ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G /\ ~(norm((g:A->complex) x) = &0)
                  ==> measure_real_integral nu (\t. w (group_mul G t x)) = &1`
   ASSUME_TAC THENL [ASM_SIMP_TAC[COMPLEX_NORM_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `k:A->bool`]
    AUT1D1_L297_A) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `k0:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?K:A->bool. compact_in top K /\
                  (!s y. s IN k0 /\ y IN k ==> group_mul G s y IN K)`
   STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `IMAGE (\z. group_mul G (FST z) (SND z))
                  ((k0:A->bool) CROSS k)` THEN
    ASM_REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
    MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
    `\x. norm((g:A->complex) x)`; `K:A->bool`; `C:real`]
    AUT1D1_L297_B) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G
                  ==> &0 <= norm((g:A->complex) x) /\
                      &0 <= (if x IN K then &1 else &0) /\ &0 <= w x`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`;
    `mu:A measure_space`; `nu:A measure_space`; `\x. norm((g:A->complex) x)`;
    `\x:A. if x IN K then &1 else &0`; `w:A->real`] AUT1D1_L297_C) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`;
    `mu:A measure_space`; `nu:A measure_space`; `\x. norm((g:A->complex) x)`;
    `\x:A. if x IN K then &1 else &0`; `w:A->real`] AUT1D1_L297_D) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`;
    `nu:A measure_space`; `v:A->bool`; `k0:A->bool`] AUT1D1_L297_F) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> norm((g:A->complex) x) * w x <=
              inv(measure_value nu (H INTER k0)) *
              measure_real_integral nu
               (\t. norm(g x) * w x *
                    (if group_mul G t x IN K then &1 else &0))`
   ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`;
      `nu:A measure_space`; `K:A->bool`; `x:A`;
      `norm((g:A->complex) x) * w x`] AUT1D1_L297_E) THEN
    ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(x:A) IN k` THENL
     [SUBGOAL_THEN `measure_value nu (H INTER k0:A->bool) <=
                    measure_value nu {t | t IN H /\ group_mul G t x IN K}`
       ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MP_TAC(ISPEC `nu:A measure_space` MEASURE_FINITE_SUBSET_SETS) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
          X_GEN_TAC `t:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      MATCH_MP_TAC rarith THEN ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
      SUBGOAL_THEN `(w:A->real) x = &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable mu (\x. norm((g:A->complex) x) * w x)`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mu:A measure_space`; `\x. norm((g:A->complex) x) * w x`;
      `\x. inv(measure_value nu (H INTER k0)) *
           measure_real_integral nu
            (\t. norm((g:A->complex) x) * w x *
                 (if group_mul G t x IN K then &1 else &0))`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a ==> b) ==> c`) THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THEN
      MATCH_MP_TAC bridge THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[ETA_AX];
      MP_TAC(ISPECL [`mu:A measure_space`;
        `\x. measure_real_integral nu
              (\t. norm((g:A->complex) x) * w x *
                   (if group_mul G t x IN K then &1 else &0))`;
        `inv(measure_value nu (H INTER k0:A->bool))`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      BETA_TAC THEN ASM_SIMP_TAC[];
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN BETA_TAC THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN BETA_TAC THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\x. ((g:A->complex) x * Cx(w x))$i) = (\x. g x$i * w x)`
     SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
      REWRITE_TAC[GSYM COMPLEX_CMUL; VECTOR_MUL_COMPONENT] THEN
      REWRITE_TAC[REAL_MUL_SYM]; ALL_TAC] THEN
    MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THEN
    MATCH_MP_TAC bridge THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    USE_THEN "bor" (MP_TAC o SPEC `\z:complex. z$i`) THEN BETA_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID];
    MP_TAC(ISPECL [`mu:A measure_space`;
      `\x. norm((g:A->complex) x * Cx(w x))`;
      `\x. norm((g:A->complex) x) * w x`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `abs((w:A->real) x) = w x` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX];
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Preliminaries for pushing a restricted Haar measure forward along a     *)
(* fundamental domain: disjoint unions, the pushforward of a               *)
(* restriction, compact products and lifts, Borel preimages.               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_DISJOINT_UNIONS_SEQ_EQ = prove
 (`!(m:A measure_space) a b.
        (!n. a n IN measure_sets m) /\ (!n. b n IN measure_sets m) /\
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j)) /\
        (!i j. ~(i = j) ==> DISJOINT (b i) (b j)) /\
        (!n. (a n IN measure_finite m <=> b n IN measure_finite m) /\
             measure_value m (a n) = measure_value m (b n))
        ==> (UNIONS {a n | n IN (:num)} IN measure_finite m <=>
             UNIONS {b n | n IN (:num)} IN measure_finite m) /\
            measure_value m (UNIONS {a n | n IN (:num)}) =
            measure_value m (UNIONS {b n | n IN (:num)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `b:num->A->bool`]
    MEASURE_VALUE_COUNTABLE_UNIONS) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `a:num->A->bool`]
    MEASURE_VALUE_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `UNIONS {a n | n IN (:num)} IN measure_finite (m:A measure_space) <=>
    UNIONS {b n | n IN (:num)} IN measure_finite m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `UNIONS {b n | n IN (:num)} IN measure_finite (m:A measure_space)` THENL
   [ASM_SMT_TAC[REAL_SERIES_UNIQUE];
     ASM_SMT_TAC[MEASURE_VALUE_NOT_FINITE]]);;

let PUSHFORWARD_RESTRICT_MEASURE = prove
 (`!(m:A measure_space) (f:A->B) u th.
        th IN measure_sets m /\ (!x. x IN th ==> f x IN u)
        ==> measure_carrier(pushforward_measure f u (restrict_measure m th)) =
            u /\
            (!t. t IN measure_sets
                        (pushforward_measure f u (restrict_measure m th)) <=>
                 t SUBSET u /\ {x | x IN th /\ f x IN t} IN measure_sets m) /\
            (!t. t IN measure_finite
                        (pushforward_measure f u (restrict_measure m th)) <=>
                 t SUBSET u /\ {x | x IN th /\ f x IN t} IN measure_finite m) /\
            (!t. t SUBSET u
                 ==> measure_value
                       (pushforward_measure f u (restrict_measure m th)) t =
                     measure_value m {x | x IN th /\ f x IN t})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `th:A->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `u:B->bool`;
                 `restrict_measure (m:A measure_space) th`]
    PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. {x | x IN th /\ (f:A->B) x IN t} SUBSET th` ASSUME_TAC
  THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

let COMPACT_IN_GROUP_SETMUL = prove
 (`!(G:A group) (top:A topology) (k:A->bool) (l:A->bool).
        topological_group G top /\ compact_in top k /\ compact_in top l
        ==> compact_in top (group_setmul G k l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_setmul G k l =
    IMAGE (\w:A#A. group_mul G (FST w) (SND w)) (k CROSS l)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_setmul; EXTENSION; IN_IMAGE; IN_CROSS;
                EXISTS_PAIR_THM; IN_ELIM_THM; FST; SND] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `prod_topology (top:A topology) top` THEN
  ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`;
                 `prod_topology (top:A topology) top`; `FST:A#A->A`;
                 `SND:A#A->A`] CONTINUOUS_MAP_GROUP_MUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]);;

let COMPACT_IN_OPEN_MAP_LIFT = prove
 (`!top top' (f:A->B) k.
        locally_compact_space top /\ open_map (top,top') f /\
        IMAGE f (topspace top) = topspace top' /\ compact_in top' k
        ==> ?d. compact_in top d /\ k SUBSET IMAGE f d`,
  REPEAT GEN_TAC THEN INTRO_TAC "lc om im ck" THEN
  USE_THEN "ck" (MP_TAC o REWRITE_RULE[compact_in]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `{v | open_in top' v /\
                        ?c. compact_in top c /\ v SUBSET IMAGE (f:A->B) c}`))
  THEN ANTS_TAC THENL
   [SIMP_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN IMAGE (f:A->B) (topspace top)` MP_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "lc" (MP_TAC o SPEC `x:A` o REWRITE_RULE[locally_compact_space])
    THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
      (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `IMAGE (f:A->B) u` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "om" (MATCH_MP_TAC o REWRITE_RULE[open_map]) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(u:A->bool) SUBSET c` THEN SET_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(B->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM])
                    ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:(B->bool)->A->bool` o
    REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `UNIONS (IMAGE (c:(B->bool)->A->bool) V)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE];
    REMOVE_THEN "lc" (K ALL_TAC) THEN REMOVE_THEN "om" (K ALL_TAC) THEN
    REMOVE_THEN "ck" (K ALL_TAC) THEN ASM SET_TAC[]]);;

let HAAR_MEASURE_PREIMAGE_BOREL = prove
 (`!(G:A group) (topG:A topology) (topH:B topology) (m:A measure_space)
    (f:A->B) t.
        haar_measure G topG m /\ continuous_map (topG,topH) f /\
        borel_in topH t
        ==> {x | x IN group_carrier G /\ f x IN t} IN measure_sets m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `topspace topG = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`topG:A topology`; `topH:B topology`; `f:A->B`; `t:B->bool`]
         BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fundamental domains: left cosets, exact versions, invariant sets, and   *)
(* HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE (the      *)
(* image measure of a Haar measure restricted to a fundamental domain is a *)
(* scalar multiple of a Haar measure).                                     *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_LEFT_COSET = prove
 (`!G gam (m:A measure_space) theta a.
        abelian_group G /\ left_invariant_measure G m /\
        gam SUBSET group_carrier G /\ a IN group_carrier G /\
        fundamental_domain gam (group_mul G) m theta
        ==> fundamental_domain gam (group_mul G) m (left_coset G a theta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundamental_domain] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `theta SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. measure_null m s /\ s SUBSET group_carrier G
        ==> measure_null m (left_coset G (a:A) s)` ASSUME_TAC THENL
   [REWRITE_TAC[measure_null] THEN
    ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G
        ==> group_mul G a (group_mul G (group_inv G a) y) = (y:A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z y. z IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G z (group_mul G a y) =
              group_mul G a (group_mul G z (y:A))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `abelian_group(G:A group)` THEN REWRITE_TAC[abelian_group] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE];
    UNDISCH_TAC
     `measure_ae m (\x:A. ?z. z IN gam /\ group_mul G z x IN theta)` THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `left_coset G (a:A) (n INTER group_carrier G)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[INTER_SUBSET] THEN
      ASM_MESON_TAC[MEASURE_NULL_SUBSET; INTER_SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G a) (x:A)`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN ANTS_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(x IN left_coset G (a:A) (n INTER group_carrier G))` THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; IN_INTER] THEN
      EXISTS_TAC `group_mul G (group_inv G a) (x:A)` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `group_mul G z (group_mul G (group_inv G a) (x:A))` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G z (group_mul G a (group_mul G (group_inv G a) (x:A)))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o SPECL
       [`z:A`; `group_mul G (group_inv G a) (x:A)`]) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ w IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `left_coset G (a:A) (IMAGE (group_mul G z) theta INTER
                                    IMAGE (group_mul G w) theta)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; IN_IMAGE; IN_INTER] THEN
    REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `x:A` THEN X_GEN_TAC `y1:A` THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `t1:A` THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `y2:A` THEN DISCH_TAC THEN
    X_GEN_TAC `t2:A` THEN DISCH_THEN SUBST_ALL_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t1:A) IN group_carrier G /\ t2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G z (t1:A) = group_mul G w t2` MP_TAC THENL
     [UNDISCH_TAC
       `group_mul G z (group_mul G a t1) =
        group_mul G w (group_mul G (a:A) t2)` THEN
      ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_MUL];
      DISCH_TAC] THEN
    EXISTS_TAC `group_mul G z (t1:A)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [EXISTS_TAC `t1:A`; EXISTS_TAC `t2:A`] THEN
    ASM_REWRITE_TAC[]]);;

let FUNDAMENTAL_DOMAIN_EXACT_SUPERSET = prove
 (`!G gam (m:A measure_space) theta.
        left_invariant_measure G m /\ gam subgroup_of G /\
        fundamental_domain gam (group_mul G) m theta
        ==> ?theta1. fundamental_domain gam (group_mul G) m theta1 /\
                     (!x. x IN group_carrier G
                          ==> ?z. z IN gam /\ group_mul G z x IN theta1) /\
                     theta SUBSET theta1 /\
                     measure_null m (theta1 DIFF theta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundamental_domain] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a s. a IN group_carrier G /\ measure_null m s /\ s SUBSET group_carrier G
          ==> measure_null m (left_coset G (a:A) s)` ASSUME_TAC THENL
   [REWRITE_TAC[measure_null] THEN
    ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE]; ALL_TAC] THEN
  SUBGOAL_THEN `gam SUBSET group_carrier (G:A group) /\ group_id G IN gam`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `theta SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  UNDISCH_TAC
   `measure_ae m (\x:A. ?z. z IN gam /\ group_mul G z x IN theta)` THEN
  ASM_REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `e = {x:A | x IN group_carrier G /\
               ~(?z. z IN gam /\ group_mul G z x IN theta)}` THEN
  SUBGOAL_THEN `measure_null m (e:A->bool) /\ e SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `n:A->bool`;
      ALL_TAC] THEN
    EXPAND_TAC "e" THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `theta UNION e:A->bool` THEN REWRITE_TAC[measure_ae] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_UNION THEN
    ASM_SMT_TAC[measure_null; MEASURE_FINITE_IMP_SETS];
    EXISTS_TAC `n:A->bool` THEN ASM_REWRITE_TAC[IN_UNION] THEN
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ w IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `(IMAGE (group_mul G z) theta INTER IMAGE (group_mul G w) theta) UNION
      (IMAGE (group_mul G z) e UNION IMAGE (group_mul G (w:A)) e)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IMAGE_UNION] THEN SET_TAC[]] THEN
    MATCH_MP_TAC MEASURE_NULL_UNION THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_UNION THEN
    REWRITE_TAC[GSYM LEFT_COSET_AS_IMAGE] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `?z. z IN gam /\ group_mul G z (x:A) IN theta` THENL
     [ASM_SMT_TAC[IN_UNION]; ALL_TAC] THEN
    EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_LID; IN_UNION] THEN
    EXPAND_TAC "e" THEN ASM SET_TAC[];
    SET_TAC[];
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `e:A->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ =
 let unique_cover_translate = prove
 (`!G gam (th:A->bool) u x.
        gam subgroup_of G /\ u IN gam /\ x IN group_carrier G /\
        (?!z. z IN gam /\ group_mul G z x IN th)
        ==> (?!z. z IN gam /\ group_mul G z (group_mul G u x) IN th)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; EXISTS_UNIQUE_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:A. z IN gam
       ==> group_mul G z (group_mul G u x) = group_mul G (group_mul G z u) x`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL_ASSOC; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `group_mul G (z:A) (group_inv G u)` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `group_mul G (group_mul G (z:A) (group_inv G u)) u = z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID; GROUP_INV;
                  SUBSET];
    MAP_EVERY X_GEN_TAC [`z1:A`; `z2:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `z1:A`; `z2:A`; `u:A`] GROUP_MUL_RCANCEL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]) in
  prove
 (`!G gam (m:A measure_space) theta theta' s.
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m theta /\
        fundamental_domain gam (group_mul G) m theta' /\
        s IN measure_sets m /\
        (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
        ==> (theta INTER s IN measure_finite m <=>
             theta' INTER s IN measure_finite m) /\
            measure_value m (theta INTER s) = measure_value m (theta' INTER s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `!t:A->bool. t IN measure_sets m ==> t SUBSET group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(theta:A->bool) IN measure_sets m /\ theta' IN measure_sets m`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?en:num->A. (!i. en i IN gam) /\ (!z. z IN gam ==> ?i. en i = z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_IMAGE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `en:num->A` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (en:num->A) i IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!th:A->bool. fundamental_domain gam (group_mul G) m th
        ==> measure_ae m (\x. ?!z. z IN gam /\ group_mul G z x IN th)`
  (LABEL_TAC "ae") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (gam:A->bool)`;
      `group_mul (G:A group)`; `m:A measure_space`; `th:A->bool`]
      FUNDAMENTAL_DOMAIN_AE_UNIQUE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[group_action] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN
    SUBGOAL_THEN `!g:A. g IN gam ==> g IN group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_MUL_ASSOC];
    ALL_TAC] THEN
  ABBREV_TAC `N = {x:A | x IN group_carrier G /\
        ~((?!z. z IN gam /\ group_mul G z x IN theta) /\
          (?!z. z IN gam /\ group_mul G z x IN theta'))}` THEN
  SUBGOAL_THEN `measure_null m (N:A->bool)` ASSUME_TAC THENL
   [REMOVE_THEN "ae" (fun th -> MP_TAC(SPEC `theta':A->bool` th) THEN
                               MP_TAC(SPEC `theta:A->bool` th)) THEN
    ASM_REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:A->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "n1"))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n2:A->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "n2"))) THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `n1 UNION n2:A->bool` THEN
    ASM_SIMP_TAC[MEASURE_NULL_UNION] THEN EXPAND_TAC "N" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN X_GEN_TAC `x:A` THEN
    REMOVE_THEN "n1" (MP_TAC o SPEC `x:A`) THEN
    REMOVE_THEN "n2" (MP_TAC o SPEC `x:A`) THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G /\ ~(x IN N) ==>
      (?!z. z IN gam /\ group_mul G z x IN theta) /\
      (?!z. z IN gam /\ group_mul G z x IN theta')` (LABEL_TAC "u") THENL
   [X_GEN_TAC `x:A` THEN EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONV_TAC TAUT; ALL_TAC] THEN
  SUBGOAL_THEN `!u x:A. u IN gam /\ x IN group_carrier G /\ ~(x IN N)
      ==> ~(group_mul G u x IN N)` (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "u" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    UNDISCH_TAC `group_mul G u x IN (N:A->bool)` THEN EXPAND_TAC "N" THEN
    REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN DISJ2_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC unique_cover_translate THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g x:A. g IN group_carrier G /\ x IN group_carrier G
      ==> group_mul G (group_inv G g) (group_mul G g x) = x` ASSUME_TAC THENL
   [SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC `c = \n. if !j. j < n ==> ~((en:num->A) j = en n)
                     then {x:A | x IN theta /\ x IN s /\ ~(x IN N) /\
                                 group_mul G (en n) x IN theta'}
                     else {}` THEN
  SUBGOAL_THEN `!n:num x:A. x IN (c:num->A->bool) n <=>
      (!j. j < n ==> ~((en:num->A) j = en n)) /\ x IN theta /\ x IN s /\
      ~(x IN N) /\ group_mul G (en n) x IN theta'` (LABEL_TAC "c") THENL
   [EXPAND_TAC "c" THEN BETA_TAC THEN REPEAT GEN_TAC THEN
    ASM_CASES_TAC `!j. j < n ==> ~((en:num->A) j = en n)` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (c:num->A->bool) n IN measure_sets m /\
                    c n SUBSET group_carrier G` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(c:num->A->bool) n IN measure_sets m` (fun th ->
      ASM_SMT_TAC[th]) THEN
    ASM_CASES_TAC `!j. j < n ==> ~((en:num->A) j = en n)` THENL
     [SUBGOAL_THEN `(c:num->A->bool) n =
        ((theta INTER s) INTER
         {x | x IN group_carrier G /\ group_mul G (en n) x IN theta'}) DIFF N`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
        ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS]
          THEN
      MATCH_MP_TAC MEASURE_SETS_INTER THEN
      ASM_SIMP_TAC[MEASURE_SETS_INTER] THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`]
        LEFT_INVARIANT_MEASURE_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `(c:num->A->bool) n = theta DIFF theta` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EXTENSION; IN_DIFF] THEN MESON_TAC[];
        ASM_SIMP_TAC[MEASURE_SETS_DIFF]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN theta /\ x IN s /\ ~(x IN N) ==> ?n. x IN
      (c:num->A->bool) n`
  (LABEL_TAC "a1") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x IN group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    USE_THEN "u" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[EXISTS_UNIQUE_THM]] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `z:A`) ASSUME_TAC) THEN
    SUBGOAL_THEN `?n. (en:num->A) n = z` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. ~(i = j) ==> DISJOINT ((c:num->A->bool) i) (c j)`
  (LABEL_TAC "cd") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
    REWRITE_TAC[SET_RULE `DISJOINT (s:A->bool) t <=> !x. x IN s /\ x IN t ==>
        F`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(en:num->A) i = en j` ASSUME_TAC THENL
     [USE_THEN "u" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; REWRITE_TAC[EXISTS_UNIQUE_THM]]
          THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`]];
    ALL_TAC] THEN
  ABBREV_TAC `d = \n. left_coset G ((en:num->A) n) (c n)` THEN
  SUBGOAL_THEN `!n y:A. y IN (d:num->A->bool) n <=> ?x. x IN (c:num->A->bool)
      n /\ y = group_mul G ((en:num->A) n) x`
  (LABEL_TAC "d") THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n y:A. y IN (d:num->A->bool) n ==> y IN theta' /\ y IN s`
      ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. ~(i = j) ==> DISJOINT ((d:num->A->bool) i) (d j)`
  (LABEL_TAC "dd") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
    REWRITE_TAC[SET_RULE `DISJOINT (s:A->bool) t <=> !x. x IN s /\ x IN t ==>
        F`] THEN
    X_GEN_TAC `y:A` THEN USE_THEN "d" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x1:A` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `x2:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `x1 IN group_carrier (G:A group) /\ x2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(en:num->A) i = en j` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (group_inv G (en i)) (group_mul G ((en:num->A) i) x1) = x1
           /\
        group_mul G (group_inv G (en j)) (group_mul G ((en:num->A) i) x1) = x2`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `y = group_mul G ((en:num->A) i) x1` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `y = group_mul G ((en:num->A) j) x2` THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "inv" (MP_TAC o SPECL [`(en:num->A) i`; `x1:A`]) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
      USE_THEN "u" (MP_TAC o SPEC `group_mul G ((en:num->A) i) x1`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`group_inv G ((en:num->A) i)`;
                                 `group_inv G ((en:num->A) j)`] o
                 CONJUNCT2 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[GROUP_INV_INV];
      ASM_SMT_TAC[ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN theta' /\ y IN s /\ ~(y IN N) ==> ?n. y IN
      (d:num->A->bool) n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `y IN group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    USE_THEN "u" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[EXISTS_UNIQUE_THM]] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)
                               (K ALL_TAC)) THEN
    SUBGOAL_THEN `w IN group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    USE_THEN "a1" (MP_TAC o SPEC `group_mul G w (y:A)`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    USE_THEN "d" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `group_mul G w (y:A)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(en:num->A) n = group_inv G w` SUBST1_TAC THENL
     [USE_THEN "u" (MP_TAC o SPEC `group_mul G w (y:A)`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `a = \n. if n = 0 then theta INTER s INTER N
                      else (c:num->A->bool) (n - 1)` THEN
  ABBREV_TAC `b = \n. if n = 0
                      then (theta' INTER s) DIFF UNIONS {(d:num->A->bool) k |
                          k IN (:num)}
                      else d (n - 1)` THEN
  SUBGOAL_THEN `(a:num->A->bool) 0 = theta INTER s INTER N /\
                (!n. a (SUC n) = c n) /\
                (b:num->A->bool) 0 =
                  (theta' INTER s) DIFF UNIONS {d k | k IN (:num)} /\
                (!n. b (SUC n) = d n)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN REWRITE_TAC[NOT_SUC; SUC_SUB1];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_null m ((a:num->A->bool) 0) /\
                measure_null m ((b:num->A->bool) 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `N:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_DIFF; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (d:num->A->bool) n IN measure_sets m /\
                    (d n IN measure_finite m <=> c n IN measure_finite m) /\
                    measure_value m (d n) = measure_value m (c n)` ASSUME_TAC
                        THENL
   [GEN_TAC THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `a:num->A->bool`; `b:num->A->bool`]
    MEASURE_DISJOINT_UNIONS_SEQ_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [INDUCT_TAC THENL
       [MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[]];
      INDUCT_TAC THENL
       [MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `i:num` THEN X_GEN_TAC `j:num` THEN
      STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
      STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
      ASM_REWRITE_TAC[NOT_SUC; SUC_INJ] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:A` THEN USE_THEN "c" (fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC TAUT;
      X_GEN_TAC `i:num` THEN X_GEN_TAC `j:num` THEN
      STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
      STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
      ASM_REWRITE_TAC[NOT_SUC; SUC_INJ] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_DIFF; NOT_IN_EMPTY;
                  IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN
      MESON_TAC[];
      X_GEN_TAC `n:num` THEN STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
       [SUBGOAL_THEN `measure_null m ((a:num->A->bool) 0) /\
                      measure_null m ((b:num->A->bool) 0)` MP_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[measure_null] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {(a:num->A->bool) n | n IN (:num)} = theta INTER s /\
                UNIONS {(b:num->A->bool) n | n IN (:num)} = theta' INTER s`
   (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(a:num->A->bool) 0 = theta INTER s INTER N /\ (!n. a (SUC n) = c n) /\
    (b:num->A->bool) 0 =
      (theta' INTER s) DIFF UNIONS {(d:num->A->bool) k | k IN (:num)} /\
    (!n. b (SUC n) = d n)` (LABEL_TAC "abeq") THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THEN
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_INTER] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    USE_THEN "abeq" (fun th -> REWRITE_TAC[th; IN_INTER]) THEN
    USE_THEN "c" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC TAUT;
    STRIP_TAC THEN ASM_CASES_TAC `(x:A) IN N` THENL
     [EXISTS_TAC `0` THEN
      USE_THEN "abeq" (fun th -> REWRITE_TAC[th; IN_INTER]) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "a1" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `SUC k` THEN
      USE_THEN "abeq" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    USE_THEN "abeq" (fun th -> REWRITE_TAC[th; IN_INTER; IN_DIFF]) THENL
     [CONV_TAC TAUT; FIRST_ASSUM MATCH_ACCEPT_TAC];
    STRIP_TAC THEN
    ASM_CASES_TAC `?k. (x:A) IN (d:num->A->bool) k` THENL
     [FIRST_X_ASSUM(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `SUC k` THEN
      USE_THEN "abeq" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `0` THEN
      USE_THEN "abeq" (fun th -> REWRITE_TAC[th; IN_INTER; IN_DIFF;
        UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE =
 let invariant_set_measurable = prove
 (`!G gam (m:A measure_space) theta s.
     left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
     theta IN measure_sets m /\
     (!x. x IN group_carrier G
          ==> ?z. z IN gam /\ group_mul G z x IN theta) /\
     s SUBSET group_carrier G /\
     (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
     ==> (theta INTER s IN measure_sets m <=> s IN measure_sets m)`,
  INTRO_TAC "!G gam m theta s; li sg cg th cov ss inv" THEN
  USE_THEN "sg" (MP_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
  INTRO_TAC "gs g1 gi gm" THEN
  USE_THEN "ss" (LABEL_TAC "sc" o REWRITE_RULE[SUBSET]) THEN
  EQ_TAC THENL
   [INTRO_TAC "ts"; INTRO_TAC "sm" THEN ASM_SIMP_TAC[MEASURE_SETS_INTER]] THEN
  SUBGOAL_THEN
   `s = UNIONS {left_coset G (group_inv G z) (theta INTER s) | (z:A) IN gam}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; IN_ELIM_THM; LEFT_COSET_AS_IMAGE;
                IN_IMAGE; IN_INTER] THEN
    EQ_TAC THENL
     [INTRO_TAC "xs" THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` (LABEL_TAC "xg") THENL
       [USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "xg" (fun th -> USE_THEN "cov" (MP_TAC o C MATCH_MP th)) THEN
      INTRO_TAC "@z. zg zt" THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` (LABEL_TAC "zc") THENL
       [USE_THEN "gs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `group_mul G (z:A) x` THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 (LABEL_TAC "zg")
        (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))))
      THEN USE_THEN "inv" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    INTRO_TAC "!z; zg" THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "gs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `theta INTER s SUBSET group_carrier (G:A group)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `s:A->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE; GROUP_INV]]) in
 let coset_inter_invariant = prove
 (`!G gam g (theta:A->bool) s.
     abelian_group G /\ gam SUBSET group_carrier G /\ g IN group_carrier G /\
     theta SUBSET group_carrier G /\ s SUBSET group_carrier G /\
     (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
     ==> left_coset G (group_inv G g) (theta INTER left_coset G g s) =
         left_coset G (group_inv G g) theta INTER s /\
         left_coset G g s SUBSET group_carrier G /\
         (!z x. z IN gam /\ x IN left_coset G g s
                ==> group_mul G z x IN left_coset G g s)`,
  INTRO_TAC "!G gam g theta s; ab gs gg tg sg inv" THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_INTER] THEN X_GEN_TAC `x:A` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 SUBST1_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:A`
          (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))) THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]
      THEN EXISTS_TAC `group_mul G g (y:A)` THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        ASSUME_TAC)) THEN
      SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `group_mul G (group_inv G g) (w:A)` THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:A` THEN
    DISCH_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN MAP_EVERY X_GEN_TAC [`z:A`; `x:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:A`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ (y:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `group_mul G z (y:A)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ab" (MATCH_MP_TAC o REWRITE_RULE[abelian_group]) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]) in
 let preimage_translate = prove
 (`!G H (f:A->B) theta g t.
     group_homomorphism (G,H) f /\ theta SUBSET group_carrier G /\
     g IN group_carrier G
     ==> {x | x IN theta /\ f x IN t} =
         theta INTER {x | x IN group_carrier G /\ f x IN t} /\
         {x | x IN theta /\
              f x IN {y | y IN group_carrier H /\ group_mul H (f g) y IN t}} =
         theta INTER
         left_coset G (group_inv G g) {x | x IN group_carrier G /\ f x IN t}`,
  INTRO_TAC "!G H f theta g t; hom tg gg" THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; LEFT_COSET_AS_IMAGE;
              IN_IMAGE] THEN
  CONJ_TAC THEN X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN theta` THEN
  ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
    [ASM SET_TAC[]; ASM_SIMP_TAC[]]) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `group_mul G g (x:A)` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID]]) in
 let invariant_translate_fd = prove
 (`!G gam (m:A measure_space) theta g s.
     abelian_group G /\ left_invariant_measure G m /\ gam subgroup_of G /\
     COUNTABLE gam /\ fundamental_domain gam (group_mul G) m theta /\
     (!x. x IN group_carrier G
          ==> ?z. z IN gam /\ group_mul G z x IN theta) /\
     g IN group_carrier G /\ s SUBSET group_carrier G /\
     (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
     ==> (theta INTER left_coset G g s IN measure_sets m <=>
          theta INTER s IN measure_sets m) /\
         (theta INTER left_coset G g s IN measure_finite m <=>
          theta INTER s IN measure_finite m) /\
         measure_value m (theta INTER left_coset G g s) =
         measure_value m (theta INTER s)`,
  INTRO_TAC "!G gam m theta g s; ab li sg cg fd cov gg ss inv" THEN
  USE_THEN "fd" (LABEL_TAC "tm" o CONJUNCT1 o
    REWRITE_RULE[fundamental_domain]) THEN
  USE_THEN "sg" (LABEL_TAC "gs" o CONJUNCT1 o REWRITE_RULE[subgroup_of]) THEN
  SUBGOAL_THEN `theta SUBSET group_carrier (G:A group)` (LABEL_TAC "tg")
  THENL
   [USE_THEN "li" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1
      (REWRITE_RULE[left_invariant_measure] th))]) THEN
    MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta INTER left_coset G g s SUBSET group_carrier (G:A group)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(left_coset G (group_inv G g) (theta INTER left_coset G g s)
       IN measure_finite m <=>
     theta INTER left_coset G g s IN measure_finite m) /\
    measure_value m
     (left_coset G (group_inv G g) (theta INTER left_coset G g s)) =
    measure_value m (theta INTER left_coset G g (s:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `g:A`; `theta:A->bool`;
                 `s:A->bool`] coset_inter_invariant) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ci") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                 `theta:A->bool`; `s:A->bool`]
                invariant_set_measurable) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                 `theta:A->bool`; `left_coset G g (s:A->bool)`]
                invariant_set_measurable) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(left_coset G g s IN measure_sets m <=>
     s IN measure_sets (m:A measure_space))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE]; ALL_TAC] THEN
  ASM_CASES_TAC `s IN measure_sets (m:A measure_space)` THENL
   [MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                   `theta:A->bool`; `group_inv G (g:A)`]
                  FUNDAMENTAL_DOMAIN_LEFT_COSET) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                   `theta:A->bool`;
                   `left_coset G (group_inv G g) (theta:A->bool)`;
                   `s:A->bool`] FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "ci" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    SUBGOAL_THEN
     `~(theta INTER left_coset G g s IN measure_finite m) /\
      ~(theta INTER s IN measure_finite (m:A measure_space))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE]]]) in
 let pushforward_left_invariant = prove
 (`!G H (m:A measure_space) (f:A->B) gam theta.
     abelian_group G /\ left_invariant_measure G m /\
     group_homomorphism (G,H) f /\
     IMAGE f (group_carrier G) = group_carrier H /\
     gam subgroup_of G /\ COUNTABLE gam /\
     (!z. z IN gam ==> f z = group_id H) /\
     fundamental_domain gam (group_mul G) m theta /\
     (!x. x IN group_carrier G
          ==> ?z. z IN gam /\ group_mul G z x IN theta)
     ==> left_invariant_measure H
          (pushforward_measure f (group_carrier H) (restrict_measure m theta))`,
  INTRO_TAC "!G H m f gam theta; ab li hom onto sg cg fz fd cov" THEN
  USE_THEN "fd" (LABEL_TAC "tm" o CONJUNCT1 o
    REWRITE_RULE[fundamental_domain]) THEN
  USE_THEN "sg" (LABEL_TAC "gs" o CONJUNCT1 o REWRITE_RULE[subgroup_of]) THEN
  SUBGOAL_THEN `theta SUBSET group_carrier (G:A group)` (LABEL_TAC "tg")
  THENL
   [USE_THEN "li" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1
      (REWRITE_RULE[left_invariant_measure] th))]) THEN
    MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN theta ==> (f:A->B) x IN group_carrier H`
  (LABEL_TAC "fth") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "onto" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    USE_THEN "tg" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->B`; `group_carrier (H:B group)`;
                 `theta:A->bool`] PUSHFORWARD_RESTRICT_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "mc ms mf mv"] THEN
  USE_THEN "mc" (fun th -> REWRITE_TAC[left_invariant_measure; th]) THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?g:A. g IN group_carrier G /\ (f:A->B) g = a`
  (X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
  THENL
   [UNDISCH_TAC `(a:B) IN group_carrier H` THEN
    USE_THEN "onto" (fun th -> REWRITE_TAC[GSYM th; IN_IMAGE]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pushforward_measure (f:A->B) (group_carrier H) (restrict_measure m theta)`;
    `group_mul H ((f:A->B) g)`; `group_carrier (H:B group)`]
   PUSHFORWARD_MEASURE_EQ_SELF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SUBSET_RESTRICT] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `f:A->B`; `theta:A->bool`; `g:A`;
                 `t:B->bool`] preimage_translate) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]
  THEN
  SUBGOAL_THEN
   `!z x. z IN gam /\ x IN {x | x IN group_carrier G /\ (f:A->B) x IN t}
          ==> group_mul G z x IN {x | x IN group_carrier G /\ f x IN t}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`z:A`; `x:A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "gs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "hom" (STRIP_ASSUME_TAC o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                 `theta:A->bool`; `group_inv G (g:A)`;
                 `{x | x IN group_carrier G /\ (f:A->B) x IN t}`]
                invariant_translate_fd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; SUBSET_RESTRICT];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
 let fd_saturation_finite = prove
 (`!G gam (m:A measure_space) theta e.
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m theta /\ e IN measure_finite m
        ==> theta INTER group_setmul G gam e IN measure_finite m`,
  REPEAT GEN_TAC THEN INTRO_TAC "li sg cg fd ef" THEN
  USE_THEN "fd" (STRIP_ASSUME_TAC o REWRITE_RULE[fundamental_domain]) THEN
  USE_THEN "sg" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of]) THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `!t:A->bool. t IN measure_sets m ==> t SUBSET group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?en:num->A. (!i. en i IN gam) /\ (!z. z IN gam ==> ?i. en i = z)`
  (X_CHOOSE_THEN `en:num->A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ens")))
  THENL
   [MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `en:num->A` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (en:num->A) i IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!g x:A. g IN group_carrier G /\ x IN group_carrier G
      ==> group_mul G (group_inv G g) (group_mul G g x) = x` ASSUME_TAC THENL
   [SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. group_mul G (group_mul G ((en:num->A) i)
      (group_inv G (en j))) (en j) = en i` (LABEL_TAC "fa") THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID]; ALL_TAC] THEN
  ABBREV_TAC `nn = \n. if (en:num->A) n = group_id G then {}
     else IMAGE (group_mul G (en n)) theta INTER
          IMAGE (group_mul G (group_id G)) theta` THEN
  ABBREV_TAC `N = UNIONS {(nn:num->A->bool) n | n IN (:num)}` THEN
  SUBGOAL_THEN `measure_null m (N:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN
    X_GEN_TAC `n:num` THEN EXPAND_TAC "nn" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[MEASURE_NULL_EMPTY] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = \n. (theta DIFF N) INTER left_coset G ((en:num->A) n) e` THEN
  SUBGOAL_THEN `!n. (a:num->A->bool) n IN measure_sets m` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN GEN_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS];
      ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE; MEASURE_FINITE_IMP_SETS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `a:num->A->bool`]
    MEASURE_DISJOINTED_SETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n x:A. x IN (b:num->A->bool) n
      ==> x IN theta /\ ~(x IN N) /\
          ?y. y IN e /\ x = group_mul G (en n) y` (LABEL_TAC "bch") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN (a:num->A->bool) n` MP_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    EXPAND_TAC "a" THEN
    REWRITE_TAC[IN_INTER; IN_DIFF; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = \n. {x:A | x IN group_carrier G /\
                             group_mul G (en n) x IN (b:num->A->bool) n}` THEN
  SUBGOAL_THEN
   `!n. (c:num->A->bool) n = left_coset G (group_inv G (en n)) (b n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `group_mul G ((en:num->A) n) x` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                   GROUP_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (c:num->A->bool) n IN measure_sets m /\
       (c n IN measure_finite m <=> (b:num->A->bool) n IN measure_finite m) /\
       measure_value m (c n) = measure_value m (b n)` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`;
      `group_inv G ((en:num->A) n)`; `(b:num->A->bool) n`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `!i j. ~(i = j) ==> DISJOINT ((c:num->A->bool) i) (c j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[IN_DISJOINT; IN_ELIM_THM; NOT_EXISTS_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    ASM_CASES_TAC `(en:num->A) i = en j` THENL
     [ASM_SMT_TAC[IN_DISJOINT]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G ((en:num->A) i) x IN N` MP_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[]] THEN
    SUBGOAL_THEN `group_mul G ((en:num->A) i) (group_inv G (en j)) IN gam`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "ens"
      (X_CHOOSE_TAC `k:num` o C MATCH_MP th)) THEN
    EXPAND_TAC "N" THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN
    EXISTS_TAC `(nn:num->A->bool) k` THEN CONJ_TAC THENL
     [EXISTS_TAC `k:num` THEN REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "nn" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((en:num->A) k = group_id G)` (fun th -> REWRITE_TAC[th])
    THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((en:num->A) i = en j)` THEN REWRITE_TAC[] THEN
      REMOVE_THEN "fa" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID] THEN MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INTER; IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `group_mul G ((en:num->A) j) x` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
        ASM_SMT_TAC[]];
      EXISTS_TAC `group_mul G ((en:num->A) i) x` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL]; ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {(c:num->A->bool) n | n IN (:num)} IN measure_finite m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `e:A->bool` THEN
    ASM_SIMP_TAC[MEASURE_SETS_UNIONS_SEQ] THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[SUBSET; LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "bch" (MP_TAC o SPECL [`n:num`; `x:A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)
    THEN SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(e:A->bool) SUBSET group_carrier G` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {(b:num->A->bool) n | n IN (:num)} IN measure_finite m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `b:num->A->bool`; `c:num->A->bool`]
      MEASURE_DISJOINT_UNIONS_SEQ_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_setmul G gam e =
                UNIONS {left_coset G ((en:num->A) n) e | n IN (:num)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_setmul; UNIONS_GSPEC; EXTENSION; IN_ELIM_THM;
                LEFT_COSET_AS_IMAGE; IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `w:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:A`
        (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
      USE_THEN "ens" (X_CHOOSE_TAC `k:num` o C MATCH_MP
        (ASSUME `(z:A) IN gam`)) THEN
      EXISTS_TAC `k:num` THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))
      THEN MAP_EVERY EXISTS_TAC [`(en:num->A) k`; `y:A`] THEN
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS {(b:num->A->bool) n | n IN (:num)} UNION N` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `(en:num->A) n`;
                   `e:A->bool`] LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_FINITE_UNION THEN
    ASM_SIMP_TAC[MEASURE_NULL_IMP_FINITE];
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[UNIONS_GSPEC; SUBSET; IN_INTER; IN_UNION; IN_ELIM_THM;
                IN_DIFF; IN_UNIV; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    MESON_TAC[]]) in
 let preimage_subset_setmul = prove
 (`!G H (f:A->B) gam d D1 k.
        abelian_group G /\ group_homomorphism (G,H) f /\
        gam SUBSET group_carrier G /\ d SUBSET group_carrier G /\
        group_kernel (G,H) f SUBSET group_setmul G gam d /\
        D1 SUBSET group_carrier G /\ k SUBSET IMAGE f D1
        ==> {x | x IN group_carrier G /\ f x IN k} SUBSET
            group_setmul G gam (group_setmul G D1 d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab hom sg sd ker d1 kf" THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?y:A. y IN D1 /\ (f:A->B) x = f y` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G /\ (f:A->B) y IN group_carrier H`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (group_inv G y) (x:A) IN group_setmul G gam d`
  MP_TAC THENL
   [USE_THEN "ker" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LINV];
    ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G /\ (w:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `x:A = group_mul G y (group_mul G (group_inv G y) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `group_mul G y (w:A)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`y:A`; `w:A`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G y z = group_mul G z (y:A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]) in
 let fd_preimage_compact_finite = prove
 (`!(G:A group) (topG:A topology) (H:B group) (topH:B topology)
    (m:A measure_space) (n:B measure_space) (f:A->B) gam d th k.
        abelian_group G /\ haar_measure G topG m /\ haar_measure H topH n /\
        group_homomorphism (G,H) f /\ continuous_map (topG,topH) f /\
        open_map (topG,topH) f /\
        IMAGE f (group_carrier G) = group_carrier H /\
        gam subgroup_of G /\ COUNTABLE gam /\
        compact_in topG d /\
        group_kernel (G,H) f SUBSET group_setmul G gam d /\
        fundamental_domain gam (group_mul G) m th /\
        compact_in topH k
        ==> {x | x IN th /\ f x IN k} IN measure_finite m`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab hG hH hom cont op surj sg cg cd ker fd ck" THEN
  USE_THEN "hG" (STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure; radon_measure])
    THEN
  USE_THEN "hH" (STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure]) THEN
  SUBGOAL_THEN `topspace topG = group_carrier (G:A group) /\
                topspace topH = group_carrier (H:B group)` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN `th SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`topG:A topology`; `topH:B topology`; `f:A->B`; `k:B->bool`]
         COMPACT_IN_OPEN_MAP_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `f:A->B`; `gam:A->bool`;
                 `d:A->bool`; `D1:A->bool`; `k:B->bool`]
         preimage_subset_setmul) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[subgroup_of; COMPACT_IN_SUBSET_TOPSPACE];
    DISCH_TAC] THEN
  SUBGOAL_THEN `group_setmul G D1 d IN measure_finite (m:A measure_space)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `compact_in topG (group_setmul G D1 (d:A->bool))` MP_TAC
    THENL [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[];
           ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                 `th:A->bool`; `group_setmul G D1 (d:A->bool)`]
         fd_saturation_finite) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC `th INTER group_setmul G gam (group_setmul G D1 (d:A->bool))`
    THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `{x | x IN th /\ (f:A->B) x IN k} =
                  th INTER {x | x IN group_carrier G /\ f x IN k}`
    SUBST1_TAC THENL
     [MP_TAC(ASSUME `th SUBSET group_carrier (G:A group)`) THEN SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN CONJ_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    MATCH_MP_TAC HAAR_MEASURE_PREIMAGE_BOREL THEN
    EXISTS_TAC `topG:A topology` THEN EXISTS_TAC `topH:B topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
    MAP_EVERY MP_TAC
     [ASSUME `th SUBSET group_carrier (G:A group)`;
      ASSUME `{x | x IN group_carrier G /\ (f:A->B) x IN k} SUBSET
              group_setmul G gam (group_setmul G D1 (d:A->bool))`] THEN
    SET_TAC[]]) in
 let fd_exact_null_carrier = prove
 (`!G gam (m:A measure_space) th.
     left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
     th SUBSET group_carrier G /\
     (!x. x IN group_carrier G ==> ?z. z IN gam /\ group_mul G z x IN th) /\
     measure_null m th
     ==> measure_null m (group_carrier G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `gam SUBSET group_carrier (G:A group) /\ group_id G IN gam`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_IMAGE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `r:num->A`) THEN
  SUBGOAL_THEN `!n. (r:num->A) n IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
  EXISTS_TAC
   `UNIONS {left_coset G (group_inv G ((r:num->A) n)) th | n IN (:num)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`;
                   `group_inv G ((r:num->A) n)`; `th:A->bool`]
           LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    DISCH_THEN(fun thm -> REWRITE_TAC[measure_null; thm]) THEN
    ASM_MESON_TAC[measure_null];
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?n. z = (r:num->A) n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `left_coset G (group_inv G ((r:num->A) n)) th` THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `group_mul G ((r:num->A) n) x` THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV]]) in
  prove
   (`!(G:A group) (topG:A topology) (H:B group) (topH:B topology)
   (m:A measure_space) (n:B measure_space) (f:A->B) gam d theta.
        abelian_group G /\ abelian_group H /\
        haar_measure G topG m /\ haar_measure H topH n /\
        second_countable topG /\
        group_homomorphism (G,H) f /\ continuous_map (topG,topH) f /\
        open_map (topG,topH) f /\
        IMAGE f (group_carrier G) = group_carrier H /\
        gam subgroup_of G /\ COUNTABLE gam /\
        (!z. z IN gam ==> f z = group_id H) /\
        compact_in topG d /\
        group_kernel (G,H) f SUBSET group_setmul G gam d /\
        fundamental_domain gam (group_mul G) m theta
        ==> ?c. &0 < c /\
                !t. borel_in topH t
                    ==> {x | x IN theta /\ f x IN t} IN measure_sets m /\
                        ({x | x IN theta /\ f x IN t} IN measure_finite m <=>
                         t IN measure_finite n) /\
                        measure_value m {x | x IN theta /\ f x IN t} =
                        c * measure_value n t`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "abG abH hG hH sc hom cont op surj sg cg fz cd ker fd" THEN
  USE_THEN "hG" (STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure]) THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism]) THEN
  SUBGOAL_THEN `topspace topG = group_carrier (G:A group) /\
                topspace topH = group_carrier (H:B group) /\
                measure_carrier m = group_carrier G` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[topological_group; haar_measure;
                       left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `theta IN measure_sets m /\ theta SUBSET group_carrier (G:A
    group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                 `theta:A->bool`] FUNDAMENTAL_DOMAIN_EXACT_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `theta1:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `theta1 IN measure_sets m /\
                theta1 SUBSET group_carrier (G:A group)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC]
     THEN
  SUBGOAL_THEN `!z x. z IN gam /\ x IN group_carrier G
                      ==> (z:A) IN group_carrier G /\
                          group_mul G z x IN group_carrier G /\
                          (f:A->B) (group_mul G z x) = f x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ (f:A->B) x IN group_carrier H`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET; IN_IMAGE]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `borel_in topH (group_carrier (H:B group))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN theta1 /\ (f:A->B) x IN group_carrier H} = theta1`
  ASSUME_TAC THENL
   [MAP_EVERY MP_TAC [ASSUME `theta1 SUBSET group_carrier (G:A group)`;
                      ASSUME `IMAGE (f:A->B) (group_carrier G) = group_carrier
                        H`]
    THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->B`; `group_carrier (H:B group)`;
                 `theta1:A->bool`] PUSHFORWARD_RESTRICT_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY MP_TAC [ASSUME `theta1 SUBSET group_carrier (G:A group)`;
                      ASSUME `IMAGE (f:A->B) (group_carrier G) = group_carrier
                        H`]
    THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `m:A measure_space`; `f:A->B`;
                 `gam:A->bool`; `theta1:A->bool`]
         pushforward_left_invariant) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m' = pushforward_measure (f:A->B) (group_carrier H)
                     (restrict_measure m theta1)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:B group`; `topH:B topology`; `n:B measure_space`;
                 `m':B measure_space`] LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE)
                   THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_OPEN_MAP_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`f:A->B`; `topG:A topology`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
      SUBGOAL_THEN `{x | x IN theta1 /\ (f:A->B) x IN s} =
                    theta1 INTER {x | x IN group_carrier G /\ f x IN s}`
      SUBST1_TAC THENL
       [MP_TAC(ASSUME `theta1 SUBSET group_carrier (G:A group)`) THEN
        SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAAR_MEASURE_PREIMAGE_BOREL THEN
      MAP_EVERY EXISTS_TAC [`topG:A topology`; `topH:B topology`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `k:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
      MATCH_MP_TAC fd_preimage_compact_finite THEN
      MAP_EVERY EXISTS_TAC [`G:A group`; `topG:A topology`; `H:B group`;
                            `topH:B topology`; `n:B measure_space`;
                            `gam:A->bool`; `d:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "cm"))) THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_LE] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `measure_null m (theta1:A->bool)` ASSUME_TAC THENL
     [USE_THEN "cm" (MP_TAC o SPEC `group_carrier (H:B group)`) THEN
      ASM_SIMP_TAC[SUBSET_REFL; REAL_MUL_LZERO; measure_null];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                   `theta1:A->bool`] fd_exact_null_carrier) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `t SUBSET group_carrier (H:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN group_carrier G /\ (f:A->B) x IN t} IN measure_sets m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PREIMAGE_BOREL THEN
    MAP_EVERY EXISTS_TAC [`topG:A topology`; `topH:B topology`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN theta /\ (f:A->B) x IN t} =
    theta INTER {x | x IN group_carrier G /\ f x IN t} /\
    {x | x IN theta1 /\ (f:A->B) x IN t} =
    theta1 INTER {x | x IN group_carrier G /\ f x IN t}`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY MP_TAC [ASSUME `theta SUBSET group_carrier (G:A group)`;
                      ASSUME `theta1 SUBSET group_carrier (G:A group)`] THEN
    SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `gam:A->bool`; `m:A measure_space`;
                 `theta:A->bool`; `theta1:A->bool`;
                 `{x | x IN group_carrier G /\ (f:A->B) x IN t}`]
         FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  REMOVE_THEN "cm" (MP_TAC o SPEC `t:B->bool`) THEN
  ASM_SIMP_TAC[MEASURE_SETS_INTER]);;
