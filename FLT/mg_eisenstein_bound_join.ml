(* ========================================================================= *)
(* THE BOUND FOR THE EISENSTEIN PART OF THE RATIONAL CLASSES OF J_0(p)       *)
(* MODULO q^m, FROM THE COUNT IN COCYCLES.                                   *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, p a prime other than 2,   *)
(* 3, 5, 7, 13 and J = jzero k h p. The file proves the theorem              *)
(* MG_EISENSTEIN_BOUND_JOIN:                                                 *)
(* there are a prime q dividing the order of the cuspidal class, a finite    *)
(* set S0 of primes and a bound such that for every m the rational classes   *)
(* in the Eisenstein part modulo q^m (some number of operators T_s -         *)
(* eisenstein_system p s, s a prime outside S0, always carries them to a     *)
(* q^m-th power of a rational class) fall into at most that many classes     *)
(* modulo the q^m-th powers of rational classes.                             *)
(*                                                                           *)
(* The proof. q is a prime factor of the order of the cuspidal class, which  *)
(* is not 1 and divides p - 1; S0 = {p,q}. Fix a place over p and one over   *)
(* q. Write W for the Eisenstein part of J[q^m], W+ for its partner under    *)
(* the Weil pairing, "good" for the classes that are infinitely q-divisible  *)
(* among the classes fixed by the inertia group at p, and K0 for the group   *)
(* of the displacements of the inertia group at q. The count in cocycles on  *)
(* W and on W+ gives finite sets of pairs that represent all pairs modulo    *)
(* coboundaries, with |rep W| |good in W| <= |H^0(W)| |W meet K0| and the    *)
(* same for W+; with |W| <= |good in W| |good in W+|, |W meet K0| |W+ meet   *)
(* K0| <= |J[q]| |W| and H^0 inside J[p^2 - 1] this bounds |rep W| by        *)
(* |J[q]| |J[p^2 - 1]|^2. A good rational class in the Eisenstein part       *)
(* modulo q^m has a Kummer pair (the coboundary of a q^m-th root z of a      *)
(* class congruent to it); two such classes whose pairs have the same        *)
(* representative differ by a q^m-th power of a rational class (the quotient *)
(* of the roots, corrected by an element of W, is rational). The good        *)
(* classes have finite index among the rational classes.                     *)
(*                                                                           *)
(* Numeral priority: num, pinned after the needs lines; the interface is     *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_eisenstein_bound_join_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_pair.ml";;
type_invention_error := false;;
needs "FLT/mg_x0good_size.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_part.ml";;
type_invention_error := false;;
needs "FLT/mg_rb_jzero.ml";;
type_invention_error := false;;
needs "FLT/modcurve_specialization.ml";;
type_invention_error := false;;
needs "FLT/mg_x0good_rational.ml";;
type_invention_error := false;;
needs "FLT/mg_x0good_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_x0good_group.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_base.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_count.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_main.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_dual.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_at_q_size.ml";;
type_invention_error := false;;
needs "FLT/mg_x0cusp_class_genus.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeqcoeffap.ml";;

let mg_eisenstein_bound_join_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* The displacement x |-> f x / x of an endomorphism of an abelian group is  *)
(* an endomorphism.                                                          *)

let GROUP_HOMOMORPHISM_DISPLACEMENT = prove
 (`!(G:A group) f.
        abelian_group G /\ group_homomorphism (G,G) f
        ==> group_homomorphism (G,G) (\x. group_div G (f x) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
  ASM_REWRITE_TAC[ETA_AX; ABELIAN_GROUP_HOMOMORPHISM_INVERSION]);;

let ABELIAN_GROUP_DIV_DIV_DIV = prove
 (`!G a b c d:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G
        ==> group_div G (group_div G a b) (group_div G c d) =
            group_mul G (group_div G a c) (group_div G d b)`,
  SIMP_TAC[ABELIAN_GROUP_DIV_DIV]);;

let ABELIAN_GROUP_DIV_RCANCEL_DIV = prove
 (`!G a b c:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G
        ==> group_div G (group_div G a c) (group_div G b c) =
            group_div G a b`,
  SIMP_TAC[ABELIAN_GROUP_DIV_DIV_DIV; GROUP_DIV_REFL; GROUP_MUL_RID;
           GROUP_DIV]);;

let ABELIAN_GROUP_DIV_EQ_DIV_OF_DIV = prove
 (`!G a b c d e:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\
        e IN group_carrier G /\
        group_div G a e = c /\ group_div G b e = d
        ==> group_div G a b = group_div G c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`; `e:A`; `c:A`] ABELIAN_GROUP_DIV_EQ) THEN
  MP_TAC(ISPECL [`G:A group`; `b:A`; `e:A`; `d:A`] ABELIAN_GROUP_DIV_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC ABELIAN_GROUP_DIV_LCANCEL THEN ASM_REWRITE_TAC[]);;

(* Representatives: a relation from a set to a finite index set that is      *)
(* total on the set gives at most as many representatives as indices.        *)

let FINITE_REPRESENTATIVES_OF_RELATION = prove
 (`!(ec:B->bool) (idx:C->bool) rel good.
        FINITE idx /\
        (!x. x IN ec ==> ?i. i IN idx /\ rel x i) /\
        (!x x' i. x IN ec /\ x' IN ec /\ rel x i /\ rel x' i ==> good x x')
        ==> ?rs. FINITE rs /\ CARD rs <= CARD idx /\ rs SUBSET ec /\
                 !x. x IN ec ==> ?r. r IN rs /\ good x r`,
  REPEAT GEN_TAC THEN INTRO_TAC "fin tot gd" THEN
  EXISTS_TAC
   `IMAGE (\i:C. @x:B. x IN ec /\ rel x i)
          {i | i IN idx /\ ?x. x IN ec /\ rel x i}` THEN
  SUBGOAL_THEN `FINITE {i:C | i IN idx /\ ?x:B. x IN ec /\ rel x i}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:C. (?x:B. x IN ec /\ rel x i)
          ==> (@x. x IN ec /\ rel x i) IN ec /\
              rel (@x. x IN ec /\ rel x i) i`
  (LABEL_TAC "sel") THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    TRANS_TAC LE_TRANS
     `CARD {i:C | i IN idx /\ ?x:B. x IN ec /\ rel x i}` THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:C` THEN STRIP_TAC THEN
    REMOVE_THEN "sel" (MP_TAC o SPEC `i:C`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "tot" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:C` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "sel" (MP_TAC o SPEC `i:C`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC `@x':B. x' IN ec /\ rel x' (i:C)` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `i:C` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      USE_THEN "gd" MATCH_MP_TAC THEN EXISTS_TAC `i:C` THEN
      ASM_REWRITE_TAC[]]]);;

(* The arithmetic of the count on a pair of modules.                         *)

let PAIR_COUNT_ARITH = prove
 (`!a1 a2 t1 t2 h1 h2 u1 u2 w cq b0.
        a1 * t1 <= h1 * u1 /\ a2 * t2 <= h2 * u2 /\ w <= t1 * t2 /\
        u1 * u2 <= cq * w /\ h1 <= b0 /\ h2 <= b0 /\ 1 <= a2 /\ 1 <= w
        ==> a1 <= cq * b0 * b0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `a1 * a2:num` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t1 * t2 = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `1 <= w` THEN UNDISCH_TAC `w <= t1 * t2` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a1 * a2) * (t1 * t2) <= (cq * b0 * b0) * (t1 * t2)`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[LE_MULT_RCANCEL]] THEN
  TRANS_TAC LE_TRANS `(h1 * u1) * (h2 * u2):num` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(a1 * a2) * (t1 * t2) = (a1 * t1) * (a2 * t2):num`
    SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `(b0 * b0) * (cq * w):num` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(h1 * u1) * (h2 * u2) = (h1 * h2) * (u1 * u2):num`
    SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `(cq * b0 * b0) * (t1 * t2) = (b0 * b0) * (cq * (t1 * t2)):num`
    SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]]);;

(* ========================================================================= *)
(* Two rules for the pairs of the count in cocycles.                         *)
(* ========================================================================= *)

(* The cocycle of a pair has its values in the module.                       *)

let SELMER_PAIR_COCYCLE_VALUE = prove
 (`!(G:K group) ip dp (U:B group) act t L z0 a.
        z0 IN selmer_pair_cocycles G (ip,dp) U act t L /\
        a IN group_carrier G
        ==> FST z0 a IN group_carrier U`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[selmer_pair_cocycles; group_action_cocycles; IN_ELIM_THM;
              PRODUCT_GROUP; cartesian_product] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FST] THEN ASM_SIMP_TAC[]);;

(* Two pairs that differ by a coboundary: the cocycles differ by the         *)
(* coboundary of an element of the module.                                   *)

let SELMER_PAIR_DIV_COBOUNDARY = prove
 (`!(G:K group) (U:B group) act t c x c0 x0.
        group_div (prod_group (product_group (group_carrier G) (\a. U)) U)
                  (c,x) (c0,x0) IN selmer_pair_coboundaries G U act t
        ==> ?s. s IN group_carrier U /\
                !a. a IN group_carrier G
                    ==> group_div U (c a) (c0 a) = group_div U (act a s) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[selmer_pair_coboundaries; IN_ELIM_THM] THEN
  REWRITE_TAC[group_div; PROD_GROUP; PRODUCT_GROUP; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `w:B`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o CONJUNCT1)))) THEN
  EXISTS_TAC `s:B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `a:K`) THEN
  ASM_REWRITE_TAC[group_action_coboundary; RESTRICTION; group_div]);;

(* ========================================================================= *)
(* The Kummer map into cocycles modulo coboundaries is one to one modulo     *)
(* n-th powers.                                                              *)
(* ========================================================================= *)

(* Two roots z, z' whose coboundaries agree up to the coboundaries of s1, s2 *)
(* killed by n and a common cocycle c0: the quotient (z / z') / (s1 / s2) is *)
(* fixed, and its n-th power is z^n / z'^n.                                  *)

let KUMMER_ROOT_QUOTIENT = prove
 (`!(G:K group) (J:B group) act n z z' c0 s1 s2.
        abelian_group J /\
        (!a. a IN group_carrier G ==> group_homomorphism (J,J) (act a)) /\
        z IN group_carrier J /\ z' IN group_carrier J /\
        s1 IN group_carrier J /\ s2 IN group_carrier J /\
        (!a. a IN group_carrier G ==> c0 a IN group_carrier J) /\
        group_pow J s1 n = group_id J /\ group_pow J s2 n = group_id J /\
        (!a. a IN group_carrier G
             ==> group_div J (group_div J (act a z) z) (c0 a) =
                 group_div J (act a s1) s1) /\
        (!a. a IN group_carrier G
             ==> group_div J (group_div J (act a z') z') (c0 a) =
                 group_div J (act a s2) s2)
        ==> ?v. v IN group_carrier J /\
                (!a. a IN group_carrier G ==> act a v = v) /\
                group_pow J v n =
                group_div J (group_pow J z n) (group_pow J z' n)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab hom z z' s1 s2 c0 p1 p2 e1 e2" THEN
  EXISTS_TAC `group_div J (group_div J z z') (group_div J s1 s2):B` THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_homomorphism (J,J) ((act:K->B->B) a)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:B. x IN group_carrier J ==> (act:K->B->B) a x IN group_carrier J`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (J,J) ((act:K->B->B) a)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`J:B group`; `(act:K->B->B) a`]
      GROUP_HOMOMORPHISM_DISPLACEMENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`J:B group`;
      `(act:K->B->B) a
         (group_div J (group_div J z z') (group_div J s1 s2))`;
      `group_div J (group_div J z z') (group_div J s1 s2):B`]
     GROUP_DIV_EQ_ID) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_div J (group_div J ((act:K->B->B) a z) z)
                  (group_div J (act a z') z') =
      group_div J (group_div J (act a s1) s1)
                  (group_div J (act a s2) s2)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ABELIAN_GROUP_DIV_EQ_DIV_OF_DIV THEN
      EXISTS_TAC `(c0:K->B) a` THEN ASM_SIMP_TAC[GROUP_DIV];
      MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[GROUP_DIV]];
    MP_TAC(ISPECL [`J:B group`; `n:num`]
      ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL; GROUP_ID] THEN
    REWRITE_TAC[group_div; GROUP_INV_ID] THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW]]);;

(* Two classes xb, xb' with Kummer pairs that have one representative        *)
(* modulo coboundaries differ by an n-th power of a fixed class.             *)

let KUMMER_CLASSES_CONGRUENT = prove
 (`!(G:K group) (J:B group) act n xb xb' y y' z z' w1 w1' c0 s1 s2.
        abelian_group J /\
        (!a. a IN group_carrier G ==> group_homomorphism (J,J) (act a)) /\
        xb IN group_carrier J /\ xb' IN group_carrier J /\
        y IN group_carrier J /\ y' IN group_carrier J /\
        z IN group_carrier J /\ z' IN group_carrier J /\
        w1 IN group_carrier J /\ w1' IN group_carrier J /\
        s1 IN group_carrier J /\ s2 IN group_carrier J /\
        (!a. a IN group_carrier G ==> c0 a IN group_carrier J) /\
        (!a. a IN group_carrier G ==> act a w1 = w1) /\
        (!a. a IN group_carrier G ==> act a w1' = w1') /\
        group_div J xb y = group_pow J w1 n /\
        group_div J xb' y' = group_pow J w1' n /\
        group_pow J z n = y /\ group_pow J z' n = y' /\
        group_pow J s1 n = group_id J /\ group_pow J s2 n = group_id J /\
        (!a. a IN group_carrier G
             ==> group_div J (group_div J (act a z) z) (c0 a) =
                 group_div J (act a s1) s1) /\
        (!a. a IN group_carrier G
             ==> group_div J (group_div J (act a z') z') (c0 a) =
                 group_div J (act a s2) s2)
        ==> ?w. w IN group_carrier J /\
                (!a. a IN group_carrier G ==> act a w = w) /\
                group_div J xb xb' = group_pow J w n`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "ab hom xb xb' y y' z z' w1 w1' s1 s2 c0 f1 f2 d1 d2 r1 r2 p1 p2 e1 e2" THEN
  MP_TAC(ISPECL
   [`G:K group`; `J:B group`; `act:K->B->B`; `n:num`; `z:B`; `z':B`;
    `c0:K->B`; `s1:B`; `s2:B`] KUMMER_ROOT_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `group_mul J v (group_div J w1 w1'):B` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_DIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN
      ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th)) THEN
    ASM_SIMP_TAC[GROUP_DIV];
    MP_TAC(ISPECL [`J:B group`; `xb:B`; `y:B`; `group_pow J (w1:B) n`]
      ABELIAN_GROUP_DIV_EQ) THEN
    MP_TAC(ISPECL [`J:B group`; `xb':B`; `y':B`; `group_pow J (w1':B) n`]
      ABELIAN_GROUP_DIV_EQ) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`J:B group`; `n:num`]
      ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_DIV;
                 ABELIAN_GROUP_MUL_DIV_DIV; GROUP_POW]]);;

(* The bound: finitely many representatives modulo n-th powers of fixed      *)
(* classes for a subgroup ec, when the subgroup gd of finite index gives     *)
(* Kummer pairs that a finite set rp represents.                             *)

let KUMMER_BOUND_CORE = prove
 (`!(G:K group) (J:B group) act n ec gd we R0 (rp:((K->B)#B)->bool) bd.
        abelian_group J /\
        (!a. a IN group_carrier G ==> group_homomorphism (J,J) (act a)) /\
        ec subgroup_of J /\ gd subgroup_of J /\ we subgroup_of J /\
        (!x. x IN we ==> group_pow J x n = group_id J) /\
        FINITE R0 /\ R0 SUBSET group_carrier J /\
        (!x. x IN ec ==> ?r. r IN R0 /\ group_div J x r IN gd) /\
        FINITE rp /\ CARD R0 * CARD rp <= bd /\
        (!z0 a. z0 IN rp /\ a IN group_carrier G
                ==> FST z0 a IN group_carrier J) /\
        (!x. x IN ec /\ x IN gd
             ==> ?y z w z0 s.
                   y IN group_carrier J /\ w IN group_carrier J /\
                   (!a. a IN group_carrier G ==> act a w = w) /\
                   group_div J x y = group_pow J w n /\
                   z IN group_carrier J /\ group_pow J z n = y /\
                   z0 IN rp /\ s IN we /\
                   !a. a IN group_carrier G
                       ==> group_div J (group_div J (act a z) z)
                                       (FST z0 a) =
                           group_div J (act a s) s)
        ==> ?rs. FINITE rs /\ CARD rs <= bd /\ rs SUBSET ec /\
                 !x. x IN ec
                     ==> ?r w. r IN rs /\ w IN group_carrier J /\
                               (!a. a IN group_carrier G ==> act a w = w) /\
                               group_div J x r = group_pow J w n`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab hom ecs gds wes wek r0f r0s r0i rpf bdle rpc kum" THEN
  USE_THEN "ecs" (fun th -> LABEL_TAC "ecj"
   (REWRITE_RULE[SUBSET] (MATCH_MP SUBGROUP_OF_IMP_SUBSET th))) THEN
  USE_THEN "wes" (fun th -> LABEL_TAC "wej"
   (REWRITE_RULE[SUBSET] (MATCH_MP SUBGROUP_OF_IMP_SUBSET th))) THEN
  USE_THEN "r0s" (LABEL_TAC "r0j" o REWRITE_RULE[SUBSET]) THEN
  ABBREV_TAC `bs = \r:B. @b:B. b IN ec /\ group_div J b r IN gd` THEN
  SUBGOAL_THEN
   `!x r:B. x IN ec /\ group_div J x r IN gd
            ==> (bs r:B) IN ec /\ group_div J (bs r) r IN gd`
  (LABEL_TAC "bsp") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "bs" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec:B->bool`; `(R0:B->bool) CROSS (rp:((K->B)#B)->bool)`;
    `\(x:B) (i:B#((K->B)#B)).
        SND i IN rp /\ group_div J x (FST i) IN gd /\
        ?y z w s.
           y IN group_carrier J /\ w IN group_carrier J /\
           (!a. a IN group_carrier G ==> (act:K->B->B) a w = w) /\
           group_div J (group_div J x (bs (FST i))) y = group_pow J w n /\
           z IN group_carrier J /\ group_pow J z n = y /\ s IN we /\
           !a. a IN group_carrier G
               ==> group_div J (group_div J (act a z) z) (FST (SND i) a) =
                   group_div J (act a s) s`;
    `\(x:B) (x':B).
        ?w. w IN group_carrier J /\
            (!a. a IN group_carrier G ==> (act:K->B->B) a w = w) /\
            group_div J x x' = group_pow J w n`]
   FINITE_REPRESENTATIVES_OF_RELATION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "r0i" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
      USE_THEN "bsp" (MP_TAC o SPECL [`x:B`; `r:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `group_div J x (bs (r:B)) IN ec /\
        group_div J x (bs r) IN (gd:B->bool)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN
           `group_div J x (bs (r:B)) =
            group_div J (group_div J x r) (group_div J (bs r) r):B`
          SUBST1_TAC THENL
           [CONV_TAC SYM_CONV THEN
            MATCH_MP_TAC ABELIAN_GROUP_DIV_RCANCEL_DIV THEN
            ASM_SIMP_TAC[];
            MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]]];
        ALL_TAC] THEN
      USE_THEN "kum" (MP_TAC o SPEC `group_div J x (bs (r:B)):B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
       (X_CHOOSE_THEN `w:B` (X_CHOOSE_THEN `z0:(K->B)#B`
         (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC))))) THEN
      EXISTS_TAC `(r:B),(z0:(K->B)#B)` THEN
      ASM_REWRITE_TAC[IN_CROSS; FST; SND] THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `z:B`; `w:B`; `s:B`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:B`; `x':B`; `i:B#((K->B)#B)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xe")
       (CONJUNCTS_THEN2 (LABEL_TAC "xe'") (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 (LABEL_TAC "irp") (CONJUNCTS_THEN2
          (LABEL_TAC "g1")
          (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
            (X_CHOOSE_THEN `w1:B` (X_CHOOSE_THEN `s1:B`
              STRIP_ASSUME_TAC))))))
        (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
          (LABEL_TAC "g2")
          (X_CHOOSE_THEN `y':B` (X_CHOOSE_THEN `z':B`
            (X_CHOOSE_THEN `w1':B` (X_CHOOSE_THEN `s2:B`
              STRIP_ASSUME_TAC))))))))) THEN
      USE_THEN "bsp"
       (MP_TAC o SPECL [`x:B`; `FST(i:B#((K->B)#B))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL
       [`G:K group`; `J:B group`; `act:K->B->B`; `n:num`;
        `group_div J x (bs (FST (i:B#((K->B)#B)))):B`;
        `group_div J x' (bs (FST (i:B#((K->B)#B)))):B`;
        `y:B`; `y':B`; `z:B`; `z':B`; `w1:B`; `w1':B`;
        `FST(SND(i:B#((K->B)#B)))`; `s1:B`; `s2:B`]
       KUMMER_CLASSES_CONGRUENT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC ABELIAN_GROUP_DIV_RCANCEL_DIV THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep"))))) THEN
  EXISTS_TAC `rs:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [TRANS_TAC LE_TRANS
     `CARD((R0:B->bool) CROSS (rp:((K->B)#B)->bool))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CARD_CROSS];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]]);;

(* ========================================================================= *)
(* The bound for J_0(p).                                                     *)
(* ========================================================================= *)

let CUSPIDAL_CLASS_IN_JZERO = prove
 (`!(k:A ring) (h:real->A) n.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\ ~(n = 0)
        ==> cuspidal_class k h n IN group_carrier (jzero k h n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`]
    CUSPIDAL_DIVISOR_DEGREE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[jzero; CUSPIDAL_CLASS; CURVE_PIC0; IN_ELIM_THM] THEN
  EXISTS_TAC `cuspidal_divisor (k:A ring) h n` THEN ASM_REWRITE_TAC[]);;

let JZERO_CYCLOTOMIC_CHAIN_SUBGROUP = prove
 (`!(k:A ring) (h:real->A) p q n wc u.
        jzero_cyclotomic_chain k h p q n wc u ==> u subgroup_of jzero k h p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jzero_cyclotomic_chain] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (SUBST1_TAC o SYM) (CONJUNCTS_THEN2 (MP_TAC o SPEC `n:num`)
     (K ALL_TAC)))) THEN
  REWRITE_TAC[LE_REFL] THEN SIMP_TAC[]);;

(* The classes of H^0 lie in J[p^2 - 1].                                     *)

let r2j_jb_tm =
 `CARD {x | x IN group_carrier (jzero (k:A ring) h p) /\
            group_pow (jzero k h p) x (p EXP 2 - 1) =
            group_id (jzero k h p)}`;;
let r2j_h0_tac lab lab' unf =
  USE_THEN lab (fun th ->
    SUBGOAL_THEN
     (mk_binop `(<=):num->num->bool` (lhand(rand(concl th))) r2j_jb_tm)
     (LABEL_TAC lab')) THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; selmer_pair_invariants; IN_ELIM_THM; IN_INTER;
                unf] THEN
    X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SPECL
     [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`;
      `mp:A->bool`] X0GOOD_RATIONAL) THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[IN_JZERO_RATIONAL_CLASSES];
    ALL_TAC];;

(* The bound: the statement from which ST3_BQ_COVERING                       *)
(* (FLT/mg_step_three_bridge.ml) starts.                                     *)

let MG_EISENSTEIN_BOUND_JOIN = prove
 (`!(k:A ring) (h:real->A) p.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p /\
    ~(p = 2) /\ ~(p = 3) /\ ~(p = 5) /\ ~(p = 7) /\ ~(p = 13)
    ==> ?q S0 bd.
          prime q /\
          q divides
          group_element_order (jzero k h p) (cuspidal_class k h p) /\
          FINITE S0 /\
          !m. ?rs. FINITE rs /\ CARD rs <= bd /\
                   (!r. r IN rs
                        ==> r IN group_carrier (jzero k h p) /\
                            (!a. a IN group_carrier
                                   (galois_group(subfield_generated k {},k) I)
                                 ==> mg_jzero_act k a r = r)) /\
                   !x. x IN group_carrier (jzero k h p) /\
                       (!a. a IN group_carrier
                              (galois_group(subfield_generated k {},k) I)
                            ==> mg_jzero_act k a x = x) /\
                       (?d. !l. ALL (\s. prime s /\ ~(s IN S0)) l /\
                                LENGTH l = d
                                ==> ?w. w IN group_carrier (jzero k h p) /\
                                        (!a. a IN group_carrier
                                               (galois_group
                                                 (subfield_generated k {},k)
                                                 I)
                                             ==> mg_jzero_act k a w = w) /\
                                        ITLIST
                                         (\s y. hecke_module_bar k h p
                                                 (ring_sub hecke_alg
                                                   (hecke_gen s)
                                                   (ring_of_int hecke_alg
                                                     (eisenstein_system p s)))
                                                 y) l x =
                                        group_pow (jzero k h p) w (q EXP m))
                       ==> ?r w. r IN rs /\
                                 w IN group_carrier (jzero k h p) /\
                                 (!a. a IN group_carrier
                                        (galois_group
                                          (subfield_generated k {},k) I)
                                      ==> mg_jzero_act k a w = w) /\
                                 group_div (jzero k h p) x r =
                                 group_pow (jzero k h p) w (q EXP m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (jzero (k:A ring) h p)` ASSUME_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> group_homomorphism (jzero k h p,jzero k h p)
                               (mg_jzero_act (k:A ring) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[mg_jzero_act] THEN
    MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`]
    CUSPIDAL_CLASS_NE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`]
    CUSPIDAL_CLASS_IN_JZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`jzero (k:A ring) h p`; `cuspidal_class (k:A ring) h p`]
    GROUP_ELEMENT_ORDER_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    ADD_ORDER_OF_CUSPIDAL_CLASS_DVD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `q divides p - 1` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q:num = p)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MP_TAC(ASSUME `2 <= p`) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_LIES_OVER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vp:A->bool` (X_CHOOSE_TAC `mp:A->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] VALUATION_LIES_OVER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vq:A->bool` (X_CHOOSE_TAC `mq:A->bool`)) THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`;
                `mp:A->bool`] X0GOOD_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "idx")))) THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`;
                `mp:A->bool`] X0GOOD_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `FINITE {x | x IN group_carrier (jzero (k:A ring) h p) /\
                group_pow (jzero k h p) x (p EXP 2 - 1) =
                group_id (jzero k h p)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 * 2 <= p * p` MP_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXP_2] THEN ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `q:num` THEN EXISTS_TAC `{p:num,q}` THEN
  EXISTS_TAC
   `CARD(R0:mg_jzero_class->bool) *
    (CARD {x | x IN group_carrier (jzero (k:A ring) h p) /\
               group_pow (jzero k h p) x q = group_id (jzero k h p)} *
     CARD {x | x IN group_carrier (jzero (k:A ring) h p) /\
               group_pow (jzero k h p) x (p EXP 2 - 1) =
               group_id (jzero k h p)} *
     CARD {x | x IN group_carrier (jzero (k:A ring) h p) /\
               group_pow (jzero k h p) x (p EXP 2 - 1) =
               group_id (jzero k h p)})` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN X_GEN_TAC `m:num` THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
    JZERO_EISENSTEIN_PART_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN
   `wc1:num->mg_jzero_class->bool` (LABEL_TAC "ch1"))) THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
    JZERO_EISENSTEIN_DUAL_PART_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n2:num` (X_CHOOSE_THEN
   `wc2:num->mg_jzero_class->bool` (LABEL_TAC "ch2"))) THEN
  USE_THEN "ch1" (ASSUME_TAC o MATCH_MP JZERO_CYCLOTOMIC_CHAIN_SUBGROUP) THEN
  USE_THEN "ch2" (ASSUME_TAC o MATCH_MP JZERO_CYCLOTOMIC_CHAIN_SUBGROUP) THEN
  MP_TAC(SPECL
   [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`;
    `vq:A->bool`; `mq:A->bool`; `m:num`; `n1:num`;
    `wc1:num->mg_jzero_class->bool`;
    `jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m)`]
   JZERO_CYCLOTOMIC_CHAIN_COUNT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [SIMP_TAC[IN_JZERO_EISENSTEIN_PART]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rp1:((A->A)->mg_jzero_class)#mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "rps") (CONJUNCTS_THEN2
       (LABEL_TAC "le1") (LABEL_TAC "rep")))))) THEN
  MP_TAC(SPECL
   [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`;
    `vq:A->bool`; `mq:A->bool`; `m:num`; `n2:num`;
    `wc2:num->mg_jzero_class->bool`;
    `jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m)`]
   JZERO_CYCLOTOMIC_CHAIN_COUNT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [SIMP_TAC[IN_JZERO_EISENSTEIN_DUAL_PART]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rp2:((A->A)->mg_jzero_class)#mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
       (LABEL_TAC "le2") (K ALL_TAC)))))) THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`;
                `mp:A->bool`; `m:num`] X0GOOD_SIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gs") THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vq:A->bool`;
                `mq:A->bool`; `m:num`] JZERO_EISENSTEIN_SIZE_AT_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sq") THEN
  r2j_h0_tac "le1" "h1" IN_JZERO_EISENSTEIN_PART THEN
   r2j_h0_tac "le2" "h2" IN_JZERO_EISENSTEIN_DUAL_PART THEN
  SUBGOAL_THEN
   `1 <= CARD(rp2:((A->A)->mg_jzero_class)#mg_jzero_class->bool)`
  (LABEL_TAC "a2") THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
    ASM_SIMP_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `1 <= CARD(jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m))`
  (LABEL_TAC "w1") THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
    SUBGOAL_THEN
     `FINITE(jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{y | y IN group_carrier (jzero (k:A ring) h p) /\
             group_pow (jzero k h p) y (q EXP m) =
             group_id (jzero k h p)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC JZERO_TORSION_FINITE THEN
        ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_JZERO_EISENSTEIN_PART] THEN
        SIMP_TAC[]];
      ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id (jzero (k:A ring) h p)` THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "le1" (fun l1 -> USE_THEN "le2" (fun l2 ->
   USE_THEN "gs" (fun gs -> USE_THEN "sq" (fun sq ->
    USE_THEN "h1" (fun h1 -> USE_THEN "h2" (fun h2 ->
     USE_THEN "a2" (fun a2 -> USE_THEN "w1" (fun w1 ->
      ASSUME_TAC(MATCH_MP PAIR_COUNT_ARITH
       (end_itlist CONJ [l1;l2;gs;sq;h1;h2;a2;w1])))))))))) THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated (k:A ring) {},k) I`;
    `jzero (k:A ring) h p`; `mg_jzero_act (k:A ring)`; `q EXP m`;
    `jzero_eisenstein_classes (k:A ring) h p {p,q} (q EXP m)`;
    `jzero_inertia_divisible (k:A ring) h p (vp,mp) q`;
    `jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m)`;
    `R0:mg_jzero_class->bool`;
    `rp1:((A->A)->mg_jzero_class)#mg_jzero_class->bool`;
    `CARD(R0:mg_jzero_class->bool) *
     (CARD {x | x IN group_carrier (jzero (k:A ring) h p) /\
                group_pow (jzero k h p) x q = group_id (jzero k h p)} *
      CARD {x | x IN group_carrier (jzero (k:A ring) h p) /\
                group_pow (jzero k h p) x (p EXP 2 - 1) =
                group_id (jzero k h p)} *
      CARD {x | x IN group_carrier (jzero (k:A ring) h p) /\
                group_pow (jzero k h p) x (p EXP 2 - 1) =
                group_id (jzero k h p)})`]
   KUMMER_BOUND_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC JZERO_EISENSTEIN_CLASSES_SUBGROUP THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_JZERO_EISENSTEIN_PART];
      X_GEN_TAC `x:mg_jzero_class` THEN
      REWRITE_TAC[IN_JZERO_EISENSTEIN_CLASSES] THEN STRIP_TAC THEN
      USE_THEN "idx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC
       [`z0:((A->A)->mg_jzero_class)#mg_jzero_class`; `a:A->A`] THEN
      STRIP_TAC THEN
      USE_THEN "rps" (MP_TAC o
        SPEC `z0:((A->A)->mg_jzero_class)#mg_jzero_class` o
        REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] SELMER_PAIR_COCYCLE_VALUE)) THEN
      DISCH_THEN(MP_TAC o SPEC `a:A->A`) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   IN_JZERO_EISENSTEIN_PART] THEN
      SIMP_TAC[];
      X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`;
        `mp:A->bool`; `vq:A->bool`; `mq:A->bool`; `m:num`;
        `x:mg_jzero_class`] JZERO_EISENSTEIN_KUMMER_PAIR) THEN
      ASM_REWRITE_TAC[IN_JZERO_RATIONAL_CLASSES] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:mg_jzero_class` (X_CHOOSE_THEN
       `z:mg_jzero_class` (X_CHOOSE_THEN `t:mg_jzero_class`
        (X_CHOOSE_THEN `w:mg_jzero_class` STRIP_ASSUME_TAC)))) THEN
      USE_THEN "rep" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      DISCH_THEN(X_CHOOSE_THEN `c0:(A->A)->mg_jzero_class`
       (X_CHOOSE_THEN `x0:mg_jzero_class` (CONJUNCTS_THEN2 ASSUME_TAC
         (MP_TAC o REWRITE_RULE[GROUP_DIV_SUBGROUP_GENERATED] o
          MATCH_MP SELMER_PAIR_DIV_COBOUNDARY)))) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   group_action_coboundary; RESTRICTION] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:mg_jzero_class` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`y:mg_jzero_class`; `z:mg_jzero_class`; `w:mg_jzero_class`;
        `(c0:(A->A)->mg_jzero_class),(x0:mg_jzero_class)`;
        `s:mg_jzero_class`] THEN
      ASM_REWRITE_TAC[FST]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rse") (LABEL_TAC "fin"))))) THEN
  EXISTS_TAC `rs:mg_jzero_class->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `r:mg_jzero_class` THEN DISCH_TAC THEN
    USE_THEN "rse" (MP_TAC o SPEC `r:mg_jzero_class` o
      REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_JZERO_EISENSTEIN_CLASSES;
                    IN_JZERO_RATIONAL_CLASSES] THEN
    SIMP_TAC[];
    X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN
    USE_THEN "fin" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_JZERO_EISENSTEIN_CLASSES; IN_JZERO_RATIONAL_CLASSES] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:num` THEN
    ASM_REWRITE_TAC[GSYM CONJ_ASSOC]]);;

the_interface := mg_eisenstein_bound_join_saved_interface;;
type_invention_error := mg_eisenstein_bound_join_saved_tie;;
