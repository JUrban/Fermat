(* ========================================================================= *)
(* H^1 of the congruence subgroups Gamma_H(N) with coefficients in a module  *)
(* of GL2(Z/m) over a field of characteristic 2: right exactness at a system *)
(* of Hecke eigenvalues, where no auxiliary prime "not 1 modulo p" exists.   *)
(*                                                                           *)
(* MG_S_QUOT2: let k be a field of characteristic 2 and                      *)
(* 0 -> v1 -> v2 -> v3 -> 0 an exact sequence of finite dimensional          *)
(* k-modules with an action of GL2(Z/m), m prime to N, such that -1 acts     *)
(* trivially on v2 and v3 has no nonzero vector fixed by SL2(Z/m). Let th be *)
(* a system of eigenvalues with a prime r0 >= 5, r0 = 3 modulo 4, outside sp *)
(* (a set that contains the primes of N m) with th(T_r0) <> 0. If th occurs  *)
(* in H^1(Gamma_0(N),v3) (ml_coeff_eigen), it occurs in H^1(Gamma_0(N),v2).  *)
(* MG_S_QUOT2_GEN: the same for a surjection v2 -> v3 and every group        *)
(* Gamma_H(N) that contains -1. It is the companion of ML_COEFF_QUOT of      *)
(* FLT/ml_aut_coeffquot.ml, whose auxiliary prime r must not be 1            *)
(* modulo the characteristic: there is none in characteristic 2.             *)
(*                                                                           *)
(* How the proof goes. Write G for Gamma_H(N), s2 for the matrices of G with *)
(* upper right entry divisible by r0 (the group of the Hecke correspondence  *)
(* T_r0), ks for the matrices of s2 with lower right entry 1 modulo r0 and   *)
(* ks2 for those with lower right entry 1 or -1 modulo r0.                   *)
(*  (1) ks2 is the preimage of {1,-1} under the homomorphism "lower right    *)
(*      entry mod r0" from s2 to the units mod r0, so twice its index in s2  *)
(*      divides r0 - 1 (MGSQ_INDEX_PREIMAGE, MGSQ_UPPER_KERNEL2); as r0 = 3  *)
(*      modulo 4 the index is odd, hence invertible in k                     *)
(*      (MGSQ_ODD_INDEX_UNIT).                                               *)
(*  (2) ks2 is the union of ks and -ks, and -1 is central of order 2. The    *)
(*      reduction modulo m maps ks onto SL2(Z/m) (MGSQ_KERNEL_ONTO: N r0 is  *)
(*      prime to m), so v3 has no nonzero vector fixed by ks, and a crossed  *)
(*      homomorphism f of ks2 with values in v3 vanishes at -1: f(-1) is     *)
(*      fixed by ks (MGSQ_CROSSED_HOM_CENTRAL_ZERO). So f is determined by   *)
(*      its restriction to ks, which lifts to v2 as ks has no elliptic       *)
(*      element (SL2_INTEGER_NONELLIPTIC_CROSSED_HOMOMORPHISM_LIFT), and the *)
(*      lift extends to ks2 by f2(-s) = f2(s), -1 being trivial on v2        *)
(*      (MGSQ_LIFT_CENTRAL_INVOLUTION).                                      *)
(*  (3) By (1) and MLQUOT_LIFT_FINITE_INDEX the crossed homomorphisms of s2  *)
(*      lift from v3 to v2 (MGSQ_LIFT_UPPER). Then, as in the proof of       *)
(*      ML_COEFF_QUOT: T_r0 maps H^1(G,v3) into the image of H^1(G,v2)       *)
(*      (MGSQ_HECKE_IMAGE), an eigenclass x with T_r0 x = a x, a <> 0, lies  *)
(*      in that image (MGSQ_EIGEN_IMAGE), and MLQUOT_EIGEN_PREIMAGE gives an *)
(*      eigenclass of H^1(G,v2).                                             *)
(*                                                                           *)
(* Beside it: along an isomorphism of coefficient modules a system passes    *)
(* without any condition (MG_S_COEFF_ISO); for submodules sb inside sa of a  *)
(* module M a system of H^1(G,sa/sb) that is not Eisenstein occurs in        *)
(* H^1(G,M) when sb = 0 or the conditions of MG_S_QUOT2 hold for sa -> sa/sb *)
(* (MG_S_COEFF_SUBQUOTIENT_2); the case of the functions on the projective   *)
(* line over F_q, q odd, with sa/sb a submodule or the heart                 *)
(* (MG_S_PROJLINE_SUBQUOTIENT_2).                                            *)
(*                                                                           *)
(* Sections 1 and 2 hold general lemmas. No new constant. The file pins the  *)
(* numeral priorities after its needs lines and restores the interface at    *)
(* its end.                                                                  *)
(*                                                                           *)
(* THE NEEDS LINES.                                                          *)
(*   ml_aut_coeffquot.ml     the lemmas of the proof of ML_COEFF_QUOT that   *)
(*                           do not use the auxiliary prime:                 *)
(*                           CARD_RIGHT_COSETS_GROUP_KERNEL_DIVIDES,         *)
(*                           CROSSED_HOMOMORPHISMS_EXPAND, _RESTRICTION,     *)
(*                           _ON_SUBGROUP, MLQUOT_LIFT_FINITE_INDEX,         *)
(*                           MLQUOT_Z1_LIFT, MLQUOT_UPPER_UNITS,             *)
(*                           MLQUOT_UPPER_KERNEL, MLQUOT_RED_MODULES,        *)
(*                           MLQUOT_EIGEN_PREIMAGE, MLQUOT_SHORT_EXACT_ONTO; *)
(*                           with it ml_aut_coeff.ml (ML_COEFF_SUB and the   *)
(*                           lemmas MLCOEFF_..) and sl2transferexact.ml.     *)
(*   gl2_projective_line.ml  the functions on the projective line, their     *)
(*                           augmentation and heart, and                     *)
(*                           Library/representations.ml                      *)
(*                           (GROUP_SUBMODULE_OF_SUBMODULE).                 *)
(* Library/galois.ml is the first file that the second line brings; with the *)
(* calls of prioritize before it every file is read under the numeral        *)
(* priorities of a fresh load of the needs line that brings it.              *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 23 theorems of this file are kept.  *)

let mg_s_quot2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_coeffquot.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "FLT/gl2_projective_line.ml";;
type_invention_error := mg_s_quot2_saved_tie;;

let mg_s_quot2_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

type_invention_error := true;;

(* ========================================================================= *)
(* 1. Groups and crossed homomorphisms.                                      *)
(* ========================================================================= *)

(* The preimage of a normal subgroup j of a finite group under a             *)
(* homomorphism: its index times the order of j divides the order of the     *)
(* group (the index is that of the image of the group in the quotient).      *)
let MGSQ_INDEX_PREIMAGE = prove
 (`!G G' (f:A->B) j.
        group_homomorphism (G,G') f /\ FINITE(group_carrier G') /\
        j normal_subgroup_of G'
        ==> {x | x IN group_carrier G /\ f x IN j} subgroup_of G /\
            FINITE {right_coset G {x | x IN group_carrier G /\ f x IN j} y |
                    y | y IN group_carrier G} /\
            (CARD {right_coset G {x | x IN group_carrier G /\ f x IN j} y |
                   y | y IN group_carrier G} * CARD j) divides
            CARD(group_carrier G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `group_homomorphism (G,quotient_group G' j)
      ((right_coset G' j:B->B->bool) o (f:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `G':B group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> (f:A->B) x IN group_carrier G'`
  (LABEL_TAC "fc") THENL
   [UNDISCH_TAC `group_homomorphism (G,G') (f:A->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,quotient_group G' j)
      ((right_coset G' j:B->B->bool) o (f:A->B)) =
    {x | x IN group_carrier G /\ f x IN j}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_kernel; QUOTIENT_GROUP_ID; o_THM] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `quotient_group (G':B group) j`;
    `(right_coset G' j:B->B->bool) o (f:A->B)`]
   CARD_RIGHT_COSETS_GROUP_KERNEL_DIVIDES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_QUOTIENT_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dv")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `G':B group`; `f:A->B`; `j:B->bool`]
      SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':B group`; `j:B->bool`] LAGRANGE_THEOREM_RIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!n q c:num. n divides q ==> (n * c) divides (q * c)`) THEN
  REMOVE_THEN "dv" MP_TAC THEN ASM_SIMP_TAC[QUOTIENT_GROUP]);;

(* In the unit group of a ring 1 and -1 form a subgroup.                     *)
let MGSQ_SIGN_SUBGROUP = prove
 (`!r:A ring. {ring_1 r,ring_neg r (ring_1 r)} subgroup_of unit_group r`,
  GEN_TAC THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM; IN_INSERT;
              NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_UNIT_NEG];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_INV_1; RING_INV_NEG; RING_1];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_1; RING_NEG;
                 RING_MUL_LNEG; RING_NEG_NEG]]);;

(* A central element z with z z = 1: z (x y) = x (z y) = (z x) y and         *)
(* (z x) (z y) = x y.                                                        *)
let MGSQ_CENTRAL_INVOLUTION = prove
 (`!G z x y:K.
        z IN group_carrier G /\ x IN group_carrier G /\
        y IN group_carrier G /\
        group_mul G z z = group_id G /\
        (!w. w IN group_carrier G ==> group_mul G z w = group_mul G w z)
        ==> group_mul G z (group_mul G x y) =
            group_mul G x (group_mul G z y) /\
            group_mul G z (group_mul G x y) =
            group_mul G (group_mul G z x) y /\
            group_mul G (group_mul G z x) (group_mul G z y) =
            group_mul G x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zz2")
     (LABEL_TAC "cen"))))) THEN
  SUBGOAL_THEN
   `group_mul G z (group_mul G x y) = group_mul G (group_mul G z x) (y:K)`
  (LABEL_TAC "a1") THENL
   [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G z (group_mul G x y) = group_mul G (x:K) (group_mul G z y)`
  (LABEL_TAC "a2") THENL
   [USE_THEN "a1" SUBST1_TAC THEN
    USE_THEN "cen" (MP_TAC o SPEC `x:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "a2" ACCEPT_TAC; USE_THEN "a1" ACCEPT_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G z (group_mul G (x:K) (group_mul G z y))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "a2" (SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G z z) (group_mul G (x:K) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_MUL];
    USE_THEN "zz2" SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL_LID THEN
    ASM_SIMP_TAC[GROUP_MUL]]);;

(* A crossed homomorphism vanishes at an element z that commutes with a set  *)
(* h and acts trivially, when the module has no nonzero vector fixed by h:   *)
(* comparing f(z x) and f(x z) shows that f(z) is fixed by every x of h.     *)
let MGSQ_CROSSED_HOM_CENTRAL_ZERO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h z f.
        group_module r G M act /\ h SUBSET group_carrier G /\
        z IN group_carrier G /\
        (!x. x IN h ==> group_mul G z x = group_mul G x z) /\
        (!y. y IN group_carrier(FST M) ==> act z y = y) /\
        (!y. y IN group_carrier(FST M) /\ (!x. x IN h ==> act x y = y)
             ==> y = group_id(FST M)) /\
        f IN crossed_homomorphisms G M act
        ==> f z = group_id(FST M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hG")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cen")
    (CONJUNCTS_THEN2 (LABEL_TAC "triv") (CONJUNCTS_THEN2 (LABEL_TAC "nofix")
      ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `f:K->B`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc")
   (CONJUNCTS_THEN2 (LABEL_TAC "fm") (K ALL_TAC))) THEN
  SUBGOAL_THEN `(f:K->B) z IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "nofix" MATCH_MP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:K) IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "hG" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:K->B) x IN group_carrier(FST(M:B group#(A->B->B))) /\
    (act:K->B->B) x (f z) IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
                  MATCH_MP GROUP_MODULE_ACTION) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `(f:K->B) x`; `(act:K->B->B) x ((f:K->B) z)`;
    `(f:K->B) z`] GROUP_MUL_LCANCEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "fm" (MP_TAC o SPECL [`x:K`; `z:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "cen" (MP_TAC o SPEC `x:K`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "fm" (MP_TAC o SPECL [`z:K`; `x:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "triv" (MP_TAC o SPEC `(f:K->B) x`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_SYM THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP));;

(* Lifting through a central involution: let z be central in G with z z = 1, *)
(* h a subgroup with G = h u z h, and v a homomorphism of G-modules from M2  *)
(* to M3 such that z acts trivially on M2 and M3 and M3 has no nonzero       *)
(* vector fixed by h. If every crossed homomorphism of h with values in M3   *)
(* is v o (one with values in M2), the same holds for G: a crossed           *)
(* homomorphism f of G into M3 vanishes at z, so f(z x) = f(x); lift its     *)
(* restriction to h to f1 and put f2(x) = f1(x) on h, f2(x) = f1(z x)        *)
(* outside h.                                                                *)
let MGSQ_LIFT_CENTRAL_INVOLUTION = prove
 (`!r G h z (M2:B group#(A->B->B)) (M3:C group#(A->C->C))
    (act2:K->B->B) (act3:K->C->C) (v:B->C).
        group_module r G M2 act2 /\ group_module r G M3 act3 /\
        h subgroup_of G /\ z IN group_carrier G /\
        group_mul G z z = group_id G /\
        (!x. x IN group_carrier G ==> group_mul G z x = group_mul G x z) /\
        (!x. x IN group_carrier G ==> x IN h \/ group_mul G z x IN h) /\
        (!y. y IN group_carrier(FST M2) ==> act2 z y = y) /\
        (!y. y IN group_carrier(FST M3) ==> act3 z y = y) /\
        (!y. y IN group_carrier(FST M3) /\ (!x. x IN h ==> act3 x y = y)
             ==> y = group_id(FST M3)) /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        (!f0. f0 IN crossed_homomorphisms (subgroup_generated G h) M3 act3
              ==> ?f1. f1 IN crossed_homomorphisms
                               (subgroup_generated G h) M2 act2 /\
                       !s. s IN h ==> f0 s = v(f1 s))
        ==> !f. f IN crossed_homomorphisms G M3 act3
                ==> ?f2. f2 IN crossed_homomorphisms G M2 act2 /\
                         !x. x IN group_carrier G ==> f x = v(f2 x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "zz2") (CONJUNCTS_THEN2 (LABEL_TAC "cen")
     (CONJUNCTS_THEN2 (LABEL_TAC "cov") (CONJUNCTS_THEN2 (LABEL_TAC "t2")
      (CONJUNCTS_THEN2 (LABEL_TAC "t3") (CONJUNCTS_THEN2 (LABEL_TAC "nofix")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lift")))))))))))) THEN
  X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!s:K. s IN h ==> s IN group_carrier G` (LABEL_TAC "hG") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  (* f vanishes at z *)
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M3:C group#(A->C->C)`; `act3:K->C->C`;
    `h:K->bool`; `z:K`; `f:K->C`] MGSQ_CROSSED_HOM_CENTRAL_ZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN USE_THEN "hG" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN USE_THEN "cen" MATCH_MP_TAC THEN
      USE_THEN "hG" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "t3" ACCEPT_TAC;
      USE_THEN "nofix" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "fz")] THEN
  (* the restriction of f to h lifts *)
  USE_THEN "lift" (MP_TAC o SPEC `RESTRICTION h (f:K->C)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CROSSED_HOMOMORPHISMS_RESTRICTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1v"))) THEN
  SUBGOAL_THEN `!s:K. s IN h ==> (v:B->C) (f1 s) = (f:K->C) s`
  (LABEL_TAC "vf1") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    USE_THEN "f1v" (MP_TAC o SPEC `s:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                 `M2:B group#(A->B->B)`; `act2:K->B->B`; `f1:K->B`]
    CROSSED_HOMOMORPHISMS_ON_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1c") (LABEL_TAC "f1m")) THEN
  MP_TAC(ISPECL [`G:K group`; `M3:C group#(A->C->C)`; `act3:K->C->C`;
                 `f:K->C`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc")
   (CONJUNCTS_THEN2 (LABEL_TAC "fm") (K ALL_TAC))) THEN
  (* the projection of G onto h: x on h, z x outside h *)
  SUBGOAL_THEN
   `?pj:K->K. !x. pj x = if x IN h then x else group_mul G z x`
  (X_CHOOSE_THEN `pj:K->K` (LABEL_TAC "pj")) THENL
   [EXISTS_TAC `\x:K. if x IN h then x else group_mul G z x` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN group_carrier G ==> (pj:K->K) x IN h`
  (LABEL_TAC "pjh") THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `(x:K) IN h` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cov" (MP_TAC o SPEC `x:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x w. x IN group_carrier G /\
          w IN group_carrier(FST(M2:B group#(A->B->B)))
          ==> (act2:K->B->B) ((pj:K->K) x) w = act2 x w`
  (LABEL_TAC "pja") THENL
   [MAP_EVERY X_GEN_TAC [`x:K`; `w:B`] THEN STRIP_TAC THEN
    USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:B group#(A->B->B)`;
                   `act2:K->B->B`] GROUP_MODULE_ACTION) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`z:K`; `x:K`; `w:B`] (el 3 (CONJUNCTS th))) THEN
      MP_TAC(SPECL [`x:K`; `w:B`] (el 1 (CONJUNCTS th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "t2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G ==> (f:K->C) ((pj:K->K) x) = f x`
  (LABEL_TAC "pjf") THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "fm" (MP_TAC o SPECL [`z:K`; `x:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "fz" SUBST1_TAC THEN
    SUBGOAL_THEN `(f:K->C) x IN group_carrier(FST(M3:C group#(A->C->C)))`
    ASSUME_TAC THENL
     [USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "t3" (MP_TAC o SPEC `(f:K->C) x`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_MUL_LID THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:K. x IN group_carrier G /\ y IN group_carrier G
            ==> (pj:K->K) (group_mul G x y) = group_mul G (pj x) (pj y)`
  (LABEL_TAC "pjm") THENL
   [MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `z:K`; `x:K`; `y:K`]
      MGSQ_CENTRAL_INVOLUTION) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; USE_THEN "zz2" ACCEPT_TAC;
        USE_THEN "cen" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(fun cth ->
      USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `(x:K) IN h` THEN ASM_CASES_TAC `(y:K) IN h` THEN
      ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `group_mul G (x:K) y IN h` ASSUME_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        SUBGOAL_THEN `~(group_mul G (x:K) y IN h)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~((y:K) IN h)` THEN REWRITE_TAC[] THEN
          SUBGOAL_THEN
           `y:K = group_mul G (group_inv G x) (group_mul G x y)`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                         GROUP_MUL_LID];
            ALL_TAC] THEN
          MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN ACCEPT_TAC(CONJUNCT1 cth)];
        SUBGOAL_THEN `~(group_mul G (x:K) y IN h)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~((x:K) IN h)` THEN REWRITE_TAC[] THEN
          SUBGOAL_THEN
           `x:K = group_mul G (group_mul G x y) (group_inv G y)`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                         GROUP_MUL_RID];
            ALL_TAC] THEN
          MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN ACCEPT_TAC(CONJUNCT1(CONJUNCT2 cth))];
        SUBGOAL_THEN `group_mul G (x:K) y IN h` ASSUME_TAC THENL
         [SUBST1_TAC(SYM(CONJUNCT2(CONJUNCT2 cth))) THEN
          MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            USE_THEN "cov" (MP_TAC o SPEC `x:K`) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
            USE_THEN "cov" (MP_TAC o SPEC `y:K`) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]];
          ASM_REWRITE_TAC[] THEN
          ACCEPT_TAC(SYM(CONJUNCT2(CONJUNCT2 cth)))]]);
    ALL_TAC] THEN
  REMOVE_THEN "pj" (K ALL_TAC) THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier G) (\x:K. (f1:K->B) ((pj:K->K) x))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "f1c" MATCH_MP_TAC THEN USE_THEN "pjh" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (x:K) y IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(f1:K->B) ((pj:K->K) x) IN group_carrier(FST(M2:B group#(A->B->B))) /\
      (f1:K->B) ((pj:K->K) y) IN group_carrier(FST M2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "f1c" MATCH_MP_TAC THEN
      USE_THEN "pjh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "pjm" (MP_TAC o SPECL [`x:K`; `y:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "f1m" (MP_TAC o SPECL [`(pj:K->K) x`; `(pj:K->K) y`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "pjh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pja" (MP_TAC o SPECL [`x:K`; `(f1:K->B) ((pj:K->K) y)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_SYM THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP);
      FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
                  MATCH_MP GROUP_MODULE_ACTION) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "vf1" (MP_TAC o SPEC `(pj:K->K) x`) THEN
    ANTS_TAC THENL
     [USE_THEN "pjh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "pjf" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* Along a bijective homomorphism v of G-modules every crossed homomorphism  *)
(* with values in M3 is v o (one with values in M2): take preimages value by *)
(* value; the cocycle identity follows from the injectivity of v.            *)
let MGSQ_LIFT_ISOMORPHISM = prove
 (`!r G (M2:B group#(A->B->B)) (M3:C group#(A->C->C))
    (act2:K->B->B) (act3:K->C->C) (v:B->C).
        group_module r G M2 act2 /\ group_module r G M3 act3 /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        IMAGE v (group_carrier(FST M2)) = group_carrier(FST M3) /\
        (!x y. x IN group_carrier(FST M2) /\ y IN group_carrier(FST M2) /\
               v x = v y
               ==> x = y)
        ==> !f. f IN crossed_homomorphisms G M3 act3
                ==> ?f2. f2 IN crossed_homomorphisms G M2 act2 /\
                         !x. x IN group_carrier G ==> f x = v(f2 x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "onto")
     (LABEL_TAC "inj"))))) THEN
  X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M3:C group#(A->C->C)`; `act3:K->C->C`;
                 `f:K->C`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc")
   (CONJUNCTS_THEN2 (LABEL_TAC "fm") (K ALL_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_PRESERVES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "v2")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "v4")))) THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> ?y:B. y IN group_carrier(FST(M2:B group#(A->B->B))) /\
                    (v:B->C) y = (f:K->C) x`
  MP_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    USE_THEN "fc" (MP_TAC o SPEC `x:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "onto" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gsec:K->B` (LABEL_TAC "g")) THEN
  EXISTS_TAC `RESTRICTION (group_carrier G) (gsec:K->B)` THEN CONJ_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "g" (MP_TAC o SPEC `x:K`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (x:K) y IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "g" (MP_TAC o SPEC `x:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "g" (MP_TAC o SPEC `y:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "g" (MP_TAC o SPEC `group_mul G (x:K) y`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(act2:K->B->B) x ((gsec:K->B) y) IN
      group_carrier(FST(M2:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
                  MATCH_MP GROUP_MODULE_ACTION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "v2" (MP_TAC o SPECL
     [`(gsec:K->B) x`; `(act2:K->B->B) x ((gsec:K->B) y)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "v4" (MP_TAC o SPECL [`x:K`; `(gsec:K->B) y`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "fm" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "g" (MP_TAC o SPEC `x:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]);;

(* ========================================================================= *)
(* 2. A G-submodule s of a finite dimensional G-module M over a field        *)
(* gives the exact sequence 0 -> s -> M -> M/s -> 0 of G-modules with        *)
(* finite bases, in the form of the hypotheses of the devissage of           *)
(* eigenclasses (ML_COEFF_SUB, ML_COEFF_QUOT).                               *)
(* ========================================================================= *)

let MGSQ_SUBMODULE_DATA = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        field r /\ group_module r G M act /\ group_submodule r G M act s /\
        (?b. FINITE b /\ module_basis r M b)
        ==> group_module r G (subgroup_generated (FST M) s,SND M) act /\
            group_module r G (quotient_module M s)
              (group_quotient_module_action M s act) /\
            (?b. FINITE b /\
                 module_basis r (subgroup_generated (FST M) s,SND M) b) /\
            (?b. FINITE b /\ module_basis r (quotient_module M s) b) /\
            group_module_homomorphism r G
              ((subgroup_generated (FST M) s,SND M),M) (act,act) (\x. x) /\
            group_module_homomorphism r G (M,quotient_module M s)
              (act,group_quotient_module_action M s act)
              (right_coset (FST M) s) /\
            short_exact_module_sequence r
              ((subgroup_generated (FST M) s,SND M),M,quotient_module M s)
              ((\x. x),right_coset (FST M) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `s:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module r (M:B group#(A->B->B)) /\ submodule r M (s:B->bool) /\
    finitely_generated_module r M`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION);
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
                  GEN_REWRITE_RULE I [group_submodule]);
      MATCH_MP_TAC MODULE_BASIS_IMP_FINITELY_GENERATED THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `s:B->bool`]
    MODULE_DIMENSION_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  CONJ_TAC THEN MATCH_MP_TAC FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION));;

(* ========================================================================= *)
(* 3. The matrices of the upper group Gamma^0(r) with lower right entry 1 or *)
(* -1 modulo r: twice their index divides r - 1, and the matrices with lower *)
(* right entry 1 modulo r in Gamma_H(N) map onto SL2(Z/m) when N r is prime  *)
(* to m. The matrix -1.                                                      *)
(* ========================================================================= *)

(* A matrix of determinant 1 modulo m is the reduction of an integer matrix  *)
(* of determinant 1 that is the identity modulo n, for n prime to m (the     *)
(* case of ML_A0H_INT_DET2_LIFT_CHINESE of FLT/ml_a0_hecke.ml with the       *)
(* identity as second matrix; its file is not among the files needed here).  *)
let MGSQ_INT_DET2_LIFT_ONE = prove
 (`!m n a b c d:int.
        coprime(m,n) /\ (a * d - b * c == &1) (mod m)
        ==> ?p q r s.
                (p == a) (mod m) /\ (q == b) (mod m) /\
                (r == c) (mod m) /\ (s == d) (mod m) /\
                (p == &1) (mod n) /\ (q == &0) (mod n) /\
                (r == &0) (mod n) /\ (s == &1) (mod n) /\
                p * s - q * r = &1`,
  let lemma_det = INTEGER_RULE
   `!m a b c e p q r s:int.
        (p == a) (mod m) /\ (q == b) (mod m) /\
        (r == c) (mod m) /\ (s == e) (mod m) /\
        (a * e - b * c == &1) (mod m)
        ==> (p * s - q * r == &1) (mod m)`
  and lemma_one = INTEGER_RULE
   `!n p q r s:int.
        (p == &1) (mod n) /\ (q == &0) (mod n) /\
        (r == &0) (mod n) /\ (s == &1) (mod n)
        ==> (p * s - q * r == &1) (mod n)`
  and lemma_chi = INTEGER_RULE
   `!m n x y:int.
        coprime(m,n) /\ (x == y) (mod m) /\ (x == y) (mod n)
        ==> (x == y) (mod (m * n))`
  and lemma_left = INTEGER_RULE
   `!m n x y z:int.
        (x == y) (mod (m * n)) /\ (y == z) (mod m) ==> (x == z) (mod m)`
  and lemma_right = INTEGER_RULE
   `!m n x y z:int.
        (x == y) (mod (m * n)) /\ (y == z) (mod n) ==> (x == z) (mod n)` in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `n:int`] INT_CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    X_CHOOSE_THEN `p1:int` STRIP_ASSUME_TAC
     (SPECL [`a:int`; `&1:int`] th) THEN
    X_CHOOSE_THEN `q1:int` STRIP_ASSUME_TAC
     (SPECL [`b:int`; `&0:int`] th) THEN
    X_CHOOSE_THEN `r1:int` STRIP_ASSUME_TAC
     (SPECL [`c:int`; `&0:int`] th) THEN
    X_CHOOSE_THEN `s1:int` STRIP_ASSUME_TAC
     (SPECL [`d:int`; `&1:int`] th)) THEN
  SUBGOAL_THEN
   `(p1 * s1 - q1 * r1:int == &1) (mod m) /\
    (p1 * s1 - q1 * r1:int == &1) (mod n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`m:int`; `a:int`; `b:int`; `c:int`; `d:int`;
                    `p1:int`; `q1:int`; `r1:int`; `s1:int`] lemma_det);
      MP_TAC(SPECL [`n:int`; `p1:int`; `q1:int`; `r1:int`; `s1:int`]
        lemma_one)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m * n:int`; `p1:int`; `q1:int`; `r1:int`; `s1:int`]
    INT_DET2_LIFT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC lemma_chi THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  ASM_SMT_TAC[lemma_left; lemma_right]);;

(* The matrix -1 of SL2(Z): it is central of square 1, lies in every upper   *)
(* group, negates the lower right entry, and reduces to -1 modulo m.         *)
let MGSQ_NEG_FACTS = prove
 (`ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2 IN
   group_carrier(special_linear_group integer_ring) /\
   group_mul (special_linear_group integer_ring)
     (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
     (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
   group_id (special_linear_group integer_ring) /\
   (!x:int^2^2.
        group_mul (special_linear_group integer_ring)
          (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x =
        group_mul (special_linear_group integer_ring)
          x (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))) /\
   (!x:int^2^2.
        (group_mul (special_linear_group integer_ring)
          (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x)$2$2 = --(x$2$2)) /\
   (!r. ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2 IN
        cohcarrier_gamma0_upper r) /\
   (!m. ring_matrix_map (ring_of_int (integer_mod_ring m))
          (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) =
        ring_mat2 (ring_neg (integer_mod_ring m)
                            (ring_1 (integer_mod_ring m)))
                  (ring_0 (integer_mod_ring m))
                  (ring_0 (integer_mod_ring m))
                  (ring_neg (integer_mod_ring m)
                            (ring_1 (integer_mod_ring m))))`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN INT_ARITH_TAC;
    REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
    INT_ARITH_TAC;
    REWRITE_TAC[FORALL_RING_MAT2; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                RING_MAT2_EQ] THEN
    REPEAT GEN_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[FORALL_RING_MAT2; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                RING_MAT2_COMPONENT] THEN
    REPEAT GEN_TAC THEN INT_ARITH_TAC;
    GEN_TAC THEN
    REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2; INT_DIVIDES_0] THEN
    INT_ARITH_TAC;
    GEN_TAC THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_OF_INT_NEG; RING_OF_INT_1;
                RING_OF_INT_0]]);;

(* The matrices of Gamma_H(N) in the upper group Gamma^0(r) with lower right *)
(* entry 1 modulo r map onto SL2(Z/m) when N r is prime to m: they contain   *)
(* the principal congruence subgroup of level N r.                           *)
let MGSQ_KERNEL_ONTO = prove
 (`!N (H:int->bool) m r t.
        H subgroup_of unit_group(integer_mod_ring N) /\ coprime(N * r,m) /\
        t IN group_carrier(special_linear_group (integer_mod_ring m))
        ==> ?s. s IN cohcarrier_gamma_h N H /\
                s IN cohcarrier_gamma0_upper r /\
                (s$2$2 == &1) (mod &r) /\
                ring_matrix_map (ring_of_int (integer_mod_ring m)) s = t`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`&m:int`; `&N * &r:int`; `a:int`; `b:int`; `c:int`; `d:int`]
   MGSQ_INT_DET2_LIFT_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_coprime] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `u:int`; `w:int`] THEN
  STRIP_TAC THEN EXISTS_TAC `ring_mat2 p q u w:int^2^2` THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
              RING_MAT2_COMPONENT; RING_MATRIX_MAP_MAT2;
              INTEGER_MOD_RING_OF_INT; RING_MAT2_EQ] THEN
  SUBGOAL_THEN
   `(&N:int) divides u /\ (&r:int) divides q /\
    (w:int == &1) (mod &N) /\ (w:int == &1) (mod &r)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(q:int == &0) (mod (&N * &r))`; `(u:int == &0) (mod (&N * &r))`;
      `(w:int == &1) (mod (&N * &r))`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `w rem &N = group_id(unit_group(integer_mod_ring N))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_REM_EQ];
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]];
    UNDISCH_TAC `a rem &m = a` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_REWRITE_TAC[INT_REM_EQ];
    UNDISCH_TAC `b rem &m = b` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_REWRITE_TAC[INT_REM_EQ];
    UNDISCH_TAC `c rem &m = c` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_REWRITE_TAC[INT_REM_EQ];
    UNDISCH_TAC `d rem &m = d` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_REWRITE_TAC[INT_REM_EQ]]);;

(* The matrices of a subgroup s2 of Gamma^0(r) with lower right entry 1 or   *)
(* -1 modulo r, for a prime r >= 5: a subgroup of s2 whose index, taken      *)
(* twice, divides r - 1 (the companion of MLQUOT_UPPER_KERNEL).              *)
let MGSQ_UPPER_KERNEL2 = prove
 (`!(s2:int^2^2->bool) r.
        s2 subgroup_of special_linear_group integer_ring /\
        s2 SUBSET cohcarrier_gamma0_upper r /\ prime r /\ 5 <= r
        ==> {s | s IN s2 /\
                 ((s$2$2 == &1) (mod &r) \/ (s$2$2 == --(&1)) (mod &r))}
            subgroup_of
            subgroup_generated (special_linear_group integer_ring) s2 /\
            FINITE
             {right_coset
               (subgroup_generated (special_linear_group integer_ring) s2)
               {s | s IN s2 /\
                    ((s$2$2 == &1) (mod &r) \/ (s$2$2 == --(&1)) (mod &r))}
               y | y |
              y IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                                        s2)} /\
            (CARD
              {right_coset
                (subgroup_generated (special_linear_group integer_ring) s2)
                {s | s IN s2 /\
                     ((s$2$2 == &1) (mod &r) \/ (s$2$2 == --(&1)) (mod &r))}
                y | y |
               y IN group_carrier
                     (subgroup_generated (special_linear_group integer_ring)
                                         s2)} * 2) divides (r - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (s2:int^2^2->bool),
      unit_group(integer_mod_ring r))
     (\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2)`;
      `subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma0_upper r)`;
      `unit_group(integer_mod_ring r)`; `s2:int^2^2->bool`]
     GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[MLQUOT_UPPER_UNITS] THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  MP_TAC(SPEC `r:num` UNIT_GROUP_INTEGER_MOD_RING_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 (integer_mod_ring r) =
      ring_neg (integer_mod_ring r) (ring_1 (integer_mod_ring r)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `!n:int. (&1 == --(&1)) (mod n) ==> n divides &2`)) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`r:num`; `&2:int`] MLQUOT_SMALL_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {ring_1 (integer_mod_ring r),
          ring_neg (integer_mod_ring r) (ring_1 (integer_mod_ring r))} = 2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier
              (subgroup_generated (special_linear_group integer_ring)
                                  (s2:int^2^2->bool)) /\
         (\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2)) x IN
         {ring_1 (integer_mod_ring r),
          ring_neg (integer_mod_ring r) (ring_1 (integer_mod_ring r))}} =
    {s | s IN s2 /\
         ((s$2$2 == &1) (mod &r) \/ (s$2$2 == --(&1)) (mod &r))}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_INSERT;
                 NOT_IN_EMPTY; INTEGER_MOD_RING; INTEGER_MOD_RING_OF_INT] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (s2:int^2^2->bool)`;
    `unit_group(integer_mod_ring r)`;
    `\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2)`;
    `{ring_1 (integer_mod_ring r),
      ring_neg (integer_mod_ring r) (ring_1 (integer_mod_ring r))}`]
   MGSQ_INDEX_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
             MGSQ_SIGN_SUBGROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* A number n with 2 n dividing r - 1, r = 3 modulo 4, is odd: invertible in *)
(* a field of characteristic 2.                                              *)
let MGSQ_ODD_INDEX_UNIT = prove
 (`!(k:A ring) r n.
        field k /\ ring_char k = 2 /\ (r == 3) (mod 4) /\
        (n * 2) divides (r - 1)
        ==> ring_unit k (ring_of_num k n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`2`; `n:num`; `r - 1`] (NUMBER_RULE
   `!t n m:num. t divides n /\ (n * t) divides m ==> (t * t) divides m`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:num`; `4`] DIVISION) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `r - 1 = 4 * e` THEN
  SPEC_TAC(`r DIV 4`,`q:num`) THEN GEN_TAC THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP (ARITH_RULE
     `r - 1 = 4 * e /\ r = q * 4 + 3 ==> 2 * q + 1 = 2 * e`)
     (CONJ th1 th2)))) THEN
  DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
  REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH]);;

(* ========================================================================= *)
(* 4. The level groups in characteristic 2. Lifting of crossed homomorphisms *)
(* on the group of the Hecke correspondence at a prime r = 3 modulo 4, the   *)
(* classes that come from H^1 with coefficients in v2, and the theorems.     *)
(* ========================================================================= *)

(* Crossed homomorphisms of the group s2 of the Hecke correspondence at a    *)
(* prime r >= 5, r = 3 modulo 4, lift along a surjection v2 -> v3 of         *)
(* coefficient modules over a field of characteristic 2, when Gamma_H(N)     *)
(* contains -1, -1 acts trivially on v2 and v3 has no nonzero vector fixed   *)
(* by SL2(Z/m), N r prime to m (the companion of MLQUOT_LIFT_UPPER).         *)
let MGSQ_LIFT_UPPER = prove
 (`!(k:A ring) N (H:int->bool) m r
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D).
        H subgroup_of unit_group(integer_mod_ring N) /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h N H /\
        field k /\ ring_char k = 2 /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        IMAGE v (group_carrier(FST v2)) = group_carrier(FST v3) /\
        (!y. y IN group_carrier(FST v2)
             ==> rho2 (ring_mat2 (ring_neg (integer_mod_ring m)
                                    (ring_1 (integer_mod_ring m)))
                                 (ring_0 (integer_mod_ring m))
                                 (ring_0 (integer_mod_ring m))
                                 (ring_neg (integer_mod_ring m)
                                    (ring_1 (integer_mod_ring m)))) y = y) /\
        (!y. y IN group_carrier(FST v3) /\
             (!s. s IN group_carrier
                        (special_linear_group (integer_mod_ring m))
                  ==> rho3 s y = y)
             ==> y = group_id(FST v3)) /\
        prime r /\ 5 <= r /\ (r == 3) (mod 4) /\ coprime(N * r,m)
        ==> !f0. f0 IN crossed_homomorphisms
                        (subgroup_generated
                          (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N H))
                          (cohcarrier_gamma_h N H INTER
                           cohcarrier_gamma0_upper r))
                        v3 (ml_red_act m rho3)
                 ==> ?f1. f1 IN crossed_homomorphisms
                                 (subgroup_generated
                                   (subgroup_generated
                                     (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))
                                   (cohcarrier_gamma_h N H INTER
                                    cohcarrier_gamma0_upper r))
                                 v2 (ml_red_act m rho2) /\
                          !s. s IN cohcarrier_gamma_h N H INTER
                                   cohcarrier_gamma0_upper r
                              ==> f0 s = v(f1 s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "negG")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "onto")
      (CONJUNCTS_THEN2 (LABEL_TAC "neg2") (CONJUNCTS_THEN2 (LABEL_TAC "nofix")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))))))))) THEN
  ABBREV_TAC
   `s2 = cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper r`
  THEN
  SUBGOAL_THEN
   `(s2:int^2^2->bool) subgroup_of special_linear_group integer_ring /\
    s2 SUBSET cohcarrier_gamma0_upper r /\
    s2 SUBSET cohcarrier_gamma_h N H`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s2" THEN REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA0_UPPER_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated
      (subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N H))
      (s2:int^2^2->bool) =
    subgroup_generated (special_linear_group integer_ring) s2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2 IN s2`
  ASSUME_TAC THENL
   [EXPAND_TAC "s2" THEN
    REWRITE_TAC[IN_INTER; el 4 (CONJUNCTS MGSQ_NEG_FACTS)] THEN
    USE_THEN "negG" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s2:int^2^2->bool`; `r:num`] MLQUOT_UPPER_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `ks = {s:int^2^2 | s IN s2 /\ (s$2$2 == &1) (mod &r)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "tr"))))) THEN
  MP_TAC(ISPECL [`s2:int^2^2->bool`; `r:num`] MGSQ_UPPER_KERNEL2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ks2 = {s:int^2^2 | s IN s2 /\
                       ((s$2$2 == &1) (mod &r) \/
                        (s$2$2 == --(&1)) (mod &r))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `(ks:int^2^2->bool) SUBSET ks2 /\ ks2 SUBSET s2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ks"; "ks2"] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ks:int^2^2->bool) subgroup_of special_linear_group integer_ring /\
    (ks2:int^2^2->bool) subgroup_of special_linear_group integer_ring`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
    EXISTS_TAC `s2:int^2^2->bool` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2 IN ks2`
  ASSUME_TAC THENL
   [EXPAND_TAC "ks2" THEN REWRITE_TAC[IN_ELIM_THM; RING_MAT2_COMPONENT] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `s2:int^2^2->bool`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `ks2:int^2^2->bool`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `ks:int^2^2->bool`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* on ks, which has no elliptic element, crossed homomorphisms lift *)
  SUBGOAL_THEN
   `!f0. f0 IN crossed_homomorphisms
                 (subgroup_generated
                   (subgroup_generated (special_linear_group integer_ring)
                                       ks2)
                   (ks:int^2^2->bool))
                 (v3:D group#(A->D->D)) (ml_red_act m rho3)
         ==> ?f1. f1 IN crossed_homomorphisms
                          (subgroup_generated
                            (subgroup_generated
                              (special_linear_group integer_ring) ks2) ks)
                          (v2:C group#(A->C->C)) (ml_red_act m rho2) /\
                  !s. s IN ks ==> f0 s = (v:C->D) (f1 s)`
  (LABEL_TAC "liftks") THENL
   [SUBGOAL_THEN
     `subgroup_generated
       (subgroup_generated (special_linear_group integer_ring) ks2)
       (ks:int^2^2->bool) =
      subgroup_generated (special_linear_group integer_ring) ks`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `f0:int^2^2->D` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ks:int^2^2->bool`; `v2:C group#(A->C->C)`;
      `ml_red_act m (rho2:int^2^2->C->C)`; `v3:D group#(A->D->D)`;
      `ml_red_act m (rho3:int^2^2->D->D)`; `v:C->D`; `f0:int^2^2->D`]
     SL2_INTEGER_NONELLIPTIC_CROSSED_HOMOMORPHISM_LIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "tr" ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* ks maps onto SL2(Z/m): no nonzero vector of v3 is fixed by ks *)
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(v3:D group#(A->D->D))) /\
        (!x. x IN ks ==> ml_red_act m (rho3:int^2^2->D->D) x y = y)
        ==> y = group_id(FST v3)`
  (LABEL_TAC "nofixks") THENL
   [X_GEN_TAC `y:D` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")) THEN
    USE_THEN "nofix" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `H:int->bool`; `m:num`; `r:num`; `t:int^2^2`]
      MGSQ_KERNEL_ONTO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    USE_THEN "fix" (MP_TAC o SPEC `s:int^2^2`) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "ks" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXPAND_TAC "s2" THEN REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ml_red_act]];
    ALL_TAC] THEN
  (* on ks2, the union of ks and -ks: the central involution -1 *)
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (ks2:int^2^2->bool)`;
    `ks:int^2^2->bool`;
    `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho2:int^2^2->C->C)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`] MGSQ_LIFT_CENTRAL_INVOLUTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                  el 1 (CONJUNCTS MGSQ_NEG_FACTS)];
      GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      MATCH_ACCEPT_TAC(el 2 (CONJUNCTS MGSQ_NEG_FACTS));
      X_GEN_TAC `x:int^2^2` THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED] THEN
      MAP_EVERY EXPAND_TAC ["ks2"; "ks"] THEN
      REWRITE_TAC[IN_ELIM_THM; el 3 (CONJUNCTS MGSQ_NEG_FACTS)] THEN
      STRIP_TAC THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[];
        DISJ2_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP (INTEGER_RULE
           `!d n:int. (d == --(&1)) (mod n) ==> (--d == &1) (mod n)`))]];
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      REWRITE_TAC[ml_red_act; el 5 (CONJUNCTS MGSQ_NEG_FACTS)] THEN
      USE_THEN "neg2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:D` THEN DISCH_TAC THEN
      REMOVE_THEN "onto" (MP_TAC o SPEC `y:D` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y2:C`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `subgroup_generated (special_linear_group integer_ring)
                            (ks2:int^2^2->bool)`;
        `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
        `ml_red_act m (rho2:int^2^2->C->C)`;
        `ml_red_act m (rho3:int^2^2->D->D)`; `v:C->D`]
       GROUP_MODULE_HOMOMORPHISM_PRESERVES) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`; `y2:C`] o
       el 3 o CONJUNCTS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[ml_red_act; el 5 (CONJUNCTS MGSQ_NEG_FACTS)] THEN
      USE_THEN "neg2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "nofixks" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "liftks" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "liftks2")] THEN
  (* the index of ks2 in s2 is odd: from ks2 to s2 *)
  MP_TAC(ISPECL
   [`k:A ring`; `r:num`;
    `CARD {right_coset
            (subgroup_generated (special_linear_group integer_ring) s2)
            (ks2:int^2^2->bool) y | y |
           y IN group_carrier
                 (subgroup_generated (special_linear_group integer_ring)
                                     s2)}`] MGSQ_ODD_INDEX_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (s2:int^2^2->bool)`;
    `ks2:int^2^2->bool`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho2:int^2^2->C->C)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`] MLQUOT_LIFT_FINITE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `subgroup_generated
       (subgroup_generated (special_linear_group integer_ring) s2)
       (ks2:int^2^2->bool) =
      subgroup_generated (special_linear_group integer_ring) ks2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `f0:int^2^2->D` THEN DISCH_TAC THEN
    REMOVE_THEN "liftks2" (MP_TAC o SPEC `f0:int^2^2->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `s2:int^2^2->bool`] CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* The Hecke operator at a prime r maps H^1 with coefficients in v3 into the *)
(* image of H^1 with coefficients in v2, when the crossed homomorphisms of   *)
(* the group of the Hecke correspondence at r lift along v (the proof of     *)
(* MLQUOT_HECKE_IMAGE, with the lifting as a hypothesis).                    *)
let MGSQ_HECKE_IMAGE = prove
 (`!(k:A ring) N (H:int->bool) m r
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D) x.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        ~(r = 0) /\ coprime(r,m) /\
        (!f0. f0 IN crossed_homomorphisms
                      (subgroup_generated
                        (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N H))
                        (cohcarrier_gamma_h N H INTER
                         cohcarrier_gamma0_upper r))
                      v3 (ml_red_act m rho3)
              ==> ?f1. f1 IN crossed_homomorphisms
                               (subgroup_generated
                                 (subgroup_generated
                                   (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
                                 (cohcarrier_gamma_h N H INTER
                                  cohcarrier_gamma0_upper r))
                               v2 (ml_red_act m rho2) /\
                       !s. s IN cohcarrier_gamma_h N H INTER
                                cohcarrier_gamma0_upper r
                           ==> f0 s = v(f1 s)) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v3 rho3))
        ==> ?y. y IN group_carrier(FST(ml_h1_coeff N H m v2 rho2)) /\
                hcoh_h1_map
                 (subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))
                 v3 (ml_red_act m rho3) v y =
                ml_hecke_coeff N H m v3 rho3 r x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v3:D group#(A->D->D)`;
    `rho3:int^2^2->D->D`; `r:num`] MLCOEFF_HECKE_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `cohcarrier_gamma_h N (H:int->bool)`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `v3:D group#(A->D->D)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `x:(int^2^2->D)->bool`] MLCOEFF_H1_CASES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->D`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `group_carrier
      (subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N (H:int->bool)))`;
    `cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper r`;
    `hcoh_c_top r`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho2:int^2^2->C->C)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`;
    `(rho3:int^2^2->D->D)
       (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) r))`;
    `f:int^2^2->D`] MLQUOT_Z1_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:int^2^2->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z1"))) THEN
  EXISTS_TAC
   `hcoh_h1pi
     (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N (H:int->bool)))
     (v2:C group#(A->C->C)) (ml_red_act m (rho2:int^2^2->C->C))
     (f2:int^2^2->C)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N (H:int->bool))`;
      `v2:C group#(A->C->C)`; `ml_red_act m (rho2:int^2^2->C->C)`;
      `f2:int^2^2->C`] MLCOEFF_H1PI_IN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho2:int^2^2->C->C)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`; `f2:int^2^2->C`] MLCOEFF_H1_MAP_H1PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  USE_THEN "z1" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `group_carrier
      (subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N (H:int->bool)))`;
    `cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper r`;
    `hcoh_c_top r`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho3:int^2^2->D->D)`;
    `(rho3:int^2^2->D->D)
       (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) r))`;
    `f:int^2^2->D`] HCOH_H1_H1PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* An eigenclass x of the Hecke operator at r with eigenvalue a <> 0 comes   *)
(* from H^1 with coefficients in v2, under the same hypothesis:              *)
(* x = a^-1 T_r x (the first case of MLQUOT_EIGEN_IMAGE).                    *)
let MGSQ_EIGEN_IMAGE = prove
 (`!(k:A ring) N (H:int->bool) m r
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D) (a:A) x.
        H subgroup_of unit_group(integer_mod_ring N) /\ field k /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        ~(r = 0) /\ coprime(r,m) /\
        (!f0. f0 IN crossed_homomorphisms
                      (subgroup_generated
                        (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N H))
                        (cohcarrier_gamma_h N H INTER
                         cohcarrier_gamma0_upper r))
                      v3 (ml_red_act m rho3)
              ==> ?f1. f1 IN crossed_homomorphisms
                               (subgroup_generated
                                 (subgroup_generated
                                   (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
                                 (cohcarrier_gamma_h N H INTER
                                  cohcarrier_gamma0_upper r))
                               v2 (ml_red_act m rho2) /\
                       !s. s IN cohcarrier_gamma_h N H INTER
                                cohcarrier_gamma0_upper r
                           ==> f0 s = v(f1 s)) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v3 rho3)) /\
        ml_hecke_coeff N H m v3 rho3 r x =
        SND(ml_h1_coeff N H m v3 rho3) a x
        ==> ?y. y IN group_carrier(FST(ml_h1_coeff N H m v2 rho2)) /\
                hcoh_h1_map
                 (subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))
                 v3 (ml_red_act m rho3) v y = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `r:num`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
    `rho3:int^2^2->D->D`; `v:C->D`; `x:(int^2^2->D)->bool`]
   MGSQ_HECKE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:(int^2^2->C)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "y1"))) THEN
  SUBGOAL_THEN
   `ring_inv k (a:A) IN ring_carrier k /\
    ring_mul k (ring_inv k a) a = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `rho2:int^2^2->C->C`] MLCOEFF_H1_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v3:D group#(A->D->D)`;
    `rho3:int^2^2->D->D`] MLCOEFF_H1_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
    `v:C->D`] MLCOEFF_H1_MAP_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "vs" o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  EXISTS_TAC
   `SND (ml_h1_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2)
        (ring_inv k (a:A)) (y1:(int^2^2->C)->bool)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `ml_h1_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2`]
     MODULE_SMUL_GEN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "vs" (MP_TAC o SPECL
   [`ring_inv k (a:A)`; `y1:(int^2^2->C)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "y1" SUBST1_TAC THEN
  UNDISCH_TAC
   `ml_hecke_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3 r x =
    SND(ml_h1_coeff N H m v3 rho3) (a:A) x` THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3`]
   MODULE_MUL_SMUL_GEN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_inv k (a:A)`; `a:A`; `x:(int^2^2->D)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3`]
   MODULE_1_SMUL_GEN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* If the crossed homomorphisms of the level group lift along v, every class *)
(* of H^1 with coefficients in v3 comes from H^1 with coefficients in v2.    *)
let MGSQ_LIFT_IMAGE = prove
 (`!(k:A ring) N (H:int->bool) m
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D) x.
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        (!f. f IN crossed_homomorphisms
                    (subgroup_generated (special_linear_group integer_ring)
                                        (cohcarrier_gamma_h N H))
                    v3 (ml_red_act m rho3)
             ==> ?f2. f2 IN crossed_homomorphisms
                             (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H))
                             v2 (ml_red_act m rho2) /\
                      !s. s IN group_carrier
                                (subgroup_generated
                                  (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N H))
                          ==> f s = v(f2 s)) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v3 rho3))
        ==> ?y. y IN group_carrier(FST(ml_h1_coeff N H m v2 rho2)) /\
                hcoh_h1_map
                 (subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))
                 v3 (ml_red_act m rho3) v y = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_h1_coeff] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lift")
     ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `cohcarrier_gamma_h N (H:int->bool)`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `v3:D group#(A->D->D)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `x:(int^2^2->D)->bool`] MLCOEFF_H1_CASES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->D`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  USE_THEN "lift" (MP_TAC o SPEC `f:int^2^2->D`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:int^2^2->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fv"))) THEN
  EXISTS_TAC
   `hcoh_h1pi
     (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N (H:int->bool)))
     (v2:C group#(A->C->C)) (ml_red_act m (rho2:int^2^2->C->C))
     (f2:int^2^2->C)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N (H:int->bool))`;
      `v2:C group#(A->C->C)`; `ml_red_act m (rho2:int^2^2->C->C)`;
      `f2:int^2^2->C`] MLCOEFF_H1PI_IN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho2:int^2^2->C->C)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`; `f2:int^2^2->C`] MLCOEFF_H1_MAP_H1PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `v3:D group#(A->D->D)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `f:int^2^2->D`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "fv" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* Right exactness in characteristic 2 for a surjection v2 -> v3 of          *)
(* coefficient modules and a level group Gamma_H(N) that contains -1 (the    *)
(* companion of MLQUOT_COEFF_ONTO).                                          *)
let MG_S_QUOT2_GEN = prove
 (`!N (H:int->bool) m (k:A ring)
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D)
    (sp:num->bool) (th:num+int->A) r0.
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h N H /\
        coprime(N,m) /\ field k /\ ring_char k = 2 /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        (?b. FINITE b /\ module_basis k v2 b) /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        IMAGE v (group_carrier(FST v2)) = group_carrier(FST v3) /\
        (!y. y IN group_carrier(FST v2)
             ==> rho2 (ring_mat2 (ring_neg (integer_mod_ring m)
                                    (ring_1 (integer_mod_ring m)))
                                 (ring_0 (integer_mod_ring m))
                                 (ring_0 (integer_mod_ring m))
                                 (ring_neg (integer_mod_ring m)
                                    (ring_1 (integer_mod_ring m)))) y = y) /\
        (!y. y IN group_carrier(FST v3) /\
             (!s. s IN group_carrier
                        (special_linear_group (integer_mod_ring m))
                  ==> rho3 s y = y)
             ==> y = group_id(FST v3)) /\
        (!l. prime l ==> th(INL l) IN ring_carrier k) /\
        (!q. prime q /\ q divides N * m ==> q IN sp) /\
        prime r0 /\ 5 <= r0 /\ ~(r0 IN sp) /\ (r0 == 3) (mod 4) /\
        ~(th(INL r0) = ring_0 k) /\
        ml_coeff_eigen N H m v3 rho3 sp th
        ==> ml_coeff_eigen N H m v2 rho2 sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ml_coeff_eigen]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->D)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eig")))) THEN
  SUBGOAL_THEN `~(r0 divides N * m)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((r0:num) IN sp)` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r0 divides N) /\ coprime(r0:num,m)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN CONJ_TAC THEN
    UNDISCH_TAC `~(r0 divides N * m)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(N * r0,m) /\ ~(r0 = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LMUL] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `5 <= r0` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:num+int->A) (INL r0) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "eig" (MP_TAC o SPEC `r0:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `r0:num`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
    `rho3:int^2^2->D->D`; `v:C->D`] MGSQ_LIFT_UPPER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `r0:num`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
    `rho3:int^2^2->D->D`; `v:C->D`; `(th:num+int->A) (INL r0)`;
    `x:(int^2^2->D)->bool`] MGSQ_EIGEN_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:(int^2^2->C)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
    `v:C->D`; `sp:num->bool`; `th:num+int->A`; `x:(int^2^2->D)->bool`;
    `y0:(int^2^2->C)->bool`] MLQUOT_EIGEN_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* Along an isomorphism v2 -> v3 of coefficient modules a system that occurs *)
(* in H^1 with coefficients in v3 occurs in H^1 with coefficients in v2 (no  *)
(* condition on the system or on the characteristic).                        *)
let MG_S_COEFF_ISO = prove
 (`!N (H:int->bool) m (k:A ring)
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D)
    (sp:num->bool) (th:num+int->A).
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        field k /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        (?b. FINITE b /\ module_basis k v2 b) /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        IMAGE v (group_carrier(FST v2)) = group_carrier(FST v3) /\
        (!x y. x IN group_carrier(FST v2) /\ y IN group_carrier(FST v2) /\
               v x = v y
               ==> x = y) /\
        (!l. prime l ==> th(INL l) IN ring_carrier k) /\
        ml_coeff_eigen N H m v3 rho3 sp th
        ==> ml_coeff_eigen N H m v2 rho2 sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ml_coeff_eigen]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->D)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eig")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `cohcarrier_gamma_h N (H:int->bool)`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho2:int^2^2->C->C)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`] MGSQ_LIFT_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
    `v:C->D`; `x:(int^2^2->D)->bool`] MGSQ_LIFT_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:(int^2^2->C)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
    `v:C->D`; `sp:num->bool`; `th:num+int->A`; `x:(int^2^2->D)->bool`;
    `y0:(int^2^2->C)->bool`] MLQUOT_EIGEN_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* Devissage along a subquotient. Let M be a finite dimensional module of    *)
(* GL2(Z/m) over a field k and sb inside sa two submodules. A system that is *)
(* not Eisenstein and occurs in H^1 with coefficients in sa/sb occurs in H^1 *)
(* with coefficients in M, if sb = 0, or if k has characteristic 2, the      *)
(* level group contains -1, -1 acts trivially on sa, sa/sb has no nonzero    *)
(* vector fixed by SL2(Z/m) and the system does not vanish at a prime        *)
(* r0 >= 5, r0 = 3 modulo 4, outside sp: from sa/sb to sa by MG_S_COEFF_ISO, *)
(* resp. MG_S_QUOT2_GEN, and from sa to M by ML_COEFF_SUB.                   *)
let MG_S_COEFF_SUBQUOTIENT_2 = prove
 (`!N (H:int->bool) m (k:A ring) (M:B group#(A->B->B)) (rho:int^2^2->B->B)
    sa sb (sp:num->bool) (th:num+int->A).
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        ~(m = 0) /\ coprime(N,m) /\ field k /\
        ml_coeff_module k m M rho /\
        (?b. FINITE b /\ module_basis k M b) /\
        group_submodule k (general_linear_group (integer_mod_ring m))
          M rho sa /\
        group_submodule k (general_linear_group (integer_mod_ring m))
          M rho sb /\
        sb SUBSET sa /\
        (!l. prime l ==> th(INL l) IN ring_carrier k) /\
        (!q. prime q /\ q divides N * m ==> q IN sp) /\
        ml_non_eisenstein k sp th /\
        (sb = {group_id(FST M)} \/
         ring_char k = 2 /\
         ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN cohcarrier_gamma_h N H /\
         (!y. y IN sa
              ==> rho (ring_mat2 (ring_neg (integer_mod_ring m)
                                    (ring_1 (integer_mod_ring m)))
                                 (ring_0 (integer_mod_ring m))
                                 (ring_0 (integer_mod_ring m))
                                 (ring_neg (integer_mod_ring m)
                                    (ring_1 (integer_mod_ring m)))) y = y) /\
         (!y. y IN group_carrier
                    (FST(quotient_module
                          (subgroup_generated (FST M) sa,SND M) sb)) /\
              (!s. s IN group_carrier
                         (special_linear_group (integer_mod_ring m))
                   ==> group_quotient_module_action
                         (subgroup_generated (FST M) sa,SND M) sb rho s y =
                       y)
              ==> y = group_id
                       (FST(quotient_module
                             (subgroup_generated (FST M) sa,SND M) sb))) /\
         (?r0. prime r0 /\ 5 <= r0 /\ ~(r0 IN sp) /\ (r0 == 3) (mod 4) /\
               ~(th(INL r0) = ring_0 k))) /\
        ml_coeff_eigen N H m
          (quotient_module (subgroup_generated (FST M) sa,SND M) sb)
          (group_quotient_module_action
            (subgroup_generated (FST M) sa,SND M) sb rho) sp th
        ==> ml_coeff_eigen N H m M rho sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "alt")
          ASSUME_TAC)))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ml_coeff_module]) THEN
  (* the sequence sa -> M -> M/sa *)
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `M:B group#(A->B->B)`; `rho:int^2^2->B->B`; `sa:B->bool`]
   MGSQ_SUBMODULE_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* sb is a submodule of the module of sa; the sequence sb -> sa -> sa/sb *)
  SUBGOAL_THEN
   `group_submodule k (general_linear_group (integer_mod_ring m))
      ((subgroup_generated (FST M) sa,SND M):B group#(A->B->B))
      (rho:int^2^2->B->B) sb`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
      `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `rho:int^2^2->B->B`; `sa:B->bool`; `sb:B->bool`]
     GROUP_SUBMODULE_OF_SUBMODULE) THEN
    REWRITE_TAC[PAIR] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `(subgroup_generated (FST M) sa,SND M):B group#(A->B->B)`;
    `rho:int^2^2->B->B`; `sb:B->bool`] MGSQ_SUBMODULE_DATA) THEN
  REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(subgroup_generated (subgroup_generated (FST M) sa) sb,SND M):
     B group#(A->B->B)`;
    `(subgroup_generated (FST M) sa,SND M):B group#(A->B->B)`;
    `quotient_module
      ((subgroup_generated (FST M) sa,SND M):B group#(A->B->B)) sb`;
    `\x:B. x`;
    `right_coset (subgroup_generated (FST(M:B group#(A->B->B))) sa) sb`]
   MLQUOT_SHORT_EXACT_ONTO) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[FST] THEN DISCH_TAC]
  THEN
  SUBGOAL_THEN `(sa:B->bool) subgroup_of FST(M:B group#(A->B->B))`
  (LABEL_TAC "sasub") THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `(subgroup_generated (FST M) sa,SND M):B group#(A->B->B)`;
    `rho:int^2^2->B->B`; `sb:B->bool`] GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[FST] THEN DISCH_TAC]
  THEN
  (* from sa/sb to sa *)
  SUBGOAL_THEN
   `ml_coeff_eigen N (H:int->bool) m
      ((subgroup_generated (FST M) sa,SND M):B group#(A->B->B))
      (rho:int^2^2->B->B) sp (th:num+int->A)`
  ASSUME_TAC THENL
   [REMOVE_THEN "alt" (DISJ_CASES_THEN2
      (fun sb0 ->
        SUBGOAL_THEN
         `!x y:B.
             x IN group_carrier
                   (subgroup_generated (FST(M:B group#(A->B->B))) sa) /\
             y IN group_carrier(subgroup_generated (FST M) sa) /\
             right_coset (subgroup_generated (FST M) sa) sb x =
             right_coset (subgroup_generated (FST M) sa) sb y
             ==> x = y`
        ASSUME_TAC THENL
         [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
          MP_TAC(ISPECL
           [`subgroup_generated (FST(M:B group#(A->B->B))) sa`;
            `sb:B->bool`; `x:B`; `y:B`] RIGHT_COSET_EQ) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN SUBST1_TAC sb0 THEN
          REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN
          MP_TAC(ISPECL
           [`subgroup_generated (FST(M:B group#(A->B->B))) sa`;
            `x:B`; `y:B`] GROUP_DIV_EQ_ID) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`N:num`; `H:int->bool`; `m:num`; `k:A ring`;
          `(subgroup_generated (FST M) sa,SND M):B group#(A->B->B)`;
          `quotient_module
            ((subgroup_generated (FST M) sa,SND M):B group#(A->B->B)) sb`;
          `rho:int^2^2->B->B`;
          `group_quotient_module_action
            ((subgroup_generated (FST M) sa,SND M):B group#(A->B->B)) sb
            (rho:int^2^2->B->B)`;
          `right_coset (subgroup_generated (FST(M:B group#(A->B->B))) sa)
                       sb`;
          `sp:num->bool`; `th:num+int->A`] MG_S_COEFF_ISO) THEN
        REWRITE_TAC[FST; SND] THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[ml_coeff_module]; DISCH_THEN ACCEPT_TAC])
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`N:num`; `H:int->bool`; `m:num`; `k:A ring`;
      `(subgroup_generated (FST M) sa,SND M):B group#(A->B->B)`;
      `quotient_module
        ((subgroup_generated (FST M) sa,SND M):B group#(A->B->B)) sb`;
      `rho:int^2^2->B->B`;
      `group_quotient_module_action
        ((subgroup_generated (FST M) sa,SND M):B group#(A->B->B)) sb
        (rho:int^2^2->B->B)`;
      `right_coset (subgroup_generated (FST(M:B group#(A->B->B))) sa) sb`;
      `sp:num->bool`; `th:num+int->A`; `r0:num`] MG_S_QUOT2_GEN) THEN
    REWRITE_TAC[FST; SND] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[ml_coeff_module] THEN
    USE_THEN "sasub" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* from sa to M *)
  MP_TAC(ISPECL
   [`N:num`; `H:int->bool`; `m:num`; `k:A ring`;
    `(subgroup_generated (FST M) sa,SND M):B group#(A->B->B)`;
    `M:B group#(A->B->B)`;
    `quotient_module (M:B group#(A->B->B)) sa`;
    `rho:int^2^2->B->B`; `rho:int^2^2->B->B`;
    `group_quotient_module_action (M:B group#(A->B->B)) sa
       (rho:int^2^2->B->B)`;
    `\x:B. x`; `right_coset (FST(M:B group#(A->B->B))) sa`;
    `sp:num->bool`; `th:num+int->A`] ML_COEFF_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ml_coeff_module]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* 5. The functions on the projective line over F_q, q an odd prime, with    *)
(* values in a field of characteristic 2: a system that occurs in H^1 with   *)
(* coefficients in a submodule or in the heart occurs in H^1 with            *)
(* coefficients in all functions.                                            *)
(* ========================================================================= *)

(* The inverse of the matrix -1 over any ring is -1.                         *)
let MGSQ_NEG_SCALAR_INV = prove
 (`!r:A ring.
        ring_matrix_inv r
          (ring_mat2 (ring_neg r (ring_1 r)) (ring_0 r) (ring_0 r)
                     (ring_neg r (ring_1 r))) =
        ring_mat2 (ring_neg r (ring_1 r)) (ring_0 r) (ring_0 r)
                  (ring_neg r (ring_1 r))`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_neg r (ring_1 r):A`; `ring_0 r:A`; `ring_0 r:A`;
    `ring_neg r (ring_1 r):A`] RING_MATRIX_INV_MAT2_DET_1) THEN
  REWRITE_TAC[RING_NEG_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[RING_NEG; RING_1; RING_0; RING_MUL_LNEG; RING_MUL_RNEG;
           RING_NEG_NEG; RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO]);;

(* The matrix -1 acts trivially on the functions on the projective line.     *)
let MGSQ_CUSPIDAL_IND_NEG = prove
 (`!q (k:A ring) y.
        prime q /\
        y IN group_carrier
              (FST(product_module (cuspidal_projline q)
                     (\L:int^2->bool. ring_module k)))
        ==> cuspidal_ind q k
              (ring_mat2 (ring_neg (integer_mod_ring q)
                            (ring_1 (integer_mod_ring q)))
                         (ring_0 (integer_mod_ring q))
                         (ring_0 (integer_mod_ring q))
                         (ring_neg (integer_mod_ring q)
                            (ring_1 (integer_mod_ring q)))) y = y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`cuspidal_projline q`; `k:A ring`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `k:A ring`] GROUP_MODULE_CUSPIDAL_IND) THEN
    DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS o
               MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[GSYM RING_MATRIX_SCALAR_EQ_MAT2;
                    IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    SIMP_TAC[RING_UNIT_NEG; RING_UNIT_1];
    X_GEN_TAC `L:int^2->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[cuspidal_ind; MGSQ_NEG_SCALAR_INV; RESTRICTION] THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM RING_MATRIX_SCALAR_EQ_MAT2] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_FIXES_LINES THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; RING_UNIT_NEG; RING_UNIT_1;
                 GSYM CUSPIDAL_PROJLINE_RING_LINES]]);;

(* The functions on the projective line over F_q, q odd, in characteristic   *)
(* 2: for submodules sb inside sa with sb = 0, or with sa the functions of   *)
(* sum 0 and sb the constants (the heart), a system of H^1(Gamma_0(N),sa/sb) *)
(* that is not Eisenstein and does not vanish at a prime r0 >= 5, r0 = 3     *)
(* modulo 4, outside sp, occurs in H^1(Gamma_0(N),all functions).            *)
let MG_S_PROJLINE_SUBQUOTIENT_2 = prove
 (`!N q (kf:K ring) sa sb (sp:num->bool) (th:num+int->K).
        ~(N = 0) /\ prime q /\ ~(q = 2) /\ ~(q divides N) /\
        field kf /\ ring_char kf = 2 /\
        group_submodule kf (general_linear_group (integer_mod_ring q))
          (product_module (cuspidal_projline q)
             (\L:int^2->bool. ring_module kf))
          (cuspidal_ind q kf) sa /\
        group_submodule kf (general_linear_group (integer_mod_ring q))
          (product_module (cuspidal_projline q)
             (\L:int^2->bool. ring_module kf))
          (cuspidal_ind q kf) sb /\
        sb SUBSET sa /\
        (sb = {group_id(FST(product_module (cuspidal_projline q)
                              (\L:int^2->bool. ring_module kf)))} \/
         sa = permutation_augmentation (cuspidal_projline q) kf /\
         sb = permutation_constants (cuspidal_projline q) kf) /\
        (!l. prime l ==> th(INL l) IN ring_carrier kf) /\
        (!l. prime l /\ l divides N * q ==> l IN sp) /\
        ml_non_eisenstein kf sp th /\
        (?r0. prime r0 /\ 5 <= r0 /\ ~(r0 IN sp) /\ (r0 == 3) (mod 4) /\
              ~(th(INL r0) = ring_0 kf)) /\
        ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) q
          (quotient_module
            (subgroup_generated
              (FST(product_module (cuspidal_projline q)
                     (\L:int^2->bool. ring_module kf))) sa,
             SND(product_module (cuspidal_projline q)
                   (\L:int^2->bool. ring_module kf))) sb)
          (group_quotient_module_action
            (subgroup_generated
              (FST(product_module (cuspidal_projline q)
                     (\L:int^2->bool. ring_module kf))) sa,
             SND(product_module (cuspidal_projline q)
                   (\L:int^2->bool. ring_module kf))) sb
            (cuspidal_ind q kf)) sp th
        ==> ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) q
              (product_module (cuspidal_projline q)
                 (\L:int^2->bool. ring_module kf))
              (cuspidal_ind q kf) sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "alt")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          ASSUME_TAC)))))))))))))) THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `q:num`;
    `kf:K ring`;
    `product_module (cuspidal_projline q)
       (\L:int^2->bool. ring_module (kf:K ring))`;
    `cuspidal_ind q (kf:K ring)`;
    `sa:((int^2->bool)->K)->bool`; `sb:((int^2->bool)->K)->bool`;
    `sp:num->bool`; `th:num+int->K`] MG_S_COEFF_SUBQUOTIENT_2) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ml_coeff_module; GROUP_MODULE_CUSPIDAL_IND];
    MP_TAC(ISPECL [`q:num`; `kf:K ring`]
      GL2_PROJLINE_AUGMENTATION_SEQUENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS)];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REMOVE_THEN "alt" (DISJ_CASES_THEN2
     (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
     (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)) THEN
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  INT_DIVIDES_0] THEN
      INT_ARITH_TAC;
      GEN_TAC THEN REWRITE_TAC[permutation_augmentation; IN_ELIM_THM] THEN
      STRIP_TAC THEN MATCH_MP_TAC MGSQ_CUSPIDAL_IND_NEG THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM permutation_augmentation_module;
                  GSYM permutation_heart_module] THEN
      GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC GL2_PROJLINE_HEART_NO_SL2_FIXED THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `q:num` PRIME_ODD) THEN
      ASM_REWRITE_TAC[DIVIDES_2; EVEN_ADD; ARITH; NOT_EVEN];
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

the_interface := mg_s_quot2_saved_interface;;
type_invention_error := mg_s_quot2_saved_tie;;
