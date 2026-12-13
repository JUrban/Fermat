(* ========================================================================= *)
(* H^1 of the congruence subgroups Gamma_H(N) with coefficients in a module  *)
(* of GL2(Z/m): right exactness at a system of Hecke eigenvalues that has an *)
(* auxiliary prime.                                                          *)
(*                                                                           *)
(* ML_COEFF_QUOT: let k be a field of characteristic p and                   *)
(* 0 -> v1 -> v2 -> v3 -> 0 an exact sequence of finite dimensional          *)
(* k-modules with an action of GL2(Z/m) (ml_coeff_module), m prime to N. Let *)
(* th be a system of eigenvalues with values in k for which there is a prime *)
(* r >= 5 outside sp (a set that contains the primes of N m), not congruent  *)
(* to 1 modulo p, with th(T_r) <> 0 or r not congruent to -1 modulo p        *)
(* (ml_aux_prime). If th occurs in H^1(Gamma_H(N),v3) (ml_coeff_eigen), it   *)
(* occurs in H^1(Gamma_H(N),v2). Only the surjection v2 -> v3 is used        *)
(* (MLQUOT_COEFF_ONTO).                                                      *)
(*                                                                           *)
(* How the proof goes. Write G for Gamma_H(N), s2 for the subgroup of the    *)
(* matrices of G with upper right entry divisible by r (the group of the     *)
(* Hecke correspondence T_r) and ks for the matrices of s2 with lower right  *)
(* entry congruent to 1 modulo r.                                            *)
(*  (1) ks is the kernel of the homomorphism "lower right entry mod r" from  *)
(*      s2 to the units mod r, so its index in s2 divides r - 1; a matrix of *)
(*      ks has trace 2 mod r, so ks has no element of trace 0, 1, -1 and     *)
(*      does not contain -1 (r >= 5): MLQUOT_UPPER_KERNEL.                   *)
(*  (2) So every crossed homomorphism of ks with values in v3 is the image   *)
(*      of one with values in v2                                             *)
(*      (SL2_INTEGER_NONELLIPTIC_CROSSED_HOMOMORPHISM_LIFT of                *)
(*      FLT/sl2transferexact.ml).                                            *)
(*  (3) Corestriction after restriction is the index up to a principal       *)
(*      crossed homomorphism (MLQUOT_COR_FUN_RESTRICTION, for the            *)
(*      corestriction sum hcoh_cor_fun of FLT/cohtransferhecke.ml), and      *)
(*      corestriction is natural in the module (MLQUOT_COR_FUN_NATURAL). So  *)
(*      lifting of crossed homomorphisms along a surjection passes from a    *)
(*      subgroup to the group when the index is invertible in the ring       *)
(*      (MLQUOT_LIFT_FINITE_INDEX). As p does not divide r - 1, crossed      *)
(*      homomorphisms of s2 lift from v3 to v2 (MLQUOT_LIFT_UPPER).          *)
(*  (4) The Hecke operator T_r is, by its definition, the corestriction from *)
(*      s2 of a crossed homomorphism of s2; hence T_r maps H^1(G,v3) into    *)
(*      the image of H^1(G,v2) (MLQUOT_Z1_LIFT, MLQUOT_HECKE_IMAGE). If p    *)
(*      does not divide the index r + 1 of s2 in G, all of H^1(G,v3) is in   *)
(*      that image (MLQUOT_INDEX_IMAGE). In both cases an eigenclass x of    *)
(*      H^1(G,v3) is the image of a class of H^1(G,v2)                       *)
(*      (MLQUOT_EIGEN_IMAGE).                                                *)
(*  (5) The preimage in H^1(G,v2) of the line of x is a finite dimensional   *)
(*      space stable under the commuting operators T_l, and T_l - th(T_l)    *)
(*      maps it into the kernel of H^1(G,v2) -> H^1(G,v3), which does not    *)
(*      contain it: there is a common eigenvector                            *)
(*      (MODULE_COMMUTING_FAMILY_EIGENVECTOR; MLQUOT_EIGEN_PREIMAGE).        *)
(*                                                                           *)
(* Sections 1 and 2 hold general lemmas: on groups and crossed homomorphisms *)
(* (section 1) and on the corestriction sum hcoh_cor_fun of                  *)
(* FLT/cohtransferhecke.ml (section 2). No new constant.                     *)
(* It pins the numeral priorities after its needs lines and                  *)
(* restores the interface at its end.                                        *)
(*                                                                           *)
(* THE NEEDS LINES. Every line is used; names that need it:                  *)
(*   ml_aut_coeff.ml      nineteen lemmas on H^1 with coefficients in a      *)
(*                        module of GL2(Z/m):                                *)
(*                        MODULE_COMMUTING_FAMILY_EIGENVECTOR,               *)
(*                        SUBMODULE_CYCLIC,                                  *)
(*                        SUBMODULE_HOMOMORPHIC_PREIMAGE_GEN,                *)
(*                        CROSSED_HOMOMORPHISMS_DIV_PRINCIPAL,               *)
(*                        MLCOEFF_H1PI_IN, MLCOEFF_H1_CASES,                 *)
(*                        MLCOEFF_H1PI_SMUL, MLCOEFF_H1_MAP_H1PI,            *)
(*                        MLCOEFF_COR_FUN_CONG, MLCOEFF_RED_HOMOMORPHISM,    *)
(*                        MLCOEFF_INDEX_UPPER_PRIME, MLCOEFF_HECKE_COMMUTE,  *)
(*                        MLCOEFF_GOOD_PRIME, MLCOEFF_HECKE_DATA,            *)
(*                        MLCOEFF_HECKE_ENDO, MLCOEFF_H1_MAP_COEFF,          *)
(*                        MLCOEFF_HECKE_NATURAL, MLCOEFF_H1_MODULE,          *)
(*                        MLCOEFF_H1_FIELD.                                  *)
(*                        Its own needs lines bring the H^1 with             *)
(*                        coefficients (hcoh_cor_fun, hcoh_z1, HCOH_H1_H1PI  *)
(*                        of cohtransferhecke.ml; hcoh_h1_map of             *)
(*                        cohheckeh1.ml) and the level groups                *)
(*                        (COHCARRIER_GAMMA_H_SUBGROUP of cohlevel.ml).      *)
(*   ml_aut_defs.ml       the constants ml_coeff_module, ml_red_act,         *)
(*                        ml_h1_coeff, ml_hecke_coeff, ml_coeff_eigen,       *)
(*                        ml_aux_prime. The first line has loaded it: this   *)
(*                        line adds no file.                                 *)
(*   sl2transferexact.ml  SL2_INTEGER_NONELLIPTIC_CROSSED_HOMOMORPHISM_LIFT  *)
(*                        (four more files).                                 *)
(* In this order a fresh load reads every file under the numeral priorities  *)
(* of a fresh load of the needs line that brings it.                         *)
(* ========================================================================= *)

let ml_aut_coeffquot_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_coeff.ml";;
type_invention_error := false;;
(* Loaded by the line above already; here for its constants.                 *)
needs "FLT/ml_aut_defs.ml";;
type_invention_error := false;;
needs "FLT/sl2transferexact.ml";;
type_invention_error := ml_aut_coeffquot_saved_tie;;

let ml_aut_coeffquot_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

type_invention_error := true;;

(* ========================================================================= *)
(* 1. Groups and crossed homomorphisms.                                      *)
(* ========================================================================= *)

(* The index of the kernel of a homomorphism into a finite group divides the *)
(* order of that group.                                                      *)
let CARD_RIGHT_COSETS_GROUP_KERNEL_DIVIDES = prove
 (`!G G' (f:A->B).
        group_homomorphism (G,G') f /\ FINITE(group_carrier G')
        ==> FINITE {right_coset G (group_kernel (G,G') f) x | x |
                    x IN group_carrier G} /\
            CARD {right_coset G (group_kernel (G,G') f) x | x |
                  x IN group_carrier G} divides
            CARD(group_carrier G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{right_coset G (group_kernel (G,G') (f:A->B)) x | x |
     x IN group_carrier G} =_c
    group_image (G,G') f`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_GROUP_KERNEL;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_image (G,G') (f:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (G':B group)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
    SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP CARD_FINITE_CONG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ_ALT] CARD_EQ_CARD_IMP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC LAGRANGE_THEOREM THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_IMAGE]);;

(* Commutativity in an abelian group, as an implication.                     *)
let ABELIAN_GROUP_MUL_SYM = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G x y = group_mul G y x`,
  REWRITE_TAC[abelian_group] THEN MESON_TAC[]);;

(* In an abelian group c * s = x * y gives s / (y / c) = x.                  *)
let ABELIAN_GROUP_MUL_EQ_DIV_DIV = prove
 (`!G c s x y:A.
        abelian_group G /\ c IN group_carrier G /\ s IN group_carrier G /\
        x IN group_carrier G /\ y IN group_carrier G /\
        group_mul G c s = group_mul G x y
        ==> group_div G s (group_div G y c) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:A`; `group_div G y c:A`; `x:A`]
    ABELIAN_GROUP_DIV_EQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `c:A`; `s:A`]
    ABELIAN_GROUP_MUL_SOLVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_div] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G c) y:A = group_mul G y (group_inv G c)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_MUL_SYM THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_SYM THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]);;

(* What membership in crossed_homomorphisms gives: the values lie in the     *)
(* module, the cocycle identity holds, and a function that agrees with f on  *)
(* the group restricts to f.                                                 *)
let CROSSED_HOMOMORPHISMS_EXPAND = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) f.
        f IN crossed_homomorphisms G M act
        ==> (!s. s IN group_carrier G ==> f s IN group_carrier(FST M)) /\
            (!s t. s IN group_carrier G /\ t IN group_carrier G
                   ==> f(group_mul G s t) =
                       group_mul (FST M) (f s) (act s (f t))) /\
            (!f'. (!s. s IN group_carrier G ==> f' s = f s)
                  ==> RESTRICTION (group_carrier G) f' = f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; IN_EXTENSIONAL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f':K->B` THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:K` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* The restriction of a crossed homomorphism to a subgroup.                  *)
let CROSSED_HOMOMORPHISMS_RESTRICTION = prove
 (`!G h (M:B group#(A->B->B)) (act:K->B->B) f.
        h subgroup_of G /\ f IN crossed_homomorphisms G M act
        ==> RESTRICTION h f IN
            crossed_homomorphisms (subgroup_generated G h) M act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `f:K->B`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc")
   (CONJUNCTS_THEN2 (LABEL_TAC "fm") (K ALL_TAC))) THEN
  SUBGOAL_THEN `!s:K. s IN h ==> s IN group_carrier G` (LABEL_TAC "hG") THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!s t:K. s IN h /\ t IN h ==> group_mul G s t IN h`
  (LABEL_TAC "hm") THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
    CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                  RESTRICTION_IN_EXTENSIONAL;
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "fc" MATCH_MP_TAC THEN USE_THEN "hG" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G (s:K) t IN h` ASSUME_TAC THENL
   [USE_THEN "hm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "fm" MATCH_MP_TAC THEN
  CONJ_TAC THEN USE_THEN "hG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A crossed homomorphism of a subgroup h, in the form in which the          *)
(* corestriction takes it (the cocycle identity with the factors swapped).   *)
let CROSSED_HOMOMORPHISMS_ON_SUBGROUP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) f.
        group_module r G M act /\ h subgroup_of G /\
        f IN crossed_homomorphisms (subgroup_generated G h) M act
        ==> (!s. s IN h ==> f s IN group_carrier(FST M)) /\
            (!s t. s IN h /\ t IN h
                   ==> f(group_mul G s t) =
                       group_mul (FST M) (act s (f t)) (f s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:K->bool)`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `f:K->B`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
    CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc")
   (CONJUNCTS_THEN2 (LABEL_TAC "fm") (K ALL_TAC))) THEN
  CONJ_TAC THENL [USE_THEN "fc" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
  USE_THEN "fm" (MP_TAC o SPECL [`s:K`; `t:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_SYM THEN
  SUBGOAL_THEN `(s:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP];
    USE_THEN "fc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
                MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "fc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 2. The corestriction sum hcoh_cor_fun of                                  *)
(* FLT/cohtransferhecke.ml. It is natural                                    *)
(* in the module; after restriction it is the index, up to a principal       *)
(* crossed homomorphism; so crossed homomorphisms lift along a surjection of *)
(* modules from a subgroup of invertible index to the group, and the Hecke   *)
(* operator on cocycles has its values in the image of such a surjection     *)
(* when the crossed homomorphisms of its subgroup lift.                      *)
(* ========================================================================= *)

(* Naturality of the corestriction sum in the module.                        *)
let MLQUOT_COR_FUN_NATURAL = prove
 (`!r G h (M2:B group#(A->B->B)) (M3:C group#(A->C->C))
    (act2:K->B->B) (act3:K->C->C) (v:B->C) (f:K->B).
        group_module r G M2 act2 /\ group_module r G M3 act3 /\
        h subgroup_of G /\
        FINITE {right_coset G h y | y | y IN group_carrier G} /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        (!s. s IN h ==> f s IN group_carrier(FST M2))
        ==> !x. x IN group_carrier G
                ==> v(hcoh_cor_fun G h M2 act2 f x) =
                    hcoh_cor_fun G h M3 act3 (\s. v(f s)) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fh")))))) THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_PRESERVES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "v4")))) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(M2:B group#(A->B->B)),FST(M3:C group#(A->C->C))) (v:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN ASM_SMT_TAC[group_module_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(FST(M2:B group#(A->B->B))) /\
    abelian_group(FST(M3:C group#(A->C->C)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G h y | y | y IN group_carrier (G:K group)}
        ==> group_inv G (hcoh_rep q) IN group_carrier G /\
            (f:K->B) (hcoh_slip G h q x) IN
            group_carrier(FST(M2:B group#(A->B->B))) /\
            (act2:K->B->B) (group_inv G (hcoh_rep q))
              (f (hcoh_slip G h q x)) IN group_carrier(FST M2)`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `q:K->bool`; `x:K`]
      HCOH_SLIP_IN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `group_inv G (hcoh_rep q:K) IN group_carrier G /\
      (f:K->B) (hcoh_slip G h q x) IN
      group_carrier(FST(M2:B group#(A->B->B)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "fh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
                MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_cor_fun; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`FST(M2:B group#(A->B->B))`; `FST(M3:C group#(A->C->C))`; `v:B->C`;
    `{right_coset G h y | y | y IN group_carrier (G:K group)}`;
    `\q:K->bool. (act2:K->B->B) (group_inv G (hcoh_rep q))
                   ((f:K->B) (hcoh_slip G h q x))`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      USE_THEN "mem" (MP_TAC o SPEC `q:K->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "mem" (MP_TAC o SPEC `q:K->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "v4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* One summand of the corestriction of a crossed homomorphism f of G itself: *)
(* with rep = hcoh_rep q and rp the representative of the coset q x,        *)
(* rep^-1 slip = x rp^-1, so the cocycle identity gives                     *)
(* f(rep^-1) + rep^-1 f(slip) = f(x) + x f(rp^-1).                          *)
let MLQUOT_COR_FUN_TERM = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) f q x.
        group_module r G M act /\ h subgroup_of G /\
        f IN crossed_homomorphisms G M act /\
        q IN {right_coset G h y | y | y IN group_carrier G} /\
        x IN group_carrier G
        ==> hcoh_mul_right G x q IN
            {right_coset G h y | y | y IN group_carrier G} /\
            group_inv G (hcoh_rep q) IN group_carrier G /\
            group_inv G (hcoh_rep (hcoh_mul_right G x q)) IN
            group_carrier G /\
            hcoh_slip G h q x IN group_carrier G /\
            group_mul (FST M) (f(group_inv G (hcoh_rep q)))
              (act (group_inv G (hcoh_rep q)) (f(hcoh_slip G h q x))) =
            group_mul (FST M) (f x)
              (act x (f(group_inv G (hcoh_rep (hcoh_mul_right G x q)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `f:K->B`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "fm") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `q:K->bool`] HCOH_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `hcoh_mul_right G (x:K) q IN
    {right_coset G h y | y | y IN group_carrier G}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`] HCOH_MUL_RIGHT_BIJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 th)]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `hcoh_mul_right G (x:K) q`]
    HCOH_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `q:K->bool`; `x:K`]
    HCOH_SLIP_IN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `hcoh_slip G h q (x:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv G (hcoh_rep q:K) IN group_carrier G /\
    group_inv G (hcoh_rep (hcoh_mul_right G (x:K) q)) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (hcoh_rep q)) (hcoh_slip G h q x) =
    group_mul G (x:K) (group_inv G (hcoh_rep (hcoh_mul_right G x q)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[hcoh_slip] THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `q:K->bool`; `x:K`]
      HCOH_MUL_RIGHT_APPLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "fm" (MP_TAC o SPECL
   [`group_inv G (hcoh_rep q):K`; `hcoh_slip G h q (x:K)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "fm" (MP_TAC o SPECL
   [`x:K`; `group_inv G (hcoh_rep (hcoh_mul_right G x q)):K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Corestriction after restriction: for a crossed homomorphism f of G and a  *)
(* subgroup h of finite index n, the corestriction sum of f (which only     *)
(* sees f on h) divided by the principal crossed homomorphism of c, the sum *)
(* over the cosets q of f(rep(q)^-1), is the n-th multiple of f.            *)
let MLQUOT_COR_FUN_RESTRICTION = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) f.
        group_module r G M act /\ h subgroup_of G /\
        FINITE {right_coset G h y | y | y IN group_carrier G} /\
        f IN crossed_homomorphisms G M act
        ==> ?c. c IN group_carrier(FST M) /\
                !x. x IN group_carrier G
                    ==> group_div (FST M) (hcoh_cor_fun G h M act f x)
                                  (group_div (FST M) (act x c) c) =
                        group_pow (FST M) (f x)
                          (CARD {right_coset G h y | y |
                                 y IN group_carrier G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ac")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "am") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `f:K->B`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc") (K ALL_TAC)) THEN
  ABBREV_TAC
   `c = group_sum (FST(M:B group#(A->B->B)))
          {right_coset G h y | y | y IN group_carrier (G:K group)}
          (\q. (f:K->B)(group_inv G (hcoh_rep q)))` THEN
  EXISTS_TAC `c:B` THEN
  SUBGOAL_THEN `(c:B) IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:K->B) x IN group_carrier(FST(M:B group#(A->B->B))) /\
    (act:K->B->B) x c IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(M:B group#(A->B->B)),FST M)
                       ((act:K->B->B) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN USE_THEN "ac" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
      USE_THEN "am" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G h y | y | y IN group_carrier (G:K group)}
        ==> hcoh_mul_right G (x:K) q IN
            {right_coset G h y | y | y IN group_carrier G} /\
            group_inv G (hcoh_rep q) IN group_carrier G /\
            group_inv G (hcoh_rep (hcoh_mul_right G x q)) IN
            group_carrier G /\
            hcoh_slip G h q x IN group_carrier G /\
            group_mul (FST(M:B group#(A->B->B)))
              ((f:K->B)(group_inv G (hcoh_rep q)))
              ((act:K->B->B) (group_inv G (hcoh_rep q))
                 (f(hcoh_slip G h q x))) =
            group_mul (FST M) (f x)
              (act x (f(group_inv G (hcoh_rep (hcoh_mul_right G x q)))))`
  (LABEL_TAC "term") THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `f:K->B`;
                   `q:K->bool`; `x:K`] MLQUOT_COR_FUN_TERM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G h y | y | y IN group_carrier (G:K group)}
        ==> (f:K->B)(group_inv G (hcoh_rep q)) IN
            group_carrier(FST(M:B group#(A->B->B))) /\
            (act:K->B->B) (group_inv G (hcoh_rep q))
              (f(hcoh_slip G h q (x:K))) IN group_carrier(FST M) /\
            act x (f(group_inv G (hcoh_rep (hcoh_mul_right G x q)))) IN
            group_carrier(FST M)`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    USE_THEN "term" (MP_TAC o SPEC `q:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (K ALL_TAC))))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `c:B`;
    `hcoh_cor_fun G h (M:B group#(A->B->B)) (act:K->B->B) f (x:K)`;
    `group_pow (FST(M:B group#(A->B->B))) ((f:K->B) x)
       (CARD {right_coset G h y | y | y IN group_carrier (G:K group)})`;
    `(act:K->B->B) x c`] ABELIAN_GROUP_MUL_EQ_DIV_DIV) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[hcoh_cor_fun; RESTRICTION] THEN ASM_REWRITE_TAC[GROUP_SUM];
    MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_cor_fun; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B)))
     {right_coset G h y | y | y IN group_carrier (G:K group)}
     (\q. group_mul (FST M) ((f:K->B)(group_inv G (hcoh_rep q)))
            ((act:K->B->B) (group_inv G (hcoh_rep q))
               (f(hcoh_slip G h q (x:K)))))` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "c" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "mem" (MP_TAC o SPEC `q:K->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B)))
     {right_coset G h y | y | y IN group_carrier (G:K group)}
     (\q. group_mul (FST M) ((f:K->B) x)
            ((act:K->B->B) x
               (f(group_inv G (hcoh_rep (hcoh_mul_right G x q))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "term" (MP_TAC o SPEC `q:K->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> ACCEPT_TAC(last(CONJUNCTS th)))];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul (FST(M:B group#(A->B->B)))
     (group_sum (FST M)
       {right_coset G h y | y | y IN group_carrier (G:K group)}
       (\q. (f:K->B) x))
     (group_sum (FST M) {right_coset G h y | y | y IN group_carrier G}
       (\q. (act:K->B->B) x
              (f(group_inv G (hcoh_rep (hcoh_mul_right G x q))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "mem" (MP_TAC o SPEC `q:K->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_CONST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `h:K->bool`; `FST(M:B group#(A->B->B))`; `x:K`;
    `\q:K->bool. (act:K->B->B) x ((f:K->B)(group_inv G (hcoh_rep q)))`]
   HCOH_SUM_MUL_RIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "c" THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
    `(act:K->B->B) x`;
    `{right_coset G h y | y | y IN group_carrier (G:K group)}`;
    `\q:K->bool. (f:K->B)(group_inv G (hcoh_rep q))`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      USE_THEN "mem" (MP_TAC o SPEC `q:K->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* Lifting through a subgroup of invertible index: let v be a surjective     *)
(* homomorphism of G-modules from M2 to M3 over a ring r, and h a subgroup   *)
(* of G of finite index invertible in r. If every crossed homomorphism of h  *)
(* with values in M3 is v o (one with values in M2), the same holds for G:   *)
(* lift the restriction of f to f1, corestrict, subtract the principal       *)
(* crossed homomorphism of a preimage of c and divide by the index.          *)
let MLQUOT_LIFT_FINITE_INDEX = prove
 (`!r G h (M2:B group#(A->B->B)) (M3:C group#(A->C->C))
    (act2:K->B->B) (act3:K->C->C) (v:B->C).
        group_module r G M2 act2 /\ group_module r G M3 act3 /\
        h subgroup_of G /\
        FINITE {right_coset G h y | y | y IN group_carrier G} /\
        ring_unit r (ring_of_num r
          (CARD {right_coset G h y | y | y IN group_carrier G})) /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        IMAGE v (group_carrier(FST M2)) = group_carrier(FST M3) /\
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
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "onto") (LABEL_TAC "lift")))))))) THEN
  X_GEN_TAC `f:K->C` THEN DISCH_TAC THEN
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
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                 `M2:B group#(A->B->B)`; `act2:K->B->B`; `f1:K->B`]
    HCOH_COR_FUN_MEM_COCYCLES1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                 `M3:C group#(A->C->C)`; `act3:K->C->C`; `f:K->C`]
    MLQUOT_COR_FUN_RESTRICTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c3:C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "res"))) THEN
  SUBGOAL_THEN
   `?c2:B. c2 IN group_carrier(FST(M2:B group#(A->B->B))) /\
           (v:B->C) c2 = c3`
  (X_CHOOSE_THEN `c2:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc2")))
  THENL
   [REMOVE_THEN "onto" (MP_TAC o SPEC `c3:C` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:C group#(A->C->C)`;
                 `act3:K->C->C`] GROUP_MODULE_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN])
   (LABEL_TAC "va")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vs")) THEN
  FIRST_ASSUM(LABEL_TAC "vd" o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:B group#(A->B->B)`;
                 `act2:K->B->B`] GROUP_MODULE_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "a2" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`G:K group`; `M2:B group#(A->B->B)`; `act2:K->B->B`;
    `hcoh_cor_fun G h (M2:B group#(A->B->B)) (act2:K->B->B) f1`]
   CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c2c" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`G:K group`; `M3:C group#(A->C->C)`; `act3:K->C->C`;
                 `f:K->C`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fc" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> (v:B->C) (hcoh_cor_fun G h (M2:B group#(A->B->B)) act2 f1 x) =
              hcoh_cor_fun G h (M3:C group#(A->C->C)) act3 (f:K->C) x`
  (LABEL_TAC "nat") THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `h:K->bool`; `M2:B group#(A->B->B)`;
      `M3:C group#(A->C->C)`; `act2:K->B->B`; `act3:K->C->C`; `v:B->C`;
      `f1:K->B`] MLQUOT_COR_FUN_NATURAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`; `h:K->bool`; `M3:C group#(A->C->C)`; `act3:K->C->C`;
      `\s:K. (v:B->C) (f1 s)`; `f:K->C`] MLCOEFF_COR_FUN_CONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = CARD {right_coset G h y | y | y IN group_carrier (G:K group)}` THEN
  SUBGOAL_THEN
   `ring_inv r (ring_of_num r n:A) IN ring_carrier r /\
    ring_mul r (ring_inv r (ring_of_num r n)) (ring_of_num r n) = ring_1 r`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM; RING_MUL_LINV]; ALL_TAC] THEN
  ABBREV_TAC `a:A = ring_inv r (ring_of_num r n)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M2:B group#(A->B->B)`; `act2:K->B->B`;
    `hcoh_cor_fun G h (M2:B group#(A->B->B)) (act2:K->B->B) f1`; `c2:B`]
   CROSSED_HOMOMORPHISMS_DIV_PRINCIPAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M2:B group#(A->B->B)`; `act2:K->B->B`; `a:A`;
    `RESTRICTION (group_carrier G)
      (\s:K. group_div (FST(M2:B group#(A->B->B)))
               (hcoh_cor_fun G h M2 (act2:K->B->B) f1 s)
               (group_div (FST M2) (act2 s (c2:B)) c2))`]
   MLCOEFF_H1PI_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier G)
     (\s:K. SND (M2:B group#(A->B->B)) (a:A)
        (RESTRICTION (group_carrier G)
          (\s:K. group_div (FST M2)
                   (hcoh_cor_fun G h M2 (act2:K->B->B) f1 s)
                   (group_div (FST M2) (act2 s (c2:B)) c2)) s))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `hcoh_cor_fun G h (M2:B group#(A->B->B)) (act2:K->B->B) f1 (x:K) IN
    group_carrier(FST M2) /\
    act2 x (c2:B) IN group_carrier(FST M2) /\
    group_div (FST M2) (act2 x c2) c2 IN group_carrier(FST M2) /\
    (f:K->C) x IN group_carrier(FST(M3:C group#(A->C->C)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "c2c" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "a2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "a2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "fc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "vs" (MP_TAC o SPECL
   [`a:A`;
    `group_div (FST(M2:B group#(A->B->B)))
       (hcoh_cor_fun G h M2 (act2:K->B->B) f1 (x:K))
       (group_div (FST M2) (act2 x (c2:B)) c2)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "vd" (MP_TAC o SPECL
   [`hcoh_cor_fun G h (M2:B group#(A->B->B)) (act2:K->B->B) f1 (x:K)`;
    `group_div (FST(M2:B group#(A->B->B))) ((act2:K->B->B) x (c2:B)) c2`])
  THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "vd" (MP_TAC o SPECL [`(act2:K->B->B) x (c2:B)`; `c2:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "va" (MP_TAC o SPECL [`x:K`; `c2:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "nat" (MP_TAC o SPEC `x:K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "vc2" SUBST1_TAC THEN
  USE_THEN "res" (MP_TAC o SPEC `x:K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M3:C group#(A->C->C))`;
                 `SND(M3:C group#(A->C->C))`] MODULE_OF_NUM_SMUL) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `(f:K->C) x`]) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`r:A ring`; `M3:C group#(A->C->C)`] MODULE_MUL_SMUL_GEN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `ring_of_num r n:A`; `(f:K->C) x`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `M3:C group#(A->C->C)`] MODULE_1_SMUL_GEN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The step through an auxiliary operator: the Hecke operator on cocycles   *)
(* is the corestriction from s2 of the crossed homomorphism                 *)
(* s |-> tphi(f(c s)) of s2. If the crossed homomorphisms of s2 lift along  *)
(* v, it is v o (a crossed homomorphism of G with values in M2).            *)
let MLQUOT_Z1_LIFT = prove
 (`!r G s1 s2 (c:K->K) (M2:B group#(A->B->B)) (M3:C group#(A->C->C))
    (act2:K->B->B) (act3:K->C->C) (v:B->C) tphi f.
        group_module r G M2 act2 /\ group_module r G M3 act3 /\
        s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 y | y | y IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        module_homomorphism r (M3,M3) tphi /\
        hcoh_is_twist s2 c M3 act3 tphi /\
        (!f0. f0 IN crossed_homomorphisms (subgroup_generated G s2) M3 act3
              ==> ?f1. f1 IN crossed_homomorphisms
                               (subgroup_generated G s2) M2 act2 /\
                       !s. s IN s2 ==> f0 s = v(f1 s)) /\
        f IN crossed_homomorphisms G M3 act3
        ==> ?f2. f2 IN crossed_homomorphisms G M2 act2 /\
                 RESTRICTION (group_carrier G) (\x. v(f2 x)) =
                 hcoh_z1 G s2 c M3 act3 tphi f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lift")
        ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`G:K group`; `M3:C group#(A->C->C)`; `act3:K->C->C`;
                 `f:K->C`] CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fc" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!s:K. s IN s2 ==> s IN group_carrier G /\ (c:K->K) s IN group_carrier G`
  (LABEL_TAC "cs") THENL
   [MP_TAC(ISPECL [`G:K group`; `s1:K->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    MP_TAC(REWRITE_RULE[group_homomorphism] (ASSUME
     `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                         (c:K->K)`)) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:C. z IN group_carrier(FST(M3:C group#(A->C->C)))
          ==> (tphi:C->C) z IN group_carrier(FST M3)`
  (LABEL_TAC "tc") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:K. s IN s2
          ==> (tphi:C->C) ((f:K->C) ((c:K->K) s)) IN
              group_carrier(FST(M3:C group#(A->C->C)))`
  (LABEL_TAC "pc") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN USE_THEN "tc" MATCH_MP_TAC THEN
    USE_THEN "fc" MATCH_MP_TAC THEN
    USE_THEN "cs" (MP_TAC o SPEC `s:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "lift" (MP_TAC o SPEC
   `RESTRICTION s2 (\s:K. (tphi:C->C) ((f:K->C) ((c:K->K) s)))`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`]
      CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                    RESTRICTION_IN_EXTENSIONAL;
                    CONJUNCT2 SUBGROUP_GENERATED] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "pc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (s:K) t IN s2` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
      `M3:C group#(A->C->C)`; `act3:K->C->C`; `tphi:C->C`; `f:K->C`;
      `s:K`; `t:K`] HCOH_TRANSPORT_COCYCLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_SYM THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:C group#(A->C->C)`;
                     `act3:K->C->C`] GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
                  MATCH_MP GROUP_MODULE_ACTION) THEN
      CONJ_TAC THENL
       [USE_THEN "cs" (MP_TAC o SPEC `s:K`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        USE_THEN "pc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "pc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1v"))) THEN
  SUBGOAL_THEN
   `!s:K. s IN s2
          ==> (v:B->C) (f1 s) = (tphi:C->C) ((f:K->C) ((c:K->K) s))`
  (LABEL_TAC "vf1") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    USE_THEN "f1v" (MP_TAC o SPEC `s:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                 `M2:B group#(A->B->B)`; `act2:K->B->B`; `f1:K->B`]
    CROSSED_HOMOMORPHISMS_ON_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1c") (LABEL_TAC "f1m")) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                 `M2:B group#(A->B->B)`; `act2:K->B->B`; `f1:K->B`]
    HCOH_COR_FUN_MEM_COCYCLES1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `hcoh_cor_fun G s2 (M2:B group#(A->B->B)) (act2:K->B->B) f1` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
    `M3:C group#(A->C->C)`; `act3:K->C->C`; `tphi:C->C`; `f:K->C`]
   HCOH_Z1_IN_CROSSED_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `M3:C group#(A->C->C)`; `act3:K->C->C`;
    `hcoh_z1 G s2 (c:K->K) (M3:C group#(A->C->C)) (act3:K->C->C) tphi f`]
   CROSSED_HOMOMORPHISMS_EXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `s2:K->bool`; `M2:B group#(A->B->B)`;
    `M3:C group#(A->C->C)`; `act2:K->B->B`; `act3:K->C->C`; `v:B->C`;
    `f1:K->B`] MLQUOT_COR_FUN_NATURAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[hcoh_z1] THEN AP_THM_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `s2:K->bool`; `M3:C group#(A->C->C)`; `act3:K->C->C`;
    `\s:K. (v:B->C) (f1 s)`;
    `\s:K. (tphi:C->C) ((f:K->C) ((c:K->K) s))`] MLCOEFF_COR_FUN_CONG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* 3. The subgroup of the matrices of the upper group Gamma^0(r) with lower  *)
(* right entry congruent to 1 modulo r: the kernel of a homomorphism to the  *)
(* units modulo r; for r >= 5 it has no element of trace 0, 1 or -1 and does *)
(* not contain -1.                                                           *)
(* ========================================================================= *)

(* The lower right entry modulo r is a homomorphism on Gamma^0(r) (the       *)
(* companion of COHCARRIER_GAMMA0_UNITS of FLT/cohlevel.ml).                 *)
let MLQUOT_UPPER_UNITS = prove
 (`!r. group_homomorphism
        (subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma0_upper r),
         unit_group(integer_mod_ring r))
        (\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2))`,
  GEN_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           COHCARRIER_GAMMA0_UPPER_SUBGROUP;
           CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2; IN_ELIM_THM;
              RING_MAT2_COMPONENT; SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REPEAT DISCH_TAC THEN
    REWRITE_TAC[INTEGER_MOD_RING_UNIT; RING_OF_INT] THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INT_REM_DIV] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REPEAT DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    REPEAT DISCH_TAC THEN
    REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL] THEN
    SUBGOAL_THEN
     `ring_of_int (integer_mod_ring r) b' = ring_0 (integer_mod_ring r)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR];
      ALL_TAC] THEN
    SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_OF_INT; RING_MUL]]);;

(* A multiple of r >= 5 of absolute value at most 4 is zero.                 *)
let MLQUOT_SMALL_DIVIDES = prove
 (`!r (n:int). 5 <= r /\ &r divides n /\ abs n <= &4 ==> n = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  UNDISCH_TAC `5 <= r` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* A matrix of Gamma^0(r) with lower right entry 1 mod r has trace 2 mod r:  *)
(* for r >= 5 it is not -1 and its trace is not 0, 1 or -1.                  *)
let MLQUOT_NONELLIPTIC = prove
 (`!r (x:int^2^2).
        5 <= r /\ x IN cohcarrier_gamma0_upper r /\ (x$2$2 == &1) (mod &r)
        ==> ~(x = ring_mat2 (--(&1)) (&0) (&0) (--(&1))) /\
            ~(x$1$1 + x$2$2 = &0) /\ ~(x$1$1 + x$2$2 = &1) /\
            ~(x$1$1 + x$2$2 = --(&1))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
              RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&r:int) divides (a + d) - &2` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(d:int == &1) (mod &r)`; `(&r:int) divides b`;
      `a * d - b * c:int = &1`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:int. a + d = t /\ abs(t - &2) <= &4 ==> t = &2`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `t:int` THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(SYM(CONJUNCT1 th))) THEN
    MP_TAC(SPECL [`r:num`; `(a + d) - &2:int`] MLQUOT_SMALL_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [STRIP_TAC THEN REMOVE_THEN "tr" (MP_TAC o SPEC `--(&2):int`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_TAC THEN REMOVE_THEN "tr" (MP_TAC o SPEC `&0:int`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_TAC THEN REMOVE_THEN "tr" (MP_TAC o SPEC `&1:int`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_TAC THEN REMOVE_THEN "tr" (MP_TAC o SPEC `--(&1):int`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* A divisor of r - 1 is invertible in a field whose characteristic does     *)
(* not divide r - 1.                                                         *)
let MLQUOT_INDEX_UNIT = prove
 (`!(k:A ring) r n.
        field k /\ 1 <= r /\ ~((r == 1) (mod (ring_char k))) /\
        n divides r - 1
        ==> ring_unit k (ring_of_num k n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~((r == 1) (mod (ring_char (k:A ring))))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `r = (r - 1) + 1` SUBST1_TAC THENL
   [UNDISCH_TAC `1 <= r` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!p n a:num. p divides n /\ n divides a ==> (a + 1 == 1) (mod p)`) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* The matrices of a subgroup s2 of Gamma^0(r) with lower right entry 1 mod  *)
(* r, for a prime r >= 5: a subgroup of index dividing r - 1 that does not   *)
(* contain -1 and has no element of trace 0, 1 or -1.                        *)
let MLQUOT_UPPER_KERNEL = prove
 (`!(s2:int^2^2->bool) r.
        s2 subgroup_of special_linear_group integer_ring /\
        s2 SUBSET cohcarrier_gamma0_upper r /\ prime r /\ 5 <= r
        ==> {s | s IN s2 /\ (s$2$2 == &1) (mod &r)} subgroup_of
            subgroup_generated (special_linear_group integer_ring) s2 /\
            FINITE
             {right_coset
               (subgroup_generated (special_linear_group integer_ring) s2)
               {s | s IN s2 /\ (s$2$2 == &1) (mod &r)} y | y |
              y IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                                        s2)} /\
            CARD
             {right_coset
               (subgroup_generated (special_linear_group integer_ring) s2)
               {s | s IN s2 /\ (s$2$2 == &1) (mod &r)} y | y |
              y IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                                        s2)} divides r - 1 /\
            ~(ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN
              {s | s IN s2 /\ (s$2$2 == &1) (mod &r)}) /\
            (!x. x IN {s | s IN s2 /\ (s$2$2 == &1) (mod &r)}
                 ==> ~(x$1$1 + x$2$2 = &0) /\ ~(x$1$1 + x$2$2 = &1) /\
                     ~(x$1$1 + x$2$2 = --(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:int^2^2. x IN s2 ==> x IN cohcarrier_gamma0_upper r`
  (LABEL_TAC "sub") THENL
   [FIRST_ASSUM(ACCEPT_TAC o GEN_REWRITE_RULE I [SUBSET]); ALL_TAC] THEN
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
  SUBGOAL_THEN
   `group_kernel
     (subgroup_generated (special_linear_group integer_ring)
        (s2:int^2^2->bool),
      unit_group(integer_mod_ring r))
     (\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2)) =
    {s | s IN s2 /\ (s$2$2 == &1) (mod &r)}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_kernel; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 UNIT_GROUP; INTEGER_MOD_RING; INTEGER_MOD_RING_OF_INT;
                 INT_REM_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC `r:num` UNIT_GROUP_INTEGER_MOD_RING_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (s2:int^2^2->bool)`;
      `unit_group(integer_mod_ring r)`;
      `\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2)`]
     SUBGROUP_GROUP_KERNEL) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (s2:int^2^2->bool)`;
      `unit_group(integer_mod_ring r)`;
      `\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2)`]
     CARD_RIGHT_COSETS_GROUP_KERNEL_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (s2:int^2^2->bool)`;
      `unit_group(integer_mod_ring r)`;
      `\s:int^2^2. ring_of_int (integer_mod_ring r) (s$2$2)`]
     CARD_RIGHT_COSETS_GROUP_KERNEL_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`r:num`; `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`]
     MLQUOT_NONELLIPTIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "sub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[]];
    X_GEN_TAC `x:int^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:num`; `x:int^2^2`] MLQUOT_NONELLIPTIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "sub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]]]);;

(* ========================================================================= *)
(* 4. The level groups. Lifting of crossed homomorphisms on the group of the *)
(* Hecke correspondence at an auxiliary prime, and the classes of H^1 with   *)
(* coefficients in v3 that come from H^1 with coefficients in v2.            *)
(* ========================================================================= *)

(* Two modules of GL2(Z/m) and a homomorphism between them, over any         *)
(* subgroup of SL2(Z) acting through the reduction mod m.                    *)
let MLQUOT_RED_MODULES = prove
 (`!(k:A ring) m (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D)
    (sg:int^2^2->bool).
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v
        ==> group_module k
             (subgroup_generated (special_linear_group integer_ring) sg)
             v2 (ml_red_act m rho2) /\
            group_module k
             (subgroup_generated (special_linear_group integer_ring) sg)
             v3 (ml_red_act m rho3) /\
            group_module_homomorphism k
             (subgroup_generated (special_linear_group integer_ring) sg)
             (v2,v3) (ml_red_act m rho2,ml_red_act m rho3) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_coeff_module; ml_red_act] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `sg:int^2^2->bool`] MLCOEFF_RED_HOMOMORPHISM) THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group(integer_mod_ring m):(int^2^2)group`;
      `subgroup_generated (special_linear_group integer_ring)
                          (sg:int^2^2->bool)`;
      `v2:C group#(A->C->C)`; `rho2:int^2^2->C->C`;
      `ring_matrix_map (ring_of_int (integer_mod_ring m)):int^2^2->int^2^2`]
     GROUP_MODULE_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group(integer_mod_ring m):(int^2^2)group`;
      `subgroup_generated (special_linear_group integer_ring)
                          (sg:int^2^2->bool)`;
      `v3:D group#(A->D->D)`; `rho3:int^2^2->D->D`;
      `ring_matrix_map (ring_of_int (integer_mod_ring m)):int^2^2->int^2^2`]
     GROUP_MODULE_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group(integer_mod_ring m):(int^2^2)group`;
      `subgroup_generated (special_linear_group integer_ring)
                          (sg:int^2^2->bool)`;
      `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
      `rho3:int^2^2->D->D`;
      `ring_matrix_map (ring_of_int (integer_mod_ring m)):int^2^2->int^2^2`;
      `v:C->D`] GROUP_MODULE_HOMOMORPHISM_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* Crossed homomorphisms of the group s2 of the Hecke correspondence at a    *)
(* prime r >= 5 lift along a surjection of coefficient modules over a field *)
(* whose characteristic does not divide r - 1: they lift on the subgroup ks *)
(* of the matrices with lower right entry 1 mod r, which has no elliptic    *)
(* elements, and the index of ks in s2 is invertible.                       *)
let MLQUOT_LIFT_UPPER = prove
 (`!(k:A ring) N (H:int->bool) m r
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D).
        H subgroup_of unit_group(integer_mod_ring N) /\ field k /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        IMAGE v (group_carrier(FST v2)) = group_carrier(FST v3) /\
        prime r /\ 5 <= r /\ ~((r == 1) (mod (ring_char k)))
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  MP_TAC(ISPECL [`s2:int^2^2->bool`; `r:num`] MLQUOT_UPPER_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `ks = {s:int^2^2 | s IN s2 /\ (s$2$2 == &1) (mod &r)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "tr"))))) THEN
  SUBGOAL_THEN `(ks:int^2^2->bool) SUBSET s2` ASSUME_TAC THENL
   [EXPAND_TAC "ks" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ks:int^2^2->bool) subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
    EXISTS_TAC `s2:int^2^2->bool` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `s2:int^2^2->bool`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `ks:int^2^2->bool`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!f0. f0 IN crossed_homomorphisms
                 (subgroup_generated
                   (subgroup_generated (special_linear_group integer_ring) s2)
                   (ks:int^2^2->bool))
                 (v3:D group#(A->D->D)) (ml_red_act m rho3)
         ==> ?f1. f1 IN crossed_homomorphisms
                          (subgroup_generated
                            (subgroup_generated
                              (special_linear_group integer_ring) s2) ks)
                          (v2:C group#(A->C->C)) (ml_red_act m rho2) /\
                  !s. s IN ks ==> f0 s = (v:C->D) (f1 s)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `subgroup_generated
       (subgroup_generated (special_linear_group integer_ring) s2)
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
  MP_TAC(ISPECL
   [`k:A ring`; `r:num`;
    `CARD {right_coset
            (subgroup_generated (special_linear_group integer_ring) s2)
            (ks:int^2^2->bool) y | y |
           y IN group_carrier
                 (subgroup_generated (special_linear_group integer_ring)
                                     s2)}`] MLQUOT_INDEX_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `5 <= r` THEN ARITH_TAC; DISCH_TAC]
  THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (s2:int^2^2->bool)`;
    `ks:int^2^2->bool`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho2:int^2^2->C->C)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`] MLQUOT_LIFT_FINITE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `s2:int^2^2->bool`] CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* The Hecke operator at the auxiliary prime r maps H^1 with coefficients in *)
(* v3 into the image of H^1 with coefficients in v2: on a class of f it is  *)
(* the class of hcoh_z1 f, which MLQUOT_Z1_LIFT lifts.                      *)
let MLQUOT_HECKE_IMAGE = prove
 (`!(k:A ring) N (H:int->bool) m r
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D) x.
        H subgroup_of unit_group(integer_mod_ring N) /\ field k /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        IMAGE v (group_carrier(FST v2)) = group_carrier(FST v3) /\
        prime r /\ 5 <= r /\ coprime(r,m) /\
        ~((r == 1) (mod (ring_char k))) /\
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
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `5 <= r` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `cohcarrier_gamma_h N (H:int->bool)`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `r:num`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
    `rho3:int^2^2->D->D`; `v:C->D`] MLQUOT_LIFT_UPPER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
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

(* If the index r + 1 of the group of the Hecke correspondence at r is       *)
(* invertible in k as well, every class of H^1 with coefficients in v3      *)
(* comes from H^1 with coefficients in v2.                                  *)
let MLQUOT_INDEX_IMAGE = prove
 (`!(k:A ring) N (H:int->bool) m r
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D) x.
        H subgroup_of unit_group(integer_mod_ring N) /\ field k /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        IMAGE v (group_carrier(FST v2)) = group_carrier(FST v3) /\
        prime r /\ 5 <= r /\ ~(r divides N) /\ coprime(r,m) /\
        ~((r == 1) (mod (ring_char k))) /\
        ~(ring_char k divides (r + 1)) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v3 rho3))
        ==> ?y. y IN group_carrier(FST(ml_h1_coeff N H m v2 rho2)) /\
                hcoh_h1_map
                 (subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))
                 v3 (ml_red_act m rho3) v y = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_h1_coeff] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v3:D group#(A->D->D)`;
    `rho3:int^2^2->D->D`; `r:num`] MLCOEFF_HECKE_DATA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `5 <= r` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
    `cohcarrier_gamma_h N (H:int->bool)`] MLQUOT_RED_MODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `r:num`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
    `rho3:int^2^2->D->D`; `v:C->D`] MLQUOT_LIFT_UPPER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `r:num`]
    MLCOEFF_INDEX_UPPER_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_unit k (ring_of_num (k:A ring) (r + 1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0]; ALL_TAC] THEN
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
    `cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper r`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho2:int^2^2->C->C)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`] MLQUOT_LIFT_FINITE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:int^2^2->D`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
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

(* An eigenclass x of the Hecke operator at the auxiliary prime r, with      *)
(* eigenvalue a <> 0 or with r + 1 invertible in k, comes from H^1 with     *)
(* coefficients in v2: in the first case x = a^-1 T_r x.                    *)
let MLQUOT_EIGEN_IMAGE = prove
 (`!(k:A ring) N (H:int->bool) m r
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D) (a:A) x.
        H subgroup_of unit_group(integer_mod_ring N) /\ field k /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        IMAGE v (group_carrier(FST v2)) = group_carrier(FST v3) /\
        prime r /\ 5 <= r /\ ~(r divides N) /\ coprime(r,m) /\
        ~((r == 1) (mod (ring_char k))) /\
        a IN ring_carrier k /\
        x IN group_carrier(FST(ml_h1_coeff N H m v3 rho3)) /\
        ml_hecke_coeff N H m v3 rho3 r x =
        SND(ml_h1_coeff N H m v3 rho3) a x /\
        (~(a = ring_0 k) \/ ~(ring_char k divides (r + 1)))
        ==> ?y. y IN group_carrier(FST(ml_h1_coeff N H m v2 rho2)) /\
                hcoh_h1_map
                 (subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))
                 v3 (ml_red_act m rho3) v y = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `r:num`;
      `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
      `rho3:int^2^2->D->D`; `v:C->D`; `x:(int^2^2->D)->bool`]
     MLQUOT_INDEX_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `r:num`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
    `rho3:int^2^2->D->D`; `v:C->D`; `x:(int^2^2->D)->bool`]
   MLQUOT_HECKE_IMAGE) THEN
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

(* ========================================================================= *)
(* 5. The eigenvector. A system that occurs in H^1 with coefficients in v3,  *)
(* in a class that comes from H^1 with coefficients in v2, occurs there: the *)
(* preimage of the line of the eigenclass x is stable under the commuting    *)
(* operators T_l, which act on it as th(T_l) modulo the kernel.              *)
(* ========================================================================= *)

let MLQUOT_EIGEN_PREIMAGE = prove
 (`!(k:A ring) N (H:int->bool) m
    (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho2:int^2^2->C->C) (rho3:int^2^2->D->D) (v:C->D)
    (sp:num->bool) (th:num+int->A) x y0.
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        field k /\
        ml_coeff_module k m v2 rho2 /\ ml_coeff_module k m v3 rho3 /\
        (?b. FINITE b /\ module_basis k v2 b) /\
        group_module_homomorphism k
          (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        (!l. prime l ==> th(INL l) IN ring_carrier k) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v3 rho3)) /\
        ~(x = group_id(FST(ml_h1_coeff N H m v3 rho3))) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides N * m)
             ==> ml_hecke_coeff N H m v3 rho3 l x =
                 SND(ml_h1_coeff N H m v3 rho3) (th(INL l)) x) /\
        y0 IN group_carrier(FST(ml_h1_coeff N H m v2 rho2)) /\
        hcoh_h1_map
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         v3 (ml_red_act m rho3) v y0 = x
        ==> ml_coeff_eigen N H m v2 rho2 sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "thc")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "eig") (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "y0x"))))))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `rho2:int^2^2->C->C`; `b:C->bool`] MLCOEFF_H1_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v3:D group#(A->D->D)`;
    `rho3:int^2^2->D->D`] MLCOEFF_H1_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
    `v:C->D`] MLCOEFF_H1_MAP_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vs")) THEN
  FIRST_ASSUM(LABEL_TAC "vd" o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_ASSUM(LABEL_TAC "vc" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ml_h1_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2`;
    `ml_hecke_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2`;
    `\l. (th:num+int->A) (INL l)`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides N * m)}`;
    `{y | y IN group_carrier(FST(ml_h1_coeff N (H:int->bool) m
                                   (v2:C group#(A->C->C)) rho2)) /\
          hcoh_h1_map
           (subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H))
           (v3:D group#(A->D->D)) (ml_red_act m rho3) (v:C->D) y IN
          {SND (ml_h1_coeff N H m v3 rho3) (a:A) x | a |
           a IN ring_carrier (k:A ring)}}`;
    `group_kernel
      (FST(ml_h1_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2),
       FST(ml_h1_coeff N H m (v3:D group#(A->D->D)) rho3))
      (hcoh_h1_map
        (subgroup_generated (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N H))
        v3 (ml_red_act m rho3) (v:C->D))`]
   MODULE_COMMUTING_FAMILY_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ml_coeff_eigen; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:(int^2^2->C)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
        `v2:C group#(A->C->C)`; `rho2:int^2^2->C->C`; `l:num`]
       MLCOEFF_HECKE_ENDO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      USE_THEN "thc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`l:num`; `l':num`; `y:(int^2^2->C)->bool`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l':num`] MLCOEFF_GOOD_PRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
      `rho2:int^2^2->C->C`; `l:num`; `l':num`; `y:(int^2^2->C)->bool`]
     MLCOEFF_HECKE_COMMUTE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`k:A ring`;
      `ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3`;
      `x:(int^2^2->D)->bool`] SUBMODULE_CYCLIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ml_h1_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2`;
      `ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3`;
      `hcoh_h1_map
        (subgroup_generated (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N (H:int->bool)))
        (v3:D group#(A->D->D)) (ml_red_act m rho3) (v:C->D)`;
      `{SND (ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3)
            (a:A) x | a | a IN ring_carrier (k:A ring)}`]
     SUBMODULE_HOMOMORPHIC_PREIMAGE_GEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MATCH_MP_TAC SUBMODULE_GROUP_KERNEL_GEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; group_kernel; NOT_FORALL_THM;
                NOT_IMP] THEN
    EXISTS_TAC `y0:(int^2^2->C)->bool` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_1 (k:A ring)` THEN REWRITE_TAC[RING_1] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3`]
     MODULE_1_SMUL_GEN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `y:(int^2^2->C)->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM; group_kernel] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ya"))))) THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(th:num+int->A) (INL l) IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "thc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `rho2:int^2^2->C->C`; `l:num`] MLCOEFF_HECKE_ENDO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "t2c" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v3:D group#(A->D->D)`;
    `rho3:int^2^2->D->D`; `l:num`] MLCOEFF_HECKE_ENDO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "t3s" o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  SUBGOAL_THEN
   `hcoh_h1_map
     (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N (H:int->bool)))
     (v3:D group#(A->D->D)) (ml_red_act m rho3) (v:C->D)
     (ml_hecke_coeff N H m (v2:C group#(A->C->C)) rho2 l y) =
    SND (ml_h1_coeff N H m v3 rho3) ((th:num+int->A) (INL l))
        (hcoh_h1_map
          (subgroup_generated (special_linear_group integer_ring)
                              (cohcarrier_gamma_h N H))
          v3 (ml_red_act m rho3) v y)`
  (LABEL_TAC "key") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
      `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
      `v:C->D`; `l:num`; `y:(int^2^2->C)->bool`] MLCOEFF_HECKE_NATURAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ya" SUBST1_TAC THEN
    USE_THEN "t3s" (MP_TAC o SPECL [`a:A`; `x:(int^2^2->D)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eig" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `FST(ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3)`;
      `SND(ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3)`]
     MODULE_SMUL_SMUL_SYM) THEN
    REWRITE_TAC[PAIR] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_hecke_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2 l y IN
    group_carrier(FST(ml_h1_coeff N H m v2 rho2)) /\
    SND (ml_h1_coeff N H m v2 rho2) ((th:num+int->A) (INL l)) y IN
    group_carrier(FST(ml_h1_coeff N H m v2 rho2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "t2c" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`k:A ring`;
        `ml_h1_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2`]
       MODULE_SMUL_GEN) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `ring_mul k ((th:num+int->A) (INL l)) a` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      USE_THEN "key" SUBST1_TAC THEN USE_THEN "ya" SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`k:A ring`;
        `ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3`]
       MODULE_MUL_SMUL_GEN) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
    USE_THEN "vd" (MP_TAC o SPECL
     [`ml_hecke_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2 l y`;
      `SND (ml_h1_coeff N (H:int->bool) m (v2:C group#(A->C->C)) rho2)
           ((th:num+int->A) (INL l)) y`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "vs" (MP_TAC o SPECL
     [`(th:num+int->A) (INL l)`; `y:(int^2^2->C)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "key" SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ml_h1_coeff N (H:int->bool) m (v3:D group#(A->D->D)) rho3`]
     MODULE_SMUL_GEN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "vc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* The last map of a short exact sequence of modules is onto.                *)
let MLQUOT_SHORT_EXACT_ONTO = prove
 (`!(r:A ring) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (u:B->C) (v:C->D).
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> IMAGE v (group_carrier(FST M2)) = group_carrier(FST M3)`,
  REWRITE_TAC[FORALL_PAIR_THM; short_exact_module_sequence;
              module_epimorphism; group_epimorphism; FST] THEN
  SIMP_TAC[]);;

(* Right exactness for a surjection v2 -> v3 of coefficient modules, at a    *)
(* system with an auxiliary prime (the kernel plays no role).                *)
let MLQUOT_COEFF_ONTO = prove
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
        (!l. prime l ==> th(INL l) IN ring_carrier k) /\
        (!q. prime q /\ q divides N * m ==> q IN sp) /\
        ml_aux_prime (ring_char k) k sp th /\
        ml_coeff_eigen N H m v3 rho3 sp th
        ==> ml_coeff_eigen N H m v2 rho2 sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ml_aux_prime]) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ml_coeff_eigen]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->D)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eig")))) THEN
  SUBGOAL_THEN `~(r divides N * m)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((r:num) IN sp)` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r divides N) /\ coprime(r:num,m)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN CONJ_TAC THEN
    UNDISCH_TAC `~(r divides N * m)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:num+int->A) (INL r) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "eig" (MP_TAC o SPEC `r:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `r:num`;
    `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
    `rho3:int^2^2->D->D`; `v:C->D`; `(th:num+int->A) (INL r)`;
    `x:(int^2^2->D)->bool`] MLQUOT_EIGEN_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:(int^2^2->C)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `v2:C group#(A->C->C)`;
    `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
    `v:C->D`; `sp:num->bool`; `th:num+int->A`; `x:(int^2^2->D)->bool`;
    `y0:(int^2^2->C)->bool`] MLQUOT_EIGEN_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* The main theorem: right exactness of H^1 with coefficients at a           *)
(* system with an auxiliary prime.                                           *)
let ML_COEFF_QUOT = prove
 (`!N (H:int->bool) m p (k:A ring)
   (v1:B group#(A->B->B)) (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
   (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) (rho3:int^2^2->D->D)
   (u:B->C) (v:C->D) (sp:num->bool) (th:num+int->A).
     ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
     ~(m = 0) /\ coprime(N,m) /\ field k /\ ring_char k = p /\
     ml_coeff_module k m v1 rho1 /\ ml_coeff_module k m v2 rho2 /\
     ml_coeff_module k m v3 rho3 /\
     (?b. FINITE b /\ module_basis k v1 b) /\
     (?b. FINITE b /\ module_basis k v2 b) /\
     (?b. FINITE b /\ module_basis k v3 b) /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (v1,v2) (rho1,rho2) u /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (v2,v3) (rho2,rho3) v /\
     short_exact_module_sequence k (v1,v2,v3) (u,v) /\
     (!l. prime l ==> th(INL l) IN ring_carrier k) /\
     (!q. prime q /\ q divides N * m ==> q IN sp) /\
     ml_aux_prime p k sp th /\
     ml_coeff_eigen N H m v3 rho3 sp th
     ==> ml_coeff_eigen N H m v2 rho2 sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `ring_char (k:A ring) = p` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
    `v3:D group#(A->D->D)`; `u:B->C`; `v:C->D`]
   MLQUOT_SHORT_EXACT_ONTO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `H:int->bool`; `m:num`; `k:A ring`; `v2:C group#(A->C->C)`;
    `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
    `v:C->D`; `sp:num->bool`; `th:num+int->A`] MLQUOT_COEFF_ONTO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

the_interface := ml_aut_coeffquot_saved_interface;;
type_invention_error := ml_aut_coeffquot_saved_tie;;

