(* ========================================================================= *)
(* Transfer exactness for Gamma_H(L,H) <= Gamma_H(L,H') when every unit of   *)
(* H' is 1 mod a divisor r >= 4 of L, and the unconditional forms of the     *)
(* degeneracy-map, corner-image and ML(HQ) group-ring basis theorems that    *)
(* assumed it.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

needs "FLT/sl2transferexact.ml";;
needs "FLT/twringfinite.ml";;
needs "Algebra/completelocal.ml";;
needs "FLT/heckeopsplit.ml";;
needs "ANT/integral_primes.ml";;
needs "FLT/heckeopcomm.ml";;
needs "FLT/heckedatamlfree.ml";;
needs "FLT/twcores.ml";;
needs "FLT/cohcornerrank.ml";;
needs "FLT/cohcarrier_base.ml";;

(* ------------------------------------------------------------------------- *)
(* Transfer exactness at two levels: for unit subgroups H, H' mod L with     *)
(* cohcarrier_level_le L L H' H 1 and every unit of H' congruent to 1        *)
(* mod a divisor r >= 4 of L, the transfer from Gamma_H(L,H') to its         *)
(* normal subgroup Gamma_H(L,H) of finite index is exact for every           *)
(* abelian V: Gamma_H(L,H') has no -I and no element of trace 0, 1 or        *)
(* -1, so the transfer theorems of FLT/sl2transferexact.ml apply.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_EXACT_COHCARRIER_GAMMA_H = prove
 (`!L (H:int->bool) (H':int->bool) r (V:B group).
     ~(L = 0) /\
     H subgroup_of unit_group(integer_mod_ring L) /\
     H' subgroup_of unit_group(integer_mod_ring L) /\
     cohcarrier_level_le L L H' H 1 /\ abelian_group V /\
     r divides L /\ 4 <= r /\ (!u. u IN H' ==> (u == &1) (mod &r))
     ==> group_transfer_exact
          (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h L H'))
          (cohcarrier_gamma_h L H) V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(H:int->bool) SUBSET H'` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    UNDISCH_TAC `cohcarrier_level_le L L H' (H:int->bool) 1` THEN
    REWRITE_TAC[cohcarrier_level_le] THEN
    DISCH_THEN(MP_TAC o SPEC `u:int` o last o CONJUNCTS) THEN
    SUBGOAL_THEN `u rem &L = u` (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
    UNDISCH_TAC `H subgroup_of unit_group(integer_mod_ring L)` THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM; ring_unit] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H SUBSET cohcarrier_gamma_h L (H':int->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; cohcarrier_gamma_h; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(SPECL [`L:num`; `H':int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (special_linear_group
    integer_ring) (cohcarrier_gamma_h L H')) = cohcarrier_gamma_h L
      (H':int->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(&r:int) divides &L` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_divides]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d. ring_mat2 a b c d IN cohcarrier_gamma_h L H'
              ==> (a == &1) (mod &r) /\ (d == &1) (mod &r)`
  (LABEL_TAC "cong") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `((d:int) rem &L == &1) (mod &r)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `((d:int) rem &L == d) (mod &L)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `((d:int) == &1) (mod &r)` ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!x d r L:int. (x == &1) (mod r) /\ (x == d) (mod L) /\ r divides L
                      ==> (d == &1) (mod r)`) THEN
      MAP_EVERY EXISTS_TAC [`d rem &L`; `&L:int`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b c d r L:int. (d == &1) (mod r) /\ a * d - b * c = &1 /\
                        L divides c /\ r divides L ==> (a == &1) (mod r)`) THEN
    MAP_EVERY EXISTS_TAC [`b:int`; `c:int`; `d:int`; `&L:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&r:int) divides &1) /\ ~((&r:int) divides &2) /\
                ~((&r:int) divides &3)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_divides] THEN REPEAT CONJ_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(INTEGER_RULE
   `!a d r:int. (a == &1) (mod r) /\ (d == &1) (mod r)
                ==> (a + d = &0 ==> r divides &2) /\
                    (a + d = &1 ==> r divides &1) /\
                    (a + d = -- &1 ==> r divides &3) /\
                    (a = -- &1 ==> r divides &2)`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H normal_subgroup_of
    subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h L (H':int->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation;
                SUBGROUP_GENERATED] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_NORMAL THEN
    ASM_SMT_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {left_coset (subgroup_generated (special_linear_group integer_ring)
     (cohcarrier_gamma_h L H')) x (cohcarrier_gamma_h L H) |x|
            x IN cohcarrier_gamma_h L (H':int->bool)}`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`L:num`; `H':int->bool`; `L:num`; `H:int->bool`; `1`]
      COHCARRIER_J_DEG_COSETS) THEN
    ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; IMAGE_I; ARITH_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN
      cohcarrier_gamma_h L H') /\
    (!x:int^2^2. x IN cohcarrier_gamma_h L H'
                 ==> ~(x$1$1 + x$2$2 = &0) /\ ~(x$1$1 + x$2$2 = &1) /\
                     ~(x$1$1 + x$2$2 = --(&1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN(fun th -> USE_THEN "cong" (MP_TAC o C MATCH_MP th)) THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "cong" (MP_TAC o C MATCH_MP th)) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_transfer_exact] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SL2_INTEGER_NONELLIPTIC_TRANSFER_SURJECTIVE;
    MATCH_MP_TAC SL2_INTEGER_NONELLIPTIC_TRANSFER_KERNEL] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The degeneracy map j_deg L H' L H 1 is onto, with kernel generated by     *)
(* the classes dia(s) y - y, s in Gamma_H(L,H'), without the transfer        *)
(* exactness hypothesis (discharged by the theorem above).                   *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_J_DEG_ONE_SURJECTIVE_KERNEL_UNCOND = prove
 (`!(ro:R ring) L (H:int->bool) (H':int->bool) r (V:B group)
      (e:R->B->B).
       ~(L = 0) /\
       H subgroup_of unit_group(integer_mod_ring L) /\
       H' subgroup_of unit_group(integer_mod_ring L) /\
       cohcarrier_level_le L L H' H 1 /\ module ro (V,e) /\
       r divides L /\ 4 <= r /\ (!u. u IN H' ==> (u == &1) (mod &r))
       ==> (!y. y IN group_carrier(FST(cohcarrier_h1 L H' (V,e)))
                ==> ?x. x IN group_carrier(FST(cohcarrier_h1 L H (V,e))) /\
                        cohcarrier_j_deg L H' L H 1 (V,e) x = y) /\
           (!x. x IN group_carrier(FST(cohcarrier_h1 L H (V,e)))
                ==> (cohcarrier_j_deg L H' L H 1 (V,e) x =
                     group_id(FST(cohcarrier_h1 L H' (V,e))) <=>
                     x IN group_carrier
                      (subgroup_generated (FST(cohcarrier_h1 L H (V,e)))
                        {group_div (FST(cohcarrier_h1 L H (V,e)))
                           (cohcarrier_diamond_raw L H s y) y |
                         s,y | s IN cohcarrier_gamma_h L H' /\
                               y IN group_carrier
                                     (FST(cohcarrier_h1 L H (V,e)))})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL COHCARRIER_J_DEG_ONE_SURJECTIVE_KERNEL) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_TRANSFER_EXACT_COHCARRIER_GAMMA_H THEN
    EXISTS_TAC `r:num` THEN ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
    DISCH_THEN ACCEPT_TAC]);;
