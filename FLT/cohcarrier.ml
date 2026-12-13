(* ========================================================================= *)
(* The carrier H1 = Hom(Gamma_H(M), A) with its operators. The diamond       *)
(* operators come from conjugation by Gamma_0(M), and the Hecke operator T_l *)
(* is the transfer from Gamma_H(M) n Gamma^0(l) after cohcarrier_conj_upper  *)
(* l. The file needs FLT/cohlevel.ml and Library/group_cohomology.ml.        *)
(*                                                                           *)
(*   cohcarrier_h1 and MODULE_COHCARRIER_H1: the carrier H1 as a module.     *)
(*                                                                           *)
(*   cohcarrier_diamond_raw, COHCARRIER_DIAMOND_RAW_HOMOMORPHISM,            *)
(*   cohcarrier_diamond, COHCARRIER_DIAMOND_EQ_RAW and                       *)
(*   COHCARRIER_DIAMOND_HOMOMORPHISM: the diamond operators.                 *)
(*                                                                           *)
(*   COHCARRIER_GAMMA0_UPPER_FINITE_INDEX and                                *)
(*   GROUP_TRANSFER_HOMOMORPHISM_MODULE: finite index and the transfer.      *)
(*                                                                           *)
(*   cohcarrier_hecke_t and COHCARRIER_HECKE_T_HOMOMORPHISM: the Hecke       *)
(*   operator T_l.                                                           *)
(* ========================================================================= *)

needs "FLT/cohlevel.ml";;
needs "Library/group_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* The carrier. cohcarrier_h1 M H (A,e): the homomorphisms from Gamma_H(M)   *)
(* to the additive group A of an R-module (A,e), as functions extensional on *)
(* Gamma_H(M), with the pointwise operations of product_module. It is a      *)
(* module (MODULE_COHCARRIER_H1), built like hom_module, with carrier and    *)
(* operations given by CARRIER_COHCARRIER_H1 and COHCARRIER_H1_OPS.          *)
(* COHCARRIER_H1_PRECOMPOSE: precomposition with a homomorphism from         *)
(* Gamma_H'(M') to Gamma_H(M) is a module homomorphism between the carriers. *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_h1 = new_definition
 `cohcarrier_h1 M (H:int->bool) (A:B group#(R->B->B)) =
        subgroup_generated
         (FST(product_module (cohcarrier_gamma_h M H) (\g:int^2^2. A)))
         {f | f IN EXTENSIONAL (cohcarrier_gamma_h M H) /\
              group_homomorphism
               (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H),FST A) f},
        SND(product_module (cohcarrier_gamma_h M H) (\g:int^2^2. A))`;;

let CARRIER_COHCARRIER_H1 = prove
 (`!r M (H:int->bool) (A:B group#(R->B->B)).
        H subgroup_of unit_group(integer_mod_ring M) /\ module r A
        ==> group_carrier(FST(cohcarrier_h1 M H A)) =
            {f | f IN EXTENSIONAL (cohcarrier_gamma_h M H) /\
                 group_homomorphism
                  (subgroup_generated (special_linear_group integer_ring)
                     (cohcarrier_gamma_h M H),FST A) f} /\
            submodule r
             (product_module (cohcarrier_gamma_h M H) (\g:int^2^2. A))
             {f | f IN EXTENSIONAL (cohcarrier_gamma_h M H) /\
                  group_homomorphism
                   (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h M H),FST A) f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `A:B group#(R->B->B)`; `\g:int^2^2 x:B. x`]
   SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; CROSSED_HOMOMORPHISMS_TRIVIAL;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[cohcarrier_h1] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    REWRITE_RULE[product_module]) THEN
  REWRITE_TAC[product_module] THEN SIMP_TAC[]);;

let MODULE_COHCARRIER_H1 = prove
 (`!r M (H:int->bool) (A:B group#(R->B->B)).
        H subgroup_of unit_group(integer_mod_ring M) /\ module r A
        ==> module r (cohcarrier_h1 M H A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CARRIER_COHCARRIER_H1) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[cohcarrier_h1] THEN
  MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
  ASM_REWRITE_TAC[]);;

let COHCARRIER_H1_OPS = prove
 (`!M (H:int->bool) (V:B group) (e:R->B->B).
        group_id(FST(cohcarrier_h1 M H (V,e))) =
        RESTRICTION (cohcarrier_gamma_h M H) (\i. group_id V) /\
        group_mul(FST(cohcarrier_h1 M H (V,e))) =
        (\x y. RESTRICTION (cohcarrier_gamma_h M H)
                 (\i. group_mul V (x i) (y i))) /\
        SND(cohcarrier_h1 M H (V,e)) =
        (\a x. RESTRICTION (cohcarrier_gamma_h M H) (\i. e a (x i)))`,
  REWRITE_TAC[cohcarrier_h1; product_module; CONJUNCT2 SUBGROUP_GENERATED;
              PRODUCT_GROUP]);;

let COHCARRIER_H1_PRECOMPOSE = prove
 (`!r M (H:int->bool) M' (H':int->bool) (V:B group) (e:R->B->B) c.
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H'),
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M H)) c
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),cohcarrier_h1 M' H' (V,e))
             (\f. RESTRICTION (cohcarrier_gamma_h M' H') (f o c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `(V:B group,e:R->B->B)`]
    CARRIER_COHCARRIER_H1) THEN
  MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN cohcarrier_gamma_h M' H' ==> (c:int^2^2->int^2^2) g IN
                                         cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M' H'),
        subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H)) (c:int^2^2->int^2^2)` THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
  ASM_REWRITE_TAC[COHCARRIER_H1_OPS; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:int^2^2->B` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M' (H':int->bool))`; `V:B group`;
      `(f:int^2^2->B) o (c:int^2^2->int^2^2)`]
     GROUP_HOMOMORPHISM_RESTRICTION) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M (H:int->bool))` THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators. cohcarrier_diamond_raw M H s: f |-> (g |-> f(s g   *)
(* s^-1)) on Gamma_H(M), for s in Gamma_0(M), which normalizes Gamma_H(M).   *)
(* It is a module endomorphism of H1 (COHCARRIER_DIAMOND_RAW_HOMOMORPHISM),  *)
(* the identity for s in Gamma_H(M) since A is abelian                       *)
(* (COHCARRIER_DIAMOND_RAW_TRIVIAL), and contravariant in s                  *)
(* (COHCARRIER_DIAMOND_RAW_MUL).                                             *)
(* COHCARRIER_GAMMA0_UNITS_SURJECTIVE: for M nonzero, every unit of Z/M is d *)
(* mod M for some s in Gamma_0(M). cohcarrier_diamond M H d: the diamond     *)
(* operator of a chosen s in Gamma_0(M) with d mod M = d. Every such s gives *)
(* the same map on H1 (COHCARRIER_DIAMOND_EQ_RAW), and for a unit d it is a  *)
(* module endomorphism (COHCARRIER_DIAMOND_HOMOMORPHISM).                    *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_diamond_raw = new_definition
 `cohcarrier_diamond_raw M (H:int->bool) (s:int^2^2) (f:int^2^2->B) =
        RESTRICTION (cohcarrier_gamma_h M H)
         (\g. f(group_mul (special_linear_group integer_ring) s
                 (group_mul (special_linear_group integer_ring) g
                   (group_inv (special_linear_group integer_ring) s))))`;;

let COHCARRIER_DIAMOND_RAW_HOMOMORPHISM = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) s.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        s IN congruence_subgroup_0 M
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),cohcarrier_h1 M H (V,e))
             (cohcarrier_diamond_raw M H s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_diamond_raw M H s =
    (\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h M H)
       (f o group_conjugation (special_linear_group integer_ring) s))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; cohcarrier_diamond_raw; o_DEF;
                group_conjugation];
    ALL_TAC] THEN
  MATCH_MP_TAC COHCARRIER_H1_PRECOMPOSE THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONJUNCT2 SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    cohcarrier_gamma_h M H SUBSET
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `H:int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 M` THEN
    REWRITE_TAC[congruence_subgroup_0] THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
    ASM_MESON_TAC[COHCARRIER_GAMMA_H_NORMAL];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(g:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
      (h:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
    REWRITE_TAC[group_conjugation; IMP_IMP] THEN GROUP_TAC]);;

let COHCARRIER_DIAMOND_RAW_TRIVIAL = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) s f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        s IN cohcarrier_gamma_h M H /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond_raw M H s f = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `(V:B group,e:R->B->B)`]
    CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
    is_conj(concl th) &&
    can (find_term ((=) `EXTENSIONAL:(int^2^2->bool)->(int^2^2->B)->bool`))
        (concl th))) THEN
  SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M H)) = cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; cohcarrier_diamond_raw; RESTRICTION] THEN
  X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[IN_EXTENSIONAL]] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H)`; `V:B group`; `f:int^2^2->B`]
   GROUP_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M H)`; `V:B group`; `f:int^2^2->B`]
   GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) s IN cohcarrier_gamma_h M H /\
    group_mul (special_linear_group integer_ring) g
      (group_inv (special_linear_group integer_ring) s) IN
    cohcarrier_gamma_h M H`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(f:int^2^2->B) s IN group_carrier V /\ f g IN group_carrier V`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h M H),V) (f:int^2^2->B)` THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:B group`; `(f:int^2^2->B) s`; `(f:int^2^2->B) g`]
    GROUP_CONJUGATION_EQ_SELF) THEN
  ASM_REWRITE_TAC[group_conjugation] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[abelian_group]);;

let COHCARRIER_DIAMOND_RAW_MUL = prove
 (`!M (H:int->bool) s t (f:int^2^2->B).
        s IN congruence_subgroup_0 M /\ t IN congruence_subgroup_0 M
        ==> cohcarrier_diamond_raw M H
             (group_mul (special_linear_group integer_ring) s t) f =
            cohcarrier_diamond_raw M H t (cohcarrier_diamond_raw M H s f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_diamond_raw; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `g:int^2^2` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_NORMAL] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (t:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (g:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `H:int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    MAP_EVERY UNDISCH_TAC
     [`(s:int^2^2) IN congruence_subgroup_0 M`;
      `(t:int^2^2) IN congruence_subgroup_0 M`;
      `(g:int^2^2) IN cohcarrier_gamma_h M H`] THEN
    REWRITE_TAC[congruence_subgroup_0] THEN SET_TAC[];
    REWRITE_TAC[IMP_IMP] THEN GROUP_TAC]);;

let COHCARRIER_GAMMA0_UNITS_SURJECTIVE = prove
 (`!M d. ~(M = 0) /\ d IN group_carrier(unit_group(integer_mod_ring M))
         ==> ?s. s IN congruence_subgroup_0 M /\
                 ring_of_int (integer_mod_ring M) (s$2$2) = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
  ASM_CASES_TAC `M = 0` THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?a b:int. a * d - b * &M = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(d:int,&M)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 a b (&M) (d:int)` THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                  INTEGER_MOD_RING_OF_INT; INT_REM_EQ_SELF; INT_ABS_NUM] THEN
  CONV_TAC INTEGER_RULE);;

let cohcarrier_diamond = new_definition
 `cohcarrier_diamond M (H:int->bool) d (f:int^2^2->B) =
        cohcarrier_diamond_raw M H
         (@s. s IN congruence_subgroup_0 M /\
              ring_of_int (integer_mod_ring M) (s$2$2) = d) f`;;

let COHCARRIER_DIAMOND_EQ_RAW = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) d s f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        s IN congruence_subgroup_0 M /\
        ring_of_int (integer_mod_ring M) (s$2$2) = d /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond M H d f = cohcarrier_diamond_raw M H s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_diamond] THEN
  ABBREV_TAC
   `s0 = @s. s IN congruence_subgroup_0 M /\
             ring_of_int (integer_mod_ring M) (s$2$2) = d` THEN
  SUBGOAL_THEN
   `s0 IN congruence_subgroup_0 M /\
    ring_of_int (integer_mod_ring M) (s0$2$2) = d`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) s IN
    congruence_subgroup_0 M`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = group_mul (special_linear_group integer_ring) (s0:int^2^2)
          (group_inv (special_linear_group integer_ring) (s:int^2^2))` THEN
  SUBGOAL_THEN `(k:int^2^2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k:int^2^2) IN cohcarrier_gamma_h M H` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN
    EXPAND_TAC "k" THEN
    MP_TAC(SPEC `M:num` COHCARRIER_GAMMA0_UNITS) THEN
    SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             CONGRUENCE_SUBGROUP_0; CONJUNCT2 SUBGROUP_GENERATED;
             SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(d:int) IN group_carrier(unit_group(integer_mod_ring M))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV] THEN ASM_SMT_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s0 = group_mul (special_linear_group integer_ring) k (s:int^2^2)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
      (s0:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0; subgroup_of; SUBSET];
      ALL_TAC] THEN
    EXPAND_TAC "k" THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_DIAMOND_RAW_MUL] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
  ASM_REWRITE_TAC[]);;

let COHCARRIER_DIAMOND_HOMOMORPHISM = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) d.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\ d IN group_carrier(unit_group(integer_mod_ring M))
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),cohcarrier_h1 M H (V,e))
             (cohcarrier_diamond M H d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_diamond M H d:(int^2^2->B)->(int^2^2->B) =
    cohcarrier_diamond_raw M H
     (@s. s IN congruence_subgroup_0 M /\
          ring_of_int (integer_mod_ring M) (s$2$2) = d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; cohcarrier_diamond]; ALL_TAC] THEN
  MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`M:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite index.                                                             *)
(* FINITE_LEFT_COSETS_SUBGROUP_INTER: if the subgroup l has finite index in  *)
(* G, then k n l has finite index in the subgroup k, since x(k n l) = k n xl *)
(* for x in k. COHCARRIER_GAMMA0_UPPER_FINITE_INDEX: Gamma^0(l) has finite   *)
(* index in SL2(Z) for l nonzero, as it contains Gamma(l). So Gamma_H(M) n   *)
(* Gamma^0(l) has finite index in Gamma_H(M) for every M                     *)
(* (COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE), and it is a subgroup of         *)
(* Gamma_H(M) (COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF).                        *)
(* ------------------------------------------------------------------------- *)

let FINITE_LEFT_COSETS_SUBGROUP_INTER = prove
 (`!G k l:A->bool.
        k subgroup_of G /\ l subgroup_of G /\
        FINITE {left_coset G x l |x| x IN group_carrier G}
        ==> FINITE {left_coset G x (k INTER l) |x| x IN k}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\X. k INTER X)
                    {left_coset G x (l:A->bool) |x| x IN group_carrier G}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `left_coset G x (l:A->bool)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE; EXTENSION; IN_IMAGE; IN_INTER] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    ASM_MESON_TAC[subgroup_of];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G x) (y:A) IN k` MP_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]]);;

let COHCARRIER_GAMMA0_UPPER_FINITE_INDEX = prove
 (`!l. ~(l = 0)
       ==> FINITE {left_coset (special_linear_group integer_ring) x
                     (cohcarrier_gamma0_upper l) |x|
                   x IN group_carrier(special_linear_group integer_ring)}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
  EXISTS_TAC `principal_congruence_subgroup l` THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA0_UPPER_SUBGROUP; PRINCIPAL_CONGRUENCE_SUBGROUP;
               NORMAL_SUBGROUP_IMP_SUBGROUP; SUBSET_REFL;
               INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
  SIMP_TAC[]);;

let COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE = prove
 (`!M (H:int->bool) l.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> FINITE
             {left_coset
                (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) x
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
              x IN cohcarrier_gamma_h M H}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_INTER THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
               COHCARRIER_GAMMA0_UPPER_FINITE_INDEX]);;

let COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF = prove
 (`!M (H:int->bool) l.
        H subgroup_of unit_group(integer_mod_ring M)
        ==> (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l)
            subgroup_of
            subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M H)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
  REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; COHCARRIER_GAMMA0_UPPER_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The transfer. GROUP_TRANSFER_HOMOMORPHISM_MODULE: for a subgroup h of     *)
(* finite index in G and a homomorphism phi from h to the additive group of  *)
(* a module, g |-> the sum over the left cosets X of h of phi(t(g,X)) is a   *)
(* homomorphism on G, where t is group_transfer_element. This is the         *)
(* transfer; with the trivial action it is the degree-1 corestriction, and   *)
(* the proof uses GROUP_CORESTRICTION_COCYCLES_1. GROUP_SUM_ABELIAN_MUL_EQ   *)
(* and GROUP_SUM_ABELIAN_HOM_EQ: finite sums in an abelian group are         *)
(* additive and commute with endomorphisms.                                  *)
(* GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED: restricting to s does  *)
(* not change homomorphisms on the subgroup generated by s.                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_HOMOMORPHISM_MODULE = prove
 (`!r G h (V:B group) (e:A->B->B) (fhom:K->B).
        module r (V,e) /\ h subgroup_of G /\
        FINITE {left_coset G g h |g| g IN group_carrier G} /\
        group_homomorphism (subgroup_generated G h,V) fhom
        ==> group_homomorphism (G,V)
             (\g. group_sum V {left_coset G x h |x| x IN group_carrier G}
                    (\X. fhom(group_transfer_element G g X)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `c = RESTRICTION (group_tuples (subgroup_generated G h) 1)
          (\t:num->K. (fhom:K->B) (t 0))` THEN
  SUBGOAL_THEN
   `c IN group_cocycles (subgroup_generated G (h:K->bool)) (V:B group,e:A->B->B)
          (\g x. x) 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `(V:B group,e:A->B->B)`; `\g:K x:B. x`; `c:(num->K)->B`]
      GROUP_COCYCLES_1) THEN
    ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL] THEN DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                     `(V:B group,e:A->B->B)`; `1`; `c:(num->K)->B`]
        IN_GROUP_COCHAINS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "c" THEN REWRITE_TAC[FST] THEN
      MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
      REWRITE_TAC[IN_GROUP_TUPLES; ARITH_RULE `i < 1 <=> i = 0`] THEN
      SIMP_TAC[FORALL_UNWIND_THM2] THEN
      UNDISCH_TAC
       `group_homomorphism (subgroup_generated G (h:K->bool),V)
         (fhom:K->B)` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      REWRITE_TAC[CROSSED_HOMOMORPHISMS_TRIVIAL; IN_ELIM_THM; FST] THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM_RESTRICTION] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `fhom:K->B` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "c" THEN REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES] THEN
      SIMP_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `\g:K x:B. x`; `h:K->bool`; `c:(num->K)->B`]
    GROUP_CORESTRICTION_COCYCLES_1) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `\g:K x:B. x`;
                 `group_corestriction_cochain_1 G h (V:B group,e:A->B->B)
                    (\g:K x:B. x) c`]
    GROUP_COCYCLES_1_CROSSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `\g:K x:B. x`; `h:K->bool`; `c:(num->K)->B`]
    GROUP_CORESTRICTION_COCHAIN_1) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; FST] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `\g. group_corestriction_cochain_1 G h (V:B group,e:A->B->B)
          (\g:K x:B. x) c (\i:num. g)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES] THEN
    SIMP_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      GROUP_TRANSFER_ELEMENT]]);;

let GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED = prove
 (`!G s (V:B group) (f:A->B).
        s subgroup_of G
        ==> (group_homomorphism (subgroup_generated G s,V) (RESTRICTION s f) <=>
             group_homomorphism (subgroup_generated G s,V) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`; `V:B group`; `f:A->B`]
    GROUP_HOMOMORPHISM_RESTRICTION) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let GROUP_SUM_ABELIAN_MUL_EQ = prove
 (`!(V:B group) (k:K->bool) w v v'.
        abelian_group V /\ FINITE k /\
        (!X. X IN k ==> v X IN group_carrier V /\ v' X IN group_carrier V /\
                        w X = group_mul V (v X) (v' X))
        ==> group_sum V k w =
            group_mul V (group_sum V k v) (group_sum V k v')`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum V k (\X. group_mul V ((v:K->B) X) ((v':K->B) X))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT]]);;

let GROUP_SUM_ABELIAN_HOM_EQ = prove
 (`!(V:B group) (k:K->bool) w v h.
        abelian_group V /\ group_homomorphism (V,V) h /\ FINITE k /\
        (!X. X IN k ==> v X IN group_carrier V /\ w X = h (v X))
        ==> group_sum V k w = h (group_sum V k v)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `group_sum V k (\X. (h:B->B) ((v:K->B) X))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`V:B group`; `V:B group`; `h:B->B`; `k:K->bool`;
                   `v:K->B`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator. cohcarrier_hecke_t M H l A f: g |-> the sum over the  *)
(* left cosets X of Gamma_H(M) n Gamma^0(l) in Gamma_H(M) of                 *)
(* f(cohcarrier_conj_upper l (t(g,X))) (COHCARRIER_HECKE_T_APPLY), the       *)
(* transfer of f o cohcarrier_conj_upper l. For l nonzero the cosets are     *)
(* finitely many and cohcarrier_conj_upper l (t(g,X)) lies in Gamma_H(M)     *)
(* (COHCARRIER_HECKE_T_COSETS). So T_l maps H1 to H1                         *)
(* (COHCARRIER_HECKE_T_IN_H1) and is a module endomorphism                   *)
(* (COHCARRIER_HECKE_T_HOMOMORPHISM).                                        *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_hecke_t = new_definition
 `cohcarrier_hecke_t M (H:int->bool) l (A:B group#(R->B->B))
                     (f:int^2^2->B) =
        RESTRICTION (cohcarrier_gamma_h M H)
         (\g. group_sum (FST A)
                {left_coset
                   (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h M H)) x
                   (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
                 x IN cohcarrier_gamma_h M H}
                (\X. f(cohcarrier_conj_upper l
                        (group_transfer_element
                          (subgroup_generated (special_linear_group
                            integer_ring)
                             (cohcarrier_gamma_h M H)) g X))))`;;

let COHCARRIER_HECKE_T_APPLY = prove
 (`!M (H:int->bool) l (A:B group#(R->B->B)) f g.
        g IN cohcarrier_gamma_h M H
        ==> cohcarrier_hecke_t M H l A f g =
            group_sum (FST A)
             {left_coset
                (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) x
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
              x IN cohcarrier_gamma_h M H}
             (\X. f(cohcarrier_conj_upper l
                     (group_transfer_element
                       (subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h M H)) g X)))`,
  SIMP_TAC[cohcarrier_hecke_t; RESTRICTION]);;

let COHCARRIER_HECKE_T_COSETS = prove
 (`!M (H:int->bool) l.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> FINITE
             {left_coset
                (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) x
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
              x IN cohcarrier_gamma_h M H} /\
            !g X. g IN cohcarrier_gamma_h M H /\
                  X IN {left_coset
                         (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) x
                         (cohcarrier_gamma_h M H INTER
                          cohcarrier_gamma0_upper l) |x|
                        x IN cohcarrier_gamma_h M H}
                  ==> cohcarrier_conj_upper l
                       (group_transfer_element
                         (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) g X) IN
                      cohcarrier_gamma_h M H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
    `g:int^2^2`; `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; IN_INTER] THEN
  STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN
  ASM_REWRITE_TAC[]);;

let COHCARRIER_HECKE_T_IN_H1 = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_hecke_t M H l (V,e) f IN
            group_carrier(FST(cohcarrier_h1 M H (V,e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `(V:B group,e:R->B->B)`]
    CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th]) THEN
                       REWRITE_TAC[CONJUNCT1 th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION_IN_EXTENSIONAL; FST] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l`;
    `V:B group`; `e:R->B->B`;
    `(f:int^2^2->B) o cohcarrier_conj_upper l`]
   GROUP_TRANSFER_HOMOMORPHISM_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE] THEN
    SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M (H:int->bool))` THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP; o_THM]]);;

let COHCARRIER_HECKE_T_HOMOMORPHISM = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B).
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e)
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),cohcarrier_h1 M H (V,e))
             (cohcarrier_hecke_t M H l (V,e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`] COHCARRIER_HECKE_T_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f z. f IN group_carrier(FST(cohcarrier_h1 M H (V,e:R->B->B))) /\
          z IN cohcarrier_gamma_h M H
          ==> (f:int^2^2->B) z IN group_carrier V`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_SIMP_TAC[FST; IN_ELIM_THM; GROUP_HOMOMORPHISM; SUBSET;
                 FORALL_IN_IMAGE; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COHCARRIER_H1_OPS] THEN
    MAP_EVERY X_GEN_TAC [`f:int^2^2->B`; `f':int^2^2->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
    ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THENL
     [ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; FST] THEN
      GEN_REWRITE_TAC RAND_CONV [RESTRICTION] THEN
      ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; FST] THEN
      MATCH_MP_TAC GROUP_SUM_ABELIAN_MUL_EQ THEN
      ASM_SIMP_TAC[RESTRICTION];
      ASM_REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION]];
    REWRITE_TAC[COHCARRIER_H1_OPS] THEN
    MAP_EVERY X_GEN_TAC [`a:R`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
    ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THENL
     [ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; FST] THEN
      GEN_REWRITE_TAC RAND_CONV [RESTRICTION] THEN
      ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; FST] THEN
      MATCH_MP_TAC GROUP_SUM_ABELIAN_HOM_EQ THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION]]]);;
