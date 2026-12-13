(* ========================================================================= *)
(* The inequality of Greenberg and Wiles at a set of Taylor-Wiles primes,    *)
(* with auxiliary primes for the adjoint module.                             *)
(*                                                                           *)
(* Let r be a residual representation into GL_2(k), k a finite field of      *)
(* characteristic p, unramified outside Sp, such that p^2 does not divide    *)
(* the order of its image, and let ad0 be its adjoint module of trace 0.     *)
(*                                                                           *)
(* (1) UNRAMIFIED_H1_BOUND: for a profinite group Gq with a subset Iq        *)
(* (inertia) and an element frob such that at every open normal subgroup U   *)
(* every g is frob^n times an element of <Iq u U>, and a finite discrete     *)
(* k[Gq]-module M on which Iq acts trivially, the classes of H^1(Gq,M) of    *)
(* the continuous crossed homomorphisms that vanish on Iq span a space of    *)
(* dimension at most h^0(Gq,M).                                              *)
(*                                                                           *)
(* (2) TRACE_ZERO_COHOMOLOGY_1_AUXILIARY_PRIMES: there is a finite set A of  *)
(* primes outside Sp such that a continuous crossed homomorphism of the      *)
(* Galois group unramified outside Sp into ad0 that is a coboundary on a     *)
(* decomposition group over each prime of A is principal (a seed in a        *)
(* finite group whose order is not divisible by p^2, a prime from the seed   *)
(* by the density theorem, the choice of finitely many primes).              *)
(*                                                                           *)
(* (3) TAYLOR_WILES_PRIMES_GW_BOUND_Q: there is a number rr such that for    *)
(* every n there is a set Q of rr Taylor-Wiles primes of level n, off any    *)
(* given finite set, at which the dual Selmer module vanishes and the        *)
(* inequality of Greenberg and Wiles holds for the Selmer conditions that    *)
(* are 0 at the places of the minimal set and everything at Q                *)
(* (greenberg_wiles_bound_q of FLT/gsbound.ml). The set Q is chosen          *)
(* for the group unramified outside Sp u A; the inequality at Sp u Q follows *)
(* from the inequality with an error term                                    *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_BOUND) at Sp u A u Q with the     *)
(* unramified classes as the conditions at A: there the dual Selmer module   *)
(* and the error term vanish, the terms at A are <= 0 by (1), and the Selmer *)
(* module of the smaller set inflates into the one of the larger set.        *)
(* ========================================================================= *)

let twprimesgw_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/gsbound.ml";;
needs "FLT/twprimesq.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/tamecohomology.ml";;
needs "FLT/tame_local_structure_qbar.ml";;
type_invention_error := twprimesgw_saved_tie;;

let twprimesgw_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The classes that are trivial on inertia (beside TAME_H1_BOUND of          *)
(* FLT/tamecohomology.ml, with the first clause of its structure).           *)
(* ------------------------------------------------------------------------- *)

let UNRAMIFIED_H1_BOUND = prove
 (`!(k:K ring) (Gq:E group) topq Iq frob (M:X group#(K->X->X)) (act:E->X->X).
        field k /\
        profinite_group Gq topq /\ discrete_group_module k Gq topq M act /\
        FINITE(group_carrier(FST M)) /\
        FINITE(group_carrier
                 (FST(group_continuous_cohomology Gq topq M act 1))) /\
        Iq SUBSET group_carrier Gq /\ frob IN group_carrier Gq /\
        (!U. U normal_subgroup_of Gq /\ open_in topq U
             ==> !s. s IN group_carrier Gq
                     ==> ?n. group_mul Gq (group_inv Gq (group_pow Gq frob n))
                               s IN
                             group_carrier(subgroup_generated Gq
                                            (Iq UNION U))) /\
        (!s x. s IN Iq /\ x IN group_carrier(FST M) ==> act s x = x)
        ==> module_dimension k
              (subgroup_generated
                 (FST(group_continuous_cohomology Gq topq M act 1))
                 {right_coset
                   (subgroup_generated (FST(group_cochains Gq M 1))
                      (group_continuous_cocycles Gq topq M act 1))
                   (group_continuous_coboundaries Gq topq M act 1)
                   (RESTRICTION (group_tuples Gq 1) (\t. c(t 0))) |c|
                  c IN continuous_crossed_homomorphisms Gq topq M act /\
                  !s. s IN Iq ==> c s = group_id(FST M)},
               SND(group_continuous_cohomology Gq topq M act 1)) <=
            module_dimension k (group_continuous_cohomology Gq topq M act 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
    THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  ABBREV_TAC
   `Pm = product_module (group_carrier Gq)
           (\s:E. (M:X group#(K->X->X)))` THEN
  ABBREV_TAC
   `Lt = {c | c IN continuous_crossed_homomorphisms Gq topq
                     (M:X group#(K->X->X)) (act:E->X->X) /\
              !s. s IN Iq ==> c s = group_id(FST M)}` THEN
  SUBGOAL_THEN
   `module k (Pm:(E->X)group#(K->(E->X)->(E->X))) /\
    submodule k Pm
      (continuous_crossed_homomorphisms Gq topq
         (M:X group#(K->X->X)) (act:E->X->X)) /\
    (!s. s IN group_carrier Gq
         ==> module_homomorphism k (Pm,M) (\c:E->X. c s)) /\
    group_id(FST Pm) =
    RESTRICTION (group_carrier Gq) (\s:E. group_id(FST M))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Pm" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:E` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `group_carrier(Gq:E group)`;
                     `\s:E. (M:X group#(K->X->X))`; `s:E`]
        MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[product_module; FST; PRODUCT_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (Pm:(E->X)group#(K->(E->X)->(E->X))) Lt`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(Lt:(E->X)->bool) =
      continuous_crossed_homomorphisms Gq topq
        (M:X group#(K->X->X)) (act:E->X->X) INTER
      {c | c IN group_carrier(FST(Pm:(E->X)group#(K->(E->X)->(E->X)))) /\
           !s. s IN Iq ==> c s = group_id(FST M)}`
    SUBST1_TAC THENL
     [EXPAND_TAC "Lt" THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `c:E->X` THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1 o
        GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      MATCH_MP_TAC SUBMODULE_INTER THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `Pm:(E->X)group#(K->(E->X)->(E->X))`;
        `\s:E. (M:X group#(K->X->X))`; `\(s:E) (c:E->X). c s`;
        `\s:E. {group_id(FST(M:X group#(K->X->X)))}`; `Iq:E->bool`]
       SUBMODULE_SELMER_SET) THEN
      REWRITE_TAC[IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:E` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:K ring`; `FST(M:X group#(K->X->X))`;
                       `SND(M:X group#(K->X->X))`] SUBMODULE_TRIVIAL) THEN
        ASM_REWRITE_TAC[PAIR]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `principal_crossed_homomorphisms Gq (M:X group#(K->X->X))
      (act:E->X->X) SUBSET Lt /\
    Lt SUBSET continuous_crossed_homomorphisms Gq topq M act`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC; EXPAND_TAC "Lt" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]] THEN
    MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                   `M:X group#(K->X->X)`; `act:E->X->X`]
      PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Lt" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `c:E->X` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `(c:E->X) IN principal_crossed_homomorphisms Gq
        (M:X group#(K->X->X)) act` THEN
    REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:X`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    X_GEN_TAC `s:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:E) IN group_carrier Gq` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Lt:(E->X)->bool) subgroup_of
    FST(Pm:(E->X)group#(K->(E->X)->(E->X))) /\
    module k (subgroup_generated (FST Pm) Lt,SND Pm)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [SUBMODULE_GEN] o
        check (fun th -> rand(concl th) = `Lt:(E->X)->bool`));
      MP_TAC(ISPECL
       [`k:K ring`; `FST(Pm:(E->X)group#(K->(E->X)->(E->X)))`;
        `SND(Pm:(E->X)group#(K->(E->X)->(E->X)))`; `Lt:(E->X)->bool`]
       MODULE_SUBMODULE) THEN
      ASM_REWRITE_TAC[PAIR]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`]
    FINITE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`]
    CONTINUOUS_CROSSED_HOMOMORPHISMS_COMMON_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:E->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_monomorphism k
     ((subgroup_generated (FST(Pm:(E->X)group#(K->(E->X)->(E->X)))) Lt,
       SND Pm),M:X group#(K->X->X))
     (\c:E->X. c(frob:E))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_MONOMORPHISM_ALT; FST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    X_GEN_TAC `c:E->X` THEN EXPAND_TAC "Lt" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:E->X) IN crossed_homomorphisms Gq (M:X group#(K->X->X)) act`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(c:E->X) IN continuous_crossed_homomorphisms Gq topq
          (M:X group#(K->X->X)) act` THEN
      SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN group_carrier Gq
          ==> (c:E->X) s = group_id(FST(M:X group#(K->X->X)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CROSSED_HOMOMORPHISM_FROBENIUS_ZERO THEN
      MAP_EVERY EXISTS_TAC
       [`k:K ring`; `act:E->X->X`; `frob:E`; `Iq UNION U:E->bool`] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `M:X group#(K->X->X)`;
                     `act:E->X->X`; `c:E->X`; `Iq UNION U:E->bool`]
        CROSSED_HOMOMORPHISM_VANISH_SUBGROUP_GENERATED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_UNION] THEN X_GEN_TAC `s:E` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(c:E->X) IN crossed_homomorphisms Gq (M:X group#(K->X->X)) act` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `s:E` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_module k (M:X group#(K->X->X))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `(subgroup_generated (FST(Pm:(E->X)group#(K->(E->X)->(E->X)))) Lt,
      SND Pm)`;
    `M:X group#(K->X->X)`; `\c:E->X. c(frob:E)`]
   MODULE_MONOMORPHISM_DIMENSION_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`; `Lt:(E->X)->bool`]
    MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "<="
    with Failure _ -> false)) THEN
  EXPAND_TAC "Lt" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  CONV_TAC ALPHA_NORM_CONV THEN INT_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The classes of the crossed homomorphisms that vanish on Iq form a         *)
(* submodule of H^1(Gq,M) when Iq acts trivially (SUBMODULE_UNRAMIFIED_H1):  *)
(* they are the classes that become principal on the subgroup generated by   *)
(* Iq (SUBMODULE_GROUP_CONTINUOUS_COHOMOLOGY_1_PULLBACK_PRINCIPAL of         *)
(* FLT/twprimesq.ml).                                                        *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_UNRAMIFIED_H1 = prove
 (`!(k:K ring) (Gq:E group) topq Iq (M:X group#(K->X->X)) (act:E->X->X).
        profinite_group Gq topq /\ discrete_group_module k Gq topq M act /\
        Iq SUBSET group_carrier Gq /\
        (!s x. s IN Iq /\ x IN group_carrier(FST M) ==> act s x = x)
        ==> submodule k (group_continuous_cohomology Gq topq M act 1)
              {right_coset
                (subgroup_generated (FST(group_cochains Gq M 1))
                   (group_continuous_cocycles Gq topq M act 1))
                (group_continuous_coboundaries Gq topq M act 1)
                (RESTRICTION (group_tuples Gq 1) (\t. c(t 0))) |c|
               c IN continuous_crossed_homomorphisms Gq topq M act /\
               !s. s IN Iq ==> c s = group_id(FST M)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`;
                 `subgroup_generated (Gq:E group) Iq`; `\x:E. x`]
    SUBMODULE_GROUP_CONTINUOUS_COHOMOLOGY_1_PULLBACK_PRINCIPAL) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((num->E)->X)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w"))) THEN
  SUBGOAL_THEN
   `!c. c IN continuous_crossed_homomorphisms Gq topq
               (M:X group#(K->X->X)) (act:E->X->X)
        ==> ((?m. m IN group_carrier(FST M) /\
                  !h. h IN group_carrier(subgroup_generated Gq Iq)
                      ==> c h = group_div (FST M) (act h m) m) <=>
             (!s. s IN Iq ==> c s = group_id(FST M)))`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `c:E->X` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:E->X) IN crossed_homomorphisms Gq (M:X group#(K->X->X)) act`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(c:E->X) IN continuous_crossed_homomorphisms Gq topq
          (M:X group#(K->X->X)) act` THEN
      SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `m:X` STRIP_ASSUME_TAC) THEN
      X_GEN_TAC `s:E` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:E`) THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED_INC; GROUP_DIV_REFL];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `M:X group#(K->X->X)`;
                     `act:E->X->X`; `c:E->X`; `Iq:E->bool`]
        CROSSED_HOMOMORPHISM_VANISH_SUBGROUP_GENERATED) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC `group_id(FST(M:X group#(K->X->X)))` THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_DIV_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset
      (subgroup_generated (FST(group_cochains Gq (M:X group#(K->X->X)) 1))
         (group_continuous_cocycles Gq topq M act 1))
      (group_continuous_coboundaries Gq topq M act 1)
      (RESTRICTION (group_tuples Gq 1) (\t. c(t 0))) |c|
     c IN continuous_crossed_homomorphisms Gq topq M (act:E->X->X) /\
     !s. s IN Iq ==> c s = group_id(FST M)} = w`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:((num->E)->X)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:E->X`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "w" (MP_TAC o SPEC `c:E->X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eq" (MP_TAC o SPEC `c:E->X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `Gq:E group`; `topq:E topology`;
                   `M:X group#(K->X->X)`; `act:E->X->X`;
                   `x:((num->E)->X)->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1 o
        GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:E->X` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "w" (MP_TAC o SPEC `c:E->X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "eq" (MP_TAC o SPEC `c:E->X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:((num->E)->X)->bool`)) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A sum of integers over a disjoint union of two finite sets, when the      *)
(* terms over the second set are <= 0 (ISUM_UNION_LE_LEFT).                  *)
(* ------------------------------------------------------------------------- *)

let ISUM_UNION_LE_LEFT = prove
 (`!(f:A->int) g s t.
        FINITE s /\ FINITE t /\ DISJOINT s t /\
        (!x. x IN s ==> f x = g x) /\ (!x. x IN t ==> f x <= &0)
        ==> isum (s UNION t) f <= isum s g`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ISUM_UNION] THEN
  MATCH_MP_TAC(INT_ARITH `a:int = c /\ b <= &0 ==> a + b <= c`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A->int`; `(\x. &0):A->int`; `t:A->bool`] ISUM_LE) THEN
    ASM_REWRITE_TAC[ISUM_0]]);;

(* ------------------------------------------------------------------------- *)
(* A crossed homomorphism is principal iff it is g |-> g m - m on the group  *)
(* for some m.                                                               *)
(* ------------------------------------------------------------------------- *)

let IN_PRINCIPAL_CROSSED_HOMOMORPHISMS_POINTWISE = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) f.
        f IN crossed_homomorphisms G M act
        ==> (f IN principal_crossed_homomorphisms G M act <=>
             ?m. m IN group_carrier(FST M) /\
                 !g. g IN group_carrier G
                     ==> f g = group_div (FST M) (act g m) m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; IN_EXTENSIONAL] THEN
  STRIP_TAC THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; group_div] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [CONJ_SYM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `g:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to a subgroup of unit index. If the restriction of a crossed  *)
(* homomorphism f of G to a subgroup h is principal and the index of h is a  *)
(* unit of the ring of scalars, then f is principal: corestriction after     *)
(* restriction multiplies a 1-cocycle by the index up to a coboundary        *)
(* (GROUP_CORESTRICTION_RESTRICTION_1 of Library/group_cohomology.ml), and   *)
(* the corestriction of a coboundary is a coboundary.                        *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_PRINCIPAL_UNIT_INDEX = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) h f m.
        group_module r G M act /\ h subgroup_of G /\
        FINITE {left_coset G g h |g| g IN group_carrier G} /\
        ring_unit r
         (ring_of_num r (CARD {left_coset G g h |g| g IN group_carrier G})) /\
        f IN crossed_homomorphisms G M act /\
        m IN group_carrier(FST M) /\
        (!g. g IN h ==> f g = group_div (FST M) (act g m) m)
        ==> ?y. y IN group_carrier(FST M) /\
                !g. g IN group_carrier G
                    ==> f g = group_div (FST M) (act g y) y`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `d = CARD {left_coset G g h |g| g IN group_carrier(G:K group)}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  ABBREV_TAC
   `c = RESTRICTION (group_tuples G 1) (\t:num->K. (f:K->B)(t 0))` THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN
    group_carrier(FST(group_cochains G (M:B group#(A->B->B)) 1)) /\
    (!g. g IN group_carrier G ==> c (\i:num. g) = (f:K->B) g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS th]) THEN
      EXPAND_TAC "c" THEN MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN CONJ_TAC THENL
       [X_GEN_TAC `t:num->K` THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
        REWRITE_TAC[ARITH] THEN ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC];
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `1`;
                 `c:(num->K)->B`] IN_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN group_cocycles G (M:B group#(A->B->B)) act 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_1 th]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier G) (\g:K. (c:(num->K)->B) (\i. g)) = f`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:K` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[IN_EXTENSIONAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `c1 = RESTRICTION (group_tuples (subgroup_generated G h) 1)
                     (c:(num->K)->B)` THEN
  SUBGOAL_THEN
   `(c1:(num->K)->B) IN
    group_coboundaries (subgroup_generated G h)
      (M:B group#(A->B->B)) act 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COBOUNDARIES_1_POINTWISE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `m:B`] THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS th]) THEN
      EXPAND_TAC "c1" THEN MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
      ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN ASM SET_TAC[];
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN EXPAND_TAC "c1" THEN
      ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[group_div]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `c1:(num->K)->B`]
    GROUP_CORESTRICTION_COBOUNDARIES_1) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COBOUNDARIES_1 th]) THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "corx" o REWRITE_RULE[RESTRICTION_EXTENSION])
                    ASSUME_TAC) o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `c:(num->K)->B`]
    GROUP_CORESTRICTION_RESTRICTION_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "corm"))) THEN
  ABBREV_TAC `u = ring_inv r (ring_of_num r d:A)` THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ ring_of_num r d IN ring_carrier r /\
    ring_mul r u (ring_of_num r d) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_INV; RING_OF_NUM; RING_MUL_LINV];
    ALL_TAC] THEN
  EXISTS_TAC `SND (M:B group#(A->B->B)) u (group_div (FST M) x m')` THEN
  SUBGOAL_THEN
   `!a z. a IN ring_carrier r /\ z IN group_carrier(FST M)
          ==> SND (M:B group#(A->B->B)) a z IN group_carrier(FST M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:K->B) g IN group_carrier(FST(M:B group#(A->B->B))) /\
    (act:K->B->B) g x IN group_carrier(FST M) /\
    act g m' IN group_carrier(FST M) /\
    group_div (FST M) x m' IN group_carrier(FST M) /\
    group_pow (FST M) (f g) d IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_DIV; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(M:B group#(A->B->B)))
      (group_div (FST M) ((act:K->B->B) g x) x)
      (group_div (FST M) m' (act g m')) =
    group_pow (FST M) ((f:K->B) g) d`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_div] THEN
    REMOVE_THEN "corx" (MP_TAC o SPEC `g:K`) THEN
    REMOVE_THEN "corm" (MP_TAC o SPEC `g:K`) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G (z:B) a b.
        z IN group_carrier G /\ a IN group_carrier G /\ b IN group_carrier G
        ==> group_mul G
             (group_mul G z (group_mul G a (group_inv G b)))
             (group_mul G b (group_inv G a)) = z`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) g (SND (M:B group#(A->B->B)) u (group_div (FST M) x m')) =
    SND M u (group_div (FST M) (act g x) (act g m'))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
   MODULE_SMUL_DIV)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_DIV]) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `(act:K->B->B) g x`;
                 `(act:K->B->B) g m'`; `x:B`; `m':B`]
    ABELIAN_GROUP_DIV_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
   MODULE_OF_NUM_SMUL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL_GEN th);
                 MATCH_MP MODULE_1_SMUL_GEN th]));;

(* ------------------------------------------------------------------------- *)
(* Crossed homomorphisms that agree on a set agree on the subgroup it        *)
(* generates (CROSSED_HOMOMORPHISMS_EQ_SUBGROUP_GENERATED of                 *)
(* FLT/unipotentbound.ml, restated with its proof so that this file          *)
(* does not need that file).                                                 *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISMS_AGREE_SUBGROUP_GENERATED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c d s.
        group_module r G M act /\
        c IN crossed_homomorphisms G M act /\
        d IN crossed_homomorphisms G M act /\
        (!g. g IN s /\ g IN group_carrier G ==> c g = d g)
        ==> !g. g IN group_carrier(subgroup_generated G s) ==> c g = d g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `c:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `d:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
        ==> !g. g IN group_carrier G
                ==> (f:K->B)(group_inv G g) =
                    group_inv (FST M) (act (group_inv G g) (f g))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `f:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B))
                   (act:K->B->B)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    SUBGOAL_THEN
     `(f:K->B)(group_mul G (group_inv G g) g) =
      group_mul (FST(M:B group#(A->B->B))) (f (group_inv G g))
        ((act:K->B->B) (group_inv G g) (f g))`
    MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `\g. g IN group_carrier G /\ (c:K->B) g = d g`;
    `s:K->bool`] SUBGROUP_GENERATED_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    MAP_EVERY X_GEN_TAC [`g:K`; `h:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The seed. Let G be a finite group whose order is not divisible by p^2 and *)
(* M a G-module over a field of characteristic p. A crossed homomorphism     *)
(* that is a coboundary at every single element is principal: a subgroup of  *)
(* order p (or the trivial one) has index prime to p, it is cyclic, and on a *)
(* cyclic group a crossed homomorphism that is a coboundary at the generator *)
(* is principal. So a crossed homomorphism that is not principal has an      *)
(* element u with f u outside (u - 1)M (CROSSED_HOMOMORPHISM_SEED_FINITE);   *)
(* the same along an epimorphism onto such a group through which the action  *)
(* factors (CROSSED_HOMOMORPHISM_SEED_EPIMORPHISM).                          *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_SEED_FINITE = prove
 (`!k (G:K group) (M:B group#(A->B->B)) (act:K->B->B) f p.
        field k /\ ring_char k = p /\ prime p /\
        FINITE(group_carrier G) /\
        ~(p EXP 2 divides CARD(group_carrier G)) /\
        group_module k G M act /\
        f IN crossed_homomorphisms G M act /\
        ~(f IN principal_crossed_homomorphisms G M act)
        ==> ?u. u IN group_carrier G /\
                !m. m IN group_carrier(FST M)
                    ==> ~(f u = group_div (FST M) (act u m) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `f:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP;
              TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?h m. h subgroup_of (G:K group) /\
          ~(p divides CARD {left_coset G g h |g| g IN group_carrier G}) /\
          m IN group_carrier(FST(M:B group#(A->B->B))) /\
          !g. g IN h ==> (f:K->B) g = group_div (FST M) (act g m) m`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `p divides CARD(group_carrier(G:K group))` THENL
     [MP_TAC(ISPECL [`G:K group`; `p:num`] CAUCHY_GROUP_THEOREM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:K` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`group_carrier(subgroup_generated G {u:K})`; `m:B`] THEN
      ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`G:K group`;
                       `group_carrier(subgroup_generated G {u:K})`]
          LAGRANGE_THEOREM_LEFT) THEN
        ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
        MP_TAC(ISPECL [`G:K group`; `u:K`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
        ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED] THEN
        DISCH_THEN SUBST1_TAC THEN
        UNDISCH_TAC `~(p EXP 2 divides CARD(group_carrier(G:K group)))` THEN
        SPEC_TAC(`CARD {left_coset G g (group_carrier
                    (subgroup_generated G {u:K})) |g|
                        g IN group_carrier G}`,`n:num`) THEN
        GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        REWRITE_TAC[CONTRAPOS_THM; EXP_2] THEN
        CONV_TAC NUMBER_RULE;
        MP_TAC(ISPECL
         [`k:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
          `f:K->B`;
          `RESTRICTION (group_carrier G)
            (\g:K. group_mul (FST(M:B group#(A->B->B))) (act g m)
                             (group_inv (FST M) m))`;
          `{u:K}`] CROSSED_HOMOMORPHISMS_AGREE_SUBGROUP_GENERATED) THEN
        ASM_REWRITE_TAC[IN_SING] THEN ANTS_TAC THENL
         [CONJ_TAC THENL
           [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
              MATCH_MP PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
            REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
            EXISTS_TAC `m:B` THEN ASM_REWRITE_TAC[];
            X_GEN_TAC `g:K` THEN STRIP_TAC THEN
            ASM_REWRITE_TAC[RESTRICTION; group_div]];
          MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:K` THEN
          DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
           [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET;
                          SUBGROUP_SUBGROUP_GENERATED];
            ASM_REWRITE_TAC[RESTRICTION; group_div]]]];
      MAP_EVERY EXISTS_TAC
       [`{group_id(G:K group)}`; `group_id(FST(M:B group#(A->B->B)))`] THEN
      REWRITE_TAC[TRIVIAL_SUBGROUP_OF; GROUP_ID; IN_SING] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`G:K group`; `{group_id(G:K group)}`]
          LAGRANGE_THEOREM_LEFT) THEN
        ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF; CARD_SING; MULT_CLAUSES] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `g:K` THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[GROUP_ID; GROUP_DIV_REFL]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `f:K->B`; `m:B`]
    CROSSED_HOMOMORPHISM_PRINCIPAL_UNIT_INDEX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[IN_PRINCIPAL_CROSSED_HOMOMORPHISMS_POINTWISE]);;

let CROSSED_HOMOMORPHISM_SEED_EPIMORPHISM = prove
 (`!k (G:H group) (G':K group) (M:B group#(A->B->B)) (act:H->B->B)
    (act':K->B->B) (q:H->K) f p.
        field k /\ ring_char k = p /\ prime p /\
        group_module k G M act /\ group_module k G' M act' /\
        group_epimorphism (G,G') q /\
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = act' (q g) x) /\
        FINITE(group_carrier G') /\
        ~(p EXP 2 divides CARD(group_carrier G')) /\
        f IN crossed_homomorphisms G M act /\
        ~(f IN principal_crossed_homomorphisms G M act)
        ==> ?s. s IN group_carrier G /\
                !m. m IN group_carrier(FST M)
                    ==> ~(f s = group_div (FST M) (act s m) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act':K->B->B`)) THEN
  ASM_CASES_TAC
   `?t. t IN group_carrier G /\ (q:H->K) t = group_id G' /\
        ~((f:H->B) t = group_id(FST(M:B group#(A->B->B))))`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `t:H` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:H` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:H group`; `G':K group`;
                 `M:B group#(A->B->B)`; `act:H->B->B`; `act':K->B->B`;
                 `q:H->K`; `f:H->B`] CROSSED_HOMOMORPHISMS_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `f' = RESTRICTION (group_carrier G')
          (\h:K. (f:H->B)(@g. g IN group_carrier G /\ (q:H->K) g = h))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G':K group`; `M:B group#(A->B->B)`;
                 `act':K->B->B`; `f':K->B`; `p:num`]
    CROSSED_HOMOMORPHISM_SEED_FINITE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "principal_crossed_homomorphisms"))
       (concl th))) THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:H group`; `G':K group`; `M:B group#(A->B->B)`; `act:H->B->B`;
      `act':K->B->B`; `q:H->K`; `f:H->B`; `f':K->B`]
     PRINCIPAL_CROSSED_HOMOMORPHISMS_PULLBACK) THEN
    ASM_SIMP_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(f:H->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
    SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?s. s IN group_carrier G /\ (q:H->K) s = u`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `s:H` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `u:K`)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map on H^1 along a continuous homomorphism p : G' -> G, on the class  *)
(* of a continuous crossed homomorphism c of G: c o p is a continuous        *)
(* crossed homomorphism of G', and the class of c goes to the class of       *)
(* c o p (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS; the action of G'   *)
(* may be any action that agrees with the pulled-back one on the module).    *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS = prove
 (`!r G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
    (act:K->B->B) (act':L->B->B) (p:L->K) c.
        profinite_group G top /\ profinite_group G' top' /\
        discrete_group_module r G top M act /\
        discrete_group_module r G' top' M act' /\
        group_homomorphism (G',G) p /\ continuous_map (top',top) p /\
        (!h x. h IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> act (p h) x = act' h x) /\
        c IN continuous_crossed_homomorphisms G top M act
        ==> RESTRICTION (group_carrier G') (\h. c(p h)) IN
            continuous_crossed_homomorphisms G' top' M act' /\
            group_continuous_compatible_cohomology_map G' top' M act' 1 p
              (\x. x)
              (right_coset
                (subgroup_generated (FST(group_cochains G M 1))
                   (group_continuous_cocycles G top M act 1))
                (group_continuous_coboundaries G top M act 1)
                (RESTRICTION (group_tuples G 1) (\t. c(t 0)))) =
            right_coset
              (subgroup_generated (FST(group_cochains G' M 1))
                 (group_continuous_cocycles G' top' M act' 1))
              (group_continuous_coboundaries G' top' M act' 1)
              (RESTRICTION (group_tuples G' 1)
                 (\t. RESTRICTION (group_carrier G') (\h. c(p h)) (t 0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:K group) top /\
    topological_group (G':L group) top' /\
    group_module r G (M:B group#(A->B->B)) (act:K->B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group; discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `!h. h IN group_carrier G' ==> (p:L->K) h IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G',G) (p:L->K)` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
      is_const t &&
      fst(dest_const t) = "continuous_crossed_homomorphisms")) (concl th)))
    THEN
    REWRITE_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G':L group`; `M:B group#(A->B->B)`;
                     `\h:L. (act:K->B->B)(p h)`; `act':L->B->B`]
        CROSSED_HOMOMORPHISMS_ACTION_EQ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CROSSED_HOMOMORPHISMS_PULLBACK THEN
      EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `(c:K->B) o (p:L->K)` THEN CONJ_TAC THENL
       [UNDISCH_TAC `topological_group (G':L group) top'` THEN
        SIMP_TAC[topological_group; RESTRICTION; o_THM];
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
    CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `G':L group`;
                 `top':L topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act':L->B->B`;
                 `p:L->K`; `\x:B. x`; `1:num`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))` o
   CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[group_compatible_cochain_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->L` THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:num->L) 0 IN group_carrier G'` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Inflation along a continuous epimorphism p : G' -> G is injective on H^1. *)
(* So if s and s' are submodules of H^1(G,M) and H^1(G',M) such that the     *)
(* class of c o p lies in s' whenever the class of c lies in s, then         *)
(* dim s <= dim s' (MODULE_DIMENSION_COHOMOLOGY_1_INFLATION_LE).             *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_COHOMOLOGY_1_INFLATION_LE = prove
 (`!k G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
    (act:K->B->B) (act':L->B->B) (p:L->K) s s'.
        field k /\ profinite_group G top /\ profinite_group G' top' /\
        discrete_group_module k G top M act /\
        discrete_group_module k G' top' M act' /\
        group_epimorphism (G',G) p /\ continuous_map (top',top) p /\
        (!h x. h IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> act (p h) x = act' h x) /\
        FINITE(group_carrier
                (FST(group_continuous_cohomology G' top' M act' 1))) /\
        submodule k (group_continuous_cohomology G top M act 1) s /\
        submodule k (group_continuous_cohomology G' top' M act' 1) s' /\
        (!c. c IN continuous_crossed_homomorphisms G top M act /\
             right_coset
              (subgroup_generated (FST(group_cochains G M 1))
                 (group_continuous_cocycles G top M act 1))
              (group_continuous_coboundaries G top M act 1)
              (RESTRICTION (group_tuples G 1) (\t. c(t 0))) IN s
             ==> right_coset
                  (subgroup_generated (FST(group_cochains G' M 1))
                     (group_continuous_cocycles G' top' M act' 1))
                  (group_continuous_coboundaries G' top' M act' 1)
                  (RESTRICTION (group_tuples G' 1)
                    (\t. RESTRICTION (group_carrier G') (\h. c(p h)) (t 0)))
                 IN s')
        ==> module_dimension k
             (subgroup_generated
               (FST(group_continuous_cohomology G top M act 1)) s,
              SND(group_continuous_cohomology G top M act 1)) <=
            module_dimension k
             (subgroup_generated
               (FST(group_continuous_cohomology G' top' M act' 1)) s',
              SND(group_continuous_cohomology G' top' M act' 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `module k (group_continuous_cohomology G (top:K topology)
                (M:B group#(A->B->B)) (act:K->B->B) 1) /\
    module k (group_continuous_cohomology G' (top':L topology)
                (M:B group#(A->B->B)) (act':L->B->B) 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`; `G':L group`;
                 `top':L topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act':L->B->B`;
                 `p:L->K`; `\x:B. x`; `1:num`]
    GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `s subgroup_of FST(group_continuous_cohomology G (top:K topology)
                (M:B group#(A->B->B)) (act:K->B->B) 1) /\
    s' subgroup_of FST(group_continuous_cohomology G' (top':L topology)
                (M:B group#(A->B->B)) (act':L->B->B) 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> ?c. c IN continuous_crossed_homomorphisms G (top:K topology)
                       (M:B group#(A->B->B)) (act:K->B->B) /\
                x = right_coset
                     (subgroup_generated (FST(group_cochains G M 1))
                        (group_continuous_cocycles G top M act 1))
                     (group_continuous_coboundaries G top M act 1)
                     (RESTRICTION (group_tuples G 1) (\t. c(t 0)))`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EXISTS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
        lhand(concl th) = `s:(((num->K)->B)->bool)->bool`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN continuous_crossed_homomorphisms G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B)
        ==> RESTRICTION (group_carrier G') (\h. c((p:L->K) h)) IN
            continuous_crossed_homomorphisms G' (top':L topology) M
              (act':L->B->B) /\
            group_continuous_compatible_cohomology_map G' top' M act' 1 p
              (\x. x)
              (right_coset
                (subgroup_generated (FST(group_cochains G M 1))
                   (group_continuous_cocycles G top M act 1))
                (group_continuous_coboundaries G top M act 1)
                (RESTRICTION (group_tuples G 1) (\t. c(t 0)))) =
            right_coset
              (subgroup_generated (FST(group_cochains G' M 1))
                 (group_continuous_cocycles G' top' M act' 1))
              (group_continuous_coboundaries G' top' M act' 1)
              (RESTRICTION (group_tuples G' 1)
                 (\t. RESTRICTION (group_carrier G') (\h. c(p h)) (t 0)))`
  (LABEL_TAC "cls") THENL
   [X_GEN_TAC `c:K->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(subgroup_generated
       (FST(group_continuous_cohomology G (top:K topology)
              (M:B group#(A->B->B)) (act:K->B->B) 1)) s,
      SND(group_continuous_cohomology G top M act 1))`;
    `(subgroup_generated
       (FST(group_continuous_cohomology G' (top':L topology)
              (M:B group#(A->B->B)) (act':L->B->B) 1)) s',
      SND(group_continuous_cohomology G' top' M act' 1))`;
    `group_continuous_compatible_cohomology_map G' (top':L topology)
       (M:B group#(A->B->B)) (act':L->B->B) 1 (p:L->K) (\x:B. x)`]
   MODULE_MONOMORPHISM_DIMENSION_LE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
    MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[FST] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `group_carrier(FST(group_continuous_cohomology G' (top':L topology)
              (M:B group#(A->B->B)) (act':L->B->B) 1))` THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_ALT; FST] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FROM_SUBMODULE; FST;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:((num->K)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:K->B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "cls" (MP_TAC o SPEC `c:K->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN STRIP_TAC THEN
  USE_THEN "rep" (MP_TAC o SPEC `x:((num->K)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  USE_THEN "cls" (MP_TAC o SPEC `c:K->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "right_coset"))
        (concl th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G':L group`; `top':L topology`;
                 `M:B group#(A->B->B)`; `act':L->B->B`;
                 `RESTRICTION (group_carrier G') (\h:L. (c:K->B)(p h))`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(c:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act /\
    RESTRICTION (group_carrier G') (\h:L. (c:K->B)(p h)) IN
    crossed_homomorphisms G' M (act':L->B->B)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [continuous_crossed_homomorphisms; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_PRINCIPAL_CROSSED_HOMOMORPHISMS_POINTWISE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:B` THEN
  SIMP_TAC[RESTRICTION] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?h. h IN group_carrier G' /\ (p:L->K) h = g`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:L`) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The choice of finitely many conditions that kill H^1. Let H^1(G,M) be     *)
(* finite, and let LT q (q in P) be conditions on continuous crossed         *)
(* homomorphisms that cut out submodules of H^1(G,M). If every crossed       *)
(* homomorphism that is not principal violates LT q for some q in P outside  *)
(* any given finite set, then there is a finite subset Q of P, off a given   *)
(* finite set, with as many elements as the dimension of H^1(G,M), such that *)
(* a crossed homomorphism satisfying LT q for all q in Q is principal        *)
(* (FINITE_DIMENSIONAL_CHOICE of FLT/twprimesq.ml on H^1).                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COHOMOLOGY_1_CHOICE = prove
 (`!k G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (LT:num->(K->B)->bool) P t.
        field k /\ profinite_group G top /\
        discrete_group_module k G top M act /\
        FINITE(group_carrier
                (FST(group_continuous_cohomology G top M act 1))) /\
        (!q. q IN P
             ==> ?w. submodule k (group_continuous_cohomology G top M act 1)
                       w /\
                     !c. c IN continuous_crossed_homomorphisms G top M act
                         ==> (right_coset
                               (subgroup_generated (FST(group_cochains G M 1))
                                  (group_continuous_cocycles G top M act 1))
                               (group_continuous_coboundaries G top M act 1)
                               (RESTRICTION (group_tuples G 1) (\t. c(t 0)))
                              IN w <=> LT q c)) /\
        (!c t. c IN continuous_crossed_homomorphisms G top M act /\
               ~(c IN principal_crossed_homomorphisms G M act) /\ FINITE t
               ==> ?q. q IN P /\ ~(q IN t) /\ ~(LT q c)) /\
        FINITE t
        ==> ?Q. FINITE Q /\ Q SUBSET P /\ DISJOINT Q t /\
                CARD Q =
                module_dimension k
                 (group_continuous_cohomology G top M act 1) /\
                !c. c IN continuous_crossed_homomorphisms G top M act /\
                    (!q. q IN Q ==> LT q c)
                    ==> c IN principal_crossed_homomorphisms G M act`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module k (group_continuous_cohomology G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B) 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN continuous_crossed_homomorphisms G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B)
        ==> right_coset
             (subgroup_generated (FST(group_cochains G M 1))
                (group_continuous_cocycles G top M act 1))
             (group_continuous_coboundaries G top M act 1)
             (RESTRICTION (group_tuples G 1) (\t. c(t 0))) IN
            group_carrier(FST(group_continuous_cohomology G top M act 1))`
  (LABEL_TAC "car") THENL
   [X_GEN_TAC `c:K->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `1:num`]
      CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
      CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[profinite_group; discrete_group_module]; SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "submodule")) (concl th))) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `Kq:num->(((num->K)->B)->bool)->bool` THEN
  DISCH_THEN(LABEL_TAC "kq") THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `FST(group_continuous_cohomology G (top:K topology)
           (M:B group#(A->B->B)) (act:K->B->B) 1)`;
    `SND(group_continuous_cohomology G (top:K topology)
           (M:B group#(A->B->B)) (act:K->B->B) 1)`;
    `Kq:num->(((num->K)->B)->bool)->bool`; `P:num->bool`; `t:num->bool`]
   FINITE_DIMENSIONAL_CHOICE) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      USE_THEN "kq" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:((num->K)->B)->bool`; `t':num->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `x:((num->K)->B)->bool`]
      GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:K->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:K->B`; `t':num->bool`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 2)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                     `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
        GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_ZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "kq" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c:K->B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:num->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:K->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  USE_THEN "kq" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:K->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* H^0 along an epimorphism p : G' -> G: for a finite module the invariants  *)
(* of G and of G' (acting through p) are the same, so the dimensions of H^0  *)
(* agree.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_0_EPIMORPHISM = prove
 (`!k G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
    (act:K->B->B) (act':L->B->B) (p:L->K).
        field k /\ group_module k G M act /\ group_module k G' M act' /\
        FINITE(group_carrier(FST M)) /\
        IMAGE p (group_carrier G') = group_carrier G /\
        (!h x. h IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> act (p h) x = act' h x)
        ==> module_dimension k (group_continuous_cohomology G' top' M act' 0) =
            module_dimension k (group_continuous_cohomology G top M act 0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_CONTINUOUS_COHOMOLOGY_0_DIMENSION_FINITE] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN `IMAGE (p:L->K) (group_carrier G') = group_carrier G`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The class of a continuous crossed homomorphism lies in H^1                *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_IN_CARRIER), and what a local place  *)
(* iv : Gv -> G needs (GROUP_CONTINUOUS_COHOMOLOGY_1_LOCALIZATION): the      *)
(* pulled-back module is discrete, the localization H^1(G,M) -> H^1(Gv,M) is *)
(* a module homomorphism, and it sends the class of c to the class of        *)
(* c o iv.                                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_IN_CARRIER = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) c.
        profinite_group G top /\ discrete_group_module r G top M act /\
        c IN continuous_crossed_homomorphisms G top M act
        ==> right_coset
             (subgroup_generated (FST(group_cochains G M 1))
                (group_continuous_cocycles G top M act 1))
             (group_continuous_coboundaries G top M act 1)
             (RESTRICTION (group_tuples G 1) (\t. c(t 0))) IN
            group_carrier(FST(group_continuous_cohomology G top M act 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1:num`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `RESTRICTION (group_tuples G 1) (\t:num->K. (c:K->B)(t 0))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:K->B`]
    CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[profinite_group; discrete_group_module]; SIMP_TAC[]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_LOCALIZATION = prove
 (`!k (G:K group) top (Gv:L group) topv (M:B group#(A->B->B))
    (act:K->B->B) (iv:L->K).
        profinite_group G top /\ profinite_group Gv topv /\
        discrete_group_module k G top M act /\
        group_homomorphism (Gv,G) iv /\ continuous_map (topv,top) iv
        ==> discrete_group_module k Gv topv M (\g. act (iv g)) /\
            module k (group_continuous_cohomology Gv topv M
                        (\g. act (iv g)) 1) /\
            module_homomorphism k
             (group_continuous_cohomology G top M act 1,
              group_continuous_cohomology Gv topv M (\g. act (iv g)) 1)
             (group_continuous_compatible_cohomology_map Gv topv M
                (\g. act (iv g)) 1 iv (\x. x)) /\
            !c. c IN continuous_crossed_homomorphisms G top M act
                ==> RESTRICTION (group_carrier Gv) (\h. c(iv h)) IN
                    continuous_crossed_homomorphisms Gv topv M
                      (\g. act (iv g)) /\
                    group_continuous_compatible_cohomology_map Gv topv M
                      (\g. act (iv g)) 1 iv (\x. x)
                      (right_coset
                        (subgroup_generated (FST(group_cochains G M 1))
                           (group_continuous_cocycles G top M act 1))
                        (group_continuous_coboundaries G top M act 1)
                        (RESTRICTION (group_tuples G 1) (\t. c(t 0)))) =
                    right_coset
                      (subgroup_generated (FST(group_cochains Gv M 1))
                         (group_continuous_cocycles Gv topv M
                            (\g. act (iv g)) 1))
                      (group_continuous_coboundaries Gv topv M
                         (\g. act (iv g)) 1)
                      (RESTRICTION (group_tuples Gv 1)
                         (\t. RESTRICTION (group_carrier Gv)
                                (\h. c(iv h)) (t 0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`; `Gv:L group`;
                 `topv:L topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `iv:L->K`] DISCRETE_GROUP_MODULE_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[profinite_group]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`; `Gv:L group`;
                   `topv:L topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `M:B group#(A->B->B)`; `\g:L. (act:K->B->B) (iv g)`;
                   `iv:L->K`; `\x:B. x`; `1:num`]
      GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN SIMP_TAC[];
    X_GEN_TAC `c:K->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `top:K topology`; `Gv:L group`;
                   `topv:L topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `\g:L. (act:K->B->B) (iv g)`; `iv:L->K`; `c:K->B`]
      GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A Selmer set with conditions at more places is smaller: if the Selmer     *)
(* module for the places of S' has dimension 0 and S' SUBSET S, so has the   *)
(* one for S (MODULE_DIMENSION_SUBMODULE_MONO of Library/vectorspaces.ml).   *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_SELMER_EQ_0_MONO = prove
 (`!k (X:B group#(A->B->B)) (Y:W->C group#(A->C->C)) (res:W->B->C) L S S'.
        field k /\ module k X /\ FINITE(group_carrier(FST X)) /\
        S' SUBSET S /\
        (!v. v IN S
             ==> module k (Y v) /\ module_homomorphism k (X,Y v) (res v) /\
                 submodule k (Y v) (L v)) /\
        module_dimension k
          (subgroup_generated (FST X)
             {x | x IN group_carrier(FST X) /\
                  !v. v IN S' ==> res v x IN L v},SND X) = 0
        ==> module_dimension k
              (subgroup_generated (FST X)
                 {x | x IN group_carrier(FST X) /\
                      !v. v IN S ==> res v x IN L v},SND X) = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `X:B group#(A->B->B)`;
    `{x | x IN group_carrier(FST(X:B group#(A->B->B))) /\
          !v. v IN S ==> (res:W->B->C) v x IN L v}`;
    `{x | x IN group_carrier(FST(X:B group#(A->B->B))) /\
          !v. v IN S' ==> (res:W->B->C) v x IN L v}`]
   MODULE_DIMENSION_SUBMODULE_MONO) THEN
  ASM_REWRITE_TAC[LE] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBMODULE_SELMER_SET THEN
    EXISTS_TAC `Y:W->C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBMODULE_SELMER_SET THEN
    EXISTS_TAC `Y:W->C group#(A->C->C)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois groups unramified outside S and S', S SUBSET S'. Restriction   *)
(* to the numbers unramified outside S is a continuous epimorphism of the    *)
(* group of S' onto the group of S, and it does not change the restriction   *)
(* of an automorphism of the whole field                                     *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_TRANSITION).                             *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_TRANSITION = prove
 (`!(qb:A ring) S S'.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     S SUBSET S'
     ==> (!(g:A->A) x.
            (if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
              {},qb) (I:A->A) (S)
             then (if x IN maximal_unramified_outside (subfield_generated (qb:A
               ring) {},qb) (I:A->A) (S') then g x else x) else x) =
            (if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
              {},qb) (I:A->A) (S) then g x else x)) /\
         group_epimorphism (galois_group (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')))
           (I:A->A),galois_group (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (\f
           x. if x IN maximal_unramified_outside (subfield_generated (qb:A
           ring) {},qb) (I:A->A) (S) then f x else x) /\
         continuous_map (krull_topology (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')))
           (I:A->A),krull_topology (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (\f
           x. if x IN maximal_unramified_outside (subfield_generated (qb:A
           ring) {},qb) (I:A->A) (S) then f x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S:(A->bool)->bool`; `S':(A->bool)->bool`]
      MAXIMAL_UNRAMIFIED_OUTSIDE_MONO) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
    ASM_CASES_TAC `(x:A) IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S)` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[group_epimorphism] o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S':(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[group_epimorphism] o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`qb:A ring`; `S':(A->bool)->bool`; `galois_group
    (subfield_generated (qb:A ring) {},subfield_generated qb
    (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) (I:A->A)
    (S))) (I:A->A)`; `(\f x. if x IN maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then f x else x)`]
    GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[group_epimorphism] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `group_carrier(galois_group (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(\x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S') then g x else x)` THEN ASM_REWRITE_TAC[]
      THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1)] THEN
  REWRITE_TAC[krull_topology; CONTINUOUS_MAP_POINTWISE_TOPOLOGY;
              TOPSPACE_POINTWISE_TOPOLOGY] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN
  ASM_CASES_TAC `(x:A) IN maximal_unramified_outside (subfield_generated (qb:A
    ring) {},qb) (I:A->A) (S)` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL
     [`group_carrier(galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A))`; `{x:A}`; `\w:A. (z:A)`]
     OPEN_IN_POINTWISE_TOPOLOGY_AGREE) THEN
    REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2];
    ASM_CASES_TAC `x:A = z` THEN
    ASM_REWRITE_TAC[SET_RULE `{g:A->A | g IN s} = s`; EMPTY_GSPEC;
                    OPEN_IN_EMPTY] THEN
    W(fun (asl,w) -> MP_TAC(ISPEC (rand(rator w)) OPEN_IN_TOPSPACE)) THEN
    REWRITE_TAC[TOPSPACE_POINTWISE_TOPOLOGY]]);;

(* ------------------------------------------------------------------------- *)
(* A prime from a seed, for any module. Let c be a crossed homomorphism of   *)
(* the Galois group unramified outside S into M such that c and the action   *)
(* on M factor through a finite Galois level e, and let s be an automorphism *)
(* with c(s) outside (s - 1)M. Then there is a prime q outside any given     *)
(* finite set, with (q) not in S, such that c is not a coboundary on the     *)
(* decomposition group of any place over q: by the density theorem s is, on  *)
(* e, conjugate to a power of a Frobenius element at a place over such a q,  *)
(* a coboundary on that decomposition group would make c a coboundary at s   *)
(* (CROSSED_HOMOMORPHISM_COBOUNDARY_CONJUGATE), and the places over q are    *)
(* conjugate (CROSSED_HOMOMORPHISM_COBOUNDARY_DECOMPOSITION_TRANSPORT). This *)
(* is the argument of TAYLOR_WILES_PRIME_FROM_SEED of FLT/twprimesq.ml       *)
(* without the conditions of Taylor and Wiles on q.                          *)
(* ------------------------------------------------------------------------- *)

let GALOIS_COHOMOLOGY_1_PRIME_FROM_SEED = prove
 (`!(qb:A ring) S (R:C ring) (M:B group#(C->B->B)) (act:(A->A)->B->B)
    (c:(A->A)->B) e s t0.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE S /\ FINITE t0 /\
     group_module R (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) M act /\
     c IN crossed_homomorphisms (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) M act /\
     e IN finite_galois_subfields (subfield_generated qb {},qb) I /\
     (!g g'. g IN group_carrier(galois_group (subfield_generated (qb:A ring)
       {},qb) (I:A->A)) /\ g' IN group_carrier(galois_group (subfield_generated
       (qb:A ring) {},qb) (I:A->A)) /\
             (!x. x IN e ==> g x = g' x)
             ==> c((\x. if x IN maximal_unramified_outside (subfield_generated
               (qb:A ring) {},qb) (I:A->A) (S) then g x else x)) = c((\x. if x
               IN maximal_unramified_outside (subfield_generated (qb:A ring)
               {},qb) (I:A->A) (S) then g' x else x)) /\
                 !x. x IN group_carrier(FST M)
                     ==> act ((\x. if x IN maximal_unramified_outside
                       (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then
                       g x else x)) x = act ((\x. if x IN
                       maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S) then g' x else x)) x) /\
     s IN group_carrier(galois_group (subfield_generated (qb:A ring) {},qb)
       (I:A->A)) /\
     (!m. m IN group_carrier(FST M)
          ==> ~(c((\x. if x IN maximal_unramified_outside (subfield_generated
            (qb:A ring) {},qb) (I:A->A) (S) then s x else x)) = group_div (FST
            M) (act ((\x. if x IN maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then s x else
            x)) m) m))
     ==> ?q v0 m0.
           prime q /\ ~(q IN t0) /\ ~(ideal_generated (ring_of_integers
             (subfield_generated (qb:A ring) {})) {ring_of_num qb (q)} IN S) /\
           valuation_lies_over qb (v0,m0) q /\
           !v m mm. valuation_lies_over qb (v,m) q /\
                    mm IN group_carrier(FST M)
                    ==> ?d. d IN group_carrier(decomposition_group
                      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m)
                      INTER ring_carrier (ring_of_integers qb))) /\
                            ~(c((\x. if x IN maximal_unramified_outside
                              (subfield_generated (qb:A ring) {},qb) (I:A->A)
                              (S) then d x else x)) =
                              group_div (FST M) (act ((\x. if x IN
                                maximal_unramified_outside (subfield_generated
                                (qb:A ring) {},qb) (I:A->A) (S) then d x else
                                x)) mm) mm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  ABBREV_TAC `GQ = galois_group (subfield_generated (qb:A ring) {},qb)
    (I:A->A)` THEN
  ABBREV_TAC `actq = \g:A->A. (act:(A->A)->B->B) ((\x. if x IN
    maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) (I:A->A)
    (S) then g x else x))` THEN
  ABBREV_TAC
   `cq = RESTRICTION (group_carrier (GQ:(A->A)group))
          (\g:A->A. (c:(A->A)->B) ((\x. if x IN maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then g x else
            x)))` THEN
  SUBGOAL_THEN
   `group_module R (GQ:(A->A)group) (M:B group#(C->B->B))
      (actq:(A->A)->B->B) /\
    (cq:(A->A)->B) IN crossed_homomorphisms GQ M actq`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["actq"; "cq"] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`R:C ring`; `galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)`; `GQ:(A->A)group`;
                     `M:B group#(C->B->B)`; `act:(A->A)->B->B`; `(\f x. if x IN
                       maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S) then f x else x)`]
        GROUP_MODULE_PULLBACK) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`galois_group (subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)`;
        `GQ:(A->A)group`;
                     `M:B group#(C->B->B)`; `act:(A->A)->B->B`; `(\f x. if x IN
                       maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S) then f x else x)`;
                     `c:(A->A)->B`]
        CROSSED_HOMOMORPHISMS_PULLBACK) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (GQ:(A->A)group)
        ==> (cq:(A->A)->B) g = c((\x. if x IN maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then g x else x))
          /\
            !x. (actq:(A->A)->B->B) g x = act ((\x. if x IN
              maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
              (I:A->A) (S) then g x else x)) x`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["actq"; "cq"] THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`; `s:A->A`;
   `t0 UNION {t | prime t /\ ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb (t)} IN
     (S:(A->bool)->bool)}`]
   FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN
    MATCH_MP_TAC FINITE_PRIMES_IDEAL_GENERATED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; LEFT_IMP_EXISTS_THM;
              TAUT `~(a \/ b) <=> ~a /\ ~b`] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `v0:A->bool`; `m0:A->bool`; `f:A->A`;
                       `c0:A->A`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `v0:A->bool`; `m0:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `mm:B`] THEN STRIP_TAC THEN
  REWRITE_TAC[MESON[] `(?d:Z. P d /\ ~Q d) <=> ~(!d. P d ==> Q d)`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `R:C ring`;
                 `M:B group#(C->B->B)`; `act:(A->A)->B->B`; `c:(A->A)->B`;
                 `q:num`; `v:A->bool`; `m:A->bool`; `v0:A->bool`;
                 `m0:A->bool`; `mm:B`]
    CROSSED_HOMOMORPHISM_COBOUNDARY_DECOMPOSITION_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm':B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cob"))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v0:A->bool`; `m0:A->bool`; `q:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier GQ /\
    group_pow GQ (f:A->A) j IN group_carrier(decomposition_group
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m0) INTER ring_carrier
      (ring_of_integers qb)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
        is_const t && fst(dest_const t) = "decomposition_group"))
        (concl th) && not(is_forall(concl th)))) THEN
      EXPAND_TAC "GQ" THEN SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      MP_TAC(ISPECL [`decomposition_group (subfield_generated (qb:A ring)
        {},qb) (I:A->A) ((m0) INTER ring_carrier (ring_of_integers qb))`;
        `f:A->A`; `j:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "GQ" THEN
      REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow GQ (f:A->A) j IN group_carrier GQ /\
    group_inv GQ (c0:A->A) IN group_carrier GQ /\
    group_inv GQ (group_inv GQ (c0:A->A)) IN group_carrier GQ /\
    group_conjugation GQ (c0:A->A) (group_pow GQ f j) IN group_carrier GQ`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV; GROUP_POW];
    ALL_TAC] THEN
  ABBREV_TAC `X = group_pow GQ (f:A->A) j` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `actq:(A->A)->B->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> rand(concl th) =
      `crossed_homomorphisms GQ (M:B group#(C->B->B))
         (actq:(A->A)->B->B)`)) THEN
  SUBGOAL_THEN
   `(actq:(A->A)->B->B) (group_inv GQ (group_inv GQ (c0:A->A)))
      (group_mul (FST(M:B group#(C->B->B))) mm'
                 ((cq:(A->A)->B) (group_inv GQ c0))) IN
    group_carrier(FST M)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ABBREV_TAC
   `m2 = (actq:(A->A)->B->B) (group_inv GQ (group_inv GQ (c0:A->A)))
           (group_mul (FST(M:B group#(C->B->B))) mm'
                      ((cq:(A->A)->B) (group_inv GQ c0)))` THEN
  MP_TAC(ISPECL [`R:C ring`; `GQ:(A->A)group`; `M:B group#(C->B->B)`;
                 `actq:(A->A)->B->B`; `cq:(A->A)->B`;
                 `group_inv GQ (c0:A->A)`;
                 `group_conjugation GQ (c0:A->A) X`; `mm':B`]
    CROSSED_HOMOMORPHISM_COBOUNDARY_CONJUGATE) THEN
  SUBGOAL_THEN
   `group_mul GQ
     (group_mul GQ (group_inv GQ (c0:A->A)) (group_conjugation GQ c0 X))
     (group_inv GQ (group_inv GQ c0)) = X`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_conjugation] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G (a:Z) b.
        a IN group_carrier G /\ b IN group_carrier G
        ==> group_mul G
             (group_mul G (group_inv G a)
                (group_mul G a (group_mul G b (group_inv G a))))
             (group_inv G (group_inv G a)) = b`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[] THEN REMOVE_THEN "cob" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m2:B` o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && is_neg(rand b)))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`s:A->A`; `group_conjugation GQ (c0:A->A) X`] o
   check (fun th -> can (find_term ((=) `e:A->bool`)) (concl th) &&
                    length(fst(strip_forall(concl th))) = 2)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (MP_TAC o SPEC `m2:B`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many primes that kill H^1 of the Galois group unramified outside *)
(* S, for any finite module M. If every continuous crossed homomorphism that *)
(* is not principal fails to be a coboundary on the decomposition groups of  *)
(* some prime of P outside any given finite set, there is a finite subset Q  *)
(* of P with as many elements as the dimension of H^1 such that a crossed    *)
(* homomorphism that is a coboundary on one decomposition group over each    *)
(* prime of Q is principal                                                   *)
(* (GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL_CHOICE). The classes that are        *)
(* coboundaries on the decomposition groups over q form a submodule          *)
(* (SUBMODULE_GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL of FLT/twprimesq.ml).      *)
(* ------------------------------------------------------------------------- *)

let GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL_CHOICE = prove
 (`!(qb:A ring) S (k:K ring) (M:B group#(K->B->B)) (act:(A->A)->B->B)
    p P t.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE S /\
     (?z. z IN ring_carrier qb /\ ring_order qb z = p) /\
     field k /\ ring_char k = p /\ prime p /\
     discrete_group_module k (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (krull_topology
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) M act /\
     FINITE(group_carrier(FST M)) /\
     (!q. q IN P ==> prime q) /\
     (!c t. c IN continuous_crossed_homomorphisms (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) (krull_topology (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) M act /\
            ~(c IN principal_crossed_homomorphisms (galois_group
              (subfield_generated (qb:A ring) {},subfield_generated qb
              (maximal_unramified_outside (subfield_generated (qb:A ring)
              {},qb) (I:A->A) (S))) (I:A->A)) M act) /\
            FINITE t
            ==> ?q. q IN P /\ ~(q IN t) /\
                    !v m mm. valuation_lies_over qb (v,m) q /\
                             mm IN group_carrier(FST M)
                             ==> ?d. d IN group_carrier(decomposition_group
                               (subfield_generated (qb:A ring) {},qb) (I:A->A)
                               ((m) INTER ring_carrier (ring_of_integers qb)))
                               /\
                                     ~(c((\x. if x IN
                                       maximal_unramified_outside
                                       (subfield_generated (qb:A ring) {},qb)
                                       (I:A->A) (S) then d x else x)) =
                                       group_div (FST M)
                                         (act ((\x. if x IN
                                           maximal_unramified_outside
                                           (subfield_generated (qb:A ring)
                                           {},qb) (I:A->A) (S) then d x else
                                           x)) mm) mm)) /\
     FINITE t
     ==> ?Q. FINITE Q /\ Q SUBSET P /\ DISJOINT Q t /\
             CARD Q =
             module_dimension k (group_continuous_cohomology (galois_group
               (subfield_generated (qb:A ring) {},subfield_generated qb
               (maximal_unramified_outside (subfield_generated (qb:A ring)
               {},qb) (I:A->A) (S))) (I:A->A)) (krull_topology
               (subfield_generated (qb:A ring) {},subfield_generated qb
               (maximal_unramified_outside (subfield_generated (qb:A ring)
               {},qb) (I:A->A) (S))) (I:A->A)) (M) (act) 1) /\
             !c. c IN continuous_crossed_homomorphisms
                       (galois_group (subfield_generated (qb:A ring)
                         {},subfield_generated qb (maximal_unramified_outside
                         (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)))
                         (I:A->A)) (krull_topology (subfield_generated (qb:A
                         ring) {},subfield_generated qb
                         (maximal_unramified_outside (subfield_generated (qb:A
                         ring) {},qb) (I:A->A) (S))) (I:A->A)) M act /\
                 (!q. q IN Q
                      ==> ?v m mm.
                            valuation_lies_over qb (v,m) q /\
                            mm IN group_carrier(FST M) /\
                            !d. d IN group_carrier(decomposition_group
                              (subfield_generated (qb:A ring) {},qb) (I:A->A)
                              ((m) INTER ring_carrier (ring_of_integers qb)))
                                ==> c((\x. if x IN maximal_unramified_outside
                                  (subfield_generated (qb:A ring) {},qb)
                                  (I:A->A) (S) then d x else x)) =
                                    group_div (FST M)
                                      (act ((\x. if x IN
                                        maximal_unramified_outside
                                        (subfield_generated (qb:A ring) {},qb)
                                        (I:A->A) (S) then d x else x)) mm) mm)
                 ==> c IN principal_crossed_homomorphisms (galois_group
                   (subfield_generated (qb:A ring) {},subfield_generated qb
                   (maximal_unramified_outside (subfield_generated (qb:A ring)
                   {},qb) (I:A->A) (S))) (I:A->A)) M act`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `profinite_group (galois_group (subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (krull_topology
    (subfield_generated (qb:A ring) {},subfield_generated qb
    (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) (I:A->A)
    (S))) (I:A->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)`; `krull_topology
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) (S))) (I:A->A)`; `M:B group#(K->B->B)`;
    `act:(A->A)->B->B`;
    `\(q:num) (c:(A->A)->B).
        !v m. valuation_lies_over (qb:A ring) (v,m) q
              ==> ?mm. mm IN group_carrier(FST(M:B group#(K->B->B))) /\
                       !d. d IN group_carrier(decomposition_group
                         (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m)
                         INTER ring_carrier (ring_of_integers qb)))
                           ==> c((\x. if x IN maximal_unramified_outside
                             (subfield_generated (qb:A ring) {},qb) (I:A->A)
                             (S) then d x else x)) =
                               group_div (FST M)
                                 ((act:(A->A)->B->B) ((\x. if x IN
                                   maximal_unramified_outside
                                   (subfield_generated (qb:A ring) {},qb)
                                   (I:A->A) (S) then d x else x)) mm) mm`;
    `P:num->bool`; `t:num->bool`]
   GROUP_CONTINUOUS_COHOMOLOGY_1_CHOICE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_1 THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBMODULE_GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:(A->A)->B`; `t':num->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:(A->A)->B`; `t':num->bool`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 2)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`qb:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `valuation_lies_over (qb:A ring) (v0,m0) q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`v0:A->bool`; `m0:A->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v0:A->bool`; `m0:A->bool`; `mm:B`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:num->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:(A->A)->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "decomposition_group")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
   (X_CHOOSE_THEN `mm:B` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC CROSSED_HOMOMORPHISM_COBOUNDARY_DECOMPOSITION_TRANSPORT THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `q:num`; `v:A->bool`; `m:A->bool`; `v':A->bool`;
    `mm:B`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `(c:(A->A)->B) IN continuous_crossed_homomorphisms
        (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
          (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
          (I:A->A) (S))) (I:A->A)) (krull_topology (subfield_generated (qb:A
          ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (M:B
          group#(K->B->B)) act` THEN
    SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Pull-back between two levels S SUBSET S'. A continuous crossed            *)
(* homomorphism c0 of the group unramified outside S gives the continuous    *)
(* crossed homomorphism c1 = c0 o restriction of the group unramified        *)
(* outside S' (for an action that agrees with the action through S), and c0  *)
(* is principal if c1 is                                                     *)
(* (CONTINUOUS_CROSSED_HOMOMORPHISM_PULLBACK_UNRAMIFIED_OUTSIDE). The other  *)
(* direction is CONTINUOUS_CROSSED_HOMOMORPHISM_INFLATION_UNRAMIFIED_OUTSIDE *)
(* of FLT/twprimesq.ml.                                                      *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_CROSSED_HOMOMORPHISM_PULLBACK_UNRAMIFIED_OUTSIDE = prove
 (`!(qb:A ring) S S' (R:C ring) (M:B group#(C->B->B)) (act:(A->A)->B->B)
    (act':(A->A)->B->B) (c0:(A->A)->B).
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     S SUBSET S' /\
     discrete_group_module R (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (krull_topology
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) M act /\
     discrete_group_module R (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A)) (krull_topology
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S'))) (I:A->A)) M act' /\
     (!g x. g IN group_carrier(galois_group (subfield_generated (qb:A ring)
       {},qb) (I:A->A)) /\ x IN group_carrier(FST M)
            ==> act' ((\x. if x IN maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (S') then g x
              else x)) x = act ((\x. if x IN maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then g x else
              x)) x) /\
     c0 IN continuous_crossed_homomorphisms (galois_group (subfield_generated
       (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
       (krull_topology (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) M act
     ==> ?c1. c1 IN continuous_crossed_homomorphisms
                     (galois_group (subfield_generated (qb:A ring)
                       {},subfield_generated qb (maximal_unramified_outside
                       (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')))
                       (I:A->A)) (krull_topology (subfield_generated (qb:A
                       ring) {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S'))) (I:A->A)) M act' /\
              (!g. g IN group_carrier(galois_group (subfield_generated (qb:A
                ring) {},qb) (I:A->A))
                   ==> c1((\x. if x IN maximal_unramified_outside
                     (subfield_generated (qb:A ring) {},qb) (I:A->A) (S') then
                     g x else x)) = c0((\x. if x IN maximal_unramified_outside
                     (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then g
                     x else x))) /\
              (c1 IN principal_crossed_homomorphisms (galois_group
                (subfield_generated (qb:A ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) (I:A->A) (S'))) (I:A->A)) M act'
               ==> c0 IN principal_crossed_homomorphisms (galois_group
                 (subfield_generated (qb:A ring) {},subfield_generated qb
                 (maximal_unramified_outside (subfield_generated (qb:A ring)
                 {},qb) (I:A->A) (S))) (I:A->A)) M act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `S':(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_TRANSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `profinite_group (galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (krull_topology
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) (S))) (I:A->A)) /\
    profinite_group (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A)) (krull_topology
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) (S'))) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier(galois_group (subfield_generated (qb:A ring) {},qb)
     (I:A->A))
         ==> (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
           ring) {},qb) (I:A->A) (S) then g x else x) IN
           group_carrier(galois_group (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) /\
             (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
               ring) {},qb) (I:A->A) (S') then g x else x) IN
               group_carrier(galois_group (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')))
               (I:A->A))) /\
    (!h. h IN group_carrier(galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
         ==> ?g. g IN group_carrier(galois_group (subfield_generated (qb:A
           ring) {},qb) (I:A->A)) /\ (\x. if x IN maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then g x else x)
           = h) /\
    (!h. h IN group_carrier(galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A))
         ==> ?g. g IN group_carrier(galois_group (subfield_generated (qb:A
           ring) {},qb) (I:A->A)) /\ (\x. if x IN maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S') then g x else
           x) = h)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S:(A->bool)->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S':(A->bool)->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
    ASM_REWRITE_TAC[group_epimorphism; group_homomorphism] THEN
    REWRITE_TAC[EXTENSION; SUBSET; IN_IMAGE; FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c1 = RESTRICTION (group_carrier(galois_group (subfield_generated (qb:A
     ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A)))
           (\h:A->A. (c0:(A->A)->B) ((\x. if x IN maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then h x else
             x)))` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group (subfield_generated (qb:A ring) {},qb)
     (I:A->A))
        ==> (c1:(A->A)->B)((\x. if x IN maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (S') then g x else
          x)) = c0((\x. if x IN maximal_unramified_outside (subfield_generated
          (qb:A ring) {},qb) (I:A->A) (S) then g x else x))`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN EXPAND_TAC "c1" THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    USE_THEN "tr" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  EXISTS_TAC `c1:(A->A)->B` THEN
  MP_TAC(ISPECL
   [`R:C ring`; `galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)`; `krull_topology
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) (S))) (I:A->A)`; `galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A)`; `krull_topology
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) (S'))) (I:A->A)`;
    `M:B group#(C->B->B)`; `act:(A->A)->B->B`; `act':(A->A)->B->B`;
    `(\f x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
      {},qb) (I:A->A) (S) then f x else x)`; `c0:(A->A)->B`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS) THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_IMP_HOMOMORPHISM] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`h:A->A`; `x:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:A->A` o check (fun th ->
      is_forall(concl th) &&
      free_in `S':(A->bool)->bool` (lhand(snd(dest_forall(concl th)))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    USE_THEN "tr" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(c0:(A->A)->B) IN
    crossed_homomorphisms (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (M:B group#(C->B->B)) act /\
    (c1:(A->A)->B) IN crossed_homomorphisms (galois_group (subfield_generated
      (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A)) M act'`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [continuous_crossed_homomorphisms; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_PRINCIPAL_CROSSED_HOMOMORPHISMS_POINTWISE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:A->A` o check (fun th ->
    is_forall(concl th) &&
    is_exists(rand(snd(dest_forall(concl th)))) &&
    not(free_in `S':(A->bool)->bool`
          (lhand(snd(dest_forall(concl th))))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  REMOVE_THEN "val" (fun th -> ASM_SIMP_TAC[GSYM th]));;

(* ------------------------------------------------------------------------- *)
(* The adjoint module ad0 = trace_zero_module k (free_module k {i | i < 2})  *)
(* of a representation r into GL_2(k): the action of g by conjugation with   *)
(* r g is the action of the matrix r g (TRACE_ZERO_ACTION_GENERAL_LINEAR).   *)
(* So for a Galois representation that factors through the group unramified *)
(* outside S the action over that group depends on r g only                  *)
(* (TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE), and a representation that factors *)
(* through S factors through every larger set                                *)
(* (GALOIS_REP_FACTOR_UNRAMIFIED_OUTSIDE_MONO).                              *)
(* ------------------------------------------------------------------------- *)

let TRACE_ZERO_ACTION_GENERAL_LINEAR = prove
 (`!(k:K ring) (G:H group) (r:H->K^2^2) g.
        group_homomorphism (G,general_linear_group k) r /\
        g IN group_carrier G
        ==> hom_module_action G (free_module k {i:num | i < 2})
              (matrix_action k r) (matrix_action k r) g =
            hom_module_action (general_linear_group (k:K ring)) (free_module k
              {i:num | i < 2}) (matrix_action k (\h:K^2^2. h)) (matrix_action k
              (\h:K^2^2. h)) (r g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:H` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; hom_module_action; matrix_action] THEN
  ASM_REWRITE_TAC[]);;

let GALOIS_REP_FACTOR_UNRAMIFIED_OUTSIDE_MONO = prove
 (`!(qb:A ring) (r:(A->A)->Z) S S'.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     S SUBSET S' /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S) then g x else x)))
     ==> !g. r g = r ((\x. if x IN maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) (I:A->A) (S') then g x else x))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [th]) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `S':(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]));;

let TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S g.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     group_homomorphism (galois_group (subfield_generated (qb:A ring) {},qb)
       (I:A->A),general_linear_group k) r /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S) then g x else x))) /\
     g IN group_carrier(galois_group (subfield_generated (qb:A ring) {},qb)
       (I:A->A))
     ==> group_homomorphism (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A),general_linear_group k) r /\
         (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
           ring) {},qb) (I:A->A) (S) then g x else x) IN
           group_carrier(galois_group (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) /\
         hom_module_action (galois_group (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
           (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
           (r:(A->A)->K^2^2)) (matrix_action k r) ((\x. if x IN
           maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
           (I:A->A) (S) then g x else x)) = hom_module_action
           (general_linear_group (k:K ring)) (free_module k {i:num | i < 2})
           (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h:K^2^2. h)) (r
           g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (is_forall o concl)) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `S:(A->bool)->bool`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)`; `r:(A->A)->K^2^2`; `(\x. if
      x IN maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) (S) then g x else x)`]
      TRACE_ZERO_ACTION_GENERAL_LINEAR) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The seed for the adjoint module. If p^2 does not divide the order of the  *)
(* image of r, a crossed homomorphism c of the Galois group unramified       *)
(* outside S into ad0 that is not principal has an automorphism s with c(s)  *)
(* outside (s - 1)ad0: the pull-back of c to the whole Galois group descends *)
(* to the image of r where it vanishes on the kernel of r, and has a value   *)
(* different from 0 = (s - 1)ad0 at an element of the kernel otherwise       *)
(* (CROSSED_HOMOMORPHISM_SEED_EPIMORPHISM).                                  *)
(* ------------------------------------------------------------------------- *)

let TRACE_ZERO_COHOMOLOGY_1_SEED = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S p c.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     prime p /\ ~(p = 2) /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S) then g x else x))) /\
     residual_galois_rep (subfield_generated qb {},qb) I k r /\
     ~(p EXP 2 divides
       CARD(IMAGE (matrix_action k r) (group_carrier(galois_group
         (subfield_generated (qb:A ring) {},qb) (I:A->A))))) /\
     group_module k (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (trace_zero_module (k:K
       ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
       (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) /\
     c IN crossed_homomorphisms (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (trace_zero_module (k:K
       ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
       (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) /\
     ~(c IN principal_crossed_homomorphisms (galois_group (subfield_generated
       (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
       (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
       (hom_module_action (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (free_module (k:K ring)
       {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
       r)))
     ==> ?s. s IN group_carrier(galois_group (subfield_generated (qb:A ring)
       {},qb) (I:A->A)) /\
             !m. m IN group_carrier(FST(trace_zero_module (k:K ring)
               (free_module k {i:num | i < 2})))
                 ==> ~(c((\x. if x IN maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then s x
                   else x)) =
                       group_div (FST(trace_zero_module (k:K ring) (free_module
                         k {i:num | i < 2}))) (hom_module_action (galois_group
                         (subfield_generated (qb:A ring) {},subfield_generated
                         qb (maximal_unramified_outside (subfield_generated
                         (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                         (free_module (k:K ring) {i:num | i < 2})
                         (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
                         r) ((\x. if x IN maximal_unramified_outside
                         (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)
                         then s x else x)) m) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1)] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[residual_galois_rep] o check (fun th -> can (find_term
      (fun t -> is_const t && fst(dest_const t) = "residual_galois_rep"))
      (concl th))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group (subfield_generated (qb:A ring) {},qb)
     (I:A->A))
        ==> group_homomorphism (galois_group (subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)))
          (I:A->A),general_linear_group k)
              (r:(A->A)->K^2^2) /\
            (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
              ring) {},qb) (I:A->A) (S) then g x else x) IN
              group_carrier(galois_group (subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
              /\
            hom_module_action (galois_group (subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
              (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
              (r:(A->A)->K^2^2)) (matrix_action k r) ((\x. if x IN
              maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
              (I:A->A) (S) then g x else x)) = hom_module_action
              (general_linear_group (k:K ring)) (free_module k {i:num | i < 2})
              (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h:K^2^2. h))
              (r g)`
  (LABEL_TAC "act") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    is_eq(snd(dest_forall(concl th))))) THEN
  ABBREV_TAC `GQ = galois_group (subfield_generated (qb:A ring) {},qb)
    (I:A->A)` THEN
  ABBREV_TAC
   `Gam = subgroup_generated (general_linear_group (k:K ring))
            (IMAGE (r:(A->A)->K^2^2) (group_carrier (GQ:(A->A)group)))` THEN
  SUBGOAL_THEN
   `group_carrier (Gam:(K^2^2)group) =
    IMAGE (r:(A->A)->K^2^2) (group_carrier (GQ:(A->A)group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Gam" THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `GQ:(A->A)group` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_epimorphism (GQ:(A->A)group,Gam:(K^2^2)group)
                      (r:(A->A)->K^2^2)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_epimorphism] THEN EXPAND_TAC "Gam" THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier (Gam:(K^2^2)group)) /\
    ~(p EXP 2 divides CARD(group_carrier (Gam:(K^2^2)group)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(general_linear_group k:(K^2^2)group)` THEN
      ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP] THEN
      ASM_SMT_TAC[group_homomorphism];
      MP_TAC(ISPECL [`GQ:(A->A)group`; `k:K ring`; `r:(A->A)->K^2^2`]
        CARD_IMAGE_MATRIX_ACTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2]; ALL_TAC] THEN
  SUBGOAL_THEN `group_module k (Gam:(K^2^2)group) (trace_zero_module (k:K ring)
    (free_module k {i:num | i < 2})) (hom_module_action (general_linear_group
    (k:K ring)) (free_module k {i:num | i < 2}) (matrix_action k (\h:K^2^2. h))
    (matrix_action k (\h:K^2^2. h)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `Gam:(K^2^2)group`; `free_module (k:K ring)
     {i:num | i < 2}`;
                   `matrix_action (k:K ring) (\h:K^2^2. h)`]
      GROUP_MODULE_TRACE_ZERO_MODULE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE;
                   MODULE_DIMENSION_FREE_MODULE; FINITE_NUMSEG_LT;
                   CARD_NUMSEG_LT; FIELD_NONTRIVIAL] THEN
      MP_TAC(ISPECL [`k:K ring`; `Gam:(K^2^2)group`; `(\h:K^2^2. h)`]
        GROUP_MODULE_MATRIX_ACTION) THEN
      REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXPAND_TAC "Gam" THEN REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
      EXPAND_TAC "Gam" THEN
      REWRITE_TAC[HOM_MODULE_ACTION_SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  ABBREV_TAC `actq = \g:A->A. hom_module_action (galois_group
    (subfield_generated (qb:A ring) {},subfield_generated qb
    (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) (I:A->A)
    (S))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
    (r:(A->A)->K^2^2)) (matrix_action k r) ((\x. if x IN
    maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) (I:A->A)
    (S) then g x else x))` THEN
  MP_TAC(ISPECL [`qb:A ring`; `S:(A->bool)->bool`; `k:K ring`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
                 `hom_module_action (galois_group (subfield_generated (qb:A
                   ring) {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)))
                   (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                   (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)`;
                   `actq:(A->A)->((num->K)->num->K)->(num->K)->num->K`;
                 `c:(A->A)->(num->K)->num->K`]
    CROSSED_HOMOMORPHISM_UNRAMIFIED_OUTSIDE_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "actq" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `GQ:(A->A)group`)) THEN
  ABBREV_TAC
   `cq = RESTRICTION (group_carrier (GQ:(A->A)group))
          (\g:A->A. (c:(A->A)->(num->K)->num->K) ((\x. if x IN
            maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
            (I:A->A) (S) then g x else x)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module k (GQ:(A->A)group) (trace_zero_module (k:K ring) (free_module
     k {i:num | i < 2}))
      (actq:(A->A)->((num->K)->num->K)->(num->K)->num->K)`
  ASSUME_TAC THENL
   [EXPAND_TAC "actq" THEN
    MP_TAC(ISPECL [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)`; `GQ:(A->A)group`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
                   `hom_module_action (galois_group (subfield_generated (qb:A
                     ring) {},subfield_generated qb (maximal_unramified_outside
                     (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)))
                     (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)`;
                     `(\f x. if x IN maximal_unramified_outside
                     (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then f
                     x else x)`] GROUP_MODULE_PULLBACK) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `GQ:(A->A)group`; `Gam:(K^2^2)group`; `trace_zero_module (k:K
     ring) (free_module k {i:num | i < 2})`;
    `actq:(A->A)->((num->K)->num->K)->(num->K)->num->K`; `hom_module_action
      (general_linear_group (k:K ring)) (free_module k {i:num | i < 2})
      (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h:K^2^2. h))`;
    `r:(A->A)->K^2^2`; `cq:(A->A)->(num->K)->num->K`; `p:num`]
   CROSSED_HOMOMORPHISM_SEED_EPIMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g:A->A`; `x:(num->K)->num->K`] THEN
      STRIP_TAC THEN EXPAND_TAC "actq" THEN
      USE_THEN "act" (MP_TAC o SPEC `g:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:A->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:(num->K)->num->K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:(num->K)->num->K`) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["cq"; "actq"] THEN ASM_REWRITE_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary primes for the adjoint module. ad0 is finite                *)
(* (FINITE_TRACE_ZERO_MODULE_2). If p^2 does not divide the order of the     *)
(* image of r, there is a finite set A of primes outside S such that a       *)
(* continuous crossed homomorphism of the Galois group unramified outside S  *)
(* into ad0 that is a coboundary on one decomposition group over each prime  *)
(* of A is principal (TRACE_ZERO_COHOMOLOGY_1_AUXILIARY_PRIMES): by the      *)
(* seed, the prime from a seed and the choice of finitely many primes.       *)
(* ------------------------------------------------------------------------- *)

let FINITE_TRACE_ZERO_MODULE_2 = prove
 (`!k:K ring.
        field k /\ FINITE(ring_carrier k)
        ==> FINITE(group_carrier(FST(trace_zero_module (k:K ring) (free_module
          k {i:num | i < 2}))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[trace_zero_module] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `group_carrier(FST(hom_module (k:K ring)
    (free_module k {i:num | i < 2},free_module k {i:num | i < 2})))` THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  MATCH_MP_TAC FINITE_HOM_MODULE THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE; FINITE_NUMSEG_LT]);;

let TRACE_ZERO_COHOMOLOGY_1_AUXILIARY_PRIMES = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S p.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     (?z. z IN ring_carrier qb /\ ring_order qb z = p) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     prime p /\ ~(p = 2) /\
     FINITE S /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S) then g x else x))) /\
     residual_galois_rep (subfield_generated qb {},qb) I k r /\
     ~(p EXP 2 divides
       CARD(IMAGE (matrix_action k r) (group_carrier(galois_group
         (subfield_generated (qb:A ring) {},qb) (I:A->A))))) /\
     discrete_group_module k (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (krull_topology
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) (trace_zero_module (k:K ring) (free_module k
       {i:num | i < 2})) (hom_module_action (galois_group (subfield_generated
       (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
       (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
       (r:(A->A)->K^2^2)) (matrix_action k r))
     ==> ?A. FINITE A /\
             (!a. a IN A ==> prime a /\ ~(ideal_generated (ring_of_integers
               (subfield_generated (qb:A ring) {})) {ring_of_num qb (a)} IN S))
               /\
             !c. c IN continuous_crossed_homomorphisms
                       (galois_group (subfield_generated (qb:A ring)
                         {},subfield_generated qb (maximal_unramified_outside
                         (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)))
                         (I:A->A)) (krull_topology (subfield_generated (qb:A
                         ring) {},subfield_generated qb
                         (maximal_unramified_outside (subfield_generated (qb:A
                         ring) {},qb) (I:A->A) (S))) (I:A->A))
                         (trace_zero_module (k:K ring) (free_module k {i:num |
                         i < 2})) (hom_module_action (galois_group
                         (subfield_generated (qb:A ring) {},subfield_generated
                         qb (maximal_unramified_outside (subfield_generated
                         (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                         (free_module (k:K ring) {i:num | i < 2})
                         (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
                         r)) /\
                 (!a. a IN A
                      ==> ?v m mm.
                            valuation_lies_over qb (v,m) a /\
                            mm IN group_carrier(FST(trace_zero_module (k:K
                              ring) (free_module k {i:num | i < 2}))) /\
                            !d. d IN group_carrier(decomposition_group
                              (subfield_generated (qb:A ring) {},qb) (I:A->A)
                              ((m) INTER ring_carrier (ring_of_integers qb)))
                                ==> c((\x. if x IN maximal_unramified_outside
                                  (subfield_generated (qb:A ring) {},qb)
                                  (I:A->A) (S) then d x else x)) =
                                    group_div (FST(trace_zero_module (k:K ring)
                                      (free_module k {i:num | i < 2})))
                                      (hom_module_action (galois_group
                                        (subfield_generated (qb:A ring)
                                        {},subfield_generated qb
                                        (maximal_unramified_outside
                                        (subfield_generated (qb:A ring) {},qb)
                                        (I:A->A) (S))) (I:A->A)) (free_module
                                        (k:K ring) {i:num | i < 2})
                                        (matrix_action k (r:(A->A)->K^2^2))
                                        (matrix_action k r) ((\x. if x IN
                                        maximal_unramified_outside
                                        (subfield_generated (qb:A ring) {},qb)
                                        (I:A->A) (S) then d x else x)) mm) mm)
                 ==> c IN principal_crossed_homomorphisms
                           (galois_group (subfield_generated (qb:A ring)
                             {},subfield_generated qb
                             (maximal_unramified_outside (subfield_generated
                             (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                             (trace_zero_module (k:K ring) (free_module k
                             {i:num | i < 2})) (hom_module_action (galois_group
                             (subfield_generated (qb:A ring)
                             {},subfield_generated qb
                             (maximal_unramified_outside (subfield_generated
                             (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                             (free_module (k:K ring) {i:num | i < 2})
                             (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
                             k r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[residual_galois_rep] o check (fun th -> can (find_term
      (fun t -> is_const t && fst(dest_const t) = "residual_galois_rep"))
      (concl th))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `S:(A->bool)->bool`; `k:K ring`; `trace_zero_module (k:K ring)
     (free_module k {i:num | i < 2})`; `hom_module_action (galois_group
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) (S))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)`;
    `p:num`; `{q | prime q /\ ~(ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb (q)} IN
      (S:(A->bool)->bool))}`;
    `{}:num->bool`]
   GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL_CHOICE) THEN
  REWRITE_TAC[IN_ELIM_THM; FINITE_EMPTY; SUBSET] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC FINITE_TRACE_ZERO_MODULE_2 THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:(A->A)->(num->K)->num->K`; `t:num->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:(A->A)->(num->K)->num->K) IN
      crossed_homomorphisms (galois_group (subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action (galois_group (subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
        (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(c:(A->A)->(num->K)->num->K) IN continuous_crossed_homomorphisms
          (galois_group (subfield_generated (qb:A ring) {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated (qb:A ring)
            {},qb) (I:A->A) (S))) (I:A->A)) (krull_topology (subfield_generated
            (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
            (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
            (hom_module_action (galois_group (subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
            (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
            (r:(A->A)->K^2^2)) (matrix_action k r))` THEN
      SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `S:(A->bool)->bool`;
      `p:num`; `c:(A->A)->(num->K)->num->K`]
     TRACE_ZERO_COHOMOLOGY_1_SEED) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `S:(A->bool)->bool`;
      `k:K ring`; `trace_zero_module (k:K ring) (free_module k {i:num | i <
        2})`; `hom_module_action (galois_group (subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
        (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)`; `c:(A->A)->(num->K)->num->K`;
      `{}:A->bool`]
     GALOIS_REP_CONTINUOUS_CROSSED_FINITE_LEVEL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM(fun th ->
        ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_module] th)));
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `S:(A->bool)->bool`; `k:K ring`; `trace_zero_module (k:K
       ring) (free_module k {i:num | i < 2})`; `hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
       (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)`;
      `c:(A->A)->(num->K)->num->K`; `e:A->bool`; `s:A->A`; `t:num->bool`]
     GALOIS_COHOMOLOGY_1_PRIME_FROM_SEED) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY X_GEN_TAC [`g:A->A`; `g':A->A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:A->A`; `g':A->A`] o
        check (fun th -> can (find_term ((=) `e:A->bool`)) (concl th) &&
                         length(fst(strip_forall(concl th))) = 2)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `S:(A->bool)->bool`;
        `g:A->A`] TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE) THEN
      MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `S:(A->bool)->bool`;
        `g':A->A`] TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE) THEN
      REPEAT(ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2)]) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `(r:(A->A)->K^2^2) g`)) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
      STRIP_ASSUME_TAC)) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:num->bool` THEN
  REWRITE_TAC[DISJOINT; INTER_EMPTY] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Taylor-Wiles primes for the dual of ad0 with the cyclotomic twist, in *)
(* the form that the comparison of two levels reads: under the hypotheses of *)
(* TAYLOR_WILES_PRIMES_DUAL_SELMER_Q of FLT/twprimesq.ml there is a set      *)
(* Q of Taylor-Wiles primes, as many as the dimension of H^1 of the group    *)
(* unramified outside S, such that a continuous crossed homomorphism that is *)
(* a coboundary on one decomposition group over each prime of Q is principal *)
(* (TAYLOR_WILES_PRIMES_LOCALLY_TRIVIAL_Q): from                             *)
(* TAYLOR_WILES_PRIME_NOT_LOCALLY_TRIVIAL by the choice of finitely many     *)
(* primes.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TAYLOR_WILES_PRIMES_LOCALLY_TRIVIAL_Q = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S p n t0.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     (!m. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP m) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     prime p /\ ~(p = 2) /\
     FINITE S /\
     ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
       {ring_of_num qb (p)} IN S /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S) then g x else x))) /\
     residual_galois_rep (subfield_generated qb {},qb) I k r /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I
       k r /\
     (!g. g IN group_carrier(galois_group (subfield_generated (qb:A ring)
       {},qb) (I:A->A))
          ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                    ring_matrix_trace k (r g) = ring_add k x y /\
                    ring_matrix_det k (r g) = ring_mul k x y) /\
     (!u. u subgroup_of galois_group (subfield_generated (qb:A ring) {},qb)
       (I:A->A) /\
          {left_coset (galois_group (subfield_generated (qb:A ring) {},qb)
            (I:A->A)) g u | g | g IN group_carrier(galois_group
            (subfield_generated (qb:A ring) {},qb) (I:A->A))}
          HAS_SIZE 2
          ==> absolutely_irreducible_group_module k
                (subgroup_generated (galois_group (subfield_generated (qb:A
                  ring) {},qb) (I:A->A)) u)
                (free_module k {i | i < dimindex(:2)}) (matrix_action k r)) /\
     (p = 3
      ==> ~(9 divides
            CARD(IMAGE (matrix_action k r) (group_carrier(galois_group
              (subfield_generated (qb:A ring) {},qb) (I:A->A)))))) /\
     FINITE t0
     ==> ?Q. FINITE Q /\
             CARD Q =
             module_dimension k (group_continuous_cohomology (galois_group
               (subfield_generated (qb:A ring) {},subfield_generated qb
               (maximal_unramified_outside (subfield_generated (qb:A ring)
               {},qb) (I:A->A) (S))) (I:A->A)) (krull_topology
               (subfield_generated (qb:A ring) {},subfield_generated qb
               (maximal_unramified_outside (subfield_generated (qb:A ring)
               {},qb) (I:A->A) (S))) (I:A->A)) (dual_module (k:K ring)
               (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})))
               (hom_module_action (galois_group (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
               (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
               (hom_module_action (galois_group (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
               (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
               (r:(A->A)->K^2^2)) (matrix_action k r)) (\g:A->A. ring_mul (k:K
               ring) (ring_of_int k (cyclotomic_character (qb:A ring) p g))))
               1) /\
             (!q. q IN Q
                  ==> prime q /\ ~(q IN t0) /\ (q == 1) (mod (p EXP n)) /\
                      ~(ideal_generated (ring_of_integers (subfield_generated
                        (qb:A ring) {})) {ring_of_num qb (q)} IN S) /\
                      galois_rep_unramified_at
                        (subfield_generated qb {},qb) I
                        (general_linear_group k) r q /\
                      !v m f. valuation_lies_over qb (v,m) q /\
                              is_frobenius_at
                                (subfield_generated qb {},qb) I (v,m) q f
                              ==> ?x y. x IN ring_carrier k /\
                                        y IN ring_carrier k /\ ~(x = y) /\
                                        ring_matrix_trace k (r f) =
                                        ring_add k x y /\
                                        ring_matrix_det k (r f) =
                                        ring_mul k x y) /\
             !c. c IN continuous_crossed_homomorphisms
                       (galois_group (subfield_generated (qb:A ring)
                         {},subfield_generated qb (maximal_unramified_outside
                         (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)))
                         (I:A->A)) (krull_topology (subfield_generated (qb:A
                         ring) {},subfield_generated qb
                         (maximal_unramified_outside (subfield_generated (qb:A
                         ring) {},qb) (I:A->A) (S))) (I:A->A)) (dual_module
                         (k:K ring) (trace_zero_module (k:K ring) (free_module
                         k {i:num | i < 2}))) (hom_module_action (galois_group
                         (subfield_generated (qb:A ring) {},subfield_generated
                         qb (maximal_unramified_outside (subfield_generated
                         (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                         (trace_zero_module (k:K ring) (free_module k {i:num |
                         i < 2})) (hom_module_action (galois_group
                         (subfield_generated (qb:A ring) {},subfield_generated
                         qb (maximal_unramified_outside (subfield_generated
                         (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                         (free_module (k:K ring) {i:num | i < 2})
                         (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
                         r)) (\g:A->A. ring_mul (k:K ring) (ring_of_int k
                         (cyclotomic_character (qb:A ring) p g)))) /\
                 (!q. q IN Q
                      ==> ?v m mm.
                            valuation_lies_over qb (v,m) q /\
                            mm IN group_carrier(FST(dual_module (k:K ring)
                              (trace_zero_module (k:K ring) (free_module k
                              {i:num | i < 2})))) /\
                            !d. d IN group_carrier(decomposition_group
                              (subfield_generated (qb:A ring) {},qb) (I:A->A)
                              ((m) INTER ring_carrier (ring_of_integers qb)))
                                ==> c((\x. if x IN maximal_unramified_outside
                                  (subfield_generated (qb:A ring) {},qb)
                                  (I:A->A) (S) then d x else x)) =
                                    group_div (FST(dual_module (k:K ring)
                                      (trace_zero_module (k:K ring)
                                      (free_module k {i:num | i < 2}))))
                                      (hom_module_action (galois_group
                                        (subfield_generated (qb:A ring)
                                        {},subfield_generated qb
                                        (maximal_unramified_outside
                                        (subfield_generated (qb:A ring) {},qb)
                                        (I:A->A) (S))) (I:A->A))
                                        (trace_zero_module (k:K ring)
                                        (free_module k {i:num | i < 2}))
                                        (hom_module_action (galois_group
                                        (subfield_generated (qb:A ring)
                                        {},subfield_generated qb
                                        (maximal_unramified_outside
                                        (subfield_generated (qb:A ring) {},qb)
                                        (I:A->A) (S))) (I:A->A)) (free_module
                                        (k:K ring) {i:num | i < 2})
                                        (matrix_action k (r:(A->A)->K^2^2))
                                        (matrix_action k r)) (\g:A->A. ring_mul
                                        (k:K ring) (ring_of_int k
                                        (cyclotomic_character (qb:A ring) p
                                        g))) ((\x. if x IN
                                        maximal_unramified_outside
                                        (subfield_generated (qb:A ring) {},qb)
                                        (I:A->A) (S) then d x else x)) mm) mm)
                 ==> c IN principal_crossed_homomorphisms
                           (galois_group (subfield_generated (qb:A ring)
                             {},subfield_generated qb
                             (maximal_unramified_outside (subfield_generated
                             (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                             (dual_module (k:K ring) (trace_zero_module (k:K
                             ring) (free_module k {i:num | i < 2})))
                             (hom_module_action (galois_group
                             (subfield_generated (qb:A ring)
                             {},subfield_generated qb
                             (maximal_unramified_outside (subfield_generated
                             (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                             (trace_zero_module (k:K ring) (free_module k
                             {i:num | i < 2})) (hom_module_action (galois_group
                             (subfield_generated (qb:A ring)
                             {},subfield_generated qb
                             (maximal_unramified_outside (subfield_generated
                             (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
                             (free_module (k:K ring) {i:num | i < 2})
                             (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
                             k r)) (\g:A->A. ring_mul (k:K ring) (ring_of_int k
                             (cyclotomic_character (qb:A ring) p g))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    let t = concl th in is_forall t &&
    (let b = snd(dest_forall t) in
     is_eq b && is_comb(rhs b) && is_abs(rand(rhs b))))) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0:num) /\ ~(p divides 2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `2:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[PRIME_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(k:K ring) divides 2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `1:num` o check (fun th ->
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = "m"))
    THEN REWRITE_TAC[EXP_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb
          ==> x IN maximal_unramified_outside (subfield_generated (qb:A ring)
            {},qb) (I:A->A) (S)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1:num`] THEN
    ASM_REWRITE_TAC[EXP_1; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S:(A->bool)->bool`; `p:num`]
    GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "residual_galois_rep")) THEN
  SUBGOAL_THEN `module k (trace_zero_module (k:K ring) (free_module k {i:num |
    i < 2}))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
     {},qb) (I:A->A)`; `free_module (k:K ring) {i:num | i < 2}`;
                   `matrix_action k (r:(A->A)->K^2^2)`]
      GROUP_MODULE_TRACE_ZERO_MODULE) THEN
    MP_TAC(ISPECL [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
      {},qb) (I:A->A)`; `r:(A->A)->K^2^2`]
      GROUP_MODULE_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                 FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    SIMP_TAC[group_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `S:(A->bool)->bool`; `k:K ring`; `dual_module (k:K ring)
     (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))`;
     `hom_module_action (galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (trace_zero_module (k:K ring)
     (free_module k {i:num | i < 2})) (hom_module_action (galois_group
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) (S))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g:A->A.
     ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A ring) p
     g)))`;
    `p:num`;
    `{q | prime q /\ (q == 1) (mod (p EXP n)) /\
          ~(ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
            {})) {ring_of_num qb (q)} IN (S:(A->bool)->bool)) /\
          galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb) I
            (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q /\
          !v m f. valuation_lies_over qb (v,m) q /\
                  is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                  ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                            ~(x = y) /\
                            ring_matrix_trace k (r f) = ring_add k x y /\
                            ring_matrix_det k (r f) = ring_mul k x y}`;
    `t0:num->bool`]
   GALOIS_COHOMOLOGY_1_LOCALLY_TRIVIAL_CHOICE) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_DUAL_TRACE_ZERO_MODULE THEN ASM_REWRITE_TAC[];
      SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`c:(A->A)->((num->K)->num->K)->K`; `t:num->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `S:(A->bool)->bool`;
      `p:num`; `n:num`; `c:(A->A)->((num->K)->num->K)->K`; `t:num->bool`]
     TAYLOR_WILES_PRIME_NOT_LOCALLY_TRIVIAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:num->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "galois_rep_unramified_at")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From a larger set S' to S. If every continuous crossed homomorphism of    *)
(* the group unramified outside S' into the dual of ad0 with the cyclotomic  *)
(* twist that is a coboundary on a decomposition group over each prime of Q  *)
(* is principal, the same holds for the group unramified outside S, in the   *)
(* form that TAYLOR_WILES_DUAL_SELMER_VANISHING of FLT/twprimesq.ml          *)
(* reads (TAYLOR_WILES_LOCALLY_TRIVIAL_PULLBACK).                            *)
(* ------------------------------------------------------------------------- *)

let TAYLOR_WILES_LOCALLY_TRIVIAL_PULLBACK = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) S S' p Q.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     (!m. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP m) /\
     field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
     prime p /\ ~(p = 2) /\
     ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
       {ring_of_num qb (p)} IN S /\ S SUBSET S' /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S) then g x else x))) /\
     residual_galois_rep (subfield_generated qb {},qb) I k r /\
     (!q. q IN Q ==> prime q) /\
     (!c. c IN continuous_crossed_homomorphisms
                (galois_group (subfield_generated (qb:A ring)
                  {},subfield_generated qb (maximal_unramified_outside
                  (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')))
                  (I:A->A)) (krull_topology (subfield_generated (qb:A ring)
                  {},subfield_generated qb (maximal_unramified_outside
                  (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')))
                  (I:A->A)) (dual_module (k:K ring) (trace_zero_module (k:K
                  ring) (free_module k {i:num | i < 2}))) (hom_module_action
                  (galois_group (subfield_generated (qb:A ring)
                  {},subfield_generated qb (maximal_unramified_outside
                  (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')))
                  (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num
                  | i < 2})) (hom_module_action (galois_group
                  (subfield_generated (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) (S'))) (I:A->A)) (free_module (k:K ring)
                  {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                  (matrix_action k r)) (\g:A->A. ring_mul (k:K ring)
                  (ring_of_int k (cyclotomic_character (qb:A ring) p g)))) /\
          (!q. q IN Q
               ==> ?v m mm.
                     valuation_lies_over qb (v,m) q /\
                     mm IN group_carrier(FST(dual_module (k:K ring)
                       (trace_zero_module (k:K ring) (free_module k {i:num | i
                       < 2})))) /\
                     !d. d IN group_carrier(decomposition_group
                       (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m)
                       INTER ring_carrier (ring_of_integers qb)))
                         ==> c((\x. if x IN maximal_unramified_outside
                           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')
                           then d x else x)) =
                             group_div (FST(dual_module (k:K ring)
                               (trace_zero_module (k:K ring) (free_module k
                               {i:num | i < 2}))))
                               (hom_module_action (galois_group
                                 (subfield_generated (qb:A ring)
                                 {},subfield_generated qb
                                 (maximal_unramified_outside
                                 (subfield_generated (qb:A ring) {},qb)
                                 (I:A->A) (S'))) (I:A->A)) (trace_zero_module
                                 (k:K ring) (free_module k {i:num | i < 2}))
                                 (hom_module_action (galois_group
                                 (subfield_generated (qb:A ring)
                                 {},subfield_generated qb
                                 (maximal_unramified_outside
                                 (subfield_generated (qb:A ring) {},qb)
                                 (I:A->A) (S'))) (I:A->A)) (free_module (k:K
                                 ring) {i:num | i < 2}) (matrix_action k
                                 (r:(A->A)->K^2^2)) (matrix_action k r))
                                 (\g:A->A. ring_mul (k:K ring) (ring_of_int k
                                 (cyclotomic_character (qb:A ring) p g))) ((\x.
                                 if x IN maximal_unramified_outside
                                 (subfield_generated (qb:A ring) {},qb)
                                 (I:A->A) (S') then d x else x)) mm) mm)
          ==> c IN principal_crossed_homomorphisms
                    (galois_group (subfield_generated (qb:A ring)
                      {},subfield_generated qb (maximal_unramified_outside
                      (subfield_generated (qb:A ring) {},qb) (I:A->A) (S')))
                      (I:A->A)) (dual_module (k:K ring) (trace_zero_module (k:K
                      ring) (free_module k {i:num | i < 2})))
                      (hom_module_action (galois_group (subfield_generated
                      (qb:A ring) {},subfield_generated qb
                      (maximal_unramified_outside (subfield_generated (qb:A
                      ring) {},qb) (I:A->A) (S'))) (I:A->A)) (trace_zero_module
                      (k:K ring) (free_module k {i:num | i < 2}))
                      (hom_module_action (galois_group (subfield_generated
                      (qb:A ring) {},subfield_generated qb
                      (maximal_unramified_outside (subfield_generated (qb:A
                      ring) {},qb) (I:A->A) (S'))) (I:A->A)) (free_module (k:K
                      ring) {i:num | i < 2}) (matrix_action k
                      (r:(A->A)->K^2^2)) (matrix_action k r)) (\g:A->A.
                      ring_mul (k:K ring) (ring_of_int k (cyclotomic_character
                      (qb:A ring) p g)))))
     ==> !c0. c0 IN continuous_crossed_homomorphisms
                     (galois_group (subfield_generated (qb:A ring)
                       {},subfield_generated qb (maximal_unramified_outside
                       (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)))
                       (I:A->A)) (krull_topology (subfield_generated (qb:A
                       ring) {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S))) (I:A->A)) (dual_module (k:K
                       ring) (trace_zero_module (k:K ring) (free_module k
                       {i:num | i < 2}))) (hom_module_action (galois_group
                       (subfield_generated (qb:A ring) {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S))) (I:A->A)) (trace_zero_module
                       (k:K ring) (free_module k {i:num | i < 2}))
                       (hom_module_action (galois_group (subfield_generated
                       (qb:A ring) {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S))) (I:A->A)) (free_module (k:K
                       ring) {i:num | i < 2}) (matrix_action k
                       (r:(A->A)->K^2^2)) (matrix_action k r)) (\g:A->A.
                       ring_mul (k:K ring) (ring_of_int k (cyclotomic_character
                       (qb:A ring) p g)))) /\
              (!q v m. q IN Q /\ valuation_lies_over qb (v,m) q
                       ==> ?mm. mm IN group_carrier(FST(dual_module (k:K ring)
                         (trace_zero_module (k:K ring) (free_module k {i:num |
                         i < 2})))) /\
                                !d. d IN group_carrier(decomposition_group
                                  (subfield_generated (qb:A ring) {},qb)
                                  (I:A->A) ((m) INTER ring_carrier
                                  (ring_of_integers qb)))
                                    ==> c0((\x. if x IN
                                      maximal_unramified_outside
                                      (subfield_generated (qb:A ring) {},qb)
                                      (I:A->A) (S) then d x else x)) =
                                        group_div (FST(dual_module (k:K ring)
                                          (trace_zero_module (k:K ring)
                                          (free_module k {i:num | i < 2}))))
                                          (hom_module_action (galois_group
                                            (subfield_generated (qb:A ring)
                                            {},subfield_generated qb
                                            (maximal_unramified_outside
                                            (subfield_generated (qb:A ring)
                                            {},qb) (I:A->A) (S))) (I:A->A))
                                            (trace_zero_module (k:K ring)
                                            (free_module k {i:num | i < 2}))
                                            (hom_module_action (galois_group
                                            (subfield_generated (qb:A ring)
                                            {},subfield_generated qb
                                            (maximal_unramified_outside
                                            (subfield_generated (qb:A ring)
                                            {},qb) (I:A->A) (S))) (I:A->A))
                                            (free_module (k:K ring) {i:num | i
                                            < 2}) (matrix_action k
                                            (r:(A->A)->K^2^2)) (matrix_action k
                                            r)) (\g:A->A. ring_mul (k:K ring)
                                            (ring_of_int k
                                            (cyclotomic_character (qb:A ring) p
                                            g))) ((\x. if x IN
                                            maximal_unramified_outside
                                            (subfield_generated (qb:A ring)
                                            {},qb) (I:A->A) (S) then d x else
                                            x)) mm) mm)
              ==> c0 IN principal_crossed_homomorphisms
                         (galois_group (subfield_generated (qb:A ring)
                           {},subfield_generated qb (maximal_unramified_outside
                           (subfield_generated (qb:A ring) {},qb) (I:A->A)
                           (S))) (I:A->A)) (dual_module (k:K ring)
                           (trace_zero_module (k:K ring) (free_module k {i:num
                           | i < 2}))) (hom_module_action (galois_group
                           (subfield_generated (qb:A ring)
                           {},subfield_generated qb (maximal_unramified_outside
                           (subfield_generated (qb:A ring) {},qb) (I:A->A)
                           (S))) (I:A->A)) (trace_zero_module (k:K ring)
                           (free_module k {i:num | i < 2})) (hom_module_action
                           (galois_group (subfield_generated (qb:A ring)
                           {},subfield_generated qb (maximal_unramified_outside
                           (subfield_generated (qb:A ring) {},qb) (I:A->A)
                           (S))) (I:A->A)) (free_module (k:K ring) {i:num | i <
                           2}) (matrix_action k (r:(A->A)->K^2^2))
                           (matrix_action k r)) (\g:A->A. ring_mul (k:K ring)
                           (ring_of_int k (cyclotomic_character (qb:A ring) p
                           g))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `r:(A->A)->K^2^2`; `S:(A->bool)->bool`;
                 `S':(A->bool)->bool`]
    GALOIS_REP_FACTOR_UNRAMIFIED_OUTSIDE_MONO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o GSYM) THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    let t = concl th in is_forall t &&
    (let b = snd(dest_forall t) in
     is_eq b && is_comb(rhs b) && is_abs(rand(rhs b))))) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `1:num` o check (fun th ->
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = "m"))
    THEN REWRITE_TAC[EXP_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ideal_generated (ring_of_integers (subfield_generated (qb:A
    ring) {})) {ring_of_num qb (p)} IN (S':(A->bool)->bool)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb
           ==> x IN maximal_unramified_outside (subfield_generated (qb:A ring)
             {},qb) (I:A->A) (S)) /\
    (!x:A. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb
           ==> x IN maximal_unramified_outside (subfield_generated (qb:A ring)
             {},qb) (I:A->A) (S'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1:num`] THEN
    ASM_REWRITE_TAC[EXP_1; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S:(A->bool)->bool`; `p:num`]
    GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "aS" o CONJUNCT1))] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S':(A->bool)->bool`; `p:num`]
    GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `zp:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "aS'" o CONJUNCT1))] THEN
  X_GEN_TAC `c0:(A->A)->((num->K)->num->K)->K` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `S:(A->bool)->bool`; `S':(A->bool)->bool`; `k:K ring`;
    `dual_module (k:K ring) (trace_zero_module (k:K ring) (free_module k {i:num
      | i < 2}))`; `hom_module_action (galois_group (subfield_generated (qb:A
      ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (free_module (k:K ring)
      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
      (\g:A->A. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A
      ring) p g)))`; `hom_module_action (galois_group (subfield_generated (qb:A
      ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A))
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S'))) (I:A->A)) (free_module (k:K ring)
      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
      (\g:A->A. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A
      ring) p g)))`; `c0:(A->A)->((num->K)->num->K)->K`]
   CONTINUOUS_CROSSED_HOMOMORPHISM_PULLBACK_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REMOVE_THEN "aS'" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    REMOVE_THEN "aS" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:(A->A)->((num->K)->num->K)->K`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "val") MATCH_MP_TAC))) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (qb:A ring) (v,m) q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`] o
    check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `mm:((num->K)->num->K)->K` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(d:A->A) IN group_carrier(galois_group (subfield_generated
    (qb:A ring) {},qb) (I:A->A))` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:A->A) IN group_carrier(decomposition_group
     (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER ring_carrier
     (ring_of_integers qb)))` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "val" (fun th -> ASM_SIMP_TAC[th]) THEN
  REMOVE_THEN "aS'" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  REMOVE_THEN "aS" (fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The adjoint module at a prime a outside Sp, seen from the group           *)
(* unramified outside a larger set S. An automorphism that is trivial on the *)
(* numbers unramified outside Sp acts trivially on ad0                       *)
(* (TRACE_ZERO_ACTION_TRIVIAL_UNRAMIFIED_OUTSIDE); so does the inertia group *)
(* at a, and the classes of H^1 of the decomposition group at a that are     *)
(* represented by crossed homomorphisms vanishing on inertia form a          *)
(* submodule of dimension at most h^0 (TRACE_ZERO_UNRAMIFIED_CLASSES, by     *)
(* UNRAMIFIED_H1_BOUND with the tame structure of the decomposition group,   *)
(* QBAR_TAME_LOCAL_STRUCTURE of FLT/tame_local_structure_qbar.ml).           *)
(* ------------------------------------------------------------------------- *)

let TRACE_ZERO_ACTION_TRIVIAL_UNRAMIFIED_OUTSIDE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) Sp S g x.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     group_homomorphism (galois_group (subfield_generated (qb:A ring) {},qb)
       (I:A->A),general_linear_group k) r /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (Sp) then g x else x))) /\ Sp SUBSET S /\
     group_module k (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A)) (trace_zero_module (k:K
       ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (Sp))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
       (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) /\
     g IN group_carrier(galois_group (subfield_generated (qb:A ring) {},qb)
       (I:A->A)) /\ (\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (Sp) then g x else x) = I /\
     x IN group_carrier(FST(trace_zero_module (k:K ring) (free_module k {i:num
       | i < 2})))
     ==> hom_module_action (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (free_module (k:K ring)
       {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
       ((\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
       {},qb) (I:A->A) (S) then g x else x)) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `r:(A->A)->K^2^2`; `Sp:(A->bool)->bool`;
                 `S:(A->bool)->bool`]
    GALOIS_REP_FACTOR_UNRAMIFIED_OUTSIDE_MONO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S:(A->bool)->bool`; `g:A->A`]
    TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `Sp:(A->bool)->bool`; `g:A->A`]
    TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `I:A->A`)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:(num->K)->num->K` o el 2 o CONJUNCTS o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let TRACE_ZERO_UNRAMIFIED_CLASSES = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) Sp S a v m.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     field k /\
     group_homomorphism (galois_group (subfield_generated (qb:A ring) {},qb)
       (I:A->A),general_linear_group k) r /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (Sp) then g x else x))) /\ Sp SUBSET S /\
     group_module k (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A)) (trace_zero_module (k:K
       ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (Sp))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
       (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) /\
     prime a /\ ~(ideal_generated (ring_of_integers (subfield_generated (qb:A
       ring) {})) {ring_of_num qb (a)} IN Sp) /\ valuation_lies_over qb (v,m) a
       /\
     discrete_group_module k (decomposition_group (subfield_generated (qb:A
       ring) {},qb) (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))
       (subtopology (krull_topology (subfield_generated (qb:A ring) {},qb)
       (I:A->A)) (group_carrier (decomposition_group (subfield_generated (qb:A
       ring) {},qb) (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))))
       (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) (\g:A->A.
       hom_module_action (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A)) (free_module (k:K ring)
       {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
       (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
       {},qb) (I:A->A) (S) then g x else x)) /\
     FINITE(group_carrier(FST(trace_zero_module (k:K ring) (free_module k
       {i:num | i < 2})))) /\
     FINITE(group_carrier(FST(group_continuous_cohomology (decomposition_group
       (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER ring_carrier
       (ring_of_integers qb))) (subtopology (krull_topology (subfield_generated
       (qb:A ring) {},qb) (I:A->A)) (group_carrier (decomposition_group
       (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER ring_carrier
       (ring_of_integers qb))))) (trace_zero_module (k:K ring) (free_module k
       {i:num | i < 2})) ((\g:A->A. hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
       (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
       maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (S) then g x else x))) 1)))
     ==> (!s. s IN group_carrier (inertia_group (subfield_generated (qb:A ring)
       {},qb) (I:A->A) (ring_of_integers qb) ((m) INTER ring_carrier
       (ring_of_integers qb)))
              ==> s IN group_carrier(galois_group (subfield_generated (qb:A
                ring) {},qb) (I:A->A)) /\
                  s IN group_carrier(decomposition_group (subfield_generated
                    (qb:A ring) {},qb) (I:A->A) ((m) INTER ring_carrier
                    (ring_of_integers qb)))) /\
         (!S0 s. ~(ideal_generated (ring_of_integers (subfield_generated (qb:A
           ring) {})) {ring_of_num qb (a)} IN S0) /\ s IN group_carrier
           (inertia_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
           (ring_of_integers qb) ((m) INTER ring_carrier (ring_of_integers
           qb))) ==> (\x. if x IN maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S0) then s x else
           x) = I) /\
         submodule k (group_continuous_cohomology (decomposition_group
           (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
           ring_carrier (ring_of_integers qb))) (subtopology (krull_topology
           (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
           (decomposition_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
           ((m) INTER ring_carrier (ring_of_integers qb))))) (trace_zero_module
           (k:K ring) (free_module k {i:num | i < 2})) ((\g:A->A.
           hom_module_action (galois_group (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
           (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
           (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
           maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
           (I:A->A) (S) then g x else x))) 1)
           {right_coset (subgroup_generated (FST(group_cochains
             (decomposition_group (subfield_generated (qb:A ring) {},qb)
             (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))
             (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) 1))
             (group_continuous_cocycles (decomposition_group
             (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
             ring_carrier (ring_of_integers qb))) (subtopology (krull_topology
             (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
             (decomposition_group (subfield_generated (qb:A ring) {},qb)
             (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))))
             (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
             ((\g:A->A. hom_module_action (galois_group (subfield_generated
             (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
             (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
             (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
             maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
             (I:A->A) (S) then g x else x))) 1)) (group_continuous_coboundaries
             (decomposition_group (subfield_generated (qb:A ring) {},qb)
             (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))
             (subtopology (krull_topology (subfield_generated (qb:A ring)
             {},qb) (I:A->A)) (group_carrier (decomposition_group
             (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
             ring_carrier (ring_of_integers qb))))) (trace_zero_module (k:K
             ring) (free_module k {i:num | i < 2})) ((\g:A->A.
             hom_module_action (galois_group (subfield_generated (qb:A ring)
             {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
             (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
             (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
             maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
             (I:A->A) (S) then g x else x))) 1) (RESTRICTION (group_tuples
             (decomposition_group (subfield_generated (qb:A ring) {},qb)
             (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb))) 1) (\t.
             (c')(t 0))) |c'|
            c' IN continuous_crossed_homomorphisms
                    (decomposition_group (subfield_generated (qb:A ring) {},qb)
                      (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))
                      (subtopology (krull_topology (subfield_generated (qb:A
                      ring) {},qb) (I:A->A)) (group_carrier
                      (decomposition_group (subfield_generated (qb:A ring)
                      {},qb) (I:A->A) ((m) INTER ring_carrier (ring_of_integers
                      qb))))) (trace_zero_module (k:K ring) (free_module k
                      {i:num | i < 2})) (\g:A->A. hom_module_action
                      (galois_group (subfield_generated (qb:A ring)
                      {},subfield_generated qb (maximal_unramified_outside
                      (subfield_generated (qb:A ring) {},qb) (I:A->A) (S)))
                      (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                      (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
                      (\x. if x IN maximal_unramified_outside
                      (subfield_generated (qb:A ring) {},qb) (I:A->A) (S) then
                      g x else x)) /\
            !s. s IN group_carrier (inertia_group (subfield_generated (qb:A
              ring) {},qb) (I:A->A) (ring_of_integers qb) ((m) INTER
              ring_carrier (ring_of_integers qb))) ==> c' s =
              group_id(FST(trace_zero_module (k:K ring) (free_module k {i:num |
              i < 2})))} /\
         module_dimension k
          (subgroup_generated
            (FST(group_continuous_cohomology (decomposition_group
              (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
              ring_carrier (ring_of_integers qb))) (subtopology (krull_topology
              (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
              (decomposition_group (subfield_generated (qb:A ring) {},qb)
              (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))))
              (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              ((\g:A->A. hom_module_action (galois_group (subfield_generated
              (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
              (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
              (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
              maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
              (I:A->A) (S) then g x else x))) 1))
            {right_coset (subgroup_generated (FST(group_cochains
              (decomposition_group (subfield_generated (qb:A ring) {},qb)
              (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))
              (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              1)) (group_continuous_cocycles (decomposition_group
              (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
              ring_carrier (ring_of_integers qb))) (subtopology (krull_topology
              (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
              (decomposition_group (subfield_generated (qb:A ring) {},qb)
              (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))))
              (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              ((\g:A->A. hom_module_action (galois_group (subfield_generated
              (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
              (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
              (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
              maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
              (I:A->A) (S) then g x else x))) 1))
              (group_continuous_coboundaries (decomposition_group
              (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
              ring_carrier (ring_of_integers qb))) (subtopology (krull_topology
              (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
              (decomposition_group (subfield_generated (qb:A ring) {},qb)
              (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))))
              (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              ((\g:A->A. hom_module_action (galois_group (subfield_generated
              (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
              (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
              (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
              maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
              (I:A->A) (S) then g x else x))) 1) (RESTRICTION (group_tuples
              (decomposition_group (subfield_generated (qb:A ring) {},qb)
              (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb))) 1) (\t.
              (c')(t 0))) |c'|
             c' IN continuous_crossed_homomorphisms
                     (decomposition_group (subfield_generated (qb:A ring)
                       {},qb) (I:A->A) ((m) INTER ring_carrier
                       (ring_of_integers qb))) (subtopology (krull_topology
                       (subfield_generated (qb:A ring) {},qb) (I:A->A))
                       (group_carrier (decomposition_group (subfield_generated
                       (qb:A ring) {},qb) (I:A->A) ((m) INTER ring_carrier
                       (ring_of_integers qb))))) (trace_zero_module (k:K ring)
                       (free_module k {i:num | i < 2})) (\g:A->A.
                       hom_module_action (galois_group (subfield_generated
                       (qb:A ring) {},subfield_generated qb
                       (maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S))) (I:A->A)) (free_module (k:K
                       ring) {i:num | i < 2}) (matrix_action k
                       (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
                       maximal_unramified_outside (subfield_generated (qb:A
                       ring) {},qb) (I:A->A) (S) then g x else x)) /\
             !s. s IN group_carrier (inertia_group (subfield_generated (qb:A
               ring) {},qb) (I:A->A) (ring_of_integers qb) ((m) INTER
               ring_carrier (ring_of_integers qb))) ==> c' s =
               group_id(FST(trace_zero_module (k:K ring) (free_module k {i:num
               | i < 2})))},
           SND(group_continuous_cohomology (decomposition_group
             (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
             ring_carrier (ring_of_integers qb))) (subtopology (krull_topology
             (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
             (decomposition_group (subfield_generated (qb:A ring) {},qb)
             (I:A->A) ((m) INTER ring_carrier (ring_of_integers qb)))))
             (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
             ((\g:A->A. hom_module_action (galois_group (subfield_generated
             (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
             (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
             (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
             (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
             maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
             (I:A->A) (S) then g x else x))) 1)) <=
         module_dimension k (group_continuous_cohomology (decomposition_group
           (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
           ring_carrier (ring_of_integers qb))) (subtopology (krull_topology
           (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
           (decomposition_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
           ((m) INTER ring_carrier (ring_of_integers qb))))) (trace_zero_module
           (k:K ring) (free_module k {i:num | i < 2})) ((\g:A->A.
           hom_module_action (galois_group (subfield_generated (qb:A ring)
           {},subfield_generated qb (maximal_unramified_outside
           (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
           (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
           (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
           maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
           (I:A->A) (S) then g x else x))) 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `a:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [th])) THEN
  MP_TAC(ISPECL [`qb:A ring`; `a:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:A->A`) THEN
  MP_TAC(ISPECL [`qb:A ring`; `a:num`; `v:A->bool`; `m:A->bool`; `a:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [th])) THEN
  MP_TAC(ISPECL [`qb:A ring`; `a:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_TAME_LOCAL_STRUCTURE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tame_local_structure])) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier (inertia_group (subfield_generated (qb:A ring)
     {},qb) (I:A->A) (ring_of_integers qb) ((m) INTER ring_carrier
     (ring_of_integers qb)))
        ==> s IN group_carrier(galois_group (subfield_generated (qb:A ring)
          {},qb) (I:A->A)) /\ s IN group_carrier(decomposition_group
          (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m) INTER
          ring_carrier (ring_of_integers qb)))`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S0 s. ~(ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
     {})) {ring_of_num qb (a)} IN S0) /\ s IN group_carrier (inertia_group
     (subfield_generated (qb:A ring) {},qb) (I:A->A) (ring_of_integers qb) ((m)
     INTER ring_carrier (ring_of_integers qb))) ==> (\x. if x IN
     maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) (I:A->A)
     (S0) then s x else x) = I`
  (LABEL_TAC "fix") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QBAR_INERTIA_GROUP_FIXES_MAXIMAL_UNRAMIFIED THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `v:A->bool`; `m:A->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC QBAR_INERTIA_GROUP_INTEGERS_SUBSET_VALUATION THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC GALOIS_IMP_ALGEBRAIC_EXTENSION THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x. s IN group_carrier (inertia_group (subfield_generated (qb:A ring)
     {},qb) (I:A->A) (ring_of_integers qb) ((m) INTER ring_carrier
     (ring_of_integers qb))) /\ x IN group_carrier(FST(trace_zero_module (k:K
     ring) (free_module k {i:num | i < 2})))
          ==> (\g:A->A. hom_module_action (galois_group (subfield_generated
            (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A) (S))) (I:A->A))
            (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
            (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
            maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
            (I:A->A) (S) then g x else x)) s x = x`
  (LABEL_TAC "triv") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC TRACE_ZERO_ACTION_TRIVIAL_UNRAMIFIED_OUTSIDE THEN
    EXISTS_TAC `Sp:(A->bool)->bool` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "mem" (MP_TAC o SPEC `s:A->A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "fix" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "mem" ACCEPT_TAC;
    USE_THEN "fix" ACCEPT_TAC;
    MATCH_MP_TAC SUBMODULE_UNRAMIFIED_H1 THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[] THEN USE_THEN "triv" (ACCEPT_TAC o REWRITE_RULE[]);
    MATCH_MP_TAC UNRAMIFIED_H1_BOUND THEN
    EXISTS_TAC `f:A->A` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ((X_GEN_TAC `U:(A->A)->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `U:(A->A)->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]) ORELSE
     (REWRITE_TAC[] THEN USE_THEN "triv" (ACCEPT_TAC o REWRITE_RULE[])))]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary primes seen from a larger set. Let A kill H^1 of the group  *)
(* unramified outside Sp with values in ad0, and let B be a set of primes    *)
(* that contains A. A continuous crossed homomorphism of the group           *)
(* unramified outside Sp u B that is a coboundary on a decomposition group   *)
(* over each prime of B is principal: it vanishes on the inertia groups at   *)
(* all primes outside Sp (CROSSED_HOMOMORPHISM_COBOUNDARY_INERTIA_TRANSPORT  *)
(* at the primes of B, QBAR_INERTIA_GROUP_FIXES_MAXIMAL_UNRAMIFIED at the    *)
(* others), so it comes from the group unramified outside Sp                 *)
(* (CONTINUOUS_CROSSED_HOMOMORPHISM_INFLATION_UNRAMIFIED_OUTSIDE), where A   *)
(* kills it (TRACE_ZERO_COHOMOLOGY_1_AUXILIARY_PRIMES_UP).                   *)
(* ------------------------------------------------------------------------- *)

let TRACE_ZERO_COHOMOLOGY_1_AUXILIARY_PRIMES_UP = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) Sp A B c2.
     ring_char qb = 0 /\
     galois_extension(subfield_generated qb {},qb) I /\
     group_homomorphism (galois_group (subfield_generated (qb:A ring) {},qb)
       (I:A->A),general_linear_group k) r /\
     (!g. r g = r ((\x. if x IN maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (Sp) then g x else x))) /\
     group_module k (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A)) (trace_zero_module (k:K
       ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) (Sp))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
       (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) /\
     group_module k (galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) (Sp UNION {ideal_generated (ring_of_integers
       (subfield_generated (qb:A ring) {})) {ring_of_num qb (t)} | t IN B})))
       (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
       (hom_module_action (galois_group (subfield_generated (qb:A ring)
         {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp UNION
         {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
         {})) {ring_of_num qb (t)} | t IN B}))) (I:A->A)) (free_module (k:K
         ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
         (matrix_action k r)) /\
     (!t. t IN B ==> prime t) /\ A SUBSET B /\
     (!c. c IN continuous_crossed_homomorphisms
                (galois_group (subfield_generated (qb:A ring)
                  {},subfield_generated qb (maximal_unramified_outside
                  (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp)))
                  (I:A->A)) (krull_topology (subfield_generated (qb:A ring)
                  {},subfield_generated qb (maximal_unramified_outside
                  (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp)))
                  (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num
                  | i < 2})) (hom_module_action (galois_group
                  (subfield_generated (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) (Sp))) (I:A->A)) (free_module (k:K ring)
                  {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                  (matrix_action k r)) /\
          (!a. a IN A
               ==> ?v m mm.
                     valuation_lies_over qb (v,m) a /\
                     mm IN group_carrier(FST(trace_zero_module (k:K ring)
                       (free_module k {i:num | i < 2}))) /\
                     !d. d IN group_carrier(decomposition_group
                       (subfield_generated (qb:A ring) {},qb) (I:A->A) ((m)
                       INTER ring_carrier (ring_of_integers qb)))
                         ==> c((\x. if x IN maximal_unramified_outside
                           (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp)
                           then d x else x)) =
                             group_div (FST(trace_zero_module (k:K ring)
                               (free_module k {i:num | i < 2})))
                               (hom_module_action (galois_group
                                 (subfield_generated (qb:A ring)
                                 {},subfield_generated qb
                                 (maximal_unramified_outside
                                 (subfield_generated (qb:A ring) {},qb)
                                 (I:A->A) (Sp))) (I:A->A)) (free_module (k:K
                                 ring) {i:num | i < 2}) (matrix_action k
                                 (r:(A->A)->K^2^2)) (matrix_action k r) ((\x.
                                 if x IN maximal_unramified_outside
                                 (subfield_generated (qb:A ring) {},qb)
                                 (I:A->A) (Sp) then d x else x)) mm) mm)
          ==> c IN principal_crossed_homomorphisms
                    (galois_group (subfield_generated (qb:A ring)
                      {},subfield_generated qb (maximal_unramified_outside
                      (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp)))
                      (I:A->A)) (trace_zero_module (k:K ring) (free_module k
                      {i:num | i < 2})) (hom_module_action (galois_group
                      (subfield_generated (qb:A ring) {},subfield_generated qb
                      (maximal_unramified_outside (subfield_generated (qb:A
                      ring) {},qb) (I:A->A) (Sp))) (I:A->A)) (free_module (k:K
                      ring) {i:num | i < 2}) (matrix_action k
                      (r:(A->A)->K^2^2)) (matrix_action k r))) /\
     c2 IN continuous_crossed_homomorphisms
             (galois_group (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp UNION
               {ideal_generated (ring_of_integers (subfield_generated (qb:A
               ring) {})) {ring_of_num qb (t)} | t IN B}))) (I:A->A))
             (krull_topology (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp UNION
               {ideal_generated (ring_of_integers (subfield_generated (qb:A
               ring) {})) {ring_of_num qb (t)} | t IN B}))) (I:A->A))
               (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
             (hom_module_action (galois_group (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp UNION
               {ideal_generated (ring_of_integers (subfield_generated (qb:A
               ring) {})) {ring_of_num qb (t)} | t IN B}))) (I:A->A))
               (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
               (r:(A->A)->K^2^2)) (matrix_action k r)) /\
     (!t. t IN B
          ==> ?v m mm.
                valuation_lies_over qb (v,m) t /\
                mm IN group_carrier(FST(trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2}))) /\
                !d. d IN group_carrier(decomposition_group (subfield_generated
                  (qb:A ring) {},qb) (I:A->A) ((m) INTER ring_carrier
                  (ring_of_integers qb)))
                    ==> c2((\x. if x IN maximal_unramified_outside
                      (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp UNION
                      {ideal_generated (ring_of_integers (subfield_generated
                      (qb:A ring) {})) {ring_of_num qb (t)} | t IN B}) then d x
                      else x)) =
                        group_div (FST(trace_zero_module (k:K ring)
                          (free_module k {i:num | i < 2})))
                          (hom_module_action (galois_group (subfield_generated
                            (qb:A ring) {},subfield_generated qb
                            (maximal_unramified_outside (subfield_generated
                            (qb:A ring) {},qb) (I:A->A) (Sp UNION
                            {ideal_generated (ring_of_integers
                            (subfield_generated (qb:A ring) {})) {ring_of_num
                            qb (t)} | t IN B}))) (I:A->A)) (free_module (k:K
                            ring) {i:num | i < 2}) (matrix_action k
                            (r:(A->A)->K^2^2)) (matrix_action k r)
                             ((\x. if x IN maximal_unramified_outside
                               (subfield_generated (qb:A ring) {},qb) (I:A->A)
                               (Sp UNION {ideal_generated (ring_of_integers
                               (subfield_generated (qb:A ring) {}))
                               {ring_of_num qb (t)} | t IN B}) then d x else
                               x)) mm) mm)
     ==> c2 IN principal_crossed_homomorphisms
               (galois_group (subfield_generated (qb:A ring)
                 {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp UNION
                 {ideal_generated (ring_of_integers (subfield_generated (qb:A
                 ring) {})) {ring_of_num qb (t)} | t IN B}))) (I:A->A))
                 (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
               (hom_module_action (galois_group (subfield_generated (qb:A ring)
                 {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp UNION
                 {ideal_generated (ring_of_integers (subfield_generated (qb:A
                 ring) {})) {ring_of_num qb (t)} | t IN B}))) (I:A->A))
                 (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                 (r:(A->A)->K^2^2)) (matrix_action k r))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `S2 = (Sp:(A->bool)->bool) UNION {ideal_generated
    (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb (t)}
    | t IN (B:num->bool)}`
  THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Sp:(A->bool)->bool) SUBSET S2` ASSUME_TAC THENL
   [EXPAND_TAC "S2" THEN REWRITE_TAC[SUBSET_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `r:(A->A)->K^2^2`; `Sp:(A->bool)->bool`;
                 `S2:(A->bool)->bool`]
    GALOIS_REP_FACTOR_UNRAMIFIED_OUTSIDE_MONO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group (subfield_generated (qb:A ring) {},qb)
     (I:A->A))
        ==> (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
          ring) {},qb) (I:A->A) (S2) then g x else x) IN
          group_carrier(galois_group (subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A)) /\
            (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
              ring) {},qb) (I:A->A) (Sp) then g x else x) IN
              group_carrier(galois_group (subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A))
              /\
            hom_module_action (galois_group (subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A))
              (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
              (r:(A->A)->K^2^2)) (matrix_action k r) ((\x. if x IN
              maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
              (I:A->A) (S2) then g x else x)) = hom_module_action (galois_group
              (subfield_generated (qb:A ring) {},subfield_generated qb
              (maximal_unramified_outside (subfield_generated (qb:A ring)
              {},qb) (I:A->A) (Sp))) (I:A->A)) (free_module (k:K ring) {i:num |
              i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
              ((\x. if x IN maximal_unramified_outside (subfield_generated
              (qb:A ring) {},qb) (I:A->A) (Sp) then g x else x))`
  (LABEL_TAC "act") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                   `S2:(A->bool)->bool`; `g:A->A`]
      TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE) THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                   `Sp:(A->bool)->bool`; `g:A->A`]
      TRACE_ZERO_ACTION_UNRAMIFIED_OUTSIDE) THEN
    REPEAT(ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(STRIP_ASSUME_TAC)]) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      free_in `S2:(A->bool)->bool` (lhs(concl th)))) THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c2:(A->A)->(num->K)->num->K) IN
    crossed_homomorphisms (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A)) (trace_zero_module (k:K
      ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) (S2))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
      (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c2:(A->A)->(num->K)->num->K) IN continuous_crossed_homomorphisms
        (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
          (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
          (I:A->A) (S2))) (I:A->A)) (krull_topology (subfield_generated (qb:A
          ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A))
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action (galois_group (subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A))
          (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
          (r:(A->A)->K^2^2)) (matrix_action k r))` THEN
    SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `Sp:(A->bool)->bool`; `S2:(A->bool)->bool`; `k:K ring`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A)) (free_module (k:K ring)
      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
      r)`; `hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A)) (free_module (k:K ring)
      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
      r)`; `c2:(A->A)->(num->K)->num->K`]
   CONTINUOUS_CROSSED_HOMOMORPHISM_INFLATION_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      USE_THEN "act" (MP_TAC o SPEC `g:A->A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `d:A->A`] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `ideal_generated (ring_of_integers (subfield_generated (qb:A
      ring) {})) {ring_of_num qb (q)} IN (S2:(A->bool)->bool)` THENL
     [SUBGOAL_THEN `(q:num) IN B` ASSUME_TAC THENL
       [UNDISCH_TAC `ideal_generated (ring_of_integers (subfield_generated
         (qb:A ring) {})) {ring_of_num qb (q)} IN (S2:(A->bool)->bool)` THEN
        EXPAND_TAC "S2" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
        DISCH_THEN(DISJ_CASES_THEN2 (fun th -> FIRST_ASSUM(fun th' ->
           if is_neg(concl th') then CONTR_TAC(EQ_MP (EQF_INTRO th') th)
           else NO_TAC))
         (X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `q:num = t`
         (fun th -> REWRITE_TAC[th] THEN FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC IDEAL_GENERATED_RING_OF_NUM_PRIME_EQ THEN
        EXISTS_TAC `qb:A ring` THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `c2:(A->A)->(num->K)->num->K`)) (concl th))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `v1:A->bool` (X_CHOOSE_THEN `m1:A->bool`
       (X_CHOOSE_THEN `mm:(num->K)->num->K` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL
       [`qb:A ring`; `Sp:(A->bool)->bool`; `S2:(A->bool)->bool`;
        `k:K ring`; `trace_zero_module (k:K ring) (free_module k {i:num | i <
          2})`; `hom_module_action (galois_group (subfield_generated (qb:A
          ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A))
          (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
          (r:(A->A)->K^2^2)) (matrix_action k r)`;
          `c2:(A->A)->(num->K)->num->K`;
        `q:num`; `v1:A->bool`; `m1:A->bool`; `mm:(num->K)->num->K`]
       CROSSED_HOMOMORPHISM_COBOUNDARY_INERTIA_TRANSPORT) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC TRACE_ZERO_ACTION_TRIVIAL_UNRAMIFIED_OUTSIDE THEN
        EXISTS_TAC `Sp:(A->bool)->bool` THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MP_TAC(ISPECL [`qb:A ring`; `S2:(A->bool)->bool`; `q:num`;
                     `v:A->bool`; `m:A->bool`; `d:A->A`]
        QBAR_INERTIA_GROUP_FIXES_MAXIMAL_UNRAMIFIED) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A)`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
        `hom_module_action (galois_group (subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A))
        (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)`;
                     `c2:(A->A)->(num->K)->num->K`]
        CROSSED_HOMOMORPHISM_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:(A->A)->(num->K)->num->K`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "val"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c0:(A->A)->(num->K)->num->K` o
    check (fun th -> is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "c")) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `c2:(A->A)->(num->K)->num->K`)) (concl th))) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `d:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:A->A) IN group_carrier(galois_group (subfield_generated
      (qb:A ring) {},qb) (I:A->A))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
        is_const t && fst(dest_const t) = "decomposition_group"))
        (concl th) && not(is_forall(concl th)))) THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "val" (MP_TAC o SPEC `d:A->A`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "act" (MP_TAC o SPEC `d:A->A`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c0:(A->A)->(num->K)->num->K) IN
    crossed_homomorphisms (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A)) (trace_zero_module (k:K
      ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) (Sp))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
      (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c0:(A->A)->(num->K)->num->K) IN continuous_crossed_homomorphisms
        (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
          (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
          (I:A->A) (Sp))) (I:A->A)) (krull_topology (subfield_generated (qb:A
          ring) {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A))
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action (galois_group (subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A))
          (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
          (r:(A->A)->K^2^2)) (matrix_action k r))` THEN
    SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group (subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) (I:A->A) (Sp))) (I:A->A)`; `trace_zero_module (k:K ring)
    (free_module k {i:num | i < 2})`; `hom_module_action (galois_group
    (subfield_generated (qb:A ring) {},subfield_generated qb
    (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) (I:A->A)
    (Sp))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
    (r:(A->A)->K^2^2)) (matrix_action k r)`;
                 `c0:(A->A)->(num->K)->num->K`]
    IN_PRINCIPAL_CROSSED_HOMOMORPHISMS_POINTWISE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`galois_group (subfield_generated (qb:A ring)
    {},subfield_generated qb (maximal_unramified_outside (subfield_generated
    (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A)`; `trace_zero_module (k:K ring)
    (free_module k {i:num | i < 2})`; `hom_module_action (galois_group
    (subfield_generated (qb:A ring) {},subfield_generated qb
    (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb) (I:A->A)
    (S2))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
    (r:(A->A)->K^2^2)) (matrix_action k r)`;
                 `c2:(A->A)->(num->K)->num->K`]
    IN_PRINCIPAL_CROSSED_HOMOMORPHISMS_POINTWISE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC `m0:(num->K)->num->K` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S2:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[group_epimorphism] o
    CONJUNCT1) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `h:A->A`) THEN
  FIRST_ASSUM(fun th -> if concl th =
      `(h:A->A) IN group_carrier(galois_group (subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) (S2))) (I:A->A))`
    then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  USE_THEN "val" (MP_TAC o SPEC `g:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "act" (MP_TAC o SPEC `g:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    free_in `S2:(A->bool)->bool` (lhs(concl th)) &&
    not(is_var(rhs(concl th))))) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Taylor-Wiles primes with the bound of Greenberg and Wiles. Let A be   *)
(* the auxiliary primes of ad0 for the set Sp and S1 = Sp u A. The set Q is  *)
(* a set of Taylor-Wiles primes for S1, so its number of elements is         *)
(* h^1 of the group unramified outside S1 with values in the dual of ad0     *)
(* with the cyclotomic twist, the same for every level n. The dual Selmer    *)
(* group at (Sp;Q) is 0 because a class of it inflates to S1 u Q. For the    *)
(* bound at (Sp;Q) the Selmer group inflates into the Selmer group at        *)
(* S1 u Q with the unramified classes at the primes of A; there the bound    *)
(* for arbitrary local conditions                                            *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_BOUND of FLT/gsbound.ml)          *)
(* holds with the dual Selmer group 0, the classes trivial at every place 0  *)
(* (they come from the group unramified outside Sp and are killed by A), and *)
(* the terms at A at most 0 (UNRAMIFIED_H1_BOUND).                           *)
(* ------------------------------------------------------------------------- *)

let TAYLOR_WILES_PRIMES_GW_BOUND_Q = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Sp:(A->bool)->bool)
   (Smin:num->bool) (p:num) (Vp:num->A->bool) (M:num->A->bool).
     (!m. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP m) /\
     FINITE Sp /\
     ideal_generated (ring_of_integers (subfield_generated qb {}))
     {ring_of_num qb p} IN
     Sp /\
     (!gq.
          r gq =
          r
          (\x.
               if x IN
                  maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp
               then gq x
               else x)) /\
     residual_galois_rep (subfield_generated qb {},qb) I k r /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r /\
     (!gq.
          gq IN group_carrier (galois_group (subfield_generated qb {},qb) I)
          ==> (?x y.
                   x IN ring_carrier k /\
                   y IN ring_carrier k /\
                   ring_matrix_trace k (r gq) = ring_add k x y /\
                   ring_matrix_det k (r gq) = ring_mul k x y)) /\
     (!u.
          u subgroup_of galois_group (subfield_generated qb {},qb) I /\
          {left_coset (galois_group (subfield_generated qb {},qb) I) gq u | gq
            |
          gq IN
          group_carrier (galois_group (subfield_generated qb {},qb) I)}
            HAS_SIZE
          2
          ==> absolutely_irreducible_group_module k
              (subgroup_generated
               (galois_group (subfield_generated qb {},qb) I)
              u)
              (free_module k {i | i < dimindex (:2)})
              (matrix_action k r)) /\
     ring_char qb = 0 /\
     algebraically_closed_field qb /\
     galois_extension (subfield_generated qb {},qb) I /\
     field k /\
     FINITE (ring_carrier k) /\
     ring_char k = p /\
     prime p /\
     ~(p = 2) /\
     FINITE Smin /\
     p IN Smin /\
     (!q.
          q IN Smin
          ==> prime q /\
              ideal_generated (ring_of_integers (subfield_generated qb {}))
              {ring_of_num qb q} IN
              Sp) /\
     (!P.
          P IN Sp
          ==> (?q.
                   q IN Smin /\
                   P =
                   ideal_generated
                   (ring_of_integers (subfield_generated qb {}))
                   {ring_of_num qb q})) /\
     (!Q.
          FINITE Q /\ (!q. q IN Q ==> prime q)
          ==> discrete_group_module k
              (galois_group
               (subfield_generated qb {},
                subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                (Sp UNION
                 {ideal_generated
                  (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb t} | t IN Q})))
              I)
              (krull_topology
               (subfield_generated qb {},
                subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                (Sp UNION
                 {ideal_generated
                  (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb t} | t IN Q})))
              I)
              (trace_zero_module k (free_module k {i | i < 2}))
              (hom_module_action
               (galois_group
                (subfield_generated qb {},
                 subfield_generated qb
                 (maximal_unramified_outside (subfield_generated qb {},qb) I
                 (Sp UNION
                  {ideal_generated
                   (ring_of_integers (subfield_generated qb {}))
                   {ring_of_num qb t} | t IN Q})))
               I)
               (free_module k {i | i < 2})
               (matrix_action k r)
              (matrix_action k r))) /\
     ~(p EXP 2 divides
       CARD
       (IMAGE (matrix_action k r)
       (group_carrier (galois_group (subfield_generated qb {},qb) I))))
     ==> (?rr.
              !n Tav.
                  FINITE Tav
                  ==> (?Q.
                           FINITE Q /\
                           CARD Q = rr /\
                           (!q.
                                q IN Q
                                ==> prime q /\
                                    ~(q IN Tav) /\
                                    (q == 1) (mod (p EXP n)) /\
                                    ~(ideal_generated
                                      (ring_of_integers
                                      (subfield_generated qb {}))
                                      {ring_of_num qb q} IN
                                      Sp) /\
                                    galois_rep_unramified_at
                                    (subfield_generated qb {},qb)
                                    I
                                    (general_linear_group k)
                                    r
                                    q /\
                                    (!v m f.
                                         valuation_lies_over qb (v,m) q /\
                                         is_frobenius_at
                                         (subfield_generated qb {},qb)
                                         I
                                         (v,m)
                                         q
                                         f
                                         ==> (?x y.
                                                  x IN ring_carrier k /\
                                                  y IN ring_carrier k /\
                                                  ~(x = y) /\
                                                  ring_matrix_trace k (r f) =
                                                  ring_add k x y /\
                                                  ring_matrix_det k (r f) =
                                                  ring_mul k x y))) /\
                           (!(Gv:num->(A->A)group) (topv:num->(A->A)topology)
                             (iv:num->(A->A)->A->A) (Sw:num->bool)
                (Lsd:num->(((num->A->A)->((num->K)->num->K)->K)->bool)->bool).
                                (!v.
                                     v IN Sw UNION Q
                                     ==> profinite_group (Gv v) (topv v) /\
                                         group_homomorphism
                                         (Gv v,
                                          galois_group
                                          (subfield_generated qb {},
                                           subfield_generated qb
                                           (maximal_unramified_outside
                                            (subfield_generated qb {},qb)
                                            I
                                           (Sp UNION
                                            {ideal_generated
                                             (ring_of_integers
                                             (subfield_generated qb {}))
                                             {ring_of_num qb t} | t IN Q})))
                                          I)
                                         (iv v) /\
                                         continuous_map
                                         (topv v,
                                          krull_topology
                                          (subfield_generated qb {},
                                           subfield_generated qb
                                           (maximal_unramified_outside
                                            (subfield_generated qb {},qb)
                                            I
                                           (Sp UNION
                                            {ideal_generated
                                             (ring_of_integers
                                             (subfield_generated qb {}))
                                             {ring_of_num qb t} | t IN Q})))
                                          I)
                                         (iv v)) /\
                                (!q.
                                     q IN Q
                                     ==> (?v m.
                                              valuation_lies_over qb (v,m) q
                                                /\
                                              IMAGE
                                              (\f x.
                                                   if x IN
                                                    maximal_unramified_outside
                                                      (subfield_generated qb
                                                       {},
                                                       qb)
                                                      I
                                                      (Sp UNION
                                                       {ideal_generated
                                                        (ring_of_integers
                                                        (subfield_generated
                                                         qb
                                                        {}))
                                                        {ring_of_num qb t} |
                                                       t IN
                                                       Q})
                                                   then f x
                                                   else x)
                                              (group_carrier
                                              (decomposition_group
                                               (subfield_generated qb {},qb)
                                               I
                                              (m INTER
                                               ring_carrier
                                               (ring_of_integers qb)))) SUBSET
                                              IMAGE (iv q)
                                              (group_carrier (Gv q)))) /\
                                (!v.
                                     v IN Sw
                                     ==> Lsd v =
                                         group_carrier
                                         (FST
                                         (group_continuous_cohomology (Gv v)
                                          (topv v)
                                          (dual_module k
                                          (trace_zero_module k
                                          (free_module k {i | i < 2})))
                                          (\gq.
                                               hom_module_action
                                               (galois_group
                                                (subfield_generated qb {},
                                                 subfield_generated qb
                                                 (maximal_unramified_outside
                                                  (subfield_generated qb {},
                                                   qb)
                                                  I
                                                 (Sp UNION
                                                  {ideal_generated
                                                   (ring_of_integers
                                                   (subfield_generated qb {}))
                                                   {ring_of_num qb t} |
                                                  t IN
                                                  Q})))
                                               I)
                                               (trace_zero_module k
                                               (free_module k {i | i < 2}))
                                               (hom_module_action
                                                (galois_group
                                                 (subfield_generated qb {},
                                                  subfield_generated qb
                                                  (maximal_unramified_outside
                                                   (subfield_generated qb {},
                                                    qb)
                                                   I
                                                  (Sp UNION
                                                   {ideal_generated
                                                    (ring_of_integers
                                                    (subfield_generated qb
                                                    {}))
                                                    {ring_of_num qb t} |
                                                   t IN
                                                   Q})))
                                                I)
                                                (free_module k {i | i < 2})
                                                (matrix_action k r)
                                               (matrix_action k r))
                                               (\gq.
                                                    ring_mul k
                                                    (ring_of_int k
                                                    (cyclotomic_character qb
                                                     p
                                                    gq)))
                                               (iv v gq))
                                         1))) /\
                                (!v.
                                     v IN Q
                                     ==> Lsd v =
                                         {group_id
                                          (FST
                                          (group_continuous_cohomology (Gv v)
                                           (topv v)
                                           (dual_module k
                                           (trace_zero_module k
                                           (free_module k {i | i < 2})))
                                           (\gq.
                                                hom_module_action
                                                (galois_group
                                                 (subfield_generated qb {},
                                                  subfield_generated qb
                                                  (maximal_unramified_outside
                                                   (subfield_generated qb {},
                                                    qb)
                                                   I
                                                  (Sp UNION
                                                   {ideal_generated
                                                    (ring_of_integers
                                                    (subfield_generated qb
                                                    {}))
                                                    {ring_of_num qb t} |
                                                   t IN
                                                   Q})))
                                                I)
                                                (trace_zero_module k
                                                (free_module k {i | i < 2}))
                                                (hom_module_action
                                                 (galois_group
                                                  (subfield_generated qb {},
                                                   subfield_generated qb
                                                   (maximal_unramified_outside
                                                    (subfield_generated qb {},
                                                     qb)
                                                    I
                                                   (Sp UNION
                                                    {ideal_generated
                                                     (ring_of_integers
                                                     (subfield_generated qb
                                                     {}))
                                                     {ring_of_num qb t} |
                                                    t IN
                                                    Q})))
                                                 I)
                                                 (free_module k {i | i < 2})
                                                 (matrix_action k r)
                                                (matrix_action k r))
                                                (\gq.
                                                     ring_mul k
                                                     (ring_of_int k
                                                     (cyclotomic_character qb
                                                      p
                                                     gq)))
                                                (iv v gq))
                                          1))})
                                ==> module_dimension k
                                    (subgroup_generated
                                     (FST
                                     (group_continuous_cohomology
                                      (galois_group
                                       (subfield_generated qb {},
                                        subfield_generated qb
                                        (maximal_unramified_outside
                                         (subfield_generated qb {},qb)
                                         I
                                        (Sp UNION
                                         {ideal_generated
                                          (ring_of_integers
                                          (subfield_generated qb {}))
                                          {ring_of_num qb t} | t IN Q})))
                                      I)
                                      (krull_topology
                                       (subfield_generated qb {},
                                        subfield_generated qb
                                        (maximal_unramified_outside
                                         (subfield_generated qb {},qb)
                                         I
                                        (Sp UNION
                                         {ideal_generated
                                          (ring_of_integers
                                          (subfield_generated qb {}))
                                          {ring_of_num qb t} | t IN Q})))
                                      I)
                                      (dual_module k
                                      (trace_zero_module k
                                      (free_module k {i | i < 2})))
                                      (hom_module_action
                                       (galois_group
                                        (subfield_generated qb {},
                                         subfield_generated qb
                                         (maximal_unramified_outside
                                          (subfield_generated qb {},qb)
                                          I
                                         (Sp UNION
                                          {ideal_generated
                                           (ring_of_integers
                                           (subfield_generated qb {}))
                                           {ring_of_num qb t} | t IN Q})))
                                       I)
                                       (trace_zero_module k
                                       (free_module k {i | i < 2}))
                                       (hom_module_action
                                        (galois_group
                                         (subfield_generated qb {},
                                          subfield_generated qb
                                          (maximal_unramified_outside
                                           (subfield_generated qb {},qb)
                                           I
                                          (Sp UNION
                                           {ideal_generated
                                            (ring_of_integers
                                            (subfield_generated qb {}))
                                            {ring_of_num qb t} | t IN Q})))
                                        I)
                                        (free_module k {i | i < 2})
                                        (matrix_action k r)
                                       (matrix_action k r))
                                      (\gq.
                                           ring_mul k
                                           (ring_of_int k
                                           (cyclotomic_character qb p gq))))
                                     1))
                                     {y | y IN
                                          group_carrier
                                          (FST
                                          (group_continuous_cohomology
                                           (galois_group
                                            (subfield_generated qb {},
                                             subfield_generated qb
                                             (maximal_unramified_outside
                                              (subfield_generated qb {},qb)
                                              I
                                             (Sp UNION
                                              {ideal_generated
                                               (ring_of_integers
                                               (subfield_generated qb {}))
                                               {ring_of_num qb t} | t IN Q})))
                                           I)
                                           (krull_topology
                                            (subfield_generated qb {},
                                             subfield_generated qb
                                             (maximal_unramified_outside
                                              (subfield_generated qb {},qb)
                                              I
                                             (Sp UNION
                                              {ideal_generated
                                               (ring_of_integers
                                               (subfield_generated qb {}))
                                               {ring_of_num qb t} | t IN Q})))
                                           I)
                                           (dual_module k
                                           (trace_zero_module k
                                           (free_module k {i | i < 2})))
                                           (hom_module_action
                                            (galois_group
                                             (subfield_generated qb {},
                                              subfield_generated qb
                                              (maximal_unramified_outside
                                               (subfield_generated qb {},qb)
                                               I
                                              (Sp UNION
                                               {ideal_generated
                                                (ring_of_integers
                                                (subfield_generated qb {}))
                                                {ring_of_num qb t} | t IN
                                                  Q})))
                                            I)
                                            (trace_zero_module k
                                            (free_module k {i | i < 2}))
                                            (hom_module_action
                                             (galois_group
                                              (subfield_generated qb {},
                                               subfield_generated qb
                                               (maximal_unramified_outside
                                                (subfield_generated qb {},qb)
                                                I
                                               (Sp UNION
                                                {ideal_generated
                                                 (ring_of_integers
                                                 (subfield_generated qb {}))
                                                 {ring_of_num qb t} |
                                                t IN Q})))
                                             I)
                                             (free_module k {i | i < 2})
                                             (matrix_action k r)
                                            (matrix_action k r))
                                           (\gq.
                                                ring_mul k
                                                (ring_of_int k
                                                (cyclotomic_character qb p
                                                gq))))
                                          1)) /\
                                          (!v.
                                               v IN Sw UNION Q
                                ==> group_continuous_compatible_cohomology_map
                                                   (Gv v)
                                                   (topv v)
                                                   (dual_module k
                                                   (trace_zero_module k
                                                   (free_module k
                                                   {i | i < 2})))
                                                   (\gq.
                                                        hom_module_action
                                                        (galois_group
                                                         (subfield_generated
                                                          qb
                                                          {},
                                                          subfield_generated
                                                          qb
                                                   (maximal_unramified_outside
                                                           (subfield_generated
                                                            qb
                                                            {},
                                                            qb)
                                                           I
                                                          (Sp UNION
                                                           {ideal_generated
                                                            (ring_of_integers
                                                           (subfield_generated
                                                             qb
                                                            {}))
                                                            {ring_of_num qb t}
                                                              |
                                                           t IN
                                                           Q})))
                                                        I)
                                                        (trace_zero_module k
                                                        (free_module k
                                                        {i | i < 2}))
                                                        (hom_module_action
                                                         (galois_group
                                                          (subfield_generated
                                                           qb
                                                           {},
                                                           subfield_generated
                                                           qb
                                                   (maximal_unramified_outside
                                                           (subfield_generated
                                                             qb
                                                             {},
                                                             qb)
                                                            I
                                                           (Sp UNION
                                                            {ideal_generated
                                                             (ring_of_integers
                                                           (subfield_generated
                                                              qb
                                                             {}))
                                                             {ring_of_num qb
                                                              t} | t IN Q})))
                                                         I)
                                                         (free_module k
                                                         {i | i < 2})
                                                         (matrix_action k r)
                                                        (matrix_action k r))
                                                        (\gq.
                                                             ring_mul k
                                                             (ring_of_int k
                                                         (cyclotomic_character
                                                              qb
                                                              p
                                                             gq)))
                                                        (iv v gq))
                                                   1
                                                   (iv v)
                                                   (\x. x)
                                                   y IN
                                                   Lsd v)},
                                     SND
                                     (group_continuous_cohomology
                                      (galois_group
                                       (subfield_generated qb {},
                                        subfield_generated qb
                                        (maximal_unramified_outside
                                         (subfield_generated qb {},qb)
                                         I
                                        (Sp UNION
                                         {ideal_generated
                                          (ring_of_integers
                                          (subfield_generated qb {}))
                                          {ring_of_num qb t} | t IN Q})))
                                      I)
                                      (krull_topology
                                       (subfield_generated qb {},
                                        subfield_generated qb
                                        (maximal_unramified_outside
                                         (subfield_generated qb {},qb)
                                         I
                                        (Sp UNION
                                         {ideal_generated
                                          (ring_of_integers
                                          (subfield_generated qb {}))
                                          {ring_of_num qb t} | t IN Q})))
                                      I)
                                      (dual_module k
                                      (trace_zero_module k
                                      (free_module k {i | i < 2})))
                                      (hom_module_action
                                       (galois_group
                                        (subfield_generated qb {},
                                         subfield_generated qb
                                         (maximal_unramified_outside
                                          (subfield_generated qb {},qb)
                                          I
                                         (Sp UNION
                                          {ideal_generated
                                           (ring_of_integers
                                           (subfield_generated qb {}))
                                           {ring_of_num qb t} | t IN Q})))
                                       I)
                                       (trace_zero_module k
                                       (free_module k {i | i < 2}))
                                       (hom_module_action
                                        (galois_group
                                         (subfield_generated qb {},
                                          subfield_generated qb
                                          (maximal_unramified_outside
                                           (subfield_generated qb {},qb)
                                           I
                                          (Sp UNION
                                           {ideal_generated
                                            (ring_of_integers
                                            (subfield_generated qb {}))
                                            {ring_of_num qb t} | t IN Q})))
                                        I)
                                        (free_module k {i | i < 2})
                                        (matrix_action k r)
                                       (matrix_action k r))
                                      (\gq.
                                           ring_mul k
                                           (ring_of_int k
                                           (cyclotomic_character qb p gq))))
                                     1)) =
                                    0) /\
                           (!(c:A->A) (iota0:A->complex) (Gv:num->(A->A)group)
                             (topv:num->(A->A)topology) (iv:num->(A->A)->A->A)
                        (L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool)
                (Lsd:num->(((num->A->A)->((num->K)->num->K)->K)->bool)->bool).
                                (!v.
                                     v IN Smin UNION Q
                                     ==> valuation_lies_over qb (Vp v,M v) v)
                                       /\
                                c IN
                                group_carrier
                                (galois_group (subfield_generated qb {},qb)
                                I) /\
                                ring_monomorphism (qb,complex_ring) iota0 /\
                                (!x.
                                     x IN ring_carrier qb
                                     ==> iota0 (c x) = cnj (iota0 x)) /\
                                group_mul
                                (galois_group (subfield_generated qb {},qb)
                                I)
                                c
                                c =
                                group_id
                                (galois_group (subfield_generated qb {},qb)
                                I) /\
                                ~(c =
                                  group_id
                                  (galois_group (subfield_generated qb {},qb)
                                  I)) /\
                                Gv 0 =
                                subgroup_generated
                                (galois_group (subfield_generated qb {},qb)
                                I)
                                {c} /\
                                topv 0 =
                                discrete_topology (group_carrier (Gv 0)) /\
                                (!v.
                                     v IN Smin UNION Q
                                     ==> Gv v =
                                         decomposition_group
                                         (subfield_generated qb {},qb)
                                         I
                                         (M v INTER
                                          ring_carrier (ring_of_integers qb))
                                            /\
                                         topv v =
                                         subtopology
                                         (krull_topology
                                          (subfield_generated qb {},qb)
                                         I)
                                         (group_carrier (Gv v))) /\
                                (!v.
                                     iv v =
                                     (\f x.
                                          if x IN
                                             maximal_unramified_outside
                                             (subfield_generated qb {},qb)
                                             I
                                             (Sp UNION
                                              {ideal_generated
                                               (ring_of_integers
                                               (subfield_generated qb {}))
                                               {ring_of_num qb t} | t IN Q})
                                          then f x
                                          else x)) /\
                                (!v.
                                     v IN 0 INSERT Smin
                                     ==> L v =
                                         {group_id
                                          (FST
                                          (group_continuous_cohomology (Gv v)
                                           (topv v)
                                           (trace_zero_module k
                                           (free_module k {i | i < 2}))
                                           (\gq.
                                                hom_module_action
                                                (galois_group
                                                 (subfield_generated qb {},
                                                  subfield_generated qb
                                                  (maximal_unramified_outside
                                                   (subfield_generated qb {},
                                                    qb)
                                                   I
                                                  (Sp UNION
                                                   {ideal_generated
                                                    (ring_of_integers
                                                    (subfield_generated qb
                                                    {}))
                                                    {ring_of_num qb t} |
                                                   t IN
                                                   Q})))
                                                I)
                                                (free_module k {i | i < 2})
                                                (matrix_action k r)
                                                (matrix_action k r)
                                                (iv v gq))
                                          1))} /\
                                         Lsd v =
                                         group_carrier
                                         (FST
                                         (group_continuous_cohomology (Gv v)
                                          (topv v)
                                          (dual_module k
                                          (trace_zero_module k
                                          (free_module k {i | i < 2})))
                                          (\gq.
                                               hom_module_action
                                               (galois_group
                                                (subfield_generated qb {},
                                                 subfield_generated qb
                                                 (maximal_unramified_outside
                                                  (subfield_generated qb {},
                                                   qb)
                                                  I
                                                 (Sp UNION
                                                  {ideal_generated
                                                   (ring_of_integers
                                                   (subfield_generated qb {}))
                                                   {ring_of_num qb t} |
                                                  t IN
                                                  Q})))
                                               I)
                                               (trace_zero_module k
                                               (free_module k {i | i < 2}))
                                               (hom_module_action
                                                (galois_group
                                                 (subfield_generated qb {},
                                                  subfield_generated qb
                                                  (maximal_unramified_outside
                                                   (subfield_generated qb {},
                                                    qb)
                                                   I
                                                  (Sp UNION
                                                   {ideal_generated
                                                    (ring_of_integers
                                                    (subfield_generated qb
                                                    {}))
                                                    {ring_of_num qb t} |
                                                   t IN
                                                   Q})))
                                                I)
                                                (free_module k {i | i < 2})
                                                (matrix_action k r)
                                               (matrix_action k r))
                                               (\gq.
                                                    ring_mul k
                                                    (ring_of_int k
                                                    (cyclotomic_character qb
                                                     p
                                                    gq)))
                                               (iv v gq))
                                         1))) /\
                                (!v.
                                     v IN Q
                                     ==> L v =
                                         group_carrier
                                         (FST
                                         (group_continuous_cohomology (Gv v)
                                          (topv v)
                                          (trace_zero_module k
                                          (free_module k {i | i < 2}))
                                          (\gq.
                                               hom_module_action
                                               (galois_group
                                                (subfield_generated qb {},
                                                 subfield_generated qb
                                                 (maximal_unramified_outside
                                                  (subfield_generated qb {},
                                                   qb)
                                                  I
                                                 (Sp UNION
                                                  {ideal_generated
                                                   (ring_of_integers
                                                   (subfield_generated qb {}))
                                                   {ring_of_num qb t} |
                                                  t IN
                                                  Q})))
                                               I)
                                               (free_module k {i | i < 2})
                                               (matrix_action k r)
                                               (matrix_action k r)
                                               (iv v gq))
                                         1)) /\
                                         Lsd v =
                                         {group_id
                                          (FST
                                          (group_continuous_cohomology (Gv v)
                                           (topv v)
                                           (dual_module k
                                           (trace_zero_module k
                                           (free_module k {i | i < 2})))
                                           (\gq.
                                                hom_module_action
                                                (galois_group
                                                 (subfield_generated qb {},
                                                  subfield_generated qb
                                                  (maximal_unramified_outside
                                                   (subfield_generated qb {},
                                                    qb)
                                                   I
                                                  (Sp UNION
                                                   {ideal_generated
                                                    (ring_of_integers
                                                    (subfield_generated qb
                                                    {}))
                                                    {ring_of_num qb t} |
                                                   t IN
                                                   Q})))
                                                I)
                                                (trace_zero_module k
                                                (free_module k {i | i < 2}))
                                                (hom_module_action
                                                 (galois_group
                                                  (subfield_generated qb {},
                                                   subfield_generated qb
                                                   (maximal_unramified_outside
                                                    (subfield_generated qb {},
                                                     qb)
                                                    I
                                                   (Sp UNION
                                                    {ideal_generated
                                                     (ring_of_integers
                                                     (subfield_generated qb
                                                     {}))
                                                     {ring_of_num qb t} |
                                                    t IN
                                                    Q})))
                                                 I)
                                                 (free_module k {i | i < 2})
                                                 (matrix_action k r)
                                                (matrix_action k r))
                                                (\gq.
                                                     ring_mul k
                                                     (ring_of_int k
                                                     (cyclotomic_character qb
                                                      p
                                                     gq)))
                                                (iv v gq))
                                          1))})
                                ==> greenberg_wiles_bound_q k
                                    (galois_group
                                     (subfield_generated qb {},
                                      subfield_generated qb
                                      (maximal_unramified_outside
                                       (subfield_generated qb {},qb)
                                       I
                                      (Sp UNION
                                       {ideal_generated
                                        (ring_of_integers
                                        (subfield_generated qb {}))
                                        {ring_of_num qb t} | t IN Q})))
                                     I,
                                     krull_topology
                                     (subfield_generated qb {},
                                      subfield_generated qb
                                      (maximal_unramified_outside
                                       (subfield_generated qb {},qb)
                                       I
                                      (Sp UNION
                                       {ideal_generated
                                        (ring_of_integers
                                        (subfield_generated qb {}))
                                        {ring_of_num qb t} | t IN Q})))
                                     I)
                                    (Gv,topv,iv)
                                    (0 INSERT Smin UNION Q,p,0)
                                    (trace_zero_module k
                                     (free_module k {i | i < 2}),
                                     hom_module_action
                                     (galois_group
                                      (subfield_generated qb {},
                                       subfield_generated qb
                                       (maximal_unramified_outside
                                        (subfield_generated qb {},qb)
                                        I
                                       (Sp UNION
                                        {ideal_generated
                                         (ring_of_integers
                                         (subfield_generated qb {}))
                                         {ring_of_num qb t} | t IN Q})))
                                     I)
                                     (free_module k {i | i < 2})
                                     (matrix_action k r)
                                     (matrix_action k r))
                                    (dual_module k
                                     (trace_zero_module k
                                     (free_module k {i | i < 2})),
                                     hom_module_action
                                     (galois_group
                                      (subfield_generated qb {},
                                       subfield_generated qb
                                       (maximal_unramified_outside
                                        (subfield_generated qb {},qb)
                                        I
                                       (Sp UNION
                                        {ideal_generated
                                         (ring_of_integers
                                         (subfield_generated qb {}))
                                         {ring_of_num qb t} | t IN Q})))
                                     I)
                                     (trace_zero_module k
                                     (free_module k {i | i < 2}))
                                     (hom_module_action
                                      (galois_group
                                       (subfield_generated qb {},
                                        subfield_generated qb
                                        (maximal_unramified_outside
                                         (subfield_generated qb {},qb)
                                         I
                                        (Sp UNION
                                         {ideal_generated
                                          (ring_of_integers
                                          (subfield_generated qb {}))
                                          {ring_of_num qb t} | t IN Q})))
                                      I)
                                      (free_module k {i | i < 2})
                                      (matrix_action k r)
                                     (matrix_action k r))
                                     (\gq.
                                          ring_mul k
                                          (ring_of_int k
                                          (cyclotomic_character qb p gq))))
                                    L
                                    Lsd)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(LABEL_TAC "smin1" o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "q" &&
    free_in `Smin:num->bool` (concl th))) THEN
  FIRST_ASSUM(LABEL_TAC "smin2" o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "P")) THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th ->
    let t = concl th in is_forall t &&
    (let b = snd(dest_forall t) in
     is_eq b && is_comb(rhs b) && is_abs(rand(rhs b))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[residual_galois_rep] o check (fun th -> can (find_term
      (fun t -> is_const t && fst(dest_const t) = "residual_galois_rep"))
      (concl th))) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[EXP_1] o SPEC `1:num` o
    check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[FINITE_EMPTY; NOT_IN_EMPTY; SIMPLE_IMAGE; IMAGE_CLAUSES;
                 UNION_EMPTY] o
    SPEC `{}:num->bool` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "Q")) THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `Sp:(A->bool)->bool`; `p:num`]
    TRACE_ZERO_COHOMOLOGY_1_AUXILIARY_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "aprime") (LABEL_TAC "akill")))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module] o check (fun th ->
      not(is_forall(concl th)))) THEN
  SUBGOAL_THEN
   `FINITE((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb (t)} | t IN
     (A:num->bool)}) /\
    Sp SUBSET Sp UNION {ideal_generated (ring_of_integers (subfield_generated
      (qb:A ring) {})) {ring_of_num qb (t)} | t IN (A:num->bool)} /\
    ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
      {ring_of_num qb (p)} IN Sp UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb (t)} | t IN
      (A:num->bool)} /\
    (!a. a IN A ==> ideal_generated (ring_of_integers (subfield_generated (qb:A
      ring) {})) {ring_of_num qb (a)} IN Sp UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
      (t)} | t IN (A:num->bool)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE; IN_UNION] THEN
    SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `S1 = (Sp:(A->bool)->bool) UNION {ideal_generated
    (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb (t)}
    | t IN (A:num->bool)}`
  THEN
  MP_TAC(ISPECL [`qb:A ring`; `r:(A->A)->K^2^2`; `Sp:(A->bool)->bool`;
                 `S1:(A->bool)->bool`]
    GALOIS_REP_FACTOR_UNRAMIFIED_OUTSIDE_MONO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o GSYM)] THEN
  EXISTS_TAC
   `module_dimension k (group_continuous_cohomology (galois_group
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) (S1))) (I:A->A)) (krull_topology (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) (S1))) (I:A->A)) (dual_module (k:K ring)
     (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})))
     (hom_module_action (galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) (S1))) (I:A->A)) (trace_zero_module (k:K ring)
     (free_module k {i:num | i < 2})) (hom_module_action (galois_group
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) (S1))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g:A->A.
     ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A ring) p
     g)))) 1)` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `Tav:num->bool`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S1:(A->bool)->bool`; `p:num`; `n:num`; `Tav:num->bool`]
    TAYLOR_WILES_PRIMES_LOCALLY_TRIVIAL_Q) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      FIRST_X_ASSUM(MP_TAC o check (fun th' -> is_neg(concl th') &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "EXP")) (concl th'))) THEN
      REWRITE_TAC[th]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "qcl") (LABEL_TAC "qkill"))))) THEN
  EXISTS_TAC `Q:num->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q. q IN Q
        ==> prime q /\ ~(ideal_generated (ring_of_integers (subfield_generated
          (qb:A ring) {})) {ring_of_num qb (q)} IN (Sp:(A->bool)->bool)) /\
            ~(ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
              {})) {ring_of_num qb (q)} IN (S1:(A->bool)->bool))`
  (LABEL_TAC "qpr") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qcl" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qcl" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "qpr" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TAYLOR_WILES_DUAL_SELMER_VANISHING THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      USE_THEN "qpr" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC TAYLOR_WILES_LOCALLY_TRIVIAL_PULLBACK THEN
    EXISTS_TAC `S1:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qpr" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`c:A->A`; `iota0:A->complex`; `Gv:num->(A->A)group`;
    `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`;
    `L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool`;
    `Lsd:num->(((num->A->A)->((num->K)->num->K)->K)->bool)->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(LABEL_TAC "L0" o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && is_binary "IN" (lhand b) &&
     rand(lhand b) = `0 INSERT (Smin:num->bool)` &&
     free_in `L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool` b))) THEN
  FIRST_ASSUM(LABEL_TAC "LQ" o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && is_binary "IN" (lhand b) &&
     rand(lhand b) = `Q:num->bool` &&
     free_in `L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool` b))) THEN
  SUBGOAL_THEN `!q:num. q IN Q ==> prime q` ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qpr" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `Q:num->bool` o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "Q")) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(FST(trace_zero_module (k:K ring)
    (free_module k {i:num | i < 2}))))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_TRACE_ZERO_MODULE_2 THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE((0 INSERT Smin) UNION (Q:num->bool)) /\ p IN (0 INSERT Smin) UNION
     (Q:num->bool) /\ 0 IN (0 INSERT Smin) UNION (Q:num->bool) /\
    (!q. q IN (0 INSERT Smin) UNION (Q:num->bool) ==> q = 0 \/ prime q)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; FINITE_INSERT; IN_UNION; IN_INSERT] THEN
    USE_THEN "smin1" MP_TAC THEN
    UNDISCH_TAC `!q:num. q IN Q ==> prime q` THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN (Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (Q:num->bool)} <=>
        ?q. q IN (0 INSERT Smin) UNION (Q:num->bool) /\ ~(q = 0) /\ P =
          ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
          {})) {ring_of_num qb (q)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_INSERT; IN_ELIM_THM] THEN
    USE_THEN "smin1" MP_TAC THEN USE_THEN "smin2" MP_TAC THEN
    UNDISCH_TAC `!q:num. q IN Q ==> prime q` THEN
    MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN (0 INSERT Smin) UNION (Q:num->bool) /\ ~(q = 0)
        ==> valuation_lies_over (qb:A ring) (Vp q,M q) q /\
            (Gv:num->(A->A)group) q = decomposition_group (subfield_generated
              (qb:A ring) {},qb) (I:A->A) ((M q) INTER ring_carrier
              (ring_of_integers qb)) /\
            (topv:num->(A->A)topology) q =
            subtopology (krull_topology (subfield_generated (qb:A ring) {},qb)
              (I:A->A)) (group_carrier(Gv q))`
  (LABEL_TAC "plc1") THENL
   [X_GEN_TAC `q:num` THEN REWRITE_TAC[IN_UNION; IN_INSERT] THEN
    ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:num) IN Smin UNION Q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_UNION]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(PURE_REWRITE_RULE[ETA_AX] (ISPECL
   [`p:num`; `qb:A ring`; `(0 INSERT Smin) UNION (Q:num->bool)`;
     `(Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (Q:num->bool)}`; `Vp:num->A->bool`;
    `M:num->A->bool`; `c:A->A`; `Gv:num->(A->A)group`;
    `topv:num->(A->A)topology`; `iv:num->(A->A)->A->A`; `k:K ring`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i <
      2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)`;
      `iota0:A->complex`]
   GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COHOMOLOGY_FINITE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "fin1")] THEN
  REWRITE_TAC[greenberg_wiles_bound_q] THEN CONJ_TAC THENL
   [USE_THEN "fin1" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?VA MA. !a. a IN A
                ==> valuation_lies_over (qb:A ring)
                      ((VA:num->A->bool) a,(MA:num->A->bool) a) a`
  (X_CHOOSE_THEN `VA:num->A->bool` (X_CHOOSE_THEN `MA:num->A->bool`
    (LABEL_TAC "vma"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `a:num` THEN
    ASM_CASES_TAC `(a:num) IN A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`qb:A ring`; `a:num`] VALUATION_SUBRING_OVER_PRIME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "aprime" (MP_TAC o SPEC `a:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[valuation_lies_over] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    SIMP_TAC[INT_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN A
        ==> prime a /\ ~(a = 0) /\ ~(a IN (0 INSERT Smin) UNION (Q:num->bool))
          /\ ~(ideal_generated (ring_of_integers (subfield_generated (qb:A
          ring) {})) {ring_of_num qb (a)} IN (Sp:(A->bool)->bool) UNION
          {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
          {})) {ring_of_num qb t} | t IN (Q:num->bool)}) /\
            ~(ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
              {})) {ring_of_num qb (a)} IN (Sp:(A->bool)->bool))`
  (LABEL_TAC "adis") THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    USE_THEN "aprime" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:num` o check (fun th ->
      is_forall(concl th) &&
      (let b = snd(dest_forall(concl th)) in
       is_imp b && is_binary "IN" (rand b) &&
       rand(rand b) = `S1:(A->bool)->bool`))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "smin1" MP_TAC THEN USE_THEN "qpr" MP_TAC THEN
    REWRITE_TAC[IN_UNION; IN_INSERT; IN_ELIM_THM] THEN
    SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC
   `Vp2 = \v:num. if v IN A then (VA:num->A->bool) v else Vp v` THEN
  ABBREV_TAC
   `M2 = \v:num. if v IN A then (MA:num->A->bool) v else M v` THEN
  ABBREV_TAC
   `Gv2 = \v:num. if v IN A then decomposition_group (subfield_generated (qb:A
     ring) {},qb) (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
     (ring_of_integers qb))
                  else (Gv:num->(A->A)group) v` THEN
  ABBREV_TAC
   `topv2 = \v:num. if v IN A then subtopology (krull_topology
     (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
     (decomposition_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
     (((MA:num->A->bool) v) INTER ring_carrier (ring_of_integers qb))))
                    else (topv:num->(A->A)topology) v` THEN
  ABBREV_TAC `iv2 = \v:num. (\f x. if x IN maximal_unramified_outside
    (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
    {ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
    {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)}) then f x else
    x)` THEN
  SUBGOAL_THEN
   `(!v. v IN A
         ==> (Vp2:num->A->bool) v = VA v /\ (M2:num->A->bool) v = MA v /\
             (Gv2:num->(A->A)group) v = decomposition_group (subfield_generated
               (qb:A ring) {},qb) (I:A->A) (((MA:num->A->bool) v) INTER
               ring_carrier (ring_of_integers qb)) /\
             (topv2:num->(A->A)topology) v = subtopology (krull_topology
               (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
               (decomposition_group (subfield_generated (qb:A ring) {},qb)
               (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
               (ring_of_integers qb))))) /\
    (!v. ~(v IN A)
         ==> (Vp2:num->A->bool) v = Vp v /\ (M2:num->A->bool) v = M v /\
             (Gv2:num->(A->A)group) v = Gv v /\
             (topv2:num->(A->A)topology) v = topv v) /\
    (!v. (iv2:num->(A->A)->A->A) v = (\f x. if x IN maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
      UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
      {})) {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)}) then f
      x else x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "cA")
    (CONJUNCTS_THEN2 (LABEL_TAC "cN") ASSUME_TAC)) THENL
   [MAP_EVERY EXPAND_TAC ["Vp2"; "M2"; "Gv2"; "topv2"; "iv2"] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool)) /\ p IN
     ((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool) /\ 0 IN ((0
     INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool) /\ ~(0 IN A) /\
    (!q. q IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool) ==> q =
      0 \/ prime q) /\
    (!q. q IN A UNION Q ==> prime q) /\ FINITE(A UNION (Q:num->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; FINITE_INSERT; IN_UNION; IN_INSERT] THEN
    USE_THEN "smin1" MP_TAC THEN USE_THEN "adis" MP_TAC THEN
    UNDISCH_TAC `!q:num. q IN Q ==> prime q` THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN (Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (A:num->bool) UNION (Q:num->bool)} <=>
        ?q. q IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool) /\
          ~(q = 0) /\ P = ideal_generated (ring_of_integers (subfield_generated
          (qb:A ring) {})) {ring_of_num qb (q)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_INSERT; IN_ELIM_THM] THEN
    USE_THEN "smin1" MP_TAC THEN USE_THEN "smin2" MP_TAC THEN
    USE_THEN "adis" MP_TAC THEN
    UNDISCH_TAC `!q:num. q IN Q ==> prime q` THEN
    SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool) /\ ~(q =
     0)
        ==> valuation_lies_over (qb:A ring) (Vp2 q,M2 q) q /\
            (Gv2:num->(A->A)group) q = decomposition_group (subfield_generated
              (qb:A ring) {},qb) (I:A->A) (((M2:num->A->bool) q) INTER
              ring_carrier (ring_of_integers qb)) /\
            (topv2:num->(A->A)topology) q =
            subtopology (krull_topology (subfield_generated (qb:A ring) {},qb)
              (I:A->A)) (group_carrier(Gv2 q))`
  (LABEL_TAC "plc2") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(q:num) IN A` THENL
     [ASM_SIMP_TAC[] THEN USE_THEN "vma" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `(q:num) IN (0 INSERT Smin) UNION (Q:num->bool)` ASSUME_TAC
        THENL
       [UNDISCH_TAC `(q:num) IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION
         (A:num->bool)` THEN ASM_REWRITE_TAC[IN_UNION];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Gv2:num->(A->A)group) 0 = subgroup_generated (galois_group
     (subfield_generated (qb:A ring) {},qb) (I:A->A)) {c} /\
    (topv2:num->(A->A)topology) 0 =
    discrete_topology(group_carrier(Gv2 0))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `(A:num->bool) UNION Q` o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "Q")) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(PURE_REWRITE_RULE[ETA_AX] (ISPECL
   [`p:num`; `qb:A ring`; `((0 INSERT Smin) UNION (Q:num->bool)) UNION
     (A:num->bool)`; `(Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}`; `Vp2:num->A->bool`;
    `M2:num->A->bool`; `c:A->A`; `Gv2:num->(A->A)group`;
    `topv2:num->(A->A)topology`; `iv2:num->(A->A)->A->A`; `k:K ring`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)`; `iota0:A->complex`]
   GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COHOMOLOGY_FINITE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "fin2")] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool)`;
     `(Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (A:num->bool) UNION (Q:num->bool)}`; `Vp2:num->A->bool`;
     `M2:num->A->bool`;
    `c:A->A`; `Gv2:num->(A->A)group`; `topv2:num->(A->A)topology`;
    `iv2:num->(A->A)->A->A`]
   GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "pl2")] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `(0 INSERT Smin) UNION (Q:num->bool)`; `(Sp:(A->bool)->bool)
     UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
     {})) {ring_of_num qb t} | t IN (Q:num->bool)}`; `Vp:num->A->bool`;
     `M:num->A->bool`;
    `c:A->A`; `Gv:num->(A->A)group`; `topv:num->(A->A)topology`;
    `iv:num->(A->A)->A->A`]
   GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "pl1")] THEN
  SUBGOAL_THEN
   `(Sp:(A->bool)->bool) SUBSET (Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (Q:num->bool)} /\ Sp SUBSET (Sp:(A->bool)->bool) UNION
     {ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
     {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)} /\
    (Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (Q:num->bool)} SUBSET (Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)} /\
    profinite_group (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (Q:num->bool)}))) (I:A->A)) (krull_topology (subfield_generated
      (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
      UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
      {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A)) /\
    profinite_group (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (krull_topology
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. (r:(A->A)->K^2^2) ((\x. if x IN maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
     UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
     {})) {ring_of_num qb t} | t IN (Q:num->bool)}) then g x else x)) = r g) /\
    (!g. (r:(A->A)->K^2^2) ((\x. if x IN maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
      UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
      {})) {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)}) then g
      x else x)) = r g)`
  (CONJUNCTS_THEN2 (LABEL_TAC "rI") (LABEL_TAC "rJ")) THENL
   [CONJ_TAC THEN GEN_TAC THEN CONV_TAC SYM_CONV THEN
    SPEC_TAC(`g:A->A`,`g:A->A`) THEN
    MATCH_MP_TAC GALOIS_REP_FACTOR_UNRAMIFIED_OUTSIDE_MONO THEN
    EXISTS_TAC `Sp:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h. h IN group_carrier(galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (Q:num->bool)}))) (I:A->A)) ==> hom_module_action (galois_group
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r) h =
     hom_module_action (general_linear_group (k:K ring)) (free_module k {i:num
     | i < 2}) (matrix_action k (\h:K^2^2. h)) (matrix_action k (\h:K^2^2. h))
     (r h)) /\
    (!h. h IN group_carrier(galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) ==>
      hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r) h = hom_module_action (general_linear_group (k:K ring)) (free_module
      k {i:num | i < 2}) (matrix_action k (\h:K^2^2. h)) (matrix_action k
      (\h:K^2^2. h)) (r h))`
  (CONJUNCTS_THEN2 (LABEL_TAC "glI") (LABEL_TAC "glJ")) THENL
   [CONJ_TAC THEN X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC TRACE_ZERO_ACTION_GENERAL_LINEAR THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_GROUP_HOMOMORPHISM_UNRAMIFIED_OUTSIDE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       (let b = snd(dest_forall(concl th)) in
        is_eq b && lhs b = `(iv:num->(A->A)->A->A) v`)
    then LABEL_TAC "ivdef" (EQ_MP (SYM(ISPEC (concl th) I_THM)) th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       (let b = snd(dest_forall(concl th)) in
        is_eq b && lhs b = `(iv2:num->(A->A)->A->A) v`)
    then LABEL_TAC "iv2def" (EQ_MP (SYM(ISPEC (concl th) I_THM)) th)
    else NO_TAC) THEN
  SUBGOAL_THEN `!v. v IN (0 INSERT Smin) UNION (Q:num->bool) ==> ~(v IN A) /\ v
    IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool)`
  (LABEL_TAC "wna") THENL
   [X_GEN_TAC `v:num` THEN USE_THEN "adis" (MP_TAC o SPEC `v:num`) THEN
    REWRITE_TAC[IN_UNION] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN A ==> a IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION
    (A:num->bool)`
  (LABEL_TAC "awj") THENL
   [SIMP_TAC[IN_UNION]; ALL_TAC] THEN
  MP_TAC(GEN `v:num` (ISPECL
   [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (Q:num->bool)}))) (I:A->A)`; `krull_topology (subfield_generated
     (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
     UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
     {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A)`;
     `(Gv:num->(A->A)group) v`;
    `(topv:num->(A->A)topology) v`; `trace_zero_module (k:K ring) (free_module
      k {i:num | i < 2})`; `hom_module_action (galois_group (subfield_generated
      (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
      UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
      {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A)) (free_module
      (k:K ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
      (matrix_action k r)`;
    `(iv:num->(A->A)->A->A) v`]
   GROUP_CONTINUOUS_COHOMOLOGY_1_LOCALIZATION)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN (mk_forall(`v:num`,mk_imp(`v IN (0 INSERT Smin) UNION
      (Q:num->bool)`,
                   rand(snd(dest_forall(concl th))))))
     (LABEL_TAC "lp1") THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(SPEC `v:num` th) THEN
      USE_THEN "pl1" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]) THEN
  MP_TAC(GEN `v:num` (ISPECL
   [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`; `krull_topology
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`; `(Gv2:num->(A->A)group)
     v`;
    `(topv2:num->(A->A)topology) v`; `trace_zero_module (k:K ring) (free_module
      k {i:num | i < 2})`; `hom_module_action (galois_group (subfield_generated
      (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
      UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
      {})) {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
      (I:A->A)) (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
      (r:(A->A)->K^2^2)) (matrix_action k r)`;
    `(iv2:num->(A->A)->A->A) v`]
   GROUP_CONTINUOUS_COHOMOLOGY_1_LOCALIZATION)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN (mk_forall(`v:num`,mk_imp(`v IN ((0 INSERT Smin) UNION
      (Q:num->bool)) UNION (A:num->bool)`,
                   rand(snd(dest_forall(concl th))))))
     (LABEL_TAC "lp2") THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(SPEC `v:num` th) THEN
      USE_THEN "pl2" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `!v g. v IN (0 INSERT Smin) UNION (Q:num->bool) /\ g IN
     group_carrier((Gv:num->(A->A)group) v)
          ==> (iv:num->(A->A)->A->A) v g IN group_carrier(galois_group
            (subfield_generated (qb:A ring) {},subfield_generated qb
            (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
            (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
            (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
            qb t} | t IN (Q:num->bool)}))) (I:A->A)) /\
              (iv2:num->(A->A)->A->A) v g IN group_carrier(galois_group
                (subfield_generated (qb:A ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                (ring_of_integers (subfield_generated (qb:A ring) {}))
                {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
                (I:A->A))`
  (LABEL_TAC "ivmem") THENL
   [MAP_EVERY X_GEN_TAC [`v:num`; `g:A->A`] THEN STRIP_TAC THEN
    USE_THEN "wna" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "pl1" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1 o
        REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
        CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
      USE_THEN "pl2" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1 o
        REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
        CONJUNCT1 o CONJUNCT2) THEN
      USE_THEN "cN" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v g x. v IN (0 INSERT Smin) UNION (Q:num->bool) /\ g IN
     group_carrier((Gv:num->(A->A)group) v) /\
            x IN group_carrier(FST(trace_zero_module (k:K ring) (free_module k
              {i:num | i < 2})))
            ==> hom_module_action (galois_group (subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A)
              ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
              (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
              (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K
              ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
              (matrix_action k r) ((iv2:num->(A->A)->A->A) v g) x =
                hom_module_action (galois_group (subfield_generated (qb:A ring)
                  {},subfield_generated qb (maximal_unramified_outside
                  (subfield_generated (qb:A ring) {},qb) (I:A->A)
                  ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
                  (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                  (r:(A->A)->K^2^2)) (matrix_action k r)
                  ((iv:num->(A->A)->A->A) v g) x`
  (LABEL_TAC "lact") THENL
   [MAP_EVERY X_GEN_TAC [`v:num`; `g:A->A`; `x:(num->K)->num->K`] THEN
    STRIP_TAC THEN
    USE_THEN "ivmem" (MP_TAC o SPECL [`v:num`; `g:A->A`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> USE_THEN "glI" (fun gl -> SUBST1_TAC(MATCH_MP gl th)))
     (fun th -> USE_THEN "glJ" (fun gl -> SUBST1_TAC(MATCH_MP gl th)))) THEN
    USE_THEN "ivdef" (fun th -> USE_THEN "iv2def" (fun th2 ->
      REWRITE_TAC[REWRITE_RULE[I_THM] th; REWRITE_RULE[I_THM] th2])) THEN
    USE_THEN "rI" (fun th -> USE_THEN "rJ" (fun th2 ->
      REWRITE_TAC[th; th2]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v i. v IN (0 INSERT Smin) UNION (Q:num->bool)
          ==> group_continuous_cocycles (Gv v) (topv v) (trace_zero_module (k:K
            ring) (free_module k {i:num | i < 2}))
                (\g:A->A. hom_module_action (galois_group (subfield_generated
                  (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (A:num->bool) UNION
                  (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num |
                  i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
                  r) ((iv2:num->(A->A)->A->A) v g)) i =
              group_continuous_cocycles (Gv v) (topv v) (trace_zero_module (k:K
                ring) (free_module k {i:num | i < 2}))
                (\g:A->A. hom_module_action (galois_group (subfield_generated
                  (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
                  (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                  (r:(A->A)->K^2^2)) (matrix_action k r)
                  ((iv:num->(A->A)->A->A) v g)) i /\
              group_continuous_coboundaries (Gv v) (topv v) (trace_zero_module
                (k:K ring) (free_module k {i:num | i < 2}))
                (\g:A->A. hom_module_action (galois_group (subfield_generated
                  (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (A:num->bool) UNION
                  (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num |
                  i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
                  r) (iv2 v g)) i =
              group_continuous_coboundaries (Gv v) (topv v) (trace_zero_module
                (k:K ring) (free_module k {i:num | i < 2}))
                (\g:A->A. hom_module_action (galois_group (subfield_generated
                  (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
                  (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                  (r:(A->A)->K^2^2)) (matrix_action k r) (iv v g)) i /\
              group_continuous_cohomology (Gv v) (topv v) (trace_zero_module
                (k:K ring) (free_module k {i:num | i < 2}))
                (\g:A->A. hom_module_action (galois_group (subfield_generated
                  (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (A:num->bool) UNION
                  (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num |
                  i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
                  r) (iv2 v g)) i =
              group_continuous_cohomology (Gv v) (topv v) (trace_zero_module
                (k:K ring) (free_module k {i:num | i < 2}))
                (\g:A->A. hom_module_action (galois_group (subfield_generated
                  (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
                  (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                  (r:(A->A)->K^2^2)) (matrix_action k r) (iv v g)) i`
  (LABEL_TAC "coheq") THENL
   [MAP_EVERY X_GEN_TAC [`v:num`; `i:num`] THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ACTION_EQ THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "lact" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN A
        ==> discrete_group_module k (decomposition_group (subfield_generated
          (qb:A ring) {},qb) (I:A->A) (((MA:num->A->bool) a) INTER ring_carrier
          (ring_of_integers qb)))
              (subtopology (krull_topology (subfield_generated (qb:A ring)
                {},qb) (I:A->A)) (group_carrier (decomposition_group
                (subfield_generated (qb:A ring) {},qb) (I:A->A)
                (((MA:num->A->bool) a) INTER ring_carrier (ring_of_integers
                qb))))) (trace_zero_module (k:K ring) (free_module k {i:num | i
                < 2})) (\g:A->A. hom_module_action (galois_group
                (subfield_generated (qb:A ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                (ring_of_integers (subfield_generated (qb:A ring) {}))
                {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
                (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if
                x IN maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                (ring_of_integers (subfield_generated (qb:A ring) {}))
                {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})
                then g x else x)) /\
            FINITE(group_carrier(FST(group_continuous_cohomology
              (decomposition_group (subfield_generated (qb:A ring) {},qb)
              (I:A->A) (((MA:num->A->bool) a) INTER ring_carrier
              (ring_of_integers qb))) (subtopology (krull_topology
              (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
              (decomposition_group (subfield_generated (qb:A ring) {},qb)
              (I:A->A) (((MA:num->A->bool) a) INTER ring_carrier
              (ring_of_integers qb))))) (trace_zero_module (k:K ring)
              (free_module k {i:num | i < 2})) ((\g:A->A. hom_module_action
              (galois_group (subfield_generated (qb:A ring)
              {},subfield_generated qb (maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A)
              ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
              (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
              (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K
              ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
              (matrix_action k r) (\x. if x IN maximal_unramified_outside
              (subfield_generated (qb:A ring) {},qb) (I:A->A)
              ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
              (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
              (A:num->bool) UNION (Q:num->bool)}) then g x else x))) 1)))`
  (LABEL_TAC "loca") THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    USE_THEN "awj" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "lp2" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    USE_THEN "fin2" (MP_TAC o SPEC `1`) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a:num` o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "cA" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "iv2def" (fun th -> REWRITE_TAC[REWRITE_RULE[I_THM] th]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(GEN `a:num` (ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `Sp:(A->bool)->bool`;
    `(Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}`; `a:num`; `(VA:num->A->bool) a`;
      `(MA:num->A->bool) a`]
   TRACE_ZERO_UNRAMIFIED_CLASSES)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN (mk_forall(`a:num`,mk_imp(`(a:num) IN A`,
                   rand(snd(dest_forall(concl th))))))
     (LABEL_TAC "unr") THENL
     [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(SPEC `a:num` th) THEN
      USE_THEN "adis" (MP_TAC o SPEC `a:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "vma" (MP_TAC o SPEC `a:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      USE_THEN "loca" (MP_TAC o SPEC `a:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE FIRST_ASSUM(ACCEPT_TAC o GSYM));
      ALL_TAC]) THEN
  ABBREV_TAC
   `L2 = \v:num.
      if v IN A
      then {right_coset (subgroup_generated (FST(group_cochains
        (decomposition_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
        (((MA:num->A->bool) v) INTER ring_carrier (ring_of_integers qb)))
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})) 1))
        (group_continuous_cocycles (decomposition_group (subfield_generated
        (qb:A ring) {},qb) (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
        (ring_of_integers qb))) (subtopology (krull_topology
        (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
        (decomposition_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
        (((MA:num->A->bool) v) INTER ring_carrier (ring_of_integers qb)))))
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        ((\g:A->A. hom_module_action (galois_group (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
        (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
        (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
        maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (A:num->bool) UNION (Q:num->bool)}) then g x else x))) 1))
        (group_continuous_coboundaries (decomposition_group (subfield_generated
        (qb:A ring) {},qb) (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
        (ring_of_integers qb))) (subtopology (krull_topology
        (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
        (decomposition_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
        (((MA:num->A->bool) v) INTER ring_carrier (ring_of_integers qb)))))
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        ((\g:A->A. hom_module_action (galois_group (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
        (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
        (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
        maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (A:num->bool) UNION (Q:num->bool)}) then g x else x))) 1) (RESTRICTION
        (group_tuples (decomposition_group (subfield_generated (qb:A ring)
        {},qb) (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
        (ring_of_integers qb))) 1) (\t. (c')(t 0))) |c'|
            c' IN continuous_crossed_homomorphisms
                    (decomposition_group (subfield_generated (qb:A ring) {},qb)
                      (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
                      (ring_of_integers qb))) (subtopology (krull_topology
                      (subfield_generated (qb:A ring) {},qb) (I:A->A))
                      (group_carrier (decomposition_group (subfield_generated
                      (qb:A ring) {},qb) (I:A->A) (((MA:num->A->bool) v) INTER
                      ring_carrier (ring_of_integers qb)))))
                    (trace_zero_module (k:K ring) (free_module k {i:num | i <
                      2})) (\g:A->A. hom_module_action (galois_group
                      (subfield_generated (qb:A ring) {},subfield_generated qb
                      (maximal_unramified_outside (subfield_generated (qb:A
                      ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
                      {ideal_generated (ring_of_integers (subfield_generated
                      (qb:A ring) {})) {ring_of_num qb t} | t IN (A:num->bool)
                      UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
                      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                      (matrix_action k r) (\x. if x IN
                      maximal_unramified_outside (subfield_generated (qb:A
                      ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
                      {ideal_generated (ring_of_integers (subfield_generated
                      (qb:A ring) {})) {ring_of_num qb t} | t IN (A:num->bool)
                      UNION (Q:num->bool)}) then g x else x)) /\
            !s. s IN group_carrier (inertia_group (subfield_generated (qb:A
              ring) {},qb) (I:A->A) (ring_of_integers qb) (((MA:num->A->bool)
              v) INTER ring_carrier (ring_of_integers qb)))
                ==> c' s = group_id(FST(trace_zero_module (k:K ring)
                  (free_module k {i:num | i < 2})))}
      else (L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v` THEN
  SUBGOAL_THEN
   `(!v. v IN A
         ==> (L2:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v =
             {right_coset (subgroup_generated (FST(group_cochains
               (decomposition_group (subfield_generated (qb:A ring) {},qb)
               (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
               (ring_of_integers qb))) (trace_zero_module (k:K ring)
               (free_module k {i:num | i < 2})) 1)) (group_continuous_cocycles
               (decomposition_group (subfield_generated (qb:A ring) {},qb)
               (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
               (ring_of_integers qb))) (subtopology (krull_topology
               (subfield_generated (qb:A ring) {},qb) (I:A->A)) (group_carrier
               (decomposition_group (subfield_generated (qb:A ring) {},qb)
               (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
               (ring_of_integers qb))))) (trace_zero_module (k:K ring)
               (free_module k {i:num | i < 2})) ((\g:A->A. hom_module_action
               (galois_group (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A)
               ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
               (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
               (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module
               (k:K ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
               (matrix_action k r) (\x. if x IN maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A)
               ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
               (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
               (A:num->bool) UNION (Q:num->bool)}) then g x else x))) 1))
               (group_continuous_coboundaries (decomposition_group
               (subfield_generated (qb:A ring) {},qb) (I:A->A)
               (((MA:num->A->bool) v) INTER ring_carrier (ring_of_integers
               qb))) (subtopology (krull_topology (subfield_generated (qb:A
               ring) {},qb) (I:A->A)) (group_carrier (decomposition_group
               (subfield_generated (qb:A ring) {},qb) (I:A->A)
               (((MA:num->A->bool) v) INTER ring_carrier (ring_of_integers
               qb))))) (trace_zero_module (k:K ring) (free_module k {i:num | i
               < 2})) ((\g:A->A. hom_module_action (galois_group
               (subfield_generated (qb:A ring) {},subfield_generated qb
               (maximal_unramified_outside (subfield_generated (qb:A ring)
               {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
               (ring_of_integers (subfield_generated (qb:A ring) {}))
               {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
               (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
               (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if
               x IN maximal_unramified_outside (subfield_generated (qb:A ring)
               {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
               (ring_of_integers (subfield_generated (qb:A ring) {}))
               {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})
               then g x else x))) 1) (RESTRICTION (group_tuples
               (decomposition_group (subfield_generated (qb:A ring) {},qb)
               (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
               (ring_of_integers qb))) 1) (\t. (c')(t 0))) |c'|
              c' IN continuous_crossed_homomorphisms
                      (decomposition_group (subfield_generated (qb:A ring)
                        {},qb) (I:A->A) (((MA:num->A->bool) v) INTER
                        ring_carrier (ring_of_integers qb))) (subtopology
                        (krull_topology (subfield_generated (qb:A ring) {},qb)
                        (I:A->A)) (group_carrier (decomposition_group
                        (subfield_generated (qb:A ring) {},qb) (I:A->A)
                        (((MA:num->A->bool) v) INTER ring_carrier
                        (ring_of_integers qb)))))
                      (trace_zero_module (k:K ring) (free_module k {i:num | i <
                        2})) (\g:A->A. hom_module_action (galois_group
                        (subfield_generated (qb:A ring) {},subfield_generated
                        qb (maximal_unramified_outside (subfield_generated
                        (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
                        {ideal_generated (ring_of_integers (subfield_generated
                        (qb:A ring) {})) {ring_of_num qb t} | t IN
                        (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))
                        (free_module (k:K ring) {i:num | i < 2}) (matrix_action
                        k (r:(A->A)->K^2^2)) (matrix_action k r) (\x. if x IN
                        maximal_unramified_outside (subfield_generated (qb:A
                        ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
                        {ideal_generated (ring_of_integers (subfield_generated
                        (qb:A ring) {})) {ring_of_num qb t} | t IN
                        (A:num->bool) UNION (Q:num->bool)}) then g x else x))
                        /\
              !s. s IN group_carrier (inertia_group (subfield_generated (qb:A
                ring) {},qb) (I:A->A) (ring_of_integers qb) (((MA:num->A->bool)
                v) INTER ring_carrier (ring_of_integers qb)))
                  ==> c' s = group_id(FST(trace_zero_module (k:K ring)
                    (free_module k {i:num | i < 2})))}) /\
    (!v. ~(v IN A)
         ==> (L2:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v =
             L v)`
  (CONJUNCTS_THEN2 (LABEL_TAC "lA") (LABEL_TAC "lN")) THENL
   [EXPAND_TAC "L2" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN (0 INSERT Smin) UNION (Q:num->bool)
        ==> submodule k
             (group_continuous_cohomology ((Gv:num->(A->A)group) v)
               ((topv:num->(A->A)topology) v) (trace_zero_module (k:K ring)
               (free_module k {i:num | i < 2})) ((\g:A->A. hom_module_action
               (galois_group (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A)
               ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
               (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
               (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i <
               2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
               ((iv:num->(A->A)->A->A) v g))) 1)
             ((L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v)`
  (LABEL_TAC "sub1") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "lp1" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_TRIVIAL_CARRIER_GEN o
      CONJUNCT1 o CONJUNCT2) THEN
    FIRST_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [IN_UNION] o
      check (fun th -> concl th = `(v:num) IN (0 INSERT Smin) UNION
        (Q:num->bool)`)) THENL
     [USE_THEN "L0" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      USE_THEN "LQ" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool)
        ==> submodule k
             (group_continuous_cohomology ((Gv2:num->(A->A)group) v)
               ((topv2:num->(A->A)topology) v) (trace_zero_module (k:K ring)
               (free_module k {i:num | i < 2})) ((\g:A->A. hom_module_action
               (galois_group (subfield_generated (qb:A ring)
               {},subfield_generated qb (maximal_unramified_outside
               (subfield_generated (qb:A ring) {},qb) (I:A->A)
               ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
               (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
               (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module
               (k:K ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
               (matrix_action k r) ((iv2:num->(A->A)->A->A) v g))) 1)
             ((L2:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v)`
  (LABEL_TAC "sub2") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(v:num) IN A` THENL
     [USE_THEN "cA" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      USE_THEN "lA" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "iv2def" (fun th -> REWRITE_TAC[REWRITE_RULE[I_THM] th]) THEN
      USE_THEN "unr" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS);
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:num) IN (0 INSERT Smin) UNION (Q:num->bool)` ASSUME_TAC
      THENL
     [UNDISCH_TAC `(v:num) IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION
       (A:num->bool)` THEN
      UNDISCH_TAC `~((v:num) IN A)` THEN
      REWRITE_TAC[IN_UNION] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    USE_THEN "cN" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "lN" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "coheq" (MP_TAC o SPECL [`v:num`; `1`]) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "sub1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(PURE_REWRITE_RULE[ETA_AX] (ISPECL
   [`p:num`; `qb:A ring`; `((0 INSERT Smin) UNION (Q:num->bool)) UNION
     (A:num->bool)`; `(Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}`; `Vp2:num->A->bool`;
    `M2:num->A->bool`; `c:A->A`; `Gv2:num->(A->A)group`;
    `topv2:num->(A->A)topology`; `iv2:num->(A->A)->A->A`; `k:K ring`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)`; `iota0:A->complex`;
    `L2:num->(((num->A->A)->(num->K)->num->K)->bool)->bool`]
   GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_BOUND)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     USE_THEN "iv2def" (ACCEPT_TAC o PURE_REWRITE_RULE[I_THM]));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Lsd2:num->(((num->A->A)->((num->K)->num->K)->K)->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "lsub")
     (CONJUNCTS_THEN2 (LABEL_TAC "lsd0")
       (CONJUNCTS_THEN2 (LABEL_TAC "lsd1") (LABEL_TAC "c2"))))) THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
     {ring_of_num qb (p)} IN (Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (Q:num->bool)} /\ ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb (p)} IN
     (Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (A:num->bool) UNION (Q:num->bool)} /\ (Q:num->bool) SUBSET ((0 INSERT
     Smin) UNION (Q:num->bool)) UNION (A:num->bool) /\
    (S1:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb (t)} | t IN Q} =
      (Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s12")))) THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; IN_UNION] THEN MESON_TAC[];
      EXPAND_TAC "S1" THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb
           ==> x IN maximal_unramified_outside (subfield_generated (qb:A ring)
             {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
             (ring_of_integers (subfield_generated (qb:A ring) {}))
             {ring_of_num qb t} | t IN (Q:num->bool)})) /\
    (!x:A. x IN ring_carrier qb /\ ring_pow qb x p = ring_1 qb
           ==> x IN maximal_unramified_outside (subfield_generated (qb:A ring)
             {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
             (ring_of_integers (subfield_generated (qb:A ring) {}))
             {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1:num`] THEN
    ASM_REWRITE_TAC[EXP_1; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
    `(Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
    (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
    (Q:num->bool)}`;
                 `p:num`]
    GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "asI" o CONJUNCT1))] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
    `(Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
    (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
    (A:num->bool) UNION (Q:num->bool)}`;
                 `p:num`]
    GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "asJ" o CONJUNCT1))] THEN
  MP_TAC(GEN `v:num` (ISPECL
   [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`; `krull_topology
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`; `(Gv2:num->(A->A)group)
     v`;
    `(topv2:num->(A->A)topology) v`; `dual_module (k:K ring) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2}))`; `hom_module_action
      (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K
      ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
      (\g:A->A. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A
      ring) p g)))`;
    `(iv2:num->(A->A)->A->A) v`]
   GROUP_CONTINUOUS_COHOMOLOGY_1_LOCALIZATION)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN (mk_forall(`v:num`,mk_imp(`v IN ((0 INSERT Smin) UNION
      (Q:num->bool)) UNION (A:num->bool)`,
                   rand(snd(dest_forall(concl th))))))
     (LABEL_TAC "lp2s") THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(SPEC `v:num` th) THEN
      USE_THEN "pl2" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S1:(A->bool)->bool`; `S1:(A->bool)->bool`; `p:num`;
                 `Q:num->bool`]
    TAYLOR_WILES_LOCALLY_TRIVIAL_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL]; DISCH_THEN(LABEL_TAC "qall")] THEN
  SUBGOAL_THEN
   `!v. v IN Q
        ==> v IN (0 INSERT Smin) UNION (Q:num->bool) /\ v IN Smin UNION Q /\
          ~(v IN A) /\ v IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION
          (A:num->bool)`
  (LABEL_TAC "qw") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:num) IN (0 INSERT Smin) UNION (Q:num->bool)` ASSUME_TAC
      THENL
     [REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "wna" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`;
                 `S1:(A->bool)->bool`; `p:num`; `Q:num->bool`]
    (INST_TYPE [`:A->A`,`:E`] TAYLOR_WILES_DUAL_SELMER_VANISHING)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qpr" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "s12" (fun s12 -> DISCH_THEN(MP_TAC o
    REWRITE_RULE[UNION_EMPTY; NOT_IN_EMPTY] o
    SPECL [`Gv2:num->(A->A)group`; `topv2:num->(A->A)topology`;
           `iv2:num->(A->A)->A->A`; `{}:num->bool`;
           `Lsd2:num->(((num->A->A)->((num->K)->num->K)->K)->bool)->bool`] o
    PURE_REWRITE_RULE[s12])) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "qw" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "pl2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "qw" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`(Vp:num->A->bool) v`; `(M:num->A->bool) v`] THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "iv2def" (fun th ->
        REWRITE_TAC[REWRITE_RULE[I_THM] th; SUBSET_REFL]);
      ALL_TAC] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "qw" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "lsd0" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "cN" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "lN" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "coheq" (MP_TAC o SPECL [`v:num`; `1`]) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "LQ" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    DISCH_THEN(LABEL_TAC "dsv")] THEN
  MP_TAC(REWRITE_RULE[] (ISPECL
   [`k:K ring`; `group_continuous_cohomology (galois_group (subfield_generated
     (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
     UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
     {})) {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
     (I:A->A)) (krull_topology (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (dual_module (k:K
     ring) (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})))
     (hom_module_action (galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (trace_zero_module
     (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
     (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
     {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
     (\g:A->A. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A
     ring) p g)))) 1`;
    `\v:num. group_continuous_cohomology ((Gv2:num->(A->A)group) v)
      ((topv2:num->(A->A)topology) v) (dual_module (k:K ring)
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})))
      ((\g:A->A. hom_module_action (galois_group (subfield_generated (qb:A
      ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
      UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
      {})) {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
      (I:A->A)) (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)) (\g:A->A. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character
      (qb:A ring) p g))) ((iv2:num->(A->A)->A->A) v g))) 1`;
    `\v:num. group_continuous_compatible_cohomology_map
              ((Gv2:num->(A->A)group) v) ((topv2:num->(A->A)topology) v)
              (dual_module (k:K ring) (trace_zero_module (k:K ring)
                (free_module k {i:num | i < 2}))) (\g:A->A. hom_module_action
                (galois_group (subfield_generated (qb:A ring)
                {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated (qb:A ring) {},qb) (I:A->A)
                ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
                (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
                (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))
                (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
                (hom_module_action (galois_group (subfield_generated (qb:A
                ring) {},subfield_generated qb (maximal_unramified_outside
                (subfield_generated (qb:A ring) {},qb) (I:A->A)
                ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
                (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
                (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module
                (k:K ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                (matrix_action k r)) (\g:A->A. ring_mul (k:K ring) (ring_of_int
                k (cyclotomic_character (qb:A ring) p g)))
                ((iv2:num->(A->A)->A->A) v g)) 1
              (iv2 v) (\x:((num->K)->num->K)->K. x)`;
    `Lsd2:num->(((num->A->A)->((num->K)->num->K)->K)->bool)->bool`;
    `((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool)`; `Q:num->bool`]
   MODULE_DIMENSION_SELMER_EQ_0_MONO)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "fin2" (MP_TAC o SPEC `1`) THEN
      ANTS_TAC THENL
       [ARITH_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "lp2s" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "lsub" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SIMP_TAC[];
      USE_THEN "dsv" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "sel0")] THEN
  SUBGOAL_THEN
   `group_module k (galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring)
     (free_module k {i:num | i < 2})) (hom_module_action (galois_group
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
     (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) /\
    group_module k (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
      (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
      /\
    group_module k (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (Q:num->bool)}))) (I:A->A)) (dual_module (k:K ring)
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})))
      (hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring)
      (free_module k {i:num | i < 2})) (hom_module_action (galois_group
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
      (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g:A->A.
      ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A ring) p
      g)))) /\
    group_module k (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (dual_module (k:K
      ring) (trace_zero_module (k:K ring) (free_module k {i:num | i < 2})))
      (hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (trace_zero_module
      (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
      (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
      (\g:A->A. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A
      ring) p g))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_ASSUM(fun th ->
      ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN A UNION Q ==> prime t /\ ~(t = 0) /\ t IN ((0 INSERT Smin) UNION
     (Q:num->bool)) UNION (A:num->bool)`
  (LABEL_TAC "aqw") THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REWRITE_TAC[PRIME_IMP_NZ] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
      UNDISCH_TAC `(t:num) IN A UNION Q` THEN REWRITE_TAC[IN_UNION] THEN
      CONV_TAC TAUT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k
     (subgroup_generated
       (FST(group_continuous_cohomology (galois_group (subfield_generated (qb:A
         ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
         UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
         ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
         (Q:num->bool)}))) (I:A->A)) (krull_topology (subfield_generated (qb:A
         ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
         UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
         ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
         (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring) (free_module
         k {i:num | i < 2})) (hom_module_action (galois_group
         (subfield_generated (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
         (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
         (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
         t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module
         (k:K ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
         (matrix_action k r)) 1))
       {x | x IN group_carrier
                  (FST(group_continuous_cohomology (galois_group
                    (subfield_generated (qb:A ring) {},subfield_generated qb
                    (maximal_unramified_outside (subfield_generated (qb:A ring)
                    {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
                    {ideal_generated (ring_of_integers (subfield_generated
                    (qb:A ring) {})) {ring_of_num qb t} | t IN (A:num->bool)
                    UNION (Q:num->bool)}))) (I:A->A)) (krull_topology
                    (subfield_generated (qb:A ring) {},subfield_generated qb
                    (maximal_unramified_outside (subfield_generated (qb:A ring)
                    {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
                    {ideal_generated (ring_of_integers (subfield_generated
                    (qb:A ring) {})) {ring_of_num qb t} | t IN (A:num->bool)
                    UNION (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K
                    ring) (free_module k {i:num | i < 2})) (hom_module_action
                    (galois_group (subfield_generated (qb:A ring)
                    {},subfield_generated qb (maximal_unramified_outside
                    (subfield_generated (qb:A ring) {},qb) (I:A->A)
                    ((Sp:(A->bool)->bool) UNION {ideal_generated
                    (ring_of_integers (subfield_generated (qb:A ring) {}))
                    {ring_of_num qb t} | t IN (A:num->bool) UNION
                    (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num
                    | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                    (matrix_action k r)) 1)) /\
            !v. v IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool)
                ==> group_continuous_compatible_cohomology_map
                      ((Gv2:num->(A->A)group) v)
                      ((topv2:num->(A->A)topology) v) (trace_zero_module (k:K
                        ring) (free_module k {i:num | i < 2}))
                      (\g:A->A. hom_module_action (galois_group
                        (subfield_generated (qb:A ring) {},subfield_generated
                        qb (maximal_unramified_outside (subfield_generated
                        (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
                        {ideal_generated (ring_of_integers (subfield_generated
                        (qb:A ring) {})) {ring_of_num qb t} | t IN
                        (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))
                        (free_module (k:K ring) {i:num | i < 2}) (matrix_action
                        k (r:(A->A)->K^2^2)) (matrix_action k r)
                        ((iv2:num->(A->A)->A->A) v g)) 1
                      (iv2 v) (\x:(num->K)->num->K. x) x =
                    group_id(FST(group_continuous_cohomology (Gv2 v) (topv2 v)
                      (trace_zero_module (k:K ring) (free_module k {i:num | i <
                      2})) ((\g:A->A. hom_module_action (galois_group
                      (subfield_generated (qb:A ring) {},subfield_generated qb
                      (maximal_unramified_outside (subfield_generated (qb:A
                      ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
                      {ideal_generated (ring_of_integers (subfield_generated
                      (qb:A ring) {})) {ring_of_num qb t} | t IN (A:num->bool)
                      UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
                      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
                      (matrix_action k r) (iv2 v g))) 1))},
      SND(group_continuous_cohomology (galois_group (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
        (Q:num->bool)}))) (I:A->A)) (krull_topology (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
        (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring) (free_module
        k {i:num | i < 2})) (hom_module_action (galois_group
        (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
        {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
        r)) 1)) = 0`
  (LABEL_TAC "sha0") THENL
   [MATCH_MP_TAC MODULE_DIMENSION_SUBGROUP_GENERATED_SUBSET_TRIVIAL THEN
    REWRITE_TAC[PAIR] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `y:((num->A->A)->(num->K)->num->K)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yloc")) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
       (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
       t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`;
       `krull_topology (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
       (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
       (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`; `trace_zero_module (k:K
       ring) (free_module k {i:num | i < 2})`; `hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
       (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
       (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
       {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
       r)`;
      `y:((num->A->A)->(num->K)->num->K)->bool`]
     GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EXISTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:(A->A)->(num->K)->num->K`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
       (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
       t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`;
       `krull_topology (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
       (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
       (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`; `trace_zero_module (k:K
       ring) (free_module k {i:num | i < 2})`; `hom_module_action (galois_group
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
       (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
       (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
       {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
       r)`;
      `c2:(A->A)->(num->K)->num->K`]
     GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_ZERO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> GEN_REWRITE_TAC I [th])] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `Sp:(A->bool)->bool`;
      `A:num->bool`; `(A:num->bool) UNION Q`;
      `c2:(A->A)->(num->K)->num->K`]
     TRACE_ZERO_COHOMOLOGY_1_AUXILIARY_PRIMES_UP) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o GSYM)) THEN
    TRY(REWRITE_TAC[SUBSET_UNION] THEN NO_TAC) THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    USE_THEN "aqw" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "plc2" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "gt" o CONJUNCT1))] THEN
    USE_THEN "yloc" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
       (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
       t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`;
       `krull_topology (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
       (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
       (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`; `(Gv2:num->(A->A)group)
       t`;
      `(topv2:num->(A->A)topology) t`; `trace_zero_module (k:K ring)
        (free_module k {i:num | i < 2})`; `hom_module_action (galois_group
        (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
        {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
        r)`;
      `(iv2:num->(A->A)->A->A) t`; `c2:(A->A)->(num->K)->num->K`]
     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS_ZERO) THEN
    ANTS_TAC THENL
     [USE_THEN "pl2" (MP_TAC o SPEC `t:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:(num->K)->num->K`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "gt" SUBST1_TAC THEN
    USE_THEN "iv2def" (fun th -> REWRITE_TAC[REWRITE_RULE[I_THM] th]) THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(Vp2:num->A->bool) t`; `(M2:num->A->bool) t`;
      `mm:(num->K)->num->K`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `(Sp:(A->bool)->bool) UNION {ideal_generated
    (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t} |
    t IN (Q:num->bool)}`; `(Sp:(A->bool)->bool) UNION {ideal_generated
    (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t} |
    t IN (A:num->bool) UNION (Q:num->bool)}`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_TRANSITION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tri")
   (CONJUNCTS_THEN2 (LABEL_TAC "epi") (LABEL_TAC "cti"))) THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier(galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))
        ==> (\x. if x IN maximal_unramified_outside (subfield_generated (qb:A
          ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
          (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
          qb t} | t IN (Q:num->bool)}) then h x else x) IN
          group_carrier(galois_group (subfield_generated (qb:A ring)
          {},subfield_generated qb (maximal_unramified_outside
          (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
          UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
          ring) {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))`
  (LABEL_TAC "rmem") THENL
   [USE_THEN "epi" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `(Sp:(A->bool)->bool) UNION {ideal_generated
                   (ring_of_integers (subfield_generated (qb:A ring) {}))
                   {ring_of_num qb t} | t IN (A:num->bool) UNION
                   (Q:num->bool)}`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [group_epimorphism] o
    CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "resJ" o CONJUNCT1 o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE])
   (LABEL_TAC "surj")) THEN
  SUBGOAL_THEN
   `!h x. h IN group_carrier(galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) /\
          x IN group_carrier(FST(trace_zero_module (k:K ring) (free_module k
            {i:num | i < 2})))
          ==> hom_module_action (galois_group (subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A)
            ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
            (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
            (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i <
            2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r) ((\x.
            if x IN maximal_unramified_outside (subfield_generated (qb:A ring)
            {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
            (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
            qb t} | t IN (Q:num->bool)}) then h x else x)) x =
            hom_module_action (galois_group (subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A)
            ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
            (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
            (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K
            ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
            (matrix_action k r) h x`
  (LABEL_TAC "cmpa") THENL
   [MAP_EVERY X_GEN_TAC [`h:A->A`; `x:(num->K)->num->K`] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "rmem" (MP_TAC o SPEC `h:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "glI"
     (MP_TAC o SPEC `(\x. if x IN maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
       UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
       {})) {ring_of_num qb t} | t IN (Q:num->bool)}) then h x else x)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "glJ" (MP_TAC o SPEC `h:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rI" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h x. h IN group_carrier(galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) /\
          x IN group_carrier(FST(dual_module (k:K ring) (trace_zero_module (k:K
            ring) (free_module k {i:num | i < 2}))))
          ==> hom_module_action (galois_group (subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A)
            ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
            (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
            (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring)
            (free_module k {i:num | i < 2})) (hom_module_action (galois_group
            (subfield_generated (qb:A ring) {},subfield_generated qb
            (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
            (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
            (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
            qb t} | t IN (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
            {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
            k r)) (\g:A->A. ring_mul (k:K ring) (ring_of_int k
            (cyclotomic_character (qb:A ring) p g))) ((\x. if x IN
            maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
            (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
            (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
            qb t} | t IN (Q:num->bool)}) then h x else x)) x =
            hom_module_action (galois_group (subfield_generated (qb:A ring)
            {},subfield_generated qb (maximal_unramified_outside
            (subfield_generated (qb:A ring) {},qb) (I:A->A)
            ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
            (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
            (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (trace_zero_module
            (k:K ring) (free_module k {i:num | i < 2})) (hom_module_action
            (galois_group (subfield_generated (qb:A ring) {},subfield_generated
            qb (maximal_unramified_outside (subfield_generated (qb:A ring)
            {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
            (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
            qb t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))
            (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
            (r:(A->A)->K^2^2)) (matrix_action k r)) (\g:A->A. ring_mul (k:K
            ring) (ring_of_int k (cyclotomic_character (qb:A ring) p g))) h x`
  (LABEL_TAC "cmps") THENL
   [MAP_EVERY X_GEN_TAC [`h:A->A`; `x:((num->K)->num->K)->K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    USE_THEN "surj" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "tri" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "asI"
     (MP_TAC o SPECL [`g:A->A`; `x:((num->K)->num->K)->K`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "asJ"
     (MP_TAC o SPECL [`g:A->A`; `x:((num->K)->num->K)->K`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k
      (group_continuous_cohomology (galois_group (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
        (Q:num->bool)}))) (I:A->A)) (krull_topology (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
        (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring) (free_module
        k {i:num | i < 2})) (hom_module_action (galois_group
        (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
        {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
        r)) 0) =
    module_dimension k
      (group_continuous_cohomology (galois_group (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
        (krull_topology (subfield_generated (qb:A ring) {},subfield_generated
        qb (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring) (free_module
        k {i:num | i < 2})) (hom_module_action (galois_group
        (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
        (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) 0) /\
    module_dimension k
      (group_continuous_cohomology (galois_group (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
        (Q:num->bool)}))) (I:A->A)) (krull_topology (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
        (Q:num->bool)}))) (I:A->A)) (dual_module (k:K ring) (trace_zero_module
        (k:K ring) (free_module k {i:num | i < 2}))) (hom_module_action
        (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K
        ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
        (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
        {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
        r)) (\g:A->A. ring_mul (k:K ring) (ring_of_int k (cyclotomic_character
        (qb:A ring) p g)))) 0) =
    module_dimension k
      (group_continuous_cohomology (galois_group (subfield_generated (qb:A
        ring) {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
        (krull_topology (subfield_generated (qb:A ring) {},subfield_generated
        qb (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (Q:num->bool)}))) (I:A->A)) (dual_module (k:K ring) (trace_zero_module
        (k:K ring) (free_module k {i:num | i < 2}))) (hom_module_action
        (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring) (free_module
        k {i:num | i < 2})) (hom_module_action (galois_group
        (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
        (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) (\g:A->A.
        ring_mul (k:K ring) (ring_of_int k (cyclotomic_character (qb:A ring) p
        g)))) 0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "h0a") (LABEL_TAC "h0s")) THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_0_EPIMORPHISM
    THEN EXISTS_TAC `(\f x. if x IN maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
      UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
      {})) {ring_of_num qb t} | t IN (Q:num->bool)}) then f x else x)` THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(USE_THEN "epi" (ACCEPT_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_epimorphism])) THEN
    MATCH_MP_TAC FINITE_DUAL_TRACE_ZERO_MODULE THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(fun th ->
      ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_module] th)));
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(LAND_CONV(DEPTH_CONV BETA_CONV)) (ISPECL
   [`\v:num. &(module_dimension k
               (subgroup_generated
                 (FST(group_continuous_cohomology ((Gv2:num->(A->A)group) v)
                   ((topv2:num->(A->A)topology) v) (trace_zero_module (k:K
                   ring) (free_module k {i:num | i < 2})) ((\g:A->A.
                   hom_module_action (galois_group (subfield_generated (qb:A
                   ring) {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) (I:A->A)
                   ((Sp:(A->bool)->bool) UNION {ideal_generated
                   (ring_of_integers (subfield_generated (qb:A ring) {}))
                   {ring_of_num qb t} | t IN (A:num->bool) UNION
                   (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num |
                   i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
                   r) ((iv2:num->(A->A)->A->A) v g))) 1))
                 ((L2:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v),
                SND(group_continuous_cohomology (Gv2 v) (topv2 v)
                  (trace_zero_module (k:K ring) (free_module k {i:num | i <
                  2})) ((\g:A->A. hom_module_action (galois_group
                  (subfield_generated (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (A:num->bool) UNION
                  (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num |
                  i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
                  r) (iv2 v g))) 1))) -
            &(module_dimension k
               (group_continuous_cohomology (Gv2 v) (topv2 v)
                 (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
                 ((\g:A->A. hom_module_action (galois_group (subfield_generated
                 (qb:A ring) {},subfield_generated qb
                 (maximal_unramified_outside (subfield_generated (qb:A ring)
                 {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                 (ring_of_integers (subfield_generated (qb:A ring) {}))
                 {ring_of_num qb t} | t IN (A:num->bool) UNION
                 (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i
                 < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
                 (iv2 v g))) 0)):int`;
    `\v:num. &(module_dimension k
               (subgroup_generated
                 (FST(group_continuous_cohomology ((Gv:num->(A->A)group) v)
                   ((topv:num->(A->A)topology) v) (trace_zero_module (k:K ring)
                   (free_module k {i:num | i < 2})) ((\g:A->A.
                   hom_module_action (galois_group (subfield_generated (qb:A
                   ring) {},subfield_generated qb (maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) (I:A->A)
                   ((Sp:(A->bool)->bool) UNION {ideal_generated
                   (ring_of_integers (subfield_generated (qb:A ring) {}))
                   {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
                   (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                   (r:(A->A)->K^2^2)) (matrix_action k r)
                   ((iv:num->(A->A)->A->A) v g))) 1))
                 ((L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v),
                SND(group_continuous_cohomology (Gv v) (topv v)
                  (trace_zero_module (k:K ring) (free_module k {i:num | i <
                  2})) ((\g:A->A. hom_module_action (galois_group
                  (subfield_generated (qb:A ring) {},subfield_generated qb
                  (maximal_unramified_outside (subfield_generated (qb:A ring)
                  {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                  (ring_of_integers (subfield_generated (qb:A ring) {}))
                  {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
                  (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                  (r:(A->A)->K^2^2)) (matrix_action k r) (iv v g))) 1))) -
            &(module_dimension k
               (group_continuous_cohomology (Gv v) (topv v) (trace_zero_module
                 (k:K ring) (free_module k {i:num | i < 2})) ((\g:A->A.
                 hom_module_action (galois_group (subfield_generated (qb:A
                 ring) {},subfield_generated qb (maximal_unramified_outside
                 (subfield_generated (qb:A ring) {},qb) (I:A->A)
                 ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
                 (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
                 (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i
                 < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
                 (iv v g))) 0)):int`;
    `(0 INSERT Smin) UNION (Q:num->bool)`; `A:num->bool`] ISUM_UNION_LE_LEFT))
      THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SET_RULE
       `DISJOINT s t <=> !x:num. x IN s ==> ~(x IN t)`] THEN
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "wna" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "wna" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "cN" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      USE_THEN "lN" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "coheq" (fun th -> FIRST_ASSUM(fun vw ->
        REWRITE_TAC[GEN `nn:num` (MP (SPECL [`v:num`; `nn:num`] th) vw)]));
      ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    USE_THEN "cA" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "lA" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "iv2def" (fun th -> REWRITE_TAC[REWRITE_RULE[I_THM] th]) THEN
    REWRITE_TAC[INT_ARITH `a - b:int <= &0 <=> a <= b`; INT_OF_NUM_LE] THEN
    USE_THEN "unr" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o el 3 o CONJUNCTS);
    DISCH_THEN(LABEL_TAC "isum")] THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
     {},subfield_generated qb (maximal_unramified_outside (subfield_generated
     (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
     (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
     | t IN (Q:num->bool)}))) (I:A->A)`; `krull_topology (subfield_generated
     (qb:A ring) {},subfield_generated qb (maximal_unramified_outside
     (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
     UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
     {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A)`; `galois_group
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`; `krull_topology
     (subfield_generated (qb:A ring) {},subfield_generated qb
     (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
     (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
     (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
     (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i <
      2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)`;
      `hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K
      ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action
      k r)`; `(\f x. if x IN maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (Q:num->bool)}) then f x else x)`;
    `{x | x IN group_carrier(FST(group_continuous_cohomology (galois_group
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (Q:num->bool)}))) (I:A->A)) (krull_topology (subfield_generated (qb:A
      ring) {},subfield_generated qb (maximal_unramified_outside
      (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
      UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
      {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
      (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
      (hom_module_action (galois_group (subfield_generated (qb:A ring)
      {},subfield_generated qb (maximal_unramified_outside (subfield_generated
      (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
      (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb t}
      | t IN (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i <
      2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) 1)) /\
          !v. v IN (0 INSERT Smin) UNION (Q:num->bool)
              ==> group_continuous_compatible_cohomology_map
              ((Gv:num->(A->A)group) v)
              ((topv:num->(A->A)topology) v) (trace_zero_module (k:K ring)
                (free_module k {i:num | i < 2}))
              (\g:A->A. hom_module_action (galois_group (subfield_generated
                (qb:A ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                (ring_of_integers (subfield_generated (qb:A ring) {}))
                {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
                (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                (r:(A->A)->K^2^2)) (matrix_action k r) ((iv:num->(A->A)->A->A)
                v g)) 1
              (iv v) (\x:(num->K)->num->K. x) x IN
                  (L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v}`;
    `{x | x IN group_carrier(FST(group_continuous_cohomology (galois_group
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (krull_topology
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K
      ring) (free_module k {i:num | i < 2})) (hom_module_action (galois_group
      (subfield_generated (qb:A ring) {},subfield_generated qb
      (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
      (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
      (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
      (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
      {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r))
      1)) /\
          !v. v IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION (A:num->bool)
              ==> group_continuous_compatible_cohomology_map
              ((Gv2:num->(A->A)group) v)
              ((topv2:num->(A->A)topology) v) (trace_zero_module (k:K ring)
                (free_module k {i:num | i < 2}))
              (\g:A->A. hom_module_action (galois_group (subfield_generated
                (qb:A ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                (ring_of_integers (subfield_generated (qb:A ring) {}))
                {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
                (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
                ((iv2:num->(A->A)->A->A) v g)) 1
              (iv2 v) (\x:(num->K)->num->K. x) x IN
                  (L2:num->(((num->A->A)->(num->K)->num->K)->bool)->bool) v}`]
   MODULE_DIMENSION_COHOMOLOGY_1_INFLATION_LE)) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 5 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL [USE_THEN "epi" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "cti" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "cmpa" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "fin2" (MP_TAC o SPEC `1`) THEN
      ANTS_TAC THENL [ARITH_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
       [`k:K ring`; `group_continuous_cohomology (galois_group
         (subfield_generated (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
         (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
         (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
         t} | t IN (Q:num->bool)}))) (I:A->A)) (krull_topology
         (subfield_generated (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
         (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
         (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
         t} | t IN (Q:num->bool)}))) (I:A->A)) (trace_zero_module (k:K ring)
         (free_module k {i:num | i < 2})) (hom_module_action (galois_group
         (subfield_generated (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
         (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
         (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
         t} | t IN (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num |
         i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) 1`;
        `\v:num. group_continuous_cohomology ((Gv:num->(A->A)group) v)
          ((topv:num->(A->A)topology) v) (trace_zero_module (k:K ring)
          (free_module k {i:num | i < 2})) ((\g:A->A. hom_module_action
          (galois_group (subfield_generated (qb:A ring) {},subfield_generated
          qb (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
          (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
          (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
          qb t} | t IN (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
          {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
          r) ((iv:num->(A->A)->A->A) v g))) 1`;
        `\v:num. group_continuous_compatible_cohomology_map
              ((Gv:num->(A->A)group) v)
              ((topv:num->(A->A)topology) v) (trace_zero_module (k:K ring)
                (free_module k {i:num | i < 2}))
              (\g:A->A. hom_module_action (galois_group (subfield_generated
                (qb:A ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                (ring_of_integers (subfield_generated (qb:A ring) {}))
                {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
                (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
                (r:(A->A)->K^2^2)) (matrix_action k r) ((iv:num->(A->A)->A->A)
                v g)) 1
              (iv v) (\x:(num->K)->num->K. x)`;
        `L:num->(((num->A->A)->(num->K)->num->K)->bool)->bool`; `(0 INSERT
          Smin) UNION (Q:num->bool)`]
       SUBMODULE_SELMER_SET)) THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "lp1" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "sub1" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
       [`k:K ring`; `group_continuous_cohomology (galois_group
         (subfield_generated (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
         (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
         (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
         t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))
         (krull_topology (subfield_generated (qb:A ring) {},subfield_generated
         qb (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
         (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
         (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
         t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))
         (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
         (hom_module_action (galois_group (subfield_generated (qb:A ring)
         {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
         UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
         ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
         (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
         (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)) 1`;
        `\v:num. group_continuous_cohomology ((Gv2:num->(A->A)group) v)
          ((topv2:num->(A->A)topology) v) (trace_zero_module (k:K ring)
          (free_module k {i:num | i < 2})) ((\g:A->A. hom_module_action
          (galois_group (subfield_generated (qb:A ring) {},subfield_generated
          qb (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
          (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
          (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
          qb t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A))
          (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
          (r:(A->A)->K^2^2)) (matrix_action k r) ((iv2:num->(A->A)->A->A) v
          g))) 1`;
        `\v:num. group_continuous_compatible_cohomology_map
              ((Gv2:num->(A->A)group) v)
              ((topv2:num->(A->A)topology) v) (trace_zero_module (k:K ring)
                (free_module k {i:num | i < 2}))
              (\g:A->A. hom_module_action (galois_group (subfield_generated
                (qb:A ring) {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated (qb:A ring)
                {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
                (ring_of_integers (subfield_generated (qb:A ring) {}))
                {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
                (I:A->A)) (free_module (k:K ring) {i:num | i < 2})
                (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k r)
                ((iv2:num->(A->A)->A->A) v g)) 1
              (iv2 v) (\x:(num->K)->num->K. x)`;
        `L2:num->(((num->A->A)->(num->K)->num->K)->bool)->bool`; `((0 INSERT
          Smin) UNION (Q:num->bool)) UNION (A:num->bool)`]
       SUBMODULE_SELMER_SET)) THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "lp2" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "sub2" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c0:(A->A)->(num->K)->num->K` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0cc")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "selc"))) THEN
    MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
     [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
       (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
       t} | t IN (Q:num->bool)}))) (I:A->A)`; `krull_topology
       (subfield_generated (qb:A ring) {},subfield_generated qb
       (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
       (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
       (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
       (Q:num->bool)}))) (I:A->A)`; `galois_group (subfield_generated (qb:A
       ring) {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
       UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
       {})) {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
       (I:A->A)`; `krull_topology (subfield_generated (qb:A ring)
       {},subfield_generated qb (maximal_unramified_outside (subfield_generated
       (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
       (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
       t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
        `hom_module_action (galois_group (subfield_generated (qb:A ring)
        {},subfield_generated qb (maximal_unramified_outside
        (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
        UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
        ring) {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
        (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
        (r:(A->A)->K^2^2)) (matrix_action k r)`; `hom_module_action
        (galois_group (subfield_generated (qb:A ring) {},subfield_generated qb
        (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
        (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated (ring_of_integers
        (subfield_generated (qb:A ring) {})) {ring_of_num qb t} | t IN
        (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module (k:K ring)
        {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2)) (matrix_action k
        r)`; `(\f x. if x IN maximal_unramified_outside (subfield_generated
        (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION
        {ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
        {ring_of_num qb t} | t IN (Q:num->bool)}) then f x else x)`;
      `c0:(A->A)->(num->K)->num->K`]
     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_1_CLASS)) THEN
    ANTS_TAC THENL
     [REPLICATE_TAC 4 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      CONJ_TAC THENL
       [USE_THEN "epi" (ACCEPT_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [group_epimorphism]);
        ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "cti" ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "cmpa" ACCEPT_TAC; USE_THEN "c0cc" ACCEPT_TAC];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    ABBREV_TAC
     `c1 = RESTRICTION (group_carrier(galois_group (subfield_generated (qb:A
       ring) {},subfield_generated qb (maximal_unramified_outside
       (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
       UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
       {})) {ring_of_num qb t} | t IN (A:num->bool) UNION (Q:num->bool)})))
       (I:A->A)))
             (\h:A->A. (c0:(A->A)->(num->K)->num->K) ((\x. if x IN
               maximal_unramified_outside (subfield_generated (qb:A ring)
               {},qb) (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
               (ring_of_integers (subfield_generated (qb:A ring) {}))
               {ring_of_num qb t} | t IN (Q:num->bool)}) then h x else x)))`
               THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
         {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
         UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
         ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
         (Q:num->bool)}))) (I:A->A)`; `krull_topology (subfield_generated (qb:A
         ring) {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
         UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
         ring) {})) {ring_of_num qb t} | t IN (A:num->bool) UNION
         (Q:num->bool)}))) (I:A->A)`; `trace_zero_module (k:K ring)
         (free_module k {i:num | i < 2})`; `hom_module_action (galois_group
         (subfield_generated (qb:A ring) {},subfield_generated qb
         (maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
         (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
         (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num qb
         t} | t IN (A:num->bool) UNION (Q:num->bool)}))) (I:A->A)) (free_module
         (k:K ring) {i:num | i < 2}) (matrix_action k (r:(A->A)->K^2^2))
         (matrix_action k r)`;
        `c1:(A->A)->(num->K)->num->K`]
       GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_IN_CARRIER) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "lp2" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c1:(A->A)->(num->K)->num->K` o el 3 o CONJUNCTS)
      THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    ASM_CASES_TAC `(v:num) IN A` THENL
     [USE_THEN "cA" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      USE_THEN "lA" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "iv2def" (fun th -> REWRITE_TAC[REWRITE_RULE[I_THM] th]) THEN
      DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier(decomposition_group (subfield_generated
         (qb:A ring) {},qb) (I:A->A) (((MA:num->A->bool) v) INTER ring_carrier
         (ring_of_integers qb))))
          (\h:A->A. (c1:(A->A)->(num->K)->num->K) ((\x. if x IN
            maximal_unramified_outside (subfield_generated (qb:A ring) {},qb)
            (I:A->A) ((Sp:(A->bool)->bool) UNION {ideal_generated
            (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
            qb t} | t IN (A:num->bool) UNION (Q:num->bool)}) then h x else
            x)))` THEN
      CONJ_TAC THENL [ALL_TAC; REFL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
      USE_THEN "adis" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS)] THEN
      USE_THEN "unr" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPECL [`(Sp:(A->bool)->bool) UNION {ideal_generated
          (ring_of_integers (subfield_generated (qb:A ring) {})) {ring_of_num
          qb t} | t IN (Q:num->bool)}`; `s:A->A`] (el 1 (CONJUNCTS th))) THEN
        MP_TAC(SPEC `s:A->A` (el 0 (CONJUNCTS th)))) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sQ") (LABEL_TAC "sD"))] THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(LABEL_TAC "sfix")] THEN
      USE_THEN "sD" (fun th ->
        REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED th]) THEN
      EXPAND_TAC "c1" THEN
      USE_THEN "sQ" (fun th -> USE_THEN "resJ" (fun rj ->
        REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED (MATCH_MP rj th)])) THEN
      USE_THEN "tri" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sfix" SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `galois_group (subfield_generated (qb:A ring)
         {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
         UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
         ring) {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A)`;
         `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
         `hom_module_action (galois_group (subfield_generated (qb:A ring)
         {},subfield_generated qb (maximal_unramified_outside
         (subfield_generated (qb:A ring) {},qb) (I:A->A) ((Sp:(A->bool)->bool)
         UNION {ideal_generated (ring_of_integers (subfield_generated (qb:A
         ring) {})) {ring_of_num qb t} | t IN (Q:num->bool)}))) (I:A->A))
         (free_module (k:K ring) {i:num | i < 2}) (matrix_action k
         (r:(A->A)->K^2^2)) (matrix_action k r)`;
        `c0:(A->A)->(num->K)->num->K`]
       CROSSED_HOMOMORPHISM_ID) THEN
      REWRITE_TAC[el 1 (CONJUNCTS GALOIS_GROUP)] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "c0cc" MP_TAC THEN
      REWRITE_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `(v:num) IN (0 INSERT Smin) UNION (Q:num->bool)` ASSUME_TAC
      THENL
     [UNDISCH_TAC `(v:num) IN ((0 INSERT Smin) UNION (Q:num->bool)) UNION
       (A:num->bool)` THEN
      UNDISCH_TAC `~((v:num) IN A)` THEN
      REWRITE_TAC[IN_UNION] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    USE_THEN "cN" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "lN" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "coheq" (MP_TAC o SPECL [`v:num`; `1`]) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier((Gv:num->(A->A)group) v))
        (\h:A->A. (c1:(A->A)->(num->K)->num->K)
                  ((iv2:num->(A->A)->A->A) v h)) =
      RESTRICTION (group_carrier(Gv v))
        (\h. (c0:(A->A)->(num->K)->num->K)
             ((iv:num->(A->A)->A->A) v h))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
      USE_THEN "ivmem" (MP_TAC o SPECL [`v:num`; `h:A->A`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXPAND_TAC "c1" THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED (CONJUNCT2 th)]) THEN
      USE_THEN "ivdef" (fun th -> USE_THEN "iv2def" (fun th2 ->
        REWRITE_TAC[REWRITE_RULE[I_THM] th; REWRITE_RULE[I_THM] th2])) THEN
      USE_THEN "tri" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "lp1" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c0:(A->A)->(num->K)->num->K` o el 3 o CONJUNCTS)
      THEN
    ANTS_TAC THENL [USE_THEN "c0cc" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "selc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "infl")] THEN
  USE_THEN "c2" MP_TAC THEN
  USE_THEN "sel0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sha0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "h0a" (fun th -> USE_THEN "h0s" (fun th2 ->
    REWRITE_TAC[th; th2])) THEN
  USE_THEN "isum" MP_TAC THEN
  USE_THEN "infl" (MP_TAC o REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
  CONV_TAC ALPHA_NORM_CONV THEN INT_POS_TAC THEN INT_ARITH_TAC);;

the_interface := twprimesgw_saved_interface;;
type_invention_error := twprimesgw_saved_tie;;
