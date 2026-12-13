(* ========================================================================= *)
(* The corestriction as one operator on the carriers H1, with the Hecke      *)
(* operator T_l and cohcarrier_j_deg as instances, and the lower operator,   *)
(* the corestriction from Gamma_H(M) n Gamma_0(qM) along                     *)
(* cohcarrier_conj_lower q. The file needs FLT/cohlevelmaps.ml.              *)
(*                                                                           *)
(*   cohcarrier_cores and COHCARRIER_CORES_HOMOMORPHISM: the                 *)
(*   corestriction.                                                          *)
(*                                                                           *)
(*   COHCARRIER_HECKE_T_CORES and COHCARRIER_J_DEG_CORES: T_l and            *)
(*   cohcarrier_j_deg as corestrictions.                                     *)
(*                                                                           *)
(*   COHCARRIER_GAMMA_H_LOWER_FINITE_INDEX and                               *)
(*   COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM: the lower group and the lower     *)
(*   conjugation.                                                            *)
(*                                                                           *)
(*   cohcarrier_hecke_lower and COHCARRIER_HECKE_LOWER_HOMOMORPHISM: the     *)
(*   lower operator.                                                         *)
(* ========================================================================= *)

needs "FLT/cohlevelmaps.ml";;

(* ------------------------------------------------------------------------- *)
(* The corestriction (the transfer applied to f o c). cohcarrier_cores M H h *)
(* c A: f |-> (g |-> the sum over the left cosets X of h in Gamma_H(M) of    *)
(* f(c(t(g,X)))) (COHCARRIER_CORES_APPLY), with t given by                   *)
(* group_transfer_element. For a subgroup h of Gamma_H(M) of finite index    *)
(* and a homomorphism c from h to Gamma_H'(M'), c(t(g,X)) lies in            *)
(* Gamma_H'(M') (COHCARRIER_CORES_COSETS), so the corestriction maps         *)
(* H1(M',H') to H1(M,H) (COHCARRIER_CORES_IN_H1, by                          *)
(* GROUP_TRANSFER_HOMOMORPHISM_MODULE) and is a module homomorphism          *)
(* (COHCARRIER_CORES_HOMOMORPHISM).                                          *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_cores = new_definition
 `cohcarrier_cores M (H:int->bool) (h:int^2^2->bool) (c:int^2^2->int^2^2)
                   (A:B group#(R->B->B)) (f:int^2^2->B) =
        RESTRICTION (cohcarrier_gamma_h M H)
         (\g. group_sum (FST A)
                {left_coset (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h M H)) x h |x|
                 x IN cohcarrier_gamma_h M H}
                (\X. f(c(group_transfer_element
                          (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h M H)) g X))))`;;

let COHCARRIER_CORES_APPLY = prove
 (`!M (H:int->bool) h c (A:B group#(R->B->B)) f g.
        g IN cohcarrier_gamma_h M H
        ==> cohcarrier_cores M H h c A f g =
            group_sum (FST A)
             {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) x h |x|
              x IN cohcarrier_gamma_h M H}
             (\X. f(c(group_transfer_element
                       (subgroup_generated
                          (special_linear_group integer_ring)
                          (cohcarrier_gamma_h M H)) g X)))`,
  SIMP_TAC[cohcarrier_cores; RESTRICTION]);;

let COHCARRIER_CORES_COSETS = prove
 (`!M (H:int->bool) M' (H':int->bool) h c g X.
        H subgroup_of unit_group(integer_mod_ring M) /\
        h subgroup_of subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) h,
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H')) c /\
        H' subgroup_of unit_group(integer_mod_ring M') /\
        g IN cohcarrier_gamma_h M H /\
        X IN {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) x h |x|
              x IN cohcarrier_gamma_h M H}
        ==> c(group_transfer_element
               (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) g X) IN
            cohcarrier_gamma_h M' H'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:int^2^2->bool) subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_transfer_element
     (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M H)) g X IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`;
      `h:int^2^2->bool`; `g:int^2^2`; `X:int^2^2->bool`]
     GROUP_TRANSFER_ELEMENT) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring) h,
      subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h M' H')) (c:int^2^2->int^2^2)` THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP]);;

let COHCARRIER_CORES_IN_H1 = prove
 (`!r M (H:int->bool) M' (H':int->bool) h c (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        h subgroup_of subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H) /\
        FINITE {left_coset (subgroup_generated
                              (special_linear_group integer_ring)
                              (cohcarrier_gamma_h M H)) x h |x|
                x IN cohcarrier_gamma_h M H} /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) h,
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H')) c /\
        f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e)))
        ==> cohcarrier_cores M H h c (V,e) f IN
            group_carrier(FST(cohcarrier_h1 M H (V,e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th])) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[cohcarrier_cores; RESTRICTION_IN_EXTENSIONAL; FST] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `h:int^2^2->bool`; `V:B group`; `e:R->B->B`;
    `(f:int^2^2->B) o (c:int^2^2->int^2^2)`]
   GROUP_TRANSFER_HOMOMORPHISM_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP] THEN
    SUBGOAL_THEN `(h:int^2^2->bool) SUBSET cohcarrier_gamma_h M H`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
        check (fun th -> can (term_match [] `s subgroup_of
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M (H:int->bool))`) (concl th))) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   COHCARRIER_GAMMA_H_SUBGROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M' (H':int->bool))` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP; o_THM]]);;

let COHCARRIER_CORES_HOMOMORPHISM = prove
 (`!r M (H:int->bool) M' (H':int->bool) h c (V:B group) (e:R->B->B).
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\ module r (V,e) /\
        h subgroup_of subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H) /\
        FINITE {left_coset (subgroup_generated
                              (special_linear_group integer_ring)
                              (cohcarrier_gamma_h M H)) x h |x|
                x IN cohcarrier_gamma_h M H} /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) h,
          subgroup_generated (special_linear_group integer_ring)
            (cohcarrier_gamma_h M' H')) c
        ==> module_homomorphism r
             (cohcarrier_h1 M' H' (V,e),cohcarrier_h1 M H (V,e))
             (cohcarrier_cores M H h c (V,e))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g X. g IN cohcarrier_gamma_h M H /\
          X IN {left_coset (subgroup_generated
                              (special_linear_group integer_ring)
                              (cohcarrier_gamma_h M H)) x h |x|
                x IN cohcarrier_gamma_h M H}
          ==> (c:int^2^2->int^2^2)
               (group_transfer_element
                 (subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M H)) g X) IN
              cohcarrier_gamma_h M' H'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_CORES_COSETS THEN
    EXISTS_TAC `h:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f z. f IN group_carrier(FST(cohcarrier_h1 M' H' (V,e:R->B->B))) /\
          z IN cohcarrier_gamma_h M' H'
          ==> (f:int^2^2->B) z IN group_carrier V`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `M':num`; `H':int->bool`;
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
    MATCH_MP_TAC COHCARRIER_CORES_IN_H1 THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `M':num`; `H':int->bool`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[COHCARRIER_H1_OPS] THEN
    MAP_EVERY X_GEN_TAC [`f:int^2^2->B`; `f':int^2^2->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
    ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THENL
     [ASM_SIMP_TAC[COHCARRIER_CORES_APPLY; FST] THEN
      GEN_REWRITE_TAC RAND_CONV [RESTRICTION] THEN
      ASM_SIMP_TAC[COHCARRIER_CORES_APPLY; FST] THEN
      MATCH_MP_TAC GROUP_SUM_ABELIAN_MUL_EQ THEN
      ASM_SIMP_TAC[RESTRICTION];
      ASM_REWRITE_TAC[cohcarrier_cores; RESTRICTION]];
    REWRITE_TAC[COHCARRIER_H1_OPS] THEN
    MAP_EVERY X_GEN_TAC [`a:R`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
    ASM_CASES_TAC `(g:int^2^2) IN cohcarrier_gamma_h M H` THENL
     [ASM_SIMP_TAC[COHCARRIER_CORES_APPLY; FST] THEN
      GEN_REWRITE_TAC RAND_CONV [RESTRICTION] THEN
      ASM_SIMP_TAC[COHCARRIER_CORES_APPLY; FST] THEN
      MATCH_MP_TAC GROUP_SUM_ABELIAN_HOM_EQ THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[cohcarrier_cores; RESTRICTION]]]);;

(* ------------------------------------------------------------------------- *)
(* T_l and cohcarrier_j_deg are corestrictions: COHCARRIER_HECKE_T_CORES     *)
(* (from Gamma_H(M) n Gamma^0(l) along cohcarrier_conj_upper l) and          *)
(* COHCARRIER_J_DEG_CORES (from the image of cohcarrier_conj_lower d along   *)
(* cohcarrier_conj_upper d).                                                 *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_CORES = prove
 (`!M (H:int->bool) l (A:B group#(R->B->B)).
        cohcarrier_hecke_t M H l A =
        cohcarrier_cores M H
         (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l)
         (cohcarrier_conj_upper l) A`,
  REWRITE_TAC[FUN_EQ_THM; cohcarrier_hecke_t; cohcarrier_cores]);;

let COHCARRIER_J_DEG_CORES = prove
 (`!M (H:int->bool) M' (H':int->bool) d (A:B group#(R->B->B)).
        cohcarrier_j_deg M H M' H' d A =
        cohcarrier_cores M H
         (IMAGE (cohcarrier_conj_lower d) (cohcarrier_gamma_h M' H'))
         (cohcarrier_conj_upper d) A`,
  REWRITE_TAC[FUN_EQ_THM; cohcarrier_j_deg; cohcarrier_cores]);;

(* ------------------------------------------------------------------------- *)
(* The lower group: Gamma_H(M) n Gamma_0(qM), a subgroup of Gamma_H(M)       *)
(* (COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF) of finite index for M and q        *)
(* nonzero (COHCARRIER_GAMMA_H_LOWER_FINITE_INDEX), as it contains           *)
(* Gamma(qM). qM and q divide the lower left entry                           *)
(* (COHCARRIER_GAMMA_H_LOWER_DVD_ENTRY), and for q coprime to M membership   *)
(* is q dividing that entry (COHCARRIER_GAMMA_H_LOWER_COPRIME).              *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF = prove
 (`!M (H:int->bool) q.
        H subgroup_of unit_group(integer_mod_ring M)
        ==> (cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M))
            subgroup_of
            subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M H)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
  REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; CONGRUENCE_SUBGROUP_0]);;

let COHCARRIER_GAMMA_H_LOWER_FINITE_INDEX = prove
 (`!M (H:int->bool) q.
        ~(M = 0) /\ ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> FINITE
             {left_coset
                (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) x
                (cohcarrier_gamma_h M H INTER
                 congruence_subgroup_0 (q * M)) |x|
              x IN cohcarrier_gamma_h M H}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_INTER THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
  EXISTS_TAC `principal_congruence_subgroup (q * M)` THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0; PRINCIPAL_CONGRUENCE_SUBGROUP;
               NORMAL_SUBGROUP_IMP_SUBGROUP; SUBSET_REFL;
               INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT; MULT_EQ_0] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  SIMP_TAC[]);;

let COHCARRIER_GAMMA_H_LOWER_DVD_ENTRY = prove
 (`!M (H:int->bool) q g.
        g IN cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)
        ==> &(q * M) divides g$2$1 /\ &q divides g$2$1`,
  REWRITE_TAC[IN_INTER; congruence_subgroup_0; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&(q * M) divides (g:int^2^2)$2$1` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

let COHCARRIER_GAMMA_H_LOWER_COPRIME = prove
 (`!M (H:int->bool) q g.
        coprime(q,M) /\ g IN cohcarrier_gamma_h M H
        ==> (g IN congruence_subgroup_0 (q * M) <=> &q divides g$2$1)`,
  REWRITE_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&M divides (g:int^2^2)$2$1` THEN
  UNDISCH_TAC `coprime(q:num,M)` THEN
  REWRITE_TAC[num_coprime; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The lower operator. For q nonzero, cohcarrier_conj_lower q maps           *)
(* Gamma_H(M) n Gamma_0(qM) into Gamma_H(M)                                  *)
(* (COHCARRIER_GAMMA_H_LOWER_CONJ_LOWER_IN) as a homomorphism                *)
(* (COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM). cohcarrier_hecke_lower M H q A:   *)
(* the corestriction from Gamma_H(M) n Gamma_0(qM) along                     *)
(* cohcarrier_conj_lower q, a module endomorphism of H1 for M and q nonzero  *)
(* (COHCARRIER_HECKE_LOWER_HOMOMORPHISM).                                    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_GAMMA_H_LOWER_CONJ_LOWER_IN = prove
 (`!M (H:int->bool) q g.
        ~(q = 0) /\
        g IN cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)
        ==> cohcarrier_conj_lower q g IN cohcarrier_gamma_h M H`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_INTER; IN_COHCARRIER_GAMMA_H_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; COHCARRIER_CONJ_LOWER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `x:int`] THEN STRIP_TAC THEN
  UNDISCH_TAC `&(q * M) divides (c:int)` THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(&q * &M) * t = &q * (&M * t):int` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE]);;

let COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM = prove
 (`!M (H:int->bool) q.
        ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M)),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H))
             (cohcarrier_conj_lower q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP; CONGRUENCE_SUBGROUP_0;
               SUBGROUP_OF_INTER; CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_CONJ_LOWER_IN] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_CONJ_LOWER_MUL THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `(x:int^2^2) IN s INTER t`) (concl th)))) THEN
  REWRITE_TAC[IN_INTER; congruence_subgroup_0; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MESON_TAC[INTEGER_RULE `(q * m:int) divides c ==> q divides c`]);;

let cohcarrier_hecke_lower = new_definition
 `cohcarrier_hecke_lower M (H:int->bool) q (A:B group#(R->B->B)) =
        cohcarrier_cores M H
         (cohcarrier_gamma_h M H INTER congruence_subgroup_0 (q * M))
         (cohcarrier_conj_lower q) A`;;

let COHCARRIER_HECKE_LOWER_HOMOMORPHISM = prove
 (`!r M (H:int->bool) q (V:B group) (e:R->B->B).
        ~(M = 0) /\ ~(q = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e)
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),cohcarrier_h1 M H (V,e))
             (cohcarrier_hecke_lower M H q (V,e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_hecke_lower] THEN
  MATCH_MP_TAC COHCARRIER_CORES_HOMOMORPHISM THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_LOWER_SUBGROUP_OF;
               COHCARRIER_GAMMA_H_LOWER_FINITE_INDEX;
               COHCARRIER_CONJ_LOWER_L_HOMOMORPHISM]);;
