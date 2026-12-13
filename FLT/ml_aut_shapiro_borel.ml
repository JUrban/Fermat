(* ========================================================================= *)
(* Modularity lifting, the automorphic side: SHAPIRO'S LEMMA FOR A SET WHOSE *)
(* BASE POINT HAS THE STABILIZER B_H, AS AN ISOMORPHISM.                     *)
(*                                                                           *)
(* Let m be prime to the level N, hm a subgroup of the units modulo m such   *)
(* that every unit is a square times an element of hm, and xs a finite set   *)
(* with a transitive action a of GL2(Z/m) whose base point x0 has the        *)
(* stabilizer B_H = {(s11 s12; 0 s22) : s11 / s22 in hm}.                    *)
(* Let hn be the units modulo N m whose reduction modulo m lies in hm.       *)
(*                                                                           *)
(*   MLSHAP_COEFF_SHAPIRO_BOREL_H_ISO   for every commutative ring k there   *)
(*        is an ISOMORPHISM ps of H^1(Gamma_0(N), k[xs]) onto                *)
(*        Hom(Gamma_hn(N m), k) with ps [f] = f(.)(x0) and                   *)
(*        ps (T_l x) = <d> T_l (ps x) for every l <> 0 prime to m and every  *)
(*        unit class d modulo N m with d d l in hm modulo m.                 *)
(*                                                                           *)
(* MLSHAP_COEFF_SHAPIRO_BOREL_H of FLT/ml_aut_shapiro_prod.ml is the         *)
(* injectivity half of this statement: the same hypotheses, the same map,    *)
(* the same two formulas, "a homomorphism that kills only 0" in the place of *)
(* "an isomorphism". Its proof has the isomorphism in hand (from             *)
(* MLSHP_GSET_SHAPIRO); the proof below is that proof, with the first        *)
(* conjunct of the statement added. The two theorems can be merged: the      *)
(* statement below implies the other one.                                    *)
(*                                                                           *)
(* Why the isomorphism is wanted: a class of Hom(Gamma_hn(N m), k) with      *)
(* <d> T_l z = c l z comes from a class x of H^1(Gamma_0(N), k[xs]) with     *)
(* T_l x = c l x, and for a discrete valuation ring k the class x can be     *)
(* reduced modulo the maximal ideal (ML_COEFF_REDUCE of FLT/                 *)
(* ml_aut_coeff.ml).                                                         *)
(*                                                                           *)
(* No new constant. It pins the numeral priorities after its needs line and  *)
(* restores the interface and the type invention flag at its end.            *)
(* ========================================================================= *)

let ml_aut_shapiro_borel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_prod.ml";;

let ml_aut_shapiro_borel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* Shapiro's lemma for a transitive set whose base point has the stabilizer  *)
(* B_H, WITH ITS MAP: an isomorphism ps of H^1(Gamma_0(N), k[xs]) onto       *)
(* Hom(Gamma_hn(N m), k), ps [f] = f(.)(x0), and                             *)
(* ps (T_l x) = <d> T_l (ps x) for every l <> 0 prime to m (the primes of N  *)
(* included) and every unit class d modulo N m with d d l in hm modulo m.    *)
let MLSHAP_COEFF_SHAPIRO_BOREL_H_ISO = prove
 (`!N m (hm:int->bool) (hn:int->bool) (xs:P->bool) a x0 (k:A ring).
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
     hm subgroup_of unit_group(integer_mod_ring m) /\
     (!u. u IN group_carrier(unit_group(integer_mod_ring m))
          ==> ?w c. w IN group_carrier(unit_group(integer_mod_ring m)) /\
                    c IN hm /\
                    u = ring_mul (integer_mod_ring m)
                          (ring_mul (integer_mod_ring m) w w) c) /\
     hn = {u | u IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
               ring_of_int (integer_mod_ring m) u IN hm} /\
     FINITE xs /\
     group_action (general_linear_group (integer_mod_ring m)) xs a /\
     x0 IN xs /\
     (!x. x IN xs
          ==> ?s. s IN group_carrier
                        (general_linear_group (integer_mod_ring m)) /\
                  a s x0 = x) /\
     (!s. s IN group_carrier(general_linear_group (integer_mod_ring m))
          ==> (a s x0 = x0 <=>
               s$2$1 = ring_0 (integer_mod_ring m) /\
               ring_div (integer_mod_ring m) (s$1$1) (s$2$2) IN hm))
     ==> ?ps. module_isomorphism k
               (ml_h1_coeff N (group_carrier(unit_group(integer_mod_ring N)))
                  m (product_module xs (\x:P. ring_module k))
                  (mgs_fun_act m a xs),
                cohcarrier_h1 (N * m) hn (ring_module k)) ps /\
              module_homomorphism k
               (ml_h1_coeff N (group_carrier(unit_group(integer_mod_ring N)))
                  m (product_module xs (\x:P. ring_module k))
                  (mgs_fun_act m a xs),
                cohcarrier_h1 (N * m) hn (ring_module k)) ps /\
              (!x. x IN group_carrier(FST(ml_h1_coeff N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         m (product_module xs (\x:P. ring_module k))
                         (mgs_fun_act m a xs))) /\
                   ps x = group_id(FST(cohcarrier_h1 (N * m) hn
                                         (ring_module k)))
                   ==> x = group_id(FST(ml_h1_coeff N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         m (product_module xs (\x:P. ring_module k))
                         (mgs_fun_act m a xs)))) /\
              (!f. f IN crossed_homomorphisms
                          (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N
                               (group_carrier(unit_group
                                 (integer_mod_ring N)))))
                          (product_module xs (\x:P. ring_module k))
                          (ml_red_act m (mgs_fun_act m a xs))
                   ==> ps (hcoh_h1pi
                            (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N
                                 (group_carrier(unit_group
                                   (integer_mod_ring N)))))
                            (product_module xs (\x:P. ring_module k))
                            (ml_red_act m (mgs_fun_act m a xs)) f) =
                       RESTRICTION (cohcarrier_gamma_h (N * m) hn)
                                   (\y. f y x0)) /\
              (!l d x. ~(l = 0) /\ coprime(l,m) /\
                       d IN group_carrier
                              (unit_group(integer_mod_ring (N * m))) /\
                       ring_of_int (integer_mod_ring m) (d * d * &l) IN hm /\
                       x IN group_carrier(FST(ml_h1_coeff N
                            (group_carrier(unit_group(integer_mod_ring N)))
                            m (product_module xs (\x:P. ring_module k))
                            (mgs_fun_act m a xs)))
                       ==> ps (ml_hecke_coeff N
                                (group_carrier(unit_group
                                  (integer_mod_ring N)))
                                m (product_module xs (\x:P. ring_module k))
                                (mgs_fun_act m a xs) l x) =
                           cohcarrier_diamond (N * m) hn d
                             (cohcarrier_hecke_t (N * m) hn l
                                (ring_module k) (ps x)))`,
  let topn_t = `group_carrier(unit_group(integer_mod_ring N))`
  and hn_t = `{u | u IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
                   ring_of_int (integer_mod_ring m) u IN (hm:int->bool)}`
  and ph0_t = `ph0:((int^2^2->P->A)->bool)->int^2^2->A`
  and x_t = `x:(int^2^2->P->A)->bool` in
  let ins = vsubst [hn_t,`hn:int->bool`] in
  let iso_t = ins
   `module_isomorphism k
     (hcoh_h1_space
       (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h N
           (group_carrier(unit_group(integer_mod_ring N)))))
       (product_module (xs:P->bool) (\x:P. ring_module (k:A ring)))
       (ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs)),
      cohcarrier_h1 (N * m) hn (ring_module k))
     (ph0:((int^2^2->P->A)->bool)->int^2^2->A)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC MLSHP_BOREL_SL_TRANSITIVE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC MLSHP_BOREL_STABILIZER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "stab") ASSUME_TAC) THEN
  SUBGOAL_THEN `~(N * m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  MP_TAC(ISPECL [`N:num`; topn_t; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                 `x0:P`; `k:A ring`] MLSHP_GSET_SHAPIRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  USE_THEN "stab" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN ph0_t (CONJUNCTS_THEN2 (LABEL_TAC "iso0")
     (CONJUNCTS_THEN2 (LABEL_TAC "phf") (LABEL_TAC "hk")))))) THEN
  MP_TAC(ISPECL [`N:num`; topn_t; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                 `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN iso_t ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_h1] THEN USE_THEN "iso0" ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(LABEL_TAC "phin" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  EXISTS_TAC ph0_t THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM
      (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM (ASSUME iso_t))) THEN
    REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    X_GEN_TAC `f:int^2^2->P->A` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gg:int^2^2` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [USE_THEN "phf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`N * m`; hn_t; `ring_module (k:A ring)`]
        MLSHAP_H1_EXTENSIONAL) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "phin" MATCH_MP_TAC THEN
      MATCH_MP_TAC MLSHAP_H1PI_IN THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `d:int`; x_t] THEN STRIP_TAC THEN
  MP_TAC MLSHP_BOREL_SIGMA THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l:num`; `sg:int^2^2`] MLSHP_TAU_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_TOP]; ALL_TAC] THEN
  ABBREV_TAC `tu = cohcarrier_conj_upper l sg` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 (N * m) subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_TOP] THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `(ph0:((int^2^2->P->A)->bool)->int^2^2->A) x IN
         group_carrier
          (FST(cohcarrier_h1 (N * m) hn (ring_module (k:A ring))))`)
  ASSUME_TAC THENL
   [USE_THEN "phin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m`; hn_t; `l:num`; `FST(ring_module (k:A ring))`;
    `SND(ring_module (k:A ring))`;
    `(ph0:((int^2^2->P->A)->bool)->int^2^2->A) x`]
   COHCARRIER_HECKE_T_IN_H1) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MODULE_RING_MODULE]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m`; `m:num`; hn_t; `FST(ring_module (k:A ring))`;
    `SND(ring_module (k:A ring))`; `d:int`;
    `ring_of_int (integer_mod_ring (N * m)) ((tu:int^2^2)$2$2)`;
    ins `cohcarrier_hecke_t (N * m) hn l (ring_module (k:A ring))
          ((ph0:((int^2^2->P->A)->bool)->int^2^2->A) x)`]
   MLSHP_DIAMOND_CLASS) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE;
      X_GEN_TAC `h:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`unit_group(integer_mod_ring m)`; `hm:int->bool`]
        IN_SUBGROUP_ID) THEN
      ASM_REWRITE_TAC[UNIT_GROUP];
      MP_TAC(SPEC `N * m` COHCARRIER_GAMMA0_UNITS) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `tu:int^2^2` o CONJUNCT1) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT; GSYM INT_OF_NUM_MUL;
                      INT_REM_REM_MUL] THEN
      UNDISCH_TAC
       `ring_of_int (integer_mod_ring m) ((sg:int^2^2)$2$2) =
        ring_of_int (integer_mod_ring m) d` THEN
      REWRITE_TAC[INTEGER_MOD_RING_OF_INT]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m`; hn_t; `FST(ring_module (k:A ring))`;
    `SND(ring_module (k:A ring))`;
    `ring_of_int (integer_mod_ring (N * m)) ((tu:int^2^2)$2$2)`;
    `tu:int^2^2`;
    ins `cohcarrier_hecke_t (N * m) hn l (ring_module (k:A ring))
          ((ph0:((int^2^2->P->A)->bool)->int^2^2->A) x)`]
   COHCARRIER_DIAMOND_EQ_RAW) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m`; hn_t; `l:num`; `tu:int^2^2`;
    `FST(ring_module (k:A ring))`; `SND(ring_module (k:A ring))`;
    `(ph0:((int^2^2->P->A)->bool)->int^2^2->A) x`]
   COHCARRIER_HECKE_T_DIAMOND_RAW_COMM) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "hk" (MP_TAC o SPECL
   [`l:num`; x_t; `sg:int^2^2`;
    `group_id(special_linear_group integer_ring):int^2^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gg:int^2^2` THEN
  ASM_CASES_TAC (ins `(gg:int^2^2) IN cohcarrier_gamma_h (N * m) hn`) THENL
   [ALL_TAC;
    TRANS_TAC EQ_TRANS `ARB:A` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`N * m`; hn_t; `ring_module (k:A ring)`]
        MLSHAP_H1_EXTENSIONAL) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "phin" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION]]] THEN
  USE_THEN "hk" (MP_TAC o SPECL
   [`l:num`; x_t; `sg:int^2^2`; `gg:int^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED;
              MLSHAP_TRANSFER_ELEMENT_SUBGROUP] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `xc:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (ins `group_transfer_element (special_linear_group integer_ring) gg xc IN
         cohcarrier_gamma_h (N * m) hn INTER cohcarrier_gamma0_upper l`)
  MP_TAC THENL
   [MATCH_MP_TAC MLSHAP_TRANSFER_ELEMENT_IN THEN
    EXISTS_TAC (ins `cohcarrier_gamma_h (N * m) hn`) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                 INTER_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `te = group_transfer_element (special_linear_group integer_ring)
           gg (xc:int^2^2->bool)` THEN
  REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N * m`; hn_t; `l:num`; `te:int^2^2`]
    COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[cohcarrier_diamond_raw; RESTRICTION] THEN AP_TERM_TAC THEN
  EXPAND_TAC "tu" THEN MATCH_MP_TAC MLSHP_CONJ_UPPER_CONJ THEN
  EXISTS_TAC `N:num` THEN EXISTS_TAC topn_t THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_shapiro_borel_saved_interface;;
type_invention_error := ml_aut_shapiro_borel_saved_tie;;
