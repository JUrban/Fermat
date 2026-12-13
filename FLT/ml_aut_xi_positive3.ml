(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE POSITIVITY OF THE CENTRAL   *)
(* ELEMENT FOR A CLASS THAT ITS OPERATOR DOES NOT KILL (no corner).          *)
(*                                                                           *)
(* Let N = N0 m^2, m the product of a finite set INs of primes that do not   *)
(* divide N0, p an odd prime, and Ap a ring of characteristic 0 with field   *)
(* of fractions (Fr,jf).                                                     *)
(*                                                                           *)
(*   ML_XI_POSITIVE_CLASS_LS  Let z0 be a class of Hom(Gamma_0(N), Fr) that  *)
(*       the operator of the central element, ml_xi_level Fr p N0 INs, does  *)
(*       not kill, with T_l z0 = jf (cl l) z0 for the l of a set ls of       *)
(*       primes outside INs, cl l in Ap. Then there is a nonzero class z of  *)
(*       Hom(Gamma_hn(N DIV m), Ap), hn = cohcarrier_tw_units p (N DIV m)    *)
(*       INs, with <d> T_l z = cl l z for the l of ls and the unit classes   *)
(*       d modulo N DIV m with d d l in cohcarrier_tw_units p m INs modulo   *)
(*       m.                                                                  *)
(*                                                                           *)
(* This is the statement ML_XI_POSITIVE_NZ_LS of                             *)
(* FLT/ml_aut_xi_positive2.ml without the corner of the localized            *)
(* cohomology and without a point of the Hecke algebra: there z0 lies in the *)
(* span of the corner at a point, where the operator is injective            *)
(* (ML_XI_LEVEL_POINT_INJECTIVE); here "not killed" is the hypothesis, and   *)
(* the conclusion is the same.                                               *)
(*                                                                           *)
(* How the proof goes: Shapiro's isomorphism for the pairs of lines          *)
(* (ML_XI_OP_SHAPIRO) turns z0 into a class xc of                            *)
(* H^1(Gamma_0(N0), Fr[mgs_pairs INs]) that the central element does not     *)
(* kill, an eigenclass of the Hecke operators at the l of ls with the values *)
(* jf (cl l); MLXQ_DESCENT, with the facts on the coset sets                 *)
(* (MLXQ_COSETS_GOOD), gives the class over Ap at the level N0 m = N DIV m.  *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_xi_positive3_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_xi_positive2.ml";;

let ml_aut_xi_positive3_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

let ML_XI_POSITIVE_CLASS_LS = prove
 (`!N N0 (INs:num->bool) p (Ap:P ring) (Fr:F ring) (jf:P->F) (cl:num->P)
    (ls:num->bool) (z0:int^2^2->F).
        ~(N = 0) /\ prime p /\ ~(p = 2) /\ FINITE INs /\
        (!q. q IN INs ==> prime q /\ ~(q divides N0)) /\
        N0 * nproduct INs (\r. r) EXP 2 = N /\
        ring_char Ap = 0 /\ field_of_fractions (Ap,Fr) jf /\
        z0 IN group_carrier
               (FST(cohcarrier_h1 N
                     (group_carrier(unit_group(integer_mod_ring N)))
                     (ring_module Fr))) /\
        ~(ml_xi_level Fr p N0 INs z0 =
          group_id
           (FST(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (ring_module Fr)))) /\
        (!l. l IN ls
             ==> prime l /\ ~(l IN INs) /\ cl l IN ring_carrier Ap /\
                 cohcarrier_hecke_t N
                  (group_carrier(unit_group(integer_mod_ring N))) l
                  (ring_module Fr) z0 =
                 SND(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module Fr))
                    (jf (cl l)) z0)
        ==> ?z. z IN group_carrier
                      (FST(cohcarrier_h1 (N DIV nproduct INs (\q. q))
                            (cohcarrier_tw_units p
                              (N DIV nproduct INs (\q. q)) INs)
                            (ring_module Ap))) /\
                ~(z = group_id
                       (FST(cohcarrier_h1 (N DIV nproduct INs (\q. q))
                             (cohcarrier_tw_units p
                               (N DIV nproduct INs (\q. q)) INs)
                             (ring_module Ap)))) /\
                !l (d:int).
                    l IN ls /\
                    d IN group_carrier
                          (unit_group
                            (integer_mod_ring (N DIV nproduct INs (\q. q)))) /\
                    ring_of_int (integer_mod_ring (nproduct INs (\r. r)))
                                (d * d * &l) IN
                    cohcarrier_tw_units p (nproduct INs (\r. r)) INs
                    ==> cohcarrier_diamond (N DIV nproduct INs (\q. q))
                         (cohcarrier_tw_units p
                           (N DIV nproduct INs (\q. q)) INs)
                         d
                         (cohcarrier_hecke_t (N DIV nproduct INs (\q. q))
                           (cohcarrier_tw_units p
                             (N DIV nproduct INs (\q. q)) INs)
                           l (ring_module Ap) z) =
                        SND(cohcarrier_h1 (N DIV nproduct INs (\q. q))
                             (cohcarrier_tw_units p
                               (N DIV nproduct INs (\q. q)) INs)
                             (ring_module Ap))
                           (cl l) z`,
  let fr = `Fr:F ring` and ap = `Ap:P ring` and jf = `jf:P->F`
  and cl = `cl:num->P` and ls = `ls:num->bool`
  and z0 = `z0:int^2^2->F` in
  let sub tm = vsubst [`INs:num->bool`,`sq:num->bool`; fr,`k:F ring`]
                      (inst [`:F`,`:A`] tm) in
  let m = `nproduct INs (\r. r)`
  and top0 = `group_carrier(unit_group(integer_mod_ring N0))`
  and wx = sub mlxq_wx and ax = sub mlxq_ax and rx = sub mlxq_rx in
  let h1x = list_mk_icomb "ml_h1_coeff" [`N0:num`; top0; m; wx; ax]
  and idof h = list_mk_icomb "group_id" [list_mk_icomb "FST" [h]]
  and inc x s = list_mk_icomb "IN" [x; s] in
  let xcv = mk_var("xc",hd(snd(dest_type(hd(snd(dest_type(type_of h1x)))))))
  and zeta_v = `zeta:int^2^2->P`
  and xi = `ml_xi_elts (Fr:F ring) p INs` in
  let jcl = mk_comb(jf,mk_comb(cl,`l:num`)) in
  let xi_xc =
    mk_comb(list_mk_icomb "hcoh_h1_map" [mlxq_gam; wx; rx; xi],xcv) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 5 cs; el 6 cs; el 7 cs;
      el 8 cs] THEN
    LABEL_TAC "n0f" (el 4 cs) THEN LABEL_TAC "xinz" (el 9 cs) THEN
    LABEL_TAC "zeig" (el 10 cs)) THEN
  (* the level: N0 <> 0, the primes of INs, m <> 0 prime to N0 *)
  SUBGOAL_THEN `~(N0 = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
    UNDISCH_TAC `N0 * nproduct INs (\r. r) EXP 2 = N` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. r IN INs ==> prime r` ASSUME_TAC THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN mlxq_use "n0f" [`r:num`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `INs:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `coprime(nproduct INs (\r. r),N0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN
    DISCH_TAC THEN mlxq_use "n0f" [`r:num`] THEN
    SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  (* the pairs of lines; Fr is a field of characteristic 0 *)
  MP_TAC(SPEC `INs:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `ring_char (Fr:F ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o
      MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N0:num`; top0; m; `mgs_pairs INs`; `mgs_pairs_acts INs`;
                 fr] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    FIRST_ASSUM(ACCEPT_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [mgs_torus_set]);
    DISCH_THEN(fun th -> let cs = CONJUNCTS th in
      ASSUME_TAC(el 2 cs) THEN
      ASSUME_TAC(REWRITE_RULE[GSYM ml_coeff_module] (el 3 cs)))] THEN
  SUBGOAL_THEN (list_mk_icomb "module" [fr; h1x]) ASSUME_TAC THENL
   [REWRITE_TAC[ml_h1_coeff] THEN
    MP_TAC(ISPECL [fr; mlxq_gam; wx; rx] MLCOEFF_H1_STRUCTURE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* Shapiro's isomorphism ph for the pairs of lines; z0 = ph xc *)
  MP_TAC(ISPECL [`N0:num`; m; `mgs_pairs INs`; `mgs_pairs_acts INs`;
                 `mgs_pairs_base INs`; fr] ML_XI_OP_SHAPIRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "phiso")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "phhecke")
     (LABEL_TAC "phxi"))))) THEN
  USE_THEN "phiso" (fun th ->
    let cs = CONJUNCTS(MATCH_MP MLXI_ISOMORPHISM_FACTS th) in
    LABEL_TAC "phhom" (el 0 cs) THEN LABEL_TAC "phinj" (el 1 cs) THEN
    LABEL_TAC "phsur" (el 2 cs)) THEN
  mlxq_use "phsur" [z0] THEN
  DISCH_THEN(X_CHOOSE_THEN xcv
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  (* the central element does not kill xc *)
  MP_TAC(ISPECL [`N0:num`; `INs:num->bool`; fr; `p:num`] ML_XI_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN (mk_neg(mk_eq(xi_xc,idof h1x))) ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "xinz" MP_TAC THEN REWRITE_TAC[ml_xi_level] THEN
    mlxq_use "phxi" [xi; xcv] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "phhom" (ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN);
    ALL_TAC] THEN
  (* the descent, with the eigen-equations of xc through ph *)
  MP_TAC(SPECL [`p:num`; `INs:num->bool`] MLXQ_COSETS_GOOD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`N0:num`; `INs:num->bool`; `p:num`; ap; fr; jf; xcv;
                 cl; ls] MLXQ_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    mlxq_use "zeig" [`l:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zl")))) THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
      REWRITE_TAC[PRIME_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(l,nproduct INs (\r. r))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `r:num` THEN
      DISCH_TAC THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((r:num) IN INs)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [fr; `N0:num`; top0; m; wx; ax; `l:num`]
      MLCOEFF_HECKE_ENDO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN NO_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN (inc jcl `ring_carrier (Fr:F ring)`) ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC ap THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "phinj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [fr; h1x] MODULE_SMUL_GEN) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    mlxq_use "phhecke" [`l:num`; xcv] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "zl" SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "phhom" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the level N DIV m = N0 m *)
  DISCH_THEN(X_CHOOSE_THEN zeta_v (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeq")))) THEN
  MP_TAC(SPECL [`N0:num`; m] MLXQ_DIV_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC zeta_v THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

the_interface := ml_aut_xi_positive3_saved_interface;;
type_invention_error := ml_aut_xi_positive3_saved_tie;;
