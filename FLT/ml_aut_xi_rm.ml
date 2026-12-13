(* ========================================================================= *)
(* Modularity lifting, the automorphic side: FROM A CLASS OF CHARACTERISTIC  *)
(* 0 THAT THE OPERATOR OF THE CENTRAL ELEMENTS DOES NOT KILL TO THE RESIDUAL *)
(* MODULARITY OF A CURVE AT A SQUAREFREE LEVEL.                              *)
(*                                                                           *)
(* Let p be an odd prime, INs a finite set of primes not dividing N0, m      *)
(* their product, N = N0 m^2 a level prime to p with N0 squarefree, sp a     *)
(* finite set that holds the primes of N; Ap a discrete valuation ring of    *)
(* characteristic 0 with a residue map pm onto a field ky of characteristic  *)
(* p and a field of fractions (Fr, jf); (A1,A2,A3,A4,A6) an elliptic curve   *)
(* with semistable model and irreducible representation modulo p.            *)
(*                                                                           *)
(*   ML_XI_CLASS_RM   if a class z0 of Hom(Gamma_0(N), Fr) with              *)
(*        ml_xi_level Fr p N0 INs z0 <> 0 has T_l z0 = jf (cl l) z0 at the   *)
(*        primes l outside sp, with cl l in Ap and pm (cl l) = a_l of the    *)
(*        curve, then the curve is residually modular at p of the level      *)
(*        N0 m, which is squarefree and prime to p.                          *)
(*   ML_RM_OF_H1_EIGEN  if the system of the curve occurs in                 *)
(*        Hom(Gamma_0(M), k), k a field of characteristic p, then the curve  *)
(*        is residually modular at p of the level M.                         *)
(*   MLXR_TW_UNITS_PPOWER  every unit modulo m has an iterate of p-power     *)
(*        exponent in cohcarrier_tw_units p m sq.                            *)
(*                                                                           *)
(* How the proof of ML_XI_CLASS_RM goes: ML_XI_POSITIVE_CLASS_LS of FLT/     *)
(* FLT/ml_aut_xi_positive3.ml gives a nonzero class of                       *)
(* Hom(Gamma_hn(N0 m), Ap), hn the units modulo N0 m whose order modulo      *)
(* every prime of INs is prime to p, with <d> T_l = cl l; ML_TWISTED_LOWER   *)
(* of FLT/ml_aut_twlower.ml (the group of the units modulo m is an           *)
(* extension of p-power index of its subgroup hm) gives the system of the    *)
(* curve in Hom(Gamma_0(N0 m), ky); then ML_RM_OF_H1_EIGEN (ML_AUT_NE,       *)
(* ML_AUT_DICT_DOWN of FLT/ml_aut_dict.ml; ML_RM_EXC of FLT/                 *)
(* ml_frame_resrep.ml).                                                      *)
(*                                                                           *)
(* The smallest case: INs = {} (m = 1, the operator is the identity, hm is   *)
(* the group of the units modulo 1): the theorem says that a nonzero         *)
(* eigenclass of the level N0 gives the residual modularity at the level N0. *)
(*                                                                           *)
(* No new constant; nothing is assumed. The file pins the numeral priorities *)
(* after its needs lines and restores the interface and the type invention   *)
(* flag at its end.                                                          *)
(* ========================================================================= *)

let ml_aut_xi_rm_saved_tie = !type_invention_error;;
(* ml_aut_xi_positive3.ml: ML_XI_POSITIVE_CLASS_LS; in its closure           *)
(* ml_aut_xi_positive2.ml (MLXQ_UNITS_SQUARE, MLXQ_TW_UNITS_REDUCE,          *)
(* MLXQ_DIV_SQUARE, MLXQ_INT_COPRIME_NPRODUCT), mg_s_phi.ml                  *)
(* (MGSP_NPRODUCT_PRIMES), cohlevel.ml (COHCARRIER_TW_UNITS_SUBGROUP).       *)
type_invention_error := false;;
needs "FLT/ml_aut_xi_positive3.ml";;
(* ml_aut_twlower.ml: ML_TWISTED_LOWER. *)
type_invention_error := false;;
needs "FLT/ml_aut_twlower.ml";;
(* ml_aut_rhostrict.ml: its closure holds ml_aut_dict.ml (ML_AUT_NE,         *)
(* ML_AUT_DICT_DOWN, MLDICT_THETA_INT_INL), ml_frame_resrep.ml (ML_RM_EXC),  *)
(* ml_aut_modular_defs.ml (ml_res_modular).                                  *)
type_invention_error := false;;
needs "FLT/ml_aut_rhostrict.ml";;

let ml_aut_xi_rm_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE UNITS MODULO m: some iterate of p-power exponent of every unit has *)
(* an order prime to p (the group has p^a e elements, p not dividing e: the  *)
(* e-th power of the p^a-th power is 1).                                     *)
(* ========================================================================= *)

let MLXR_TW_UNITS_PPOWER = prove
 (`!p m (sq:num->bool) u.
        ~(m = 0) /\ (!v. v IN sq ==> v divides m) /\ prime p /\
        u IN group_carrier(unit_group(integer_mod_ring m))
        ==> ?e. group_pow (unit_group(integer_mod_ring m)) u (p EXP e) IN
                cohcarrier_tw_units p m sq`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(unit_group(integer_mod_ring m)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring m)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; UNIT_GROUP; SUBSET; IN_ELIM_THM;
                    RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`CARD(group_carrier(unit_group(integer_mod_ring m)))`; `p:num`]
   INDEX_DECOMPOSITION) THEN
  ABBREV_TAC
   `a = index p (CARD(group_carrier(unit_group(integer_mod_ring m))))` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `~(CARD(group_carrier(unit_group(integer_mod_ring m))) = 0) /\ ~(p = 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY] THEN
    ASM_MESON_TAC[PRIME_1];
    DISCH_TAC] THEN
  EXISTS_TAC `a:num` THEN
  SUBGOAL_THEN
   `group_pow (unit_group(integer_mod_ring m)) u (p EXP a) IN
    group_carrier(unit_group(integer_mod_ring m)) /\
    group_pow (unit_group(integer_mod_ring m))
      (group_pow (unit_group(integer_mod_ring m)) u (p EXP a)) e =
    group_id(unit_group(integer_mod_ring m))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GSYM GROUP_POW_MUL; GROUP_POW_GROUP_ORDER];
    ALL_TAC] THEN
  SPEC_TAC(`group_pow (unit_group(integer_mod_ring m)) u (p EXP a)`,
           `g:int`) THEN
  GEN_TAC THEN
  REWRITE_TAC[UNIT_GROUP_POW; INTEGER_MOD_RING_POW;
              el 1 (CONJUNCTS UNIT_GROUP); el 3 (CONJUNCTS INTEGER_MOD_RING);
              INT_REM_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN EXISTS_TAC `e:num` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
    EXISTS_TAC `&m:int` THEN ASM_SIMP_TAC[GSYM num_divides]]);;

(* ========================================================================= *)
(* 2. FROM THE SYSTEM OF THE CURVE IN Hom(Gamma_0(M), k) TO THE RESIDUAL     *)
(* MODULARITY OF THE LEVEL M (the last steps of ML_T1_NOLOW_OF_RM of         *)
(* FLT/ml_aut_rhostrict.ml).                                                 *)
(* ========================================================================= *)

let ML_RM_OF_H1_EIGEN = prove
 (`!(qb:A ring) p A1 A2 A3 A4 A6 M (sp:num->bool) (k:K ring).
         qbar_setting qb /\ prime p /\ ~(p = 2) /\
         ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
         ec_semistable_model (A1,A2,A3,A4,A6) /\
         ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
         ~(M = 0) /\ FINITE sp /\ field k /\ ring_char k = p /\
         ml_h1_eigen M (group_carrier(unit_group(integer_mod_ring M))) k sp
           (ml_theta_int k (ec_ap (A1,A2,A3,A4,A6)))
         ==> ec_residually_modular_of_level (A1,A2,A3,A4,A6) p M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `(A1:int,A2:int,A3:int,A4:int,A6:int)`; `p:num`;
    `k:K ring`; `sp:num->bool`] ML_AUT_NE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `M:num`; `sp:num->bool`;
    `ec_ap (A1:int,A2:int,A3:int,A4:int,A6:int)`; `k:K ring`]
   ML_AUT_DICT_DOWN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [ml_res_modular]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:complex->complex`
   (X_CHOOSE_THEN `mi:complex->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rm")))))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M:num`; `fm:complex->complex`; `mi:complex->bool`; `sp:num->bool`]
   ML_RM_EXC) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
  USE_THEN "rm" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* 3. THE THEOREM.                                                           *)
(* ========================================================================= *)

let ML_XI_CLASS_RM = prove
 (`!(qb:A ring) p A1 A2 A3 A4 A6 N N0 (INs:num->bool) (sp:num->bool)
    (Ap:P ring) (ky:K ring) (pm:P->K) (Fr:F ring) (jf:P->F) (cl:num->P)
    (z0:int^2^2->F).
         qbar_setting qb /\ prime p /\ ~(p = 2) /\
         ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
         ec_semistable_model (A1,A2,A3,A4,A6) /\
         ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
         ~(N = 0) /\ ~(p divides N) /\ squarefree N0 /\ FINITE INs /\
         (!q. q IN INs ==> prime q /\ ~(q divides N0)) /\
         N0 * nproduct INs (\r. r) EXP 2 = N /\
         FINITE sp /\ (!q. prime q /\ q divides N ==> q IN sp) /\
         DVR Ap /\ ring_char Ap = 0 /\ residue_map (Ap,ky) pm /\
         ring_char ky = p /\ field_of_fractions (Ap,Fr) jf /\
         z0 IN group_carrier
                (FST(cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module Fr))) /\
         ~(ml_xi_level Fr p N0 INs z0 =
           group_id
            (FST(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N)))
                  (ring_module Fr)))) /\
         (!l. prime l /\ ~(l IN sp)
              ==> cl l IN ring_carrier Ap /\
                  pm (cl l) = ring_of_int ky (ec_ap (A1,A2,A3,A4,A6) l) /\
                  cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) l
                   (ring_module Fr) z0 =
                  SND(cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module Fr))
                     (jf (cl l)) z0)
         ==> ?N'. ~(N' = 0) /\ ~(p divides N') /\ squarefree N' /\
                  ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N'`,
  let m_t = `nproduct INs (\r:num. r)` in
  let hm_t = mk_comb(mk_comb(`cohcarrier_tw_units p`,m_t),`INs:num->bool`)
  and hn_t = mk_comb(mk_comb(`cohcarrier_tw_units p`,
                             mk_binop `( * ):num->num->num` `N0:num` m_t),
                     `INs:num->bool`)
  and th_t = `ml_theta_int (ky:K ring) (ec_ap (A1,A2,A3,A4,A6))` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "qbs pp p2 disc semi irr n0 pn sqf fin ins lev fsp psp dvr ch0 \
             res chk fof zc zx zeig" THEN
  MP_TAC(SPEC `INs:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m0") (LABEL_TAC "mdv")) THEN
  SUBGOAL_THEN `~(N0 = 0)` (LABEL_TAC "n00") THENL
   [USE_THEN "n0" MP_TAC THEN USE_THEN "lev" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(nproduct INs (\r. r),N0)` (LABEL_TAC "cop") THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN REWRITE_TAC[num_coprime] THEN
    MATCH_MP_TAC MLXQ_INT_COPRIME_NPRODUCT THEN
    CONJ_TAC THENL [USE_THEN "fin" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `N DIV nproduct INs (\r. r) = N0 * nproduct INs (\r. r)`
  (LABEL_TAC "ndiv") THENL
   [USE_THEN "lev" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC MLXQ_DIV_SQUARE THEN
    USE_THEN "m0" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `squarefree(N0 * nproduct INs (\r. r))` (LABEL_TAC "sqm") THENL
   [REWRITE_TAC[SQUAREFREE_MUL] THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN USE_THEN "cop" ACCEPT_TAC;
      USE_THEN "sqf" ACCEPT_TAC;
      USE_THEN "fin" (fun th ->
        REWRITE_TAC[MATCH_MP SQUAREFREE_NPRODUCT th; pairwise]) THEN
      CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
        MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[];
        X_GEN_TAC `r:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC PRIME_IMP_SQUAREFREE THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides N0 * nproduct INs (\r. r))`
  (LABEL_TAC "pnm") THENL
   [DISCH_TAC THEN USE_THEN "pn" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "lev" (SUBST1_TAC o SYM) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[EXP_2] THEN
    SPEC_TAC(`nproduct INs (\r:num. r)`,`m:num`) THEN GEN_TAC THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides N0 * nproduct INs (\r. r)
        ==> q IN (sp:num->bool)`
  (LABEL_TAC "psm") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "psp" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "lev" (SUBST1_TAC o SYM) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[EXP_2] THEN
    SPEC_TAC(`nproduct INs (\r:num. r)`,`m:num`) THEN GEN_TAC THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  USE_THEN "res" (LABEL_TAC "fk" o MATCH_MP RESIDUE_MAP_FIELD) THEN
  SUBGOAL_THEN `ring_of_num (ky:K ring) p = ring_0 ky` (LABEL_TAC "kp") THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN USE_THEN "chk" SUBST1_TAC THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  (* the class over Ap of the level N0 m *)
  MP_TAC(ISPECL
   [`N:num`; `N0:num`; `INs:num->bool`; `p:num`; `Ap:P ring`; `Fr:F ring`;
    `jf:P->F`; `cl:num->P`; `{l | prime l /\ ~(l IN (sp:num->bool))}`;
    `z0:int^2^2->F`] ML_XI_POSITIVE_CLASS_LS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun lin ->
      USE_THEN "mdv" (fun th -> MP_TAC(MATCH_MP th lin))) THEN
    DISCH_TAC THEN UNDISCH_TAC `~(l IN (sp:num->bool))` THEN
    REWRITE_TAC[] THEN USE_THEN "psp" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "lev" (SUBST1_TAC o SYM) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[EXP_2] THEN
    SPEC_TAC(`nproduct INs (\r:num. r)`,`m:num`) THEN GEN_TAC THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  USE_THEN "ndiv" (fun th ->
    REWRITE_TAC[th; IN_ELIM_THM; GSYM CONJ_ASSOC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `zeta:int^2^2->P`
   (CONJUNCTS_THEN2 (LABEL_TAC "tc")
     (CONJUNCTS_THEN2 (LABEL_TAC "tnz") (LABEL_TAC "teq")))) THEN
  (* the system of the curve in Hom(Gamma_0(N0 m), ky) *)
  MP_TAC(ISPECL
   [`N0:num`; m_t; `p:num`; hm_t; hn_t; `Ap:P ring`; `ky:K ring`; `pm:P->K`;
    `cl:num->P`; `sp:num->bool`; th_t; `zeta:int^2^2->P`]
   ML_TWISTED_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLDICT_THETA_INT_INL; RING_OF_INT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
      USE_THEN "mdv" ACCEPT_TAC;
      X_GEN_TAC `u:int` THEN DISCH_TAC THEN
      MATCH_MP_TAC MLXQ_UNITS_SQUARE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u:int` THEN DISCH_TAC THEN
      MATCH_MP_TAC MLXR_TW_UNITS_PPOWER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLXQ_TW_UNITS_REDUCE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  (* the residual modularity of the level N0 m *)
  EXISTS_TAC (mk_binop `( * ):num->num->num` `N0:num` m_t) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    mk_binop `( * ):num->num->num` `N0:num` m_t; `sp:num->bool`;
    `ky:K ring`] ML_RM_OF_H1_EIGEN) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0]);;

the_interface := ml_aut_xi_rm_saved_interface;;
type_invention_error := ml_aut_xi_rm_saved_tie;;
