(* ========================================================================= *)
(* J_0(N) under J_1(N): what the Hecke algebra of J_1(N) knows comes down to *)
(* J_0(N) along the conorm and the norm of the two function fields.          *)
(*                                                                           *)
(* Let k be an algebraically closed field, algebraic over the rationals.     *)
(* The descent between J_0(N) and J_1(N) (CJ1_DESCENT of                     *)
(* FLT/mg_jzero_descent_geo.ml) gives homomorphisms c from J_0(N) to         *)
(* J_1(N) and n back with n o c the power map of a degree e, c o n a sum of  *)
(* diamond operators, n blind to the diamond operators, and c carrying the   *)
(* Hecke operator of J_0(N) at every prime to that of J_1(N). From it:       *)
(*                                                                           *)
(*   JZERO_JONE_INTERTWINE_HECKE_MODULE: a homomorphism c that carries the   *)
(*     Hecke operators to the Hecke operators carries the action of every    *)
(*     polynomial t of hecke_alg to the action of its image in               *)
(*     hecke_alg_one (the variable of l to the Hecke generator at l);        *)
(*   CJ1_KILL: t kills J_0(N) as soon as its image times the sum of the      *)
(*     diamond generators of the residues d < N prime to N kills J_1(N).     *)
(*                                                                           *)
(* The homomorphism of hecke_alg into hecke_alg_one                          *)
(* (POLY_EXTEND_HECKE_GEN_ONE).                                              *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_jzero_descent_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_bridge_algebra.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_module.ml";;
prioritize_int();; prioritize_complex();; prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
prioritize_int();; prioritize_num();; prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_descent_geo.ml";;

let mg_jzero_descent_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("mgjd_cl",
  `:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;

(* A variant of prove: the theorem may carry premises, every one of them     *)
(* closed (none does: the descent is a theorem).                             *)

let mg_jzero_descent_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  let th' =
    if t' = t then th else
    try EQ_MP (ALPHA t' t) th
    with Failure _ -> failwith "mg_jzero_descent_prove: wrong theorem" in
  if forall (fun p -> frees p = []) (hyp th') then th'
  else failwith "mg_jzero_descent_prove: a premise is not closed";;

(* ------------------------------------------------------------------------- *)
(* J_0(N) is divisible: JZERO_ZPOW_SURJECTIVE of FLT/modcurve_ffbar.ml       *)
(* with powers by natural numbers.                                           *)
(* ------------------------------------------------------------------------- *)

let JZERO_DIVISIBLE = prove
 (`!(k:B ring) (h:real->B) N m x.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\ ~(N = 0) /\ ~(m = 0) /\
        x IN group_carrier(jzero k h N)
        ==> ?y. y IN group_carrier(jzero k h N) /\
                group_pow (jzero k h N) y m = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `&m:int`]
    JZERO_ZPOW_SURJECTIVE) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; GROUP_NPOW] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The homomorphism of hecke_alg into hecke_alg_one that sends the           *)
(* variable of l to the Hecke generator at l.                                *)
(* ------------------------------------------------------------------------- *)

let POLY_EXTEND_HECKE_GEN_ONE = prove
 (`ring_homomorphism (hecke_alg,hecke_alg_one)
     (poly_extend (integer_ring,hecke_alg_one)
        (ring_of_int hecke_alg_one) hecke_gen_one) /\
   (!l. prime l ==> hecke_gen_one l IN ring_carrier hecke_alg_one) /\
   (!d. diamond_gen d IN ring_carrier hecke_alg_one)`,
  MATCH_MP_TAC(TAUT `(q /\ r) /\ (q ==> p) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[hecke_gen_one; diamond_gen; hecke_alg_one; POLY_VAR;
                IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    DISCH_TAC THEN REWRITE_TAC[hecke_alg] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism from J_0(N) to J_1(N) that carries the Hecke operators to  *)
(* the Hecke operators carries the action of a polynomial to the action of   *)
(* its image (induction over the polynomial ring).                           *)
(* ------------------------------------------------------------------------- *)

let JZERO_JONE_INTERTWINE_HECKE_MODULE = prove
 (`!(k:B ring) (h:real->B) (N:num) c.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(N = 0) /\
        hecke_operators_commute_bar k h N /\
        group_homomorphism (jzero k h N,jone k h N) c /\
        (!l x. prime l /\ x IN group_carrier(jzero k h N)
               ==> c (hecke_operator_along k h N l x) =
                   hecke_operator_one_along k h N l (c x))
        ==> !t x. t IN ring_carrier hecke_alg /\
                  x IN group_carrier(jzero k h N)
                  ==> c (hecke_module_bar k h N t x) =
                      hecke_module_one_bar k h N
                       (poly_extend (integer_ring,hecke_alg_one)
                          (ring_of_int hecke_alg_one) hecke_gen_one t)
                       (c x)`,
  let pc = REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{l | prime l}`]
             RING_HOMOMORPHISM_POLY_CONST)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m0") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JONE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m1") THEN
  MP_TAC POLY_EXTEND_HECKE_GEN_ONE THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lh") (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier (jzero (k:B ring) h N)
         ==> c x IN group_carrier (jone k h N)) /\
    (!x a. x IN group_carrier (jzero (k:B ring) h N)
           ==> c (group_zpow (jzero k h N) x a) =
               group_zpow (jone k h N) (c x) a) /\
    (!x y. x IN group_carrier (jzero (k:B ring) h N) /\
           y IN group_carrier (jzero k h N)
           ==> c (group_mul (jzero k h N) x y) =
               group_mul (jone k h N) (c x) (c y)) /\
    (!t. t IN ring_carrier hecke_alg
         ==> poly_extend (integer_ring,hecke_alg_one)
               (ring_of_int hecke_alg_one) hecke_gen_one t IN
             ring_carrier hecke_alg_one) /\
    (!t x. t IN ring_carrier hecke_alg /\
           x IN group_carrier (jzero (k:B ring) h N)
           ==> hecke_module_bar k h N t x IN group_carrier (jzero k h N)) /\
    (!u y. u IN ring_carrier hecke_alg_one /\
           y IN group_carrier (jone (k:B ring) h N)
           ==> hecke_module_one_bar k h N u y IN group_carrier (jone k h N))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th;
                  MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
    USE_THEN "m0" (fun th -> REWRITE_TAC[MATCH_MP MODULE_SMUL th]) THEN
    USE_THEN "m1" (fun th -> REWRITE_TAC[MATCH_MP MODULE_SMUL th]) THEN
    USE_THEN "lh" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REWRITE_TAC[hecke_alg] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REWRITE_TAC[GSYM hecke_alg] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:int` THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[pc] THEN
    USE_THEN "lh" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    USE_THEN "m0" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_OF_INT_SMUL th]) THEN
    USE_THEN "m1" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_OF_INT_SMUL th]);
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    ASM_SIMP_TAC[GSYM hecke_gen; HECKE_MODULE_BAR_HECKE_GEN] THEN
    REWRITE_TAC[hecke_gen_one] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `INL l:num+num`]
      JONE_HECKE_MODULE_GEN) THEN
    ASM_SIMP_TAC[IN_UNION; IN_ELIM_THM; hecke_diamond_gen_bar;
                 hecke_operator_one_bar; OUTL] THEN
    SUBGOAL_THEN
     `(?l'. prime l' /\ INL l:num+num = INL l') /\
      (?l':num. INL l:num+num = INL l')`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    MAP_EVERY X_GEN_TAC [`t1:(num->num)->int`; `t2:(num->num)->int`] THEN
    STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "lh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    USE_THEN "m0" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th]) THEN
    USE_THEN "m1" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th]);
    MAP_EVERY X_GEN_TAC [`t1:(num->num)->int`; `t2:(num->num)->int`] THEN
    STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "lh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    USE_THEN "m0" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]) THEN
    USE_THEN "m1" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th])]);;

(* ------------------------------------------------------------------------- *)
(* From J_1(N) down to J_0(N): with P the image of t and s the sum of the    *)
(* diamond generators, c o n commutes with the action of P and c (n (s y))   *)
(* is c (n y) to the number of the residues, so the action of t on           *)
(* (n y)^number is killed by the degree e; J_0(N) is divisible.              *)
(* ------------------------------------------------------------------------- *)

let CJ1_KILL = mg_jzero_descent_prove
 (`!(k:B ring) (h:real->B) (N:num) (t:(num->num)->int).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\
    t IN ring_carrier hecke_alg /\
    (!y. y IN group_carrier(jone k h N)
         ==> hecke_module_one_bar k h N
               (ring_mul hecke_alg_one
                  (poly_extend (integer_ring,hecke_alg_one)
                     (ring_of_int hecke_alg_one) hecke_gen_one t)
                  (ring_sum hecke_alg_one {d | d < N /\ coprime(d,N)}
                     diamond_gen)) y =
             group_id(jone k h N))
    ==> !x. x IN group_carrier(jzero k h N)
            ==> hecke_module_bar k h N t x = group_id(jzero k h N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:B ring) h N` ASSUME_TAC THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m0") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JONE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "m1") THEN
  USE_THEN "m0" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "m1" (ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`] CJ1_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPEC_ALL JZERO_JONE_INTERTWINE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  MP_TAC POLY_EXTEND_HECKE_GEN_ONE THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lh") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `P = poly_extend (integer_ring,hecke_alg_one)
          (ring_of_int hecke_alg_one) hecke_gen_one (t:(num->num)->int)` THEN
  ABBREV_TAC `us = {d | d < N /\ coprime(d,N)}` THEN
  SUBGOAL_THEN `(P:((num+num)->num)->int) IN ring_carrier hecke_alg_one`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    USE_THEN "lh" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(us:num->bool) /\ ~(CARD us = 0) /\
                (!d. d IN us ==> coprime(d,N))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "us" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ r /\ (p ==> q) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d < N}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      SIMP_TAC[];
      SIMP_TAC[CARD_EQ_0] THEN DISCH_TAC THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
      EXISTS_TAC `if N = 1 then 0 else 1` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COPRIME_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[COPRIME_0] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    JONE_HECKE_MODULE_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "kd" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!d w. w IN group_carrier (jone (k:B ring) h N)
          ==> diamond_one_bar k h N d w IN group_carrier (jone k h N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "kd" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    USE_THEN "m1" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier (jone (k:B ring) h N)
         ==> (n:mgjd_cl->mgjd_cl) y IN group_carrier (jzero k h N)) /\
    (!x. x IN group_carrier (jzero (k:B ring) h N)
         ==> (c:mgjd_cl->mgjd_cl) x IN group_carrier (jone k h N)) /\
    n (group_id (jone (k:B ring) h N)) = group_id (jzero k h N) /\
    c (group_id (jzero (k:B ring) h N)) = group_id (jone k h N)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (jone (k:B ring) h N,jzero k h N)
                         (n:mgjd_cl->mgjd_cl)` THEN
    UNDISCH_TAC
     `group_homomorphism (jzero (k:B ring) h N,jone k h N)
                         (c:mgjd_cl->mgjd_cl)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier (jone (k:B ring) h N)
        ==> hecke_module_one_bar k h N
              (ring_sum hecke_alg_one us diamond_gen) y =
            group_sum (jone k h N) us (\d. diamond_one_bar k h N d y)`
  (LABEL_TAC "fs") THENL
   [MP_TAC(ISPECL
     [`hecke_alg_one`; `jone (k:B ring) h N`;
      `hecke_module_one_bar (k:B ring) h N`; `us:num->bool`; `diamond_gen`]
     MODULE_RING_SUM_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier (jone (k:B ring) h N)
        ==> (n:mgjd_cl->mgjd_cl)
              (hecke_module_one_bar k h N
                 (ring_sum hecke_alg_one us diamond_gen) y) =
            group_pow (jzero k h N) (n y) (CARD(us:num->bool))`
  (LABEL_TAC "fn") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`jone (k:B ring) h N`; `jzero (k:B ring) h N`; `n:mgjd_cl->mgjd_cl`;
      `us:num->bool`; `\d. diamond_one_bar (k:B ring) h N d (y:mgjd_cl)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (jzero (k:B ring) h N) us
                (\d:num. (n:mgjd_cl->mgjd_cl) y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC GROUP_SUM_CONST THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier (jone (k:B ring) h N)
        ==> hecke_module_one_bar k h N P w IN group_carrier (jone k h N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "m1" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d w. w IN group_carrier (jone (k:B ring) h N)
          ==> diamond_one_bar k h N d (hecke_module_one_bar k h N P w) =
              hecke_module_one_bar k h N P (diamond_one_bar k h N d w)`
  (LABEL_TAC "f7") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "kd" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    USE_THEN "m1" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier (jone (k:B ring) h N)
        ==> (c:mgjd_cl->mgjd_cl) (n (hecke_module_one_bar k h N P w)) =
            hecke_module_one_bar k h N P (c (n w))`
  (LABEL_TAC "f8") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`jone (k:B ring) h N`; `jone (k:B ring) h N`;
      `hecke_module_one_bar (k:B ring) h N P`;
      `ds:num->bool`; `\d. diamond_one_bar (k:B ring) h N d (w:mgjd_cl)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `hecke_alg_one` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier (jone (k:B ring) h N)
        ==> group_pow (jzero k h N)
              (hecke_module_bar k h N t
                 (group_pow (jzero k h N) ((n:mgjd_cl->mgjd_cl) y)
                            (CARD(us:num->bool)))) e =
            group_id (jzero k h N)`
  (LABEL_TAC "mx") THENL
   [X_GEN_TAC `y:mgjd_cl` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sum hecke_alg_one us diamond_gen IN ring_carrier hecke_alg_one`
    ASSUME_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_module_one_bar (k:B ring) h N
        (ring_sum hecke_alg_one us diamond_gen) (y:mgjd_cl) IN
      group_carrier (jone k h N) /\
      group_pow (jzero (k:B ring) h N) ((n:mgjd_cl->mgjd_cl) y)
                (CARD(us:num->bool)) IN group_carrier (jzero k h N)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "m1" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_POW]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_module_bar (k:B ring) h N t
        (group_pow (jzero k h N) ((n:mgjd_cl->mgjd_cl) y)
                   (CARD(us:num->bool))) IN group_carrier (jzero k h N)`
    ASSUME_TAC THENL
     [USE_THEN "m0" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:mgjd_cl->mgjd_cl)
        (hecke_module_bar (k:B ring) h N t
          (group_pow (jzero k h N) ((n:mgjd_cl->mgjd_cl) y)
                     (CARD(us:num->bool)))) =
      group_id (jone k h N)`
    MP_TAC THENL
     [REMOVE_THEN "ev" (MP_TAC o SPECL
       [`t:(num->num)->int`;
        `group_pow (jzero (k:B ring) h N) ((n:mgjd_cl->mgjd_cl) y)
                   (CARD(us:num->bool))`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `group_pow (jzero (k:B ring) h N) ((n:mgjd_cl->mgjd_cl) y)
                  (CARD(us:num->bool)) =
        n (hecke_module_one_bar k h N
             (ring_sum hecke_alg_one us diamond_gen) y)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "fn" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "f8" (MP_TAC o SPEC
       `hecke_module_one_bar (k:B ring) h N
          (ring_sum hecke_alg_one us diamond_gen) (y:mgjd_cl)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `hecke_module_one_bar (k:B ring) h N P
         (hecke_module_one_bar k h N
            (ring_sum hecke_alg_one us diamond_gen) (y:mgjd_cl)) =
        group_id (jone k h N)`
      SUBST1_TAC THENL
       [USE_THEN "m1" (fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]);
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o AP_TERM `n:mgjd_cl->mgjd_cl`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (jzero (k:B ring) h N)
        ==> group_pow (jzero k h N) (hecke_module_bar k h N t x) e =
            group_id (jzero k h N)`
  (LABEL_TAC "ke") THENL
   [X_GEN_TAC `x:mgjd_cl` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `CARD(us:num->bool)`;
                   `x:mgjd_cl`] JZERO_DIVISIBLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:mgjd_cl` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `e:num`;
                   `x2:mgjd_cl`] JZERO_DIVISIBLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x3:mgjd_cl` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "mx" (MP_TAC o SPEC `(c:mgjd_cl->mgjd_cl) x3`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:mgjd_cl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `e:num`; `x:mgjd_cl`]
    JZERO_DIVISIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x4:mgjd_cl`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL [`hecke_alg`; `jzero (k:B ring) h N`;
                 `hecke_module_bar (k:B ring) h N`; `t:(num->num)->int`]
    GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]));;

remove_type_abbrev "mgjd_cl";;
the_interface := mg_jzero_descent_saved_interface;;
type_invention_error := mg_jzero_descent_saved_tie;;
