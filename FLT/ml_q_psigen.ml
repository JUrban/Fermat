(* ========================================================================= *)
(* The count of generators at a Taylor-Wiles level from the inequality of    *)
(* Greenberg and Wiles: the Taylor-Wiles sets of FLT/twprimesgw.ml in        *)
(* the frame of FLT/ml_q_psiselmer.ml, the generators of a ring with a       *)
(* representation of the type, and the form for lifts of a type              *)
(* (ml_lift_type of FLT/ml_rt_defs.ml).                                      *)
(*                                                                           *)
(* THE FRAME is that of FLT/ml_q_psiselmer.ml: rb a residual                 *)
(* representation of the Galois group of Q-bar over a finite field k of      *)
(* characteristic p > 2, absolutely irreducible (also on the subgroups of    *)
(* index 2), unramified outside N p; at the primes of a set Tp scalar        *)
(* Frobenius with tame data, at the other primes of N away from p ramified   *)
(* and exactly dividing N; and the clause on the image:                      *)
(*                                                                           *)
(*      p^2 does not divide the order of the image of rb,                    *)
(*                                                                           *)
(* under which TAYLOR_WILES_PRIMES_GW_BOUND_Q gives Taylor-Wiles sets with   *)
(* the inequality of Greenberg and Wiles (greenberg_wiles_bound_q) without   *)
(* the sequence of Poitou and Tate; the counting theorems are those of       *)
(* FLT/twcountgw.ml.                                                         *)
(*                                                                           *)
(*  MLXG_GEN_DATA   there is rr such that for every n >= 1 there is a        *)
(*      Taylor-Wiles set Q of rr primes, disjoint from sp, with the          *)
(*      conclusion of the theorem on the primes at the ideals S1 of the      *)
(*      primes of N p: the dual Selmer module at (S1;Q) is 0 and the         *)
(*      inequality holds for every choice of the local groups. No test ring  *)
(*      occurs.                                                              *)
(*  MLXG_GEN_RING   for such a set Q every complete Noetherian local ring a  *)
(*      with a representation of the type whose traces separate the points   *)
(*      of a in the dual numbers is topologically generated over the         *)
(*      coefficients by CARD Q - 3 * CARD Tp elements of its maximal ideal   *)
(*      (the types of a and of the coefficients are free)                    *)
(*  MLXG_GEN_CORE, ML_IAX_GEN_H   there is rr such that for every n >= 1     *)
(*      there is a Taylor-Wiles set Q of rr primes, disjoint from sp, over   *)
(*      which every such ring a is topologically generated over the          *)
(*      coefficients by rr - 3 * CARD Tp elements of its maximal ideal       *)
(*      (ML_IAX_GEN_H: in the full frame with the Hecke data of the level)   *)
(*  ML_GEN_PROVER   Tp empty, a type (Smin,Q,{},zl,cp) of lifts and finite   *)
(*      local algebras a over a complete Noetherian local ring l: ONE number *)
(*      rr serves the test rings of three types                              *)
(*                                                                           *)
(* HOW THE PROOFS GO. (1) MLXG_GEN_DATA: the theorem on the primes at the    *)
(* representation r' of MLXD_THROUGH gives Q together with the inequality    *)
(* for Q; its number rr is a witness, not a term, and it takes places        *)
(* (Vx q,Mx q) over the primes as arguments: the places are chosen first.    *)
(* (2) MLXG_QBAR_DATA: the 29 common antecedents of the two counting         *)
(* theorems at Q-bar: the group of the extension unramified outside S1 and   *)
(* Q, the group of a complex conjugation at the place 0, decomposition       *)
(* groups at the primes, with the local packages as a hypothesis.            *)
(* (3) MLXG_COUNT: TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW gives                *)
(* 3 * CARD Tp <= CARD Q and TAYLOR_WILES_BLOC_GENERATORS_GW the generators. *)
(* (4) MLXD_FAMILIES, MLXD_FAMILY_PKG: the families of local groups and the  *)
(* local packages of the family of the conditions at the primes of N p.      *)
(* (5) MLXG_GEN_RING: the set Q is chosen before the ring a, so the step     *)
(* over a is a theorem of its own, used at as many types of rings as wanted  *)
(* with one rr. The lemmas on the local conditions and the points            *)
(* (MLXD_THROUGH, MLXD_PLACE_FLAT, .., MLXD_FAMILY_POINTS, MLXD_POINT_INJ)   *)
(* are read from FLT/ml_q_psiselmer.ml as they stand.                        *)
(*                                                                           *)
(* NEEDS LINES. FLT/ml_rt_defs.ml (ml_lift_type), FLT/                       *)
(* twprimesgw.ml (the theorem on the primes), FLT/ml_q_psiselmer.ml          *)
(* (the frame and its lemmas), FLT/twcountgw.ml (the counting                *)
(* theorems), FLT/qbarunram.ml (restriction between the groups               *)
(* unramified outside two sets). The file pins the numeral priorities after  *)
(* its needs lines and restores the interface at its end. No new constant.   *)
(* ========================================================================= *)

let ml_q_psigen_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_defs.ml";;
type_invention_error := false;;
needs "FLT/twprimesgw.ml";;
type_invention_error := false;;
needs "FLT/ml_q_psiselmer.ml";;
type_invention_error := false;;
needs "FLT/twcountgw.ml";;
type_invention_error := false;;
needs "FLT/qbarunram.ml";;
needs "FLT/qbarunram_reps.ml";;
type_invention_error := true;;

let ml_q_psigen_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE TEXTS OF THE STATEMENTS. The frame is that of FLT/                    *)
(* ml_q_psiselmer.ml (its texts mlxd_core, mlxd_a2u, mlxd_a3, mlxd_tame and  *)
(* the clauses of a representation rhoA over a ring a), with the clause on   *)
(* the image: the square of p does not divide its order.                     *)
(* ========================================================================= *)

let mlxg_h = "~(p EXP 2 divides CARD(IMAGE (matrix_action k rb) " ^
  "(group_carrier " ^ mlxd_gq ^ ")))";;

(* the clauses on a ring a with a representation rhoA and coefficients lb,   *)
(* and the generators, for a number rr of Taylor-Wiles primes                *)

let mlxg_ring_hyps =
  "noetherian_ring (a:B ring) /\\ residue_map (a,k) (pa:B->K) /\\ " ^
  "adically_complete a " ^ mlxd_ka ^ " /\\ " ^
  "residue_map ((lb:C ring),k) (pb:C->K) /\\ " ^
  "adically_complete lb (ring_kernel (lb,k) pb) /\\ " ^
  "ring_homomorphism (lb,a) (kap:C->B) /\\ " ^
  "(!y. y IN ring_carrier lb ==> pa (kap y) = pb y) /\\ " ^
  mlxd_rep_clauses "a" "pa" ^ " /\\ " ^
  "(~(p divides N) /\\ " ^ mlxd_atp_rep "galois_rep_flat_at" "a" "pa" ^
  " \\/ p divides N /\\ ~(p EXP 2 divides N) /\\ " ^
  mlxd_atp_rep "galois_rep_strict_ordinary_at" "a" "pa" ^ ") /\\ " ^
  mlxd_entries "kap" "lb" ^ " /\\ " ^
  mlxd_htr "a" ("(!y. y IN ring_carrier lb ==> g (kap y) = g' (kap y))");;
let mlxg_ring_concl (rr:string) =
  "3 * CARD (Tp:num->bool) <= " ^ rr ^ " /\\ ?x:num->B. " ^
  "(!i. i < " ^ rr ^ " - 3 * CARD Tp ==> x i IN " ^ mlxd_ka ^ ") /\\ " ^
  "IMAGE (powser_extend (lb,a) " ^ mlxd_ka ^ " kap x) " ^
  "(ring_carrier(powser_ring lb {i:num | i < " ^ rr ^ " - 3 * CARD Tp})) = " ^
  "ring_carrier a";;
let mlxg_gen_concl =
  "?rr. !n. 1 <= n ==> " ^
  "?Q. tw_set qb k rb Sg p n Q /\\ CARD Q = rr /\\ DISJOINT Q sp /\\ " ^
  "!(a:B ring) (pa:B->K) (rhoA:(A->A)->B^2^2) (lb:C ring) (pb:C->K) " ^
  "(kap:C->B). " ^ mlxg_ring_hyps ^ " ==> " ^ mlxg_ring_concl "rr";;
let mlxg_gen_hyps (fr:string) =
  fr ^ " /\\ " ^ mlxg_h ^ " /\\ " ^ mlxd_a2u ^ " /\\ " ^
  mlxd_a3 ^ " /\\ " ^ mlxd_tame;;

(* the set S1 of the ideals of the primes of N p, the representation r' (rb  *)
(* at a chosen automorphism with the same restriction to the extension       *)
(* unramified outside S1), the set of the primes of N p, the avoided set     *)

let mlxg_defs () =
  let s1,rs,tav,rsS = mlxd_twset_parts () in
  let smin = `{l:num | prime l /\ l divides N * p}` in
  s1,rs,tav,rsS,smin,
  list_mk_conj
   [mk_eq(`S1:(A->bool)->bool`,s1); mk_eq(`r':(A->A)->K^2^2`,rsS);
    mk_eq(`Smin:num->bool`,smin)];;
let mlxg_allpl =
 `!q. prime q ==> valuation_lies_over (qb:A ring)
                    ((Vx:num->A->bool) q,(Mx:num->A->bool) q) q`;;
let mlxg_tppl =
 `!v. v IN (Tp:num->bool)
      ==> (Vx:num->A->bool) v = (Vq:num->A->bool) v /\
          (Mx:num->A->bool) v = (Mq:num->A->bool) v`;;

(* ------------------------------------------------------------------------- *)
(* The theorem on the Taylor-Wiles primes with the inequality of Greenberg   *)
(* and Wiles (TAYLOR_WILES_PRIMES_GW_BOUND_Q of FLT/twprimesgw.ml) at        *)
(* given names of its eight arguments: the theorem, its 22 antecedents, the  *)
(* variables rr, n, Tav, Q of its conclusion and the five clauses on Q       *)
(* (finite; of rr elements; the clause on its primes; the dual Selmer module *)
(* is 0; the inequality for every choice of the local groups).               *)
(* ------------------------------------------------------------------------- *)

let mlxg_c8_parts (args:term list) =
  let c8 = ISPECL args TAYLOR_WILES_PRIMES_GW_BOUND_Q in
  let ante = conjuncts(lhand(concl c8)) in
  let rrv,b1 = dest_exists(rand(concl c8)) in
  let nt,b2 = strip_forall b1 in
  let qv,body = dest_exists(rand b2) in
  let bc = conjuncts body in
  if length ante = 22 && length nt = 2 && length bc = 5
  then c8,ante,rrv,el 0 nt,el 1 nt,qv,bc
  else failwith "mlxg_c8_parts";;

(* ========================================================================= *)
(* THE TAYLOR-WILES SETS WITH THE INEQUALITY. There is a number rr such that *)
(* for every n >= 1 there is a Taylor-Wiles set Q of rr primes for rb,       *)
(* disjoint from sp, with the conclusion of TAYLOR_WILES_PRIMES_GW_BOUND_Q   *)
(* at the set S1 of the ideals of the primes of N p, the representation r'   *)
(* (rb at a chosen automorphism with the same restriction to the extension   *)
(* unramified outside S1), the set Smin of the primes of N p and places      *)
(* (Vx q,Mx q): the dual Selmer module at (S1;Q) is 0, and the inequality of *)
(* Greenberg and Wiles holds at (S1;Q) for every choice of the local groups. *)
(* No test ring occurs: rr and Q are chosen before it. The antecedents of    *)
(* the theorem on the primes are those of rb (MLXD_THROUGH); the adjoint     *)
(* module is discrete over the group unramified outside S1 and any finite    *)
(* set of primes (QBAR_UNRAMIFIED_OUTSIDE_SUPERSET_TRACE_ZERO_DISCRETE);     *)
(* tw_set for rb and DISJOINT Q sp are read off the clause on the primes.    *)
(* ========================================================================= *)

let MLXG_GEN_DATA =
  let s1,rs,tav,rsS,smin,defs = mlxg_defs () in
  let c8,c8a,rrv,nv,tavv,qv,bc = mlxg_c8_parts
   [`qb:A ring`; `k:K ring`; `r':(A->A)->K^2^2`; `S1:(A->bool)->bool`;
    `Smin:num->bool`; `p:num`; `Vx:num->A->bool`; `Mx:num->A->bool`] in
  let pre = parse_term (mlxd_core ^ " /\\ " ^ mlxg_h ^ " /\\ " ^ mlxd_a2u) in
  let extra = parse_term ("tw_set (qb:A ring) (k:K ring) " ^
    "(rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p n Q /\\ " ^
    "DISJOINT Q (sp:num->bool)") in
  let body = vsubst [tav,tavv] (list_mk_conj bc) in
  let goal = mk_exists(rrv,mk_forall(nv,mk_imp(`1 <= n`,
               mk_exists(qv,mk_conj(extra,body))))) in
  let tm = mlxd_close (mlxd_cvars @ ["S1"; "r'"; "Smin"; "Vx"; "Mx"])
             (mk_imp(mk_conj(pre,defs),goal)) in
  let a2u = mlxd_ptm mlxd_a2u in
  let unr_tm = mlxd_ptm
   ("(!q. prime q /\\ ~(" ^ mlxd_spid "q" ^ " IN (S1:(A->bool)->bool)) " ^
    "==> galois_rep_unramified_at " ^ mlxd_q0 ^
    " I (general_linear_group k) rb q)") in
  let smth = ISPECL
   [`qb:A ring`; `N:num`; `p:num`; `Smin:num->bool`; `S1:(A->bool)->bool`;
    `Tp:num->bool`] MLXD_SMIN in
  let smc = conjuncts(rand(concl smth)) in
  let pid_tm = parse_term
   ("ideal_generated (" ^ mlxd_zz ^ ") {ring_of_num qb (q:num)}") in
  let qv20,b20 = dest_forall(el 20 c8a) in
  let sq' = vsubst [`Q':num->bool`,qv20]
              (find_term (is_binary "UNION") b20) in
  let gsx = `galois_group
     (subfield_generated (qb:A ring) {},
      subfield_generated qb
       (maximal_unramified_outside (subfield_generated qb {},qb) I
          (S1:(A->bool)->bool))) I`
  and tsx = `krull_topology
     (subfield_generated (qb:A ring) {},
      subfield_generated qb
       (maximal_unramified_outside (subfield_generated qb {},qb) I
          (S1:(A->bool)->bool))) I`
  and resx = `\(f:A->A) x. if x IN maximal_unramified_outside
                 (subfield_generated (qb:A ring) {},qb) I
                 (S1:(A->bool)->bool) then f x else x` in
  let disc = REWRITE_RULE[] (ISPECL
   [`qb:A ring`; `k:K ring`; `r':(A->A)->K^2^2`; `S1:(A->bool)->bool`;
    sq'; gsx; tsx; resx]
   QBAR_UNRAMIFIED_OUTSIDE_SUPERSET_TRACE_ZERO_DISCRETE) in
  if not(frees tm = []) then failwith "MLXG_GEN_DATA: statement" else
  prove
   (tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    MLXD_REV_TAC ["Smin"; "r'"; "S1"] THEN
    MP_TAC smth THEN ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN unr_tm ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN MATCH_MP_TAC(ASSUME a2u) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(ASSUME(el 8 smc)) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char (k:K ring) divides 2)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `S1:(A->bool)->bool`; `k:K ring`; `rb:(A->A)->K^2^2`;
      `r':(A->A)->K^2^2`] MLXD_THROUGH) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let c = CONJUNCTS th in
      LABEL_TAC "agree" (el 0 c) THEN
      MAP_EVERY ASSUME_TAC [el 2 c; el 3 c; el 4 c; el 5 c] THEN
      MP_TAC(el 7 c) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      MP_TAC(el 6 c) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      SUBGOAL_THEN (el 0 c8a) ASSUME_TAC THENL
       [X_GEN_TAC `m:num` THEN
        MP_TAC(ISPECL [`qb:A ring`; `p EXP m`]
          ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
        ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN (el 2 c8a) ASSUME_TAC THENL
       [MP_TAC(SPEC `p:num` (ASSUME(el 3 smc))) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
        ALL_TAC] THEN
      SUBGOAL_THEN (el 6 c8a) ASSUME_TAC THENL
       [X_GEN_TAC `gx:A->A` THEN DISCH_TAC THEN
        USE_THEN "agree" (fun th -> ASM_SIMP_TAC[th]);
        ALL_TAC] THEN
      SUBGOAL_THEN (el 20 c8a) ASSUME_TAC THENL
       [X_GEN_TAC `Q':num->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC disc THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        TRY(ACCEPT_TAC(el 1 c)) THEN REWRITE_TAC[SUBSET_UNION];
        ALL_TAC] THEN
      SUBGOAL_THEN (el 21 c8a) ASSUME_TAC THENL
       [SUBGOAL_THEN
         `IMAGE (matrix_action (k:K ring) (r':(A->A)->K^2^2))
                (group_carrier
                  (galois_group(subfield_generated (qb:A ring) {},qb) I)) =
          IMAGE (matrix_action k (rb:(A->A)->K^2^2))
                (group_carrier
                  (galois_group(subfield_generated qb {},qb) I))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(SET_RULE
           `(!x. x IN s ==> (f:C->D) x = f' x)
            ==> IMAGE f s = IMAGE f' s`) THEN
          X_GEN_TAC `gx:A->A` THEN DISCH_TAC THEN
          REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN
          USE_THEN "agree" (fun th -> ASM_SIMP_TAC[th]);
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      MP_TAC c8 THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE ACCEPT_TAC(el 1 c));
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN rrv (fun th ->
        EXISTS_TAC rrv THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`n:num`; tav] th))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FINITE_UNION] THEN
        MP_TAC(ISPECL
         [mk_abs(`q:num`,pid_tm); `Sg:(A->bool)->bool`; `{q:num | prime q}`]
         FINITE_IMAGE_INJ_GENERAL) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC IDEAL_GENERATED_RING_OF_NUM_PRIME_EQ THEN
        EXISTS_TAC `qb:A ring` THEN
        ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q:num->bool` (fun th ->
        EXISTS_TAC `Q:num->bool` THEN
        CONJ_TAC THENL [MP_TAC th; ACCEPT_TAC th])) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (ASSUME_TAC o CONJUNCT1))) THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[tw_set] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
          is_forall(concl th) &&
          (let b = snd(dest_forall(concl th)) in
           is_imp b && lhand b = `(q:num) IN Q`))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
            free_in `sp:num->bool` (concl th))) THEN
          ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM];
          MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `f:A->A`] THEN
          STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPECL
           [`v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(r':(A->A)->K^2^2) f = rb f` SUBST1_TAC THENL
           [USE_THEN "agree" MATCH_MP_TAC THEN
            MATCH_MP_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS THEN
            EXISTS_TAC `m:A->bool` THEN
            FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
            SIMP_TAC[];
            REWRITE_TAC[]]];
        REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
        X_GEN_TAC `q:num` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
          is_forall(concl th) &&
          (let b = snd(dest_forall(concl th)) in
           is_imp b && lhand b = `(q:num) IN Q`))) THEN
        ASM_REWRITE_TAC[IN_UNION]]));;

(* ========================================================================= *)
(* THE DATA AT Q-BAR. The counting theorems (TAYLOR_WILES_TANGENT_SPACE_Q_   *)
(* ZERO_GW and TAYLOR_WILES_BLOC_GENERATORS_GW of FLT/twcountgw.ml)          *)
(* take an abstract global group with local groups and 29 common             *)
(* antecedents. MLXG_QBAR_DATA gives them at Q-bar: the group of the maximal *)
(* extension unramified outside the primes of a set Smin and of a            *)
(* Taylor-Wiles set Q, the places 0 (the group of a complex conjugation c)   *)
(* and the primes of Smin and Q (decomposition groups at chosen places), the *)
(* restriction maps, L = 0 on 0 and Smin and everything on Q, the dual       *)
(* conditions; the representation is the matrix action of r, which factors   *)
(* through the extension unramified outside Smin. What stays an antecedent:  *)
(* the clauses of the theorem on the primes for Q (finite; the clause on its *)
(* primes; the dual Selmer module is 0), its twelve clauses on the places    *)
(* and the families with the inequality of Greenberg and Wiles for them, the *)
(* local conditions with their bounds at the primes of Smin and the lift     *)
(* delta of the determinant.                                                 *)
(* ========================================================================= *)

(* the terms of the instance: mlxg_data_spec () = (c8, myv, sq, gg, tt,      *)
(* spec, fam, gwb, bc), where c8 is the theorem on the primes at (qb,k,r,Sx, *)
(* Smin,p,Vx,Mx), myv the variables Q n Tav c iota0 Gv topv iv Ld Lsd, sq    *)
(* the set of the ideals, gg and tt the group and its topology, spec the     *)
(* arguments of the counting theorems, fam the twelve clauses and gwb the    *)
(* inequality at these variables, bc the five clauses on Q.                  *)

let mlxg_data_spec () =
  let c8,c8a,rrv,nv,tavv,qv,bc = mlxg_c8_parts
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `Sx:(A->bool)->bool`;
    `Smin:num->bool`; `p:num`; `Vx:num->A->bool`; `Mx:num->A->bool`] in
  let ivs = fst(strip_forall(el 4 bc)) in
  let myv = [qv; nv; tavv] @
    map2 (fun n v -> mk_var(n,type_of v))
      ["c";"iota0";"Gv";"topv";"iv";"Ld";"Lsd"] ivs in
  let ptb = concl(SPECL (snd(chop_list 3 myv)) (ASSUME(el 4 bc))) in
  let fam = conjuncts(lhand ptb) and gwb = rand ptb in
  let args = snd(strip_comb gwb) in
  let gg,tt = dest_pair(el 1 args) in
  let ms,acts = dest_pair(el 5 args) in
  let sq = rand(rand(rand(rand(rator gg)))) in
  let spec =
   [`k:K ring`; gg; tt; el 5 myv; el 6 myv; el 7 myv;
    `0 INSERT (Smin:num->bool)`; `Q:num->bool`; `p:num`; `0`;
    `matrix_action (k:K ring) (r:(A->A)->K^2^2)`; ms; acts;
    el 8 myv; el 9 myv;
    `\v:num. group_carrier(inertia_group(subfield_generated qb {},
        (qb:A ring)) I (subring_generated qb ((Vx:num->A->bool) v))
        ((Mx:num->A->bool) v))`;
    `frob:num->A->A`; `\v:num. v`; `c:A->A`; `lb:C ring`; `pb:C->K`;
    `delta:(A->A)->C`; `Zt:num->bool`;
    `Qv:num->(K#K)ring#(C->K#K)#(K#K->K)->
        ((A->A)->(num->K#K)->num->K#K)->bool`] in
  if length fam = 12 then c8,myv,sq,gg,tt,spec,fam,gwb,bc
  else failwith "mlxg_data_spec";;

(* the statement: the residual hypotheses (twelve antecedents of the theorem *)
(* on the primes and those on r), n not 0, the three clauses on Q, the       *)
(* twelve clauses on the places and the families, the inequality, the set    *)
(* Zt, and the clauses 25 to 28 of the counting theorem (the residue map,    *)
(* delta, the local conditions) imply the 29 antecedents for some Frobenius  *)
(* family.                                                                   *)

let mlxg_data_statement () =
  let c8,myv,sq,gg,tt,spec,fam,gwb,bc = mlxg_data_spec () in
  let tsq = ISPECL spec TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW in
  let ante = lhand(concl tsq) in
  let cj = conjuncts ante in
  let c8a = conjuncts(lhand(concl c8)) in
  let base12 = fst(chop_list 12 (snd(chop_list 8 c8a))) in
  let rbase =
   `FINITE (Sx:(A->bool)->bool) /\
    group_homomorphism
     (galois_group(subfield_generated (qb:A ring) {},qb) I,
      general_linear_group (k:K ring)) (r:(A->A)->K^2^2) /\
    galois_rep_odd (subfield_generated qb {},qb) I k r /\
    (!t. r (\x. if x IN maximal_unramified_outside
                          (subfield_generated qb {},qb) I Sx
                then t x else x) = r t) /\
    residual_galois_rep (subfield_generated qb {},qb) I k r /\
    discrete_group_module k
     (galois_group
       (subfield_generated qb {},
        subfield_generated qb
         (maximal_unramified_outside (subfield_generated qb {},qb) I Sx))
       I)
     (krull_topology
       (subfield_generated qb {},
        subfield_generated qb
         (maximal_unramified_outside (subfield_generated qb {},qb) I Sx))
       I)
     (free_module k {i:num | i < 2}) (matrix_action k r) /\
    (!f. group_module_homomorphism k
          (galois_group
            (subfield_generated qb {},
             subfield_generated qb
              (maximal_unramified_outside (subfield_generated qb {},qb) I
                 Sx)) I)
          (free_module k {i:num | i < 2},free_module k {i:num | i < 2})
          (matrix_action k r,matrix_action k r) f
         ==> ?lam. lam IN ring_carrier k /\
                   !y. y IN group_carrier(FST(free_module k {i:num | i < 2}))
                       ==> f y = SND(free_module k {i:num | i < 2}) lam y)` in
  let zt = `(Zt:num->bool) SUBSET Smin /\ ~(p IN Zt)` in
  let hyps = list_mk_conj
    (base12 @ [rbase; `~(n = 0)`; el 0 bc; el 2 bc; el 3 bc] @ fam @
     [gwb; zt; el 24 cj; el 25 cj; el 26 cj; el 27 cj]) in
  let vars =
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `Sx:(A->bool)->bool`;
    `Smin:num->bool`; `p:num`; `Vx:num->A->bool`; `Mx:num->A->bool`] @ myv @
   [`lb:C ring`; `pb:C->K`; `delta:(A->A)->C`; `Zt:num->bool`;
    `Qv:num->(K#K)ring#(C->K#K)#(K#K->K)->
        ((A->A)->(num->K#K)->num->K#K)->bool`] in
  if not(length cj = 29 && aconv (el 23 cj) gwb)
  then failwith "mlxg_data_statement" else
  list_mk_forall(vars,mk_imp(hyps,mk_exists(`frob:num->A->A`,ante)));;

let MLXG_QBAR_DATA =
  let c8,myv,sq,gg,tt,spec,fam,gwb,bc = mlxg_data_spec () in
  let tsq = ISPECL spec TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW in
  let ante = lhand(concl tsq) in
  let cj = conjuncts ante in
  let has s th = can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = s)) (concl th) in
  let hasv v th = free_in v (concl th) in
  let allq n th =
    is_forall(concl th) && fst(dest_var(fst(dest_forall(concl th)))) = n in
  let is_fac th =
    is_forall(concl th) &&
    (let v,b = dest_forall(concl th) in
     is_eq b && rhs b = mk_comb(`r:(A->A)->K^2^2`,v)) in
  let is_smin th =
    allq "q" th &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && lhand b = `(q:num) IN Smin`) in
  let is_perq th =
    allq "q" th && has "galois_rep_unramified_at" th &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && lhand b = `(q:num) IN Q`) in
  let is_valdef th = allq "v" th && has "valuation_lies_over" th in
  let is_gvdef th = allq "v" th && has "decomposition_group" th in
  let is_frob th =
    is_forall(concl th) && has "is_frobenius_at" th &&
    hasv `frob:num->A->A` th in
  let is_sel th = allq "Gv" th in
  let is_ldef a th =
    allq "v" th && hasv (el 9 myv) th &&
    (let b = snd(dest_forall(concl th)) in is_imp b && lhand b = a) in
  let sxsub =
    ISPECL [`Sx:(A->bool)->bool`; rand sq] (CONJUNCT1 SUBSET_UNION) in
  let rtw = ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `Sx:(A->bool)->bool`; sq;
    `p:num`; `n:num`; `q:num`; `(Vx:num->A->bool) q`; `(Mx:num->A->bool) q`]
   TAYLOR_WILES_PRIME_LOCAL_DATA_QBAR in
  let rinv = ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `Sx:(A->bool)->bool`; sq;
    `c:A->A`] INVOLUTION_LOCAL_DATA_QBAR in
  let gsx = `galois_group
     (subfield_generated (qb:A ring) {},
      subfield_generated qb
       (maximal_unramified_outside (subfield_generated qb {},qb) I
          (Sx:(A->bool)->bool))) I`
  and tsx = `krull_topology
     (subfield_generated (qb:A ring) {},
      subfield_generated qb
       (maximal_unramified_outside (subfield_generated qb {},qb) I
          (Sx:(A->bool)->bool))) I`
  and resx = `\(f:A->A) x. if x IN maximal_unramified_outside
                 (subfield_generated (qb:A ring) {},qb) I
                 (Sx:(A->bool)->bool) then f x else x` in
  let main fac =
    ASSUME_TAC(GSYM fac) THEN
    SUBGOAL_THEN
     `~(ring_char (k:K ring) divides 2) /\ ~(p = 0) /\ ~(0 IN Smin) /\
      ~(0 IN Q) /\ (!q. q IN Q ==> ~(q IN Smin))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
        MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0` o check is_smin) THEN
        ASM_REWRITE_TAC[PRIME_0];
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0` o check is_perq) THEN
        ASM_REWRITE_TAC[PRIME_0];
        X_GEN_TAC `q:num` THEN DISCH_TAC THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check is_smin) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check is_perq) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_forall(`q:num`,mk_imp(`(q:num) IN Q`,rand(concl rtw))))
    MP_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN MATCH_MP_TAC rtw THEN
      FIRST_ASSUM(MP_TAC o SPEC `q:num` o check is_perq) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(ACCEPT_TAC fac) THEN TRY(ACCEPT_TAC sxsub) THEN
      FIRST_ASSUM(MATCH_MP_TAC o check is_valdef) THEN
      ASM_REWRITE_TAC[IN_UNION];
      DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      DISCH_THEN(X_CHOOSE_TAC `frob:num->A->A`)] THEN
    MP_TAC rinv THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(ACCEPT_TAC fac) THEN ACCEPT_TAC sxsub;
      STRIP_TAC] THEN
    ASSUME_TAC(GEN `t:A->A`
      (MP (ISPECL [`qb:A ring`; `r:(A->A)->K^2^2`; `Sx:(A->bool)->bool`;
                   sq; `t:A->A`]
             GALOIS_REP_RESTRICTION_UNRAMIFIED_OUTSIDE_SUPERSET)
          (CONJ sxsub fac))) THEN
    SUBGOAL_THEN (mk_comb(mk_comb(
       `profinite_group:(A->A)group->(A->A)topology->bool`,gg),tt))
    ASSUME_TAC THENL
     [MATCH_MP_TAC PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE THEN
      ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD;
                   ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `Sx:(A->bool)->bool`; sq]
      QBAR_UNRAMIFIED_OUTSIDE_RESTRICTION_SUPERSET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ACCEPT_TAC sxsub;
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))] THEN
    SUBGOAL_THEN (el 6 cj) ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`; gsx; tsx; gg; tt; `free_module (k:K ring) {i:num | i < 2}`;
        `matrix_action (k:K ring) (r:(A->A)->K^2^2)`; resx]
       DISCRETE_GROUP_MODULE_PULLBACK) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
          MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN
          FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 7 cj) ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `Sx:(A->bool)->bool`; sq]
       QBAR_UNRAMIFIED_OUTSIDE_SCALAR_ENDOMORPHISMS_SUPERSET) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(ACCEPT_TAC fac) THEN ACCEPT_TAC sxsub;
      ALL_TAC] THEN
    SUBGOAL_THEN (el 8 cj) ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; sq; `p:num`]
       GALOIS_DUAL_TRACE_ZERO_TWIST_UNRAMIFIED_OUTSIDE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [MP_TAC(ISPECL [`qb:A ring`; `p:num`]
            ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
          ASM_REWRITE_TAC[DIVIDES_ZERO] THEN SIMP_TAC[];
          X_GEN_TAC `z:A` THEN STRIP_TAC THEN
          MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
          MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN
          ASM_REWRITE_TAC[EXP_1; ARITH_EQ; IN_UNION] THEN DISJ1_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check is_smin) THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[];
          X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC];
        DISCH_THEN(fun th -> FIRST(map ACCEPT_TAC (CONJUNCTS th)))];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_forall(`v:num`,mk_forall(`t:A->A`,mk_eq(
        mk_comb(`matrix_action (k:K ring) (r:(A->A)->K^2^2)`,
                list_mk_comb(el 7 myv,[`v:num`; `t:A->A`])),
        `matrix_action (k:K ring) (r:(A->A)->K^2^2) t`))))
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_forall(`t:A->A`,mk_eq(
        mk_comb(`matrix_action (k:K ring) (r:(A->A)->K^2^2)`,
          mk_abs(`x:A`,mk_cond(mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,
            `x:A`),rand(rand(rand(rator gg)))),`(t:A->A) x`,`x:A`))),
        `matrix_action (k:K ring) (r:(A->A)->K^2^2) t`)))
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `frob:num->A->A` THEN
    SUBGOAL_THEN (el 15 cj) ASSUME_TAC THENL
     [X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_UNION; IN_INSERT] THEN
      ASM_CASES_TAC `v = 0` THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check
          (fun th -> concl th = `v = 0`)) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `v:num` o check is_gvdef) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; STRIP_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`qb:A ring`; `(Mx:num->A->bool) v`]
          QBAR_DECOMPOSITION_GROUP_PROFINITE) THEN
        MP_TAC(ISPECL [`qb:A ring`; sq;
          `(Mx:num->A->bool) v INTER ring_carrier(ring_of_integers qb)`]
          QBAR_DECOMPOSITION_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 28 cj) ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [el 5 myv; el 6 myv; el 7 myv; `0 INSERT (Smin:num->bool)`;
        el 9 myv] o check is_sel) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `q:num` THEN DISCH_TAC THEN
          MAP_EVERY EXISTS_TAC
           [`(Vx:num->A->bool) q`; `(Mx:num->A->bool) q`] THEN
          FIRST_ASSUM(MP_TAC o SPEC `q:num` o check is_gvdef) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; STRIP_TAC] THEN
          FIRST_ASSUM(MP_TAC o SPEC `q:num` o check is_valdef) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; DISCH_TAC] THEN
          ASM_REWRITE_TAC[SUBSET_REFL];
          X_GEN_TAC `v:num` THEN DISCH_TAC THEN
          FIRST_ASSUM(MP_TAC o SPEC `v:num` o
            check (is_ldef `(v:num) IN 0 INSERT Smin`)) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
          X_GEN_TAC `v:num` THEN DISCH_TAC THEN
          FIRST_ASSUM(MP_TAC o SPEC `v:num` o
            check (is_ldef `(v:num) IN Q`)) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(0 IN (Smin:num->bool))`; `(Zt:num->bool) SUBSET Smin`] THEN
      SET_TAC[];
      ASM_REWRITE_TAC[FINITE_INSERT];
      MAP_EVERY UNDISCH_TAC
       [`!q. q IN Q ==> ~(q IN (Smin:num->bool))`;
        `~(0 IN (Q:num->bool))`] THEN
      SET_TAC[];
      ASM_REWRITE_TAC[IN_INSERT];
      REWRITE_TAC[IN_INSERT];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has "module_det" th && not(is_forall(concl th)))) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `v:num` o check is_gvdef) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; STRIP_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check is_frob) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ETA_AX] THEN SIMP_TAC[]] in
  prove
   (mlxg_data_statement (),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(main o GSYM o check is_fac));;

(* ========================================================================= *)
(* THE COUNT OF GENERATORS. The two counting theorems together: if H^0 of    *)
(* the trace zero endomorphisms has dimension 3 at the places of Z, then     *)
(* 3 * CARD Z <= CARD Q (TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW) and the ring  *)
(* r is topologically generated over lb by CARD Q - 3 * CARD Z elements of   *)
(* its maximal ideal (TAYLOR_WILES_BLOC_GENERATORS_GW).                      *)
(* ========================================================================= *)

let MLXG_COUNT =
  let bg0 = TAYLOR_WILES_BLOC_GENERATORS_GW in
  let bvs = fst(strip_forall(concl bg0)) in
  let bg = SPEC_ALL bg0
  and ts = SPEC_ALL TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW in
  let cb = conjuncts(lhand(concl bg)) in
  let nv = `n:num` in
  let bound = last cb in
  let cardq = lhand bound in
  let nsumt = rand(rand bound) in
  let zt = rand(rator nsumt) and hf = rand nsumt in
  let vv0,h0b = dest_abs hf in
  let wty = type_of vv0 in
  let cardz = mk_comb(mk_const("CARD",[wty,`:A`]),zt) in
  let three = mk_binop `( * ):num->num->num` `3` cardz in
  let nnew = mk_binop `(-):num->num->num` cardq three in
  let le3 = mk_binop `(<=):num->num->bool` three cardq in
  let finz = mk_comb(mk_const("FINITE",[wty,`:A`]),zt) in
  let h03 = mk_forall(vv0,mk_imp(
    mk_comb(mk_comb(mk_const("IN",[wty,`:A`]),vv0),zt),
    mk_eq(h0b,`3`))) in
  let sumeq = mk_eq(nsumt,mk_binop `( * ):num->num->num` cardz `3`) in
  let nsum3 = mk_comb(rator nsumt,mk_abs(vv0,`3`)) in
  let bgn = INST [nnew,nv] bg in
  let stm = list_mk_forall(subtract bvs [nv],mk_imp(
    list_mk_conj(butlast cb @ [finz; h03]),
    mk_conj(le3,rand(concl bgn)))) in
  prove
   (stm,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      let c29 = fst(chop_list 29 cs) and c37 = fst(chop_list 37 cs) in
      SUBGOAL_THEN sumeq ASSUME_TAC THENL
       [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC nsum3 THEN CONJ_TAC THENL
         [MATCH_MP_TAC NSUM_EQ THEN BETA_TAC THEN ACCEPT_TAC(el 38 cs);
          MATCH_MP_TAC NSUM_CONST THEN ACCEPT_TAC(el 37 cs)];
        ALL_TAC] THEN
      MP_TAC(MP ts (end_itlist CONJ c29)) THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN le3 ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> not(is_eq(concl th)))) THEN
        ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC bgn THEN
      REPEAT CONJ_TAC THEN TRY(FIRST(map ACCEPT_TAC c37)) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC le3 THEN ARITH_TAC));;

(* ========================================================================= *)
(* THE FAMILIES. The local groups with their topologies, maps and Selmer     *)
(* conditions for the inequality at Q-bar, and the local packages of the     *)
(* counting theorems for the family of the local conditions (flat or         *)
(* strictly ordinary at p, unipotent at the ramified primes, scalar at Tp:   *)
(* the lemmas on the places of FLT/ml_q_psiselmer.ml).                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The families of local groups, topologies, maps and Selmer conditions that *)
(* the inequality of Greenberg and Wiles at Q-bar asks: the group of c at    *)
(* the place 0, the decomposition groups at the primes, iv v = res, L and Ls *)
(* by cases.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MLXD_FAMILIES =
  let c8,myv,sq0,gg0,tt0,spec0,fam0,gwb0,bc0 = mlxg_data_spec () in
  let pc = map (vsubst mlxd_main_sub) fam0 in
  let gv = el 5 myv and tv = el 6 myv and iv = el 7 myv
  and ld = el 8 myv and lsd = el 9 myv in
  let v = `v:num` in
  let body tm = let x,b = dest_forall tm in vsubst [v,x] b in
  let ivres = mk_forall(v,mk_eq(mk_comb(iv,v),`res:(A->A)->A->A`)) in
  let hyps =
   [`~(0 IN (Smin:num->bool))`; `~(0 IN (Q:num->bool))`;
    `!q:num. q IN Q ==> ~(q IN Smin)`] in
  let goal = list_mk_exists([gv; tv; iv; ld; lsd],list_mk_conj
   [el 6 pc; el 7 pc; el 8 pc; ivres; el 10 pc; el 11 pc]) in
  let stm = mk_imp(list_mk_conj hyps,goal) in
  let sg = rand(el 6 pc) and t0 = rand(el 7 pc) in
  let b8 = body(el 8 pc) and b10 = body(el 10 pc)
  and b11 = body(el 11 pc) in
  let dom8 = lhand b8 and dom10 = lhand b10 and dom11 = lhand b11 in
  let dv = rand(lhand(rand b8)) and tvr = rand(rand(rand b8)) in
  let a10 = rand(lhand(rand b10)) and s10 = rand(rand(rand b10)) in
  let a11 = rand(lhand(rand b11)) and s11 = rand(rand(rand b11)) in
  let at f dom x = mk_forall(v,mk_imp(dom,mk_eq(mk_comb(f,v),x))) in
  let g1 = mk_exists(gv,mk_conj(el 6 pc,at gv dom8 dv))
  and w1 = mk_abs(v,mk_cond(`v = 0`,sg,dv))
  and g2 = mk_exists(tv,mk_conj(el 7 pc,at tv dom8 tvr))
  and w2 = mk_abs(v,mk_cond(`v = 0`,t0,tvr))
  and g3 = mk_exists(iv,ivres)
  and w3 = mk_abs(v,`res:(A->A)->A->A`)
  and g4 = mk_exists(ld,mk_conj(at ld dom10 a10,at ld dom11 a11))
  and w4 = mk_abs(v,mk_cond(`(v:num) IN Q`,a11,a10))
  and g5 = mk_exists(lsd,mk_conj(at lsd dom10 s10,at lsd dom11 s11))
  and w5 = mk_abs(v,mk_cond(`(v:num) IN Q`,s11,s10)) in
  let CASE0_TAC w =
    EXISTS_TAC w THEN BETA_TAC THEN REWRITE_TAC[] THEN
    X_GEN_TAC v THEN DISCH_TAC THEN ASM_SIMP_TAC[]
  and CASEQ_TAC w =
    EXISTS_TAC w THEN BETA_TAC THEN CONJ_TAC THEN
    X_GEN_TAC v THEN DISCH_TAC THEN ASM_SIMP_TAC[] in
  prove
   (list_mk_forall(frees stm,stm),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!v:num. v IN Smin UNION Q ==> ~(v = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_UNION]; ALL_TAC] THEN
    SUBGOAL_THEN `!v:num. v IN 0 INSERT Smin ==> ~(v IN Q)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    SUBGOAL_THEN g1 (X_CHOOSE_THEN gv STRIP_ASSUME_TAC) THENL
     [CASE0_TAC w1; ALL_TAC] THEN
    SUBGOAL_THEN g2 (X_CHOOSE_THEN tv STRIP_ASSUME_TAC) THENL
     [CASE0_TAC w2; ALL_TAC] THEN
    SUBGOAL_THEN g3 (X_CHOOSE_TAC iv) THENL
     [EXISTS_TAC w3 THEN BETA_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN g4 (X_CHOOSE_THEN ld STRIP_ASSUME_TAC) THENL
     [CASEQ_TAC w4; ALL_TAC] THEN
    SUBGOAL_THEN g5 (X_CHOOSE_THEN lsd STRIP_ASSUME_TAC) THENL
     [CASEQ_TAC w5; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [gv; tv; iv; ld; lsd] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC v THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local packages of the counting theorems (their clause on the places   *)
(* of S DELETE vinf) for the family: Gv v the decomposition groups, iv v =   *)
(* res, Qv the family; and H^0 of dimension 3 at the primes of Tp (the last  *)
(* hypothesis of MLXG_COUNT).                                                *)
(* ------------------------------------------------------------------------- *)

let MLXD_FAMILY_PKG =
  let vars,hyps,(places,unip,tp,unr,qv,qvdef) = mlxd_fam in
  let c8,myv,sq,gg,tt,spec,fam,gwb,bc = mlxg_data_spec () in
  let tsq = ISPECL spec TAYLOR_WILES_TANGENT_SPACE_Q_ZERO_GW in
  let c27 = vsubst mlxd_main_sub (el 27 (conjuncts(lhand(concl tsq)))) in
  let cth = ISPECL
   (map (vsubst mlxd_main_sub) spec @
    [`lb:C ring`; `pb:C->K`; `a:B ring`; `kap:C->B`; `pa:B->K`])
   MLXG_COUNT in
  let h03 = el 38 (conjuncts(lhand(concl cth))) in
  let gvdef = mk_forall(`v:num`,mk_imp(`(v:num) IN Smin`,mk_conj(
    mk_eq(`(Gv:num->(A->A)group) v`,mlxd_at_v (parse_term mlxd_sdg)),
    `(topv:num->(A->A)topology) v =
     subtopology (krull_topology (subfield_generated (qb:A ring) {},qb) I)
       (group_carrier ((Gv:num->(A->A)group) v))`))) in
  let ivdef = `!v:num. (iv:num->(A->A)->A->A) v = res` in
  let vars' = vars @
   [`Gv:num->(A->A)group`; `topv:num->(A->A)topology`;
    `iv:num->(A->A)->A->A`; qv] in
  let FIN_TAC th =
    ACCEPT_TAC th ORELSE (MP_TAC th THEN ASM_REWRITE_TAC[ADD_CLAUSES]) in
  let PLACE_TAC th args sel =
    MP_TAC(ISPECL (mlxd_bvars @ args) th) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN(FIN_TAC o sel)] in
  let vx = `(Vx:num->A->bool) v` and mx = `(Mx:num->A->bool) v` in
  let at_p tm = vsubst [`p:num`,`v:num`] tm in
  let tpargs =
   [`v:num`; vx; mx; `(sgv:num->A->A) v`; `(frv:num->A->A) v`;
    `(al:num->C) v`] in
  let C27_TAC =
    X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_DELETE; IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `v:num` (ASSUME gvdef)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC `v:num` (ASSUME places)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `v:num = p` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o check
        (fun th -> concl th = `v:num = p`)) THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check
        (is_disj o concl)) THEN
      ASM_REWRITE_TAC[] THENL
       [PLACE_TAC MLXD_PLACE_FLAT [`p:num`; at_p vx; at_p mx] CONJUNCT1;
        PLACE_TAC MLXD_PLACE_STRICT
          [`chi:(A->A)->C`; `p:num`; at_p vx; at_p mx] CONJUNCT1];
      ASM_CASES_TAC `(v:num) IN Tp` THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `v:num` (ASSUME tp)) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
        PLACE_TAC MLXD_PLACE_CONST tpargs (CONJUNCT1 o CONJUNCT1);
        ASM_REWRITE_TAC[ADD_CLAUSES] THEN
        MP_TAC(SPEC `v:num` (ASSUME unip)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        PLACE_TAC MLXD_PLACE_UNIP [`v:num`; vx; mx] CONJUNCT1]]
  and H03_TAC =
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `v:num` (ASSUME tp)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC `v:num` (ASSUME gvdef)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC `v:num` (ASSUME places)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    PLACE_TAC MLXD_PLACE_CONST tpargs (CONJUNCT2 o CONJUNCT1) in
  prove
   (mlxd_stmt vars' (hyps @ [gvdef; ivdef; qvdef]) (mk_conj(c27,h03)),
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (mlxd_isdef "Qv")) THEN
    MLXD_REV_TAC ["res"; "top'"; "G'"] THEN
    MP_TAC(ISPECL [`k:K ring`; `r':(A->A)->K^2^2`; `res:(A->A)->A->A`]
      MLXD_RES_ETA) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    CONJ_TAC THENL [C27_TAC; H03_TAC]);;

(* ========================================================================= *)
(* THE GENERATORS OVER A TEST RING. Let Q be a set of primes with the        *)
(* clauses of MLXG_GEN_DATA (finite; the clause on its primes; the dual      *)
(* Selmer module is 0; the inequality of Greenberg and Wiles for every       *)
(* choice of the local groups). For a complete Noetherian local ring a with  *)
(* residue field k, a complete local lb with a map kap : lb -> a over k and  *)
(* a representation rhoA over a of the type whose traces separate the points *)
(* of a over kap in the dual numbers: 3 * CARD Tp <= CARD Q, and a is        *)
(* topologically generated over kap by CARD Q - 3 * CARD Tp elements of its  *)
(* maximal ideal. The types of a and lb are free: the set Q is given before  *)
(* the ring. The counting theorems at Q-bar (MLXG_QBAR_DATA, MLXG_COUNT)     *)
(* with the family of the local conditions (MLXD_FAMILY_PKG) and the         *)
(* injection of the points (MLXD_FAMILY_POINTS, MLXD_POINT_INJ of            *)
(* FLT/ml_q_psiselmer.ml) give the generators.                               *)
(* ========================================================================= *)

(* the terms of the proof: the definitions of S1, r', Smin, the set sq of    *)
(* the ideals of N p and of Q, the clauses on Q, the twelve clauses on the   *)
(* places and the inequality under the names of the proof, the instances of  *)
(* MLXG_QBAR_DATA and MLXG_COUNT                                             *)

let mlxg_main_terms () =
  let s1,rs,tav,rsS,smin,defs = mlxg_defs () in
  let c8,myv,sq0,gg0,tt0,spec0,fam0,gwb0,bc0 = mlxg_data_spec () in
  let sq = vsubst mlxd_main_sub sq0 in
  let atsq tm = vsubst [sq,`Sp:(A->bool)->bool`] tm in
  let tavv = el 2 myv in
  let sub tm = vsubst [tav,tavv] (vsubst mlxd_main_sub tm) in
  let dvars = fst(strip_forall(concl MLXG_QBAR_DATA)) in
  let dth = SPECL
   (map (fun v -> if v = tavv then tav else vsubst mlxd_main_sub v) dvars)
   MLXG_QBAR_DATA in
  let cth = ISPECL
   (map (vsubst mlxd_main_sub) spec0 @
    [`lb:C ring`; `pb:C->K`; `a:B ring`; `kap:C->B`; `pa:B->K`])
   MLXG_COUNT in
  defs,sq,atsq,map sub bc0,map sub fam0,sub gwb0,myv,dth,cth;;

let MLXG_GEN_RING =
  let defs,sq,atsq,bcs,fams,gwbs,myv,dth,cth = mlxg_main_terms () in
  let finq = el 0 bcs and perq = el 2 bcs and sel = el 3 bcs
  and inner = el 4 bcs in
  let gv = el 5 myv and tv = el 6 myv and iv = el 7 myv
  and ld = el 8 myv and lsd = el 9 myv in
  let gdefs = atsq(rand(mlxd_c "gdef")) and tdefs = atsq(rand(mlxd_c "tdef"))
  and lam = atsq(rand(mlxd_c "rdef")) in
  let fam = mlxd_family `:K#K` in
  let qv = mk_var("Qv",type_of fam) in
  let a2u = mlxd_ptm mlxd_a2u and tame = mlxd_ptm mlxd_tame in
  let a3a = el 0 (mlxd_ptms mlxd_a3) and a3b = el 1 (mlxd_ptms mlxd_a3) in
  let b9 = mlxd_ptm
   ("(!s. s IN group_carrier " ^ mlxd_gq ^
    " ==> ring_matrix_map pa (rhoA s) = rb s)") in
  let b10 = mlxd_ptm (mlxd_unram "a" "rhoA")
  and b12 = mlxd_ptm (mlxd_unip true "a" "rhoA") in
  let tpclause = mlxd_ptm
   "(!v. v IN Tp ==> prime v /\\ v divides N /\\ ~((v * v) divides N))" in
  let unr_tm = mlxd_ptm
   ("(!q. prime q /\\ ~(" ^ mlxd_spid "q" ^ " IN (S1:(A->bool)->bool)) " ^
    "==> galois_rep_unramified_at " ^ mlxd_q0 ^
    " I (general_linear_group k) rb q)") in
  let smth = ISPECL
   [`qb:A ring`; `N:num`; `p:num`; `Smin:num->bool`; `S1:(A->bool)->bool`;
    `Tp:num->bool`] MLXD_SMIN in
  let smc = conjuncts(rand(concl smth)) in
  let qprime = `!q:num. q IN Q ==> prime q` in
  let allpl = mlxg_allpl and tppl = mlxg_tppl in
  let fvars,fhyps,(places,unip,tp,unr,qv0,qvdef) = mlxd_fam in
  let altm = `!v. v IN (Tp:num->bool)
        ==> ring_unit (lb:C ring) ((al:num->C) v) /\
            (r':(A->A)->K^2^2) ((frv:num->A->A) v) =
            ring_matrix_scalar k ((pb:C->K) (al v))` in
  let fe = ISPECL
   [`qb:A ring`; sq; `Vx:num->A->bool`; `Mx:num->A->bool`;
    `res:(A->A)->A->A`; `k:K ring`; `a:B ring`; `pa:B->K`;
    `rhoA:(A->A)->B^2^2`] ML_TYPE_FACTOR_EXISTS in
  let unrA = last(conjuncts(lhand(concl fe))) in
  let pidp = atsq(parse_term(mlxd_spid "p" ^ " IN (Sp:(A->bool)->bool)")) in
  let famc = conjuncts(snd(strip_exists(rand(concl
               (SPEC_ALL MLXD_FAMILIES))))) in
  let el13 = el 2 famc in
  let at_sq th = SPECL (map atsq (fst(strip_forall(concl th)))) th in
  let pkth = at_sq MLXD_FAMILY_PKG and ptth = at_sq MLXD_FAMILY_POINTS in
  let pkc = conjuncts(lhand(concl pkth)) in
  let gvdefS = el (length pkc - 3) pkc in
  let placesSQ = el 0 fams in
  let injth = ISPECL
   (map atsq mlxd_bvars @
    [`chi:(A->A)->C`; `p:num`; `(0 INSERT (Smin:num->bool)) DELETE 0`; qv])
   MLXD_POINT_INJ in
  let stm =
    let t = parse_term
     (mlxd_core ^ " /\\ " ^ mlxd_a2u ^ " /\\ " ^ mlxd_a3 ^ " /\\ " ^
      mlxd_tame ^ " /\\ " ^ mlxg_ring_hyps ^ " ==> " ^
      mlxg_ring_concl "CARD (Q:num->bool)") in
    let ante,cn = dest_imp t in
    mlxd_close
     (mlxd_cvars @ ["Vq"; "Mq"; "sgv"; "frv"; "S1"; "r'"; "Smin"; "Vx"; "Mx";
                    "n"; "Q"; "a"; "pa"; "rhoA"; "lb"; "pb"; "kap"])
     (mk_imp(list_mk_conj
       (conjuncts ante @
        [defs; allpl; tppl; `1 <= n`; finq; perq; sel; inner]),cn)) in
  let FRAME_TAC =
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    MLXD_REV_TAC ["Smin"; "r'"; "S1"] THEN
    MP_TAC smth THEN ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN unr_tm ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN MATCH_MP_TAC(ASSUME a2u) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(ASSUME(el 8 smc)) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `S1:(A->bool)->bool`; `k:K ring`; `rb:(A->A)->K^2^2`;
      `r':(A->A)->K^2^2`] MLXD_THROUGH) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let c = CONJUNCTS th in
      let sub = ASSUME `(S1:(A->bool)->bool) SUBSET S2` in
      LABEL_TAC "agree" (el 0 c) THEN
      LABEL_TAC "facS"
       (GEN `S2:(A->bool)->bool` (GEN `f0:A->A` (DISCH (concl sub)
         (MP (ISPECL
               [`qb:A ring`; `r':(A->A)->K^2^2`; `S1:(A->bool)->bool`;
                `S2:(A->bool)->bool`; `f0:A->A`]
               GALOIS_REP_RESTRICTION_UNRAMIFIED_OUTSIDE_SUPERSET)
             (CONJ sub (el 1 c)))))) THEN
      MAP_EVERY ASSUME_TAC
       [GSYM(el 1 c); el 2 c; el 3 c; el 4 c; GSYM(el 5 c);
        CONJUNCT1(CONJUNCT2
          (GEN_REWRITE_RULE I [residual_galois_rep] (el 2 c)))] THEN
      MP_TAC(el 6 c) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) in
  let Q_TAC =
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `1 <= n` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN qprime ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `q:num` (ASSUME perq)) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(0 IN (Q:num->bool)) /\ (!q:num. q IN Q ==> ~(q IN Smin))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(MATCH_MP (ASSUME qprime) (ASSUME `0 IN (Q:num->bool)`)) THEN
        REWRITE_TAC[PRIME_0];
        X_GEN_TAC `q:num` THEN DISCH_TAC THEN DISCH_TAC THEN
        MP_TAC(MATCH_MP (ASSUME perq) (ASSUME `(q:num) IN Q`)) THEN
        MP_TAC(MATCH_MP (ASSUME(el 3 smc)) (ASSUME `(q:num) IN Smin`)) THEN
        SIMP_TAC[]];
      ALL_TAC] in
  let BASICS_TAC =
    SUBGOAL_THEN `~(p = 0) /\ ~(ring_char (k:K ring) divides 2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`] ML_TYPE_LOCAL) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`lb:C ring`; `k:K ring`; `pb:C->K`]
      RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [galois_rep_adic]) THEN
    SUBGOAL_THEN (mlxd_c "agree") ASSUME_TAC THENL
     [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      MP_TAC(SPEC `f:A->A` (ASSUME b9)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "agree" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `a:B ring`; `pa:B->K`; `rhoA:(A->A)->B^2^2`;
      `r':(A->A)->K^2^2`; `p:num`] MLXD_RES_ODD) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_TAC] THEN
    MP_TAC(ISPEC `qb:A ring` QBAR_COMPLEX_CONJUGATION) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC GALOIS_IMP_ALGEBRAIC_EXTENSION THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `iota0:A->complex`
        STRIP_ASSUME_TAC))] in
  let GROUP_TAC =
    X_CHOOSE_THEN `G':(A->A)group` (ASSUME_TAC o SYM)
      (ISPEC gdefs EXISTS_REFL) THEN
    X_CHOOSE_THEN `top':(A->A)topology` (ASSUME_TAC o SYM)
      (ISPEC tdefs EXISTS_REFL) THEN
    X_CHOOSE_THEN `res:(A->A)->A->A` (ASSUME_TAC o SYM)
      (ISPEC lam EXISTS_REFL) THEN
    SUBGOAL_THEN (mlxd_c "fac") ASSUME_TAC THENL
     [X_GEN_TAC `f:A->A` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (mlxd_isrev "res")) THEN
      BETA_TAC THEN USE_THEN "facS" (MP_TAC o SPECL [sq; `f:A->A`]) THEN
      ANTS_TAC THENL [REWRITE_TAC[SUBSET_UNION]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; sq; `G':(A->A)group`; `top':(A->A)topology`;
      `res:(A->A)->A->A`; `k:K ring`; `r':(A->A)->K^2^2`] MLXD_DISC) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN unrA ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN MATCH_MP_TAC(ASSUME b10) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL
         [`qb:A ring`; `N:num`; `p:num`; `Q:num->bool`;
          `S1:(A->bool)->bool`; `q:num`] MLXD_OUTSIDE) THEN
        ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_THEN ACCEPT_TAC]];
      ALL_TAC] THEN
    MP_TAC fe THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC;
      DISCH_THEN(X_CHOOSE_THEN `rhoS:(A->A)->B^2^2`
        (ASSUME_TAC o CONJUNCT1))] THEN
    SUBGOAL_THEN pidp ASSUME_TAC THENL
     [REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
      MP_TAC(SPEC `p:num` (ASSUME(el 3 smc))) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`qb:A ring`; sq; `G':(A->A)group`; `top':(A->A)topology`;
      `res:(A->A)->A->A`; `k:K ring`; `r':(A->A)->K^2^2`; `a:B ring`;
      `pa:B->K`; `rhoA:(A->A)->B^2^2`; `lb:C ring`; `pb:C->K`; `p:num`]
     MLXD_CHI) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC;
      DISCH_THEN(X_CHOOSE_THEN `chi:(A->A)->C` STRIP_ASSUME_TAC)] in
  let vq = `(Vq:num->A->bool) v` and mq = `(Mq:num->A->bool) v`
  and fv = `(frv:num->A->A) v` in
  let SPECV_TAC tm =
    MP_TAC(SPEC `v:num` (ASSUME tm)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  let UNIP_TAC =
    X_GEN_TAC `w:num` THEN STRIP_TAC THEN
    MP_TAC(SPEC `w:num` (ASSUME(el 3 smc))) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(SPECL [`N:num`; `p:num`; `w:num`] MLXD_SMIN_DIV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(w:num) IN Smin` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (mlxd_isrev "Smin")) THEN
      SIMP_TAC[IN_ELIM_THM];
      STRIP_TAC] THEN
    MP_TAC(SPEC `w:num` (ASSUME a3b)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `w:num` (ASSUME b12)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && mlxd_has "galois_rep_unramified_at" th)) THEN
      ASM_REWRITE_TAC[]]
  and TPC_TAC =
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    SPECV_TAC tppl THEN STRIP_TAC THEN SPECV_TAC tame THEN STRIP_TAC THEN
    SPECV_TAC a3a THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SPECV_TAC altm THEN STRIP_TAC THEN
    SPECV_TAC tpclause THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`qb:A ring`; `v:num`; vq; mq; `v:num`; fv]
      IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [MLXD_HYP_TAC;
      DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [th]))] THEN
    SUBGOAL_THEN `(v:num) IN Smin /\ ~(v = p)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ASSUME(el 6 smc)) THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN UNDISCH_TAC `(v:num) IN Tp` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] in
  let LOCAL_TAC =
    SUBGOAL_THEN
     `!v. ?y. v IN (Tp:num->bool)
              ==> ring_unit (lb:C ring) y /\
                  (r':(A->A)->K^2^2) ((frv:num->A->A) v) =
                  ring_matrix_scalar k ((pb:C->K) y)`
    MP_TAC THENL
     [X_GEN_TAC `v:num` THEN ASM_CASES_TAC `(v:num) IN Tp` THEN
      ASM_REWRITE_TAC[] THEN SPECV_TAC tame THEN STRIP_TAC THEN
      SPECV_TAC a3a THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `r':(A->A)->K^2^2`;
        `lb:C ring`; `pb:C->K`; `v:num`; vq; mq; fv] MLXD_TP_SCALAR) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_TAC `al:num->C` o REWRITE_RULE[SKOLEM_THM])] THEN
    MP_TAC(SPEC_ALL MLXD_FAMILIES) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN gv (X_CHOOSE_THEN tv (X_CHOOSE_THEN iv
      (X_CHOOSE_THEN ld (X_CHOOSE_THEN lsd STRIP_ASSUME_TAC))))) THEN
    X_CHOOSE_THEN qv (ASSUME_TAC o SYM) (ISPEC fam EXISTS_REFL) THEN
    SUBGOAL_THEN gvdefS ASSUME_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN MATCH_MP_TAC(ASSUME el13) THEN
      ASM_REWRITE_TAC[IN_UNION];
      ALL_TAC] THEN
    SUBGOAL_THEN places ASSUME_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN SPECV_TAC (el 3 smc) THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(ASSUME allpl) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN placesSQ ASSUME_TAC THENL
     [X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME allpl) THENL
       [SPECV_TAC (el 3 smc) THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        MATCH_MP_TAC(ASSUME qprime) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN unip ASSUME_TAC THENL [UNIP_TAC; ALL_TAC] THEN
    SUBGOAL_THEN tp ASSUME_TAC THENL [TPC_TAC; ALL_TAC] in
  let FINAL_TAC =
    MP_TAC pkth THEN ANTS_TAC THENL [MLXD_HYP_TAC; STRIP_TAC] THEN
    MP_TAC ptth THEN ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_TAC] THEN
    MP_TAC injth THEN ANTS_TAC THENL [MLXD_HYP_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`c:A->A`; `iota0:A->complex`; gv; tv; iv; ld; lsd]
      (ASSUME inner)) THEN
    ANTS_TAC THENL [MLXD_HYP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC dth THEN
    ANTS_TAC THENL [MLXD_HYP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `frob:num->A->A` (fun a29 ->
      MATCH_MP_TAC cth THEN
      REPEAT CONJ_TAC THEN TRY(FIRST(map ACCEPT_TAC (CONJUNCTS a29))) THEN
      TRY MLXD_ASM_TAC THEN
      FIRST_ASSUM(MP_TAC o check (fun th ->
        is_exists(concl th) && mlxd_has "INJ" th)) THEN
      ASM_REWRITE_TAC[])) in
  if not(frees stm = []) then failwith "MLXG_GEN_RING: statement" else
  prove
   (stm,
    FRAME_TAC THEN Q_TAC THEN BASICS_TAC THEN GROUP_TAC THEN LOCAL_TAC THEN
    FINAL_TAC);;

(* ========================================================================= *)
(* THE MAIN STATEMENT IN THE FRAME OF FLT/ml_q_psiselmer.ml, with the        *)
(* clause on the image (the square of p does not divide its order): there    *)
(* is rr such that for every n >= 1 there is a Taylor-Wiles set Q of rr      *)
(* primes, disjoint from sp, over which every ring a with a representation   *)
(* of the type is topologically generated by rr - 3 * CARD Tp elements. The  *)
(* places (Vx q,Mx q) are chosen first (MLXD_PLACES), then rr and Q          *)
(* (MLXG_GEN_DATA), then the ring (MLXG_GEN_RING).                           *)
(* ========================================================================= *)

let mlxg_gen_core_text =
  "!" ^ mlxd_cb ^ " " ^ mlxd_tbinders ^ ". " ^
  mlxg_gen_hyps mlxd_core ^ " ==> " ^ mlxg_gen_concl;;
let mlxg_gen_text =
  "!" ^ mlxd_fb ^ " " ^ mlxd_tbinders ^ ". " ^
  mlxg_gen_hyps mlxd_frame ^ " ==> " ^ mlxg_gen_concl;;

(* a theorem at given terms for some of its binders (by name), after an      *)
(* instantiation of its type variables                                       *)

let mlxg_spec (th:thm) (tyin:(hol_type*hol_type)list)
              (asg:(string*term)list) =
  let th' = INST_TYPE tyin th in
  SPECL (map (fun v -> try assoc (fst(dest_var v)) asg with Failure _ -> v)
             (fst(strip_forall(concl th')))) th';;

let MLXG_GEN_CORE =
  let s1,rs,tav,rsS,smin,defs = mlxg_defs () in
  let asg = ["S1",s1; "r'",rs; "Smin",smin] in
  let dth = mlxg_spec MLXG_GEN_DATA [] asg
  and rth = mlxg_spec MLXG_GEN_RING [] asg in
  let tame = mlxd_ptm mlxd_tame in
  prove
   (parse_term mlxg_gen_core_text,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `Tp:num->bool`; `Vq:num->A->bool`; `Mq:num->A->bool`]
     MLXD_PLACES) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `v:num` (ASSUME tame)) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      DISCH_THEN(X_CHOOSE_THEN `Vx:num->A->bool`
       (X_CHOOSE_THEN `Mx:num->A->bool` STRIP_ASSUME_TAC))] THEN
    MP_TAC dth THEN ANTS_TAC THENL [MLXD_HYP_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rr:num` (fun th ->
      EXISTS_TAC `rr:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `n:num` th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:num->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `Q:num->bool` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `CARD (Q:num->bool)`)) THEN
    MATCH_MP_TAC rth THEN MLXD_HYP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statement in the full frame (with the Hecke data of the level, which  *)
(* the proof does not use).                                                  *)
(* ------------------------------------------------------------------------- *)

let ML_IAX_GEN_H = prove
 (parse_term mlxg_gen_text,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL MLXG_GEN_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE PROVER OF THE COUNT OF GENERATORS FOR LIFTS OF A TYPE. In the frame   *)
(* above with Tp empty: a level N whose primes other than p divide it once   *)
(* and are ramified for r, the set Smin of the type holding exactly these    *)
(* primes besides p, and the condition cp at p flat (p not dividing N) or    *)
(* strictly ordinary (p dividing N once). There is ONE number rr such that   *)
(* for every n >= 1 there is a Taylor-Wiles set Q of rr primes, disjoint     *)
(* from sp, over which every finite local l-algebra a with a lift of the     *)
(* type (Smin,Q,{},zl,cp) whose traces separate the points of a in the dual  *)
(* numbers over l is topologically generated over l by rr elements of its    *)
(* maximal ideal; the test rings of three types D1, D2, D3 are served by the *)
(* same rr (and the same sets Q).                                            *)
(*                                                                           *)
(* A finite l-algebra is Noetherian, and complete for its maximal ideal when *)
(* it is local (ADICALLY_COMPLETE_FINITE_LOCAL_ALGEBRA of FLT/               *)
(* numcrit.ml); the clauses of the frame on rhoA follow from ml_lift_type:   *)
(* a prime outside N * (the product of Q) and p is outside Smin and Q, and   *)
(* the primes of N other than p are in Smin.                                 *)
(* ========================================================================= *)

let MLXG_LEVEL_CLAUSE = prove
 (`!N (Q:num->bool) (Smin:num->bool) p q.
        FINITE Q /\ (!t. t IN Smin /\ ~(t = p) ==> t divides N) /\
        ~(q divides cohcarrier_tw_level N Q) /\ ~(q = p)
        ==> ~(q IN Smin) /\ ~(q IN Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_tw_level] THEN STRIP_TAC THEN
  CONJ_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && not(is_eq(rand(concl th))))) THEN
  REWRITE_TAC[] THENL
   [MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC DIVIDES_LMUL THEN
    MP_TAC(ISPECL [`I:num->num`; `Q:num->bool`; `q:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]]);;

let ML_GEN_PROVER =
  let stm =
    `!N (Sg:(A->bool)->bool) (Smin:num->bool) cp (k:K ring) (l:L ring) p
      (pl:L->K) (qb:A ring) (r:(A->A)->K^2^2) (sp:num->bool) (zl:num->K).
   prime p /\ ~(p = 2) /\ field (k:K ring) /\ FINITE(ring_carrier k) /\
   ring_char k = p /\ qbar_setting (qb:A ring) /\
   FINITE (Sg:(A->bool)->bool) /\ FINITE (sp:num->bool) /\
   residual_galois_rep (subfield_generated qb {},qb) I k
     (r:(A->A)->K^2^2) /\
   galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r /\
   (!s. s IN group_carrier
              (galois_group (subfield_generated qb {},qb) I)
        ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                  ring_matrix_trace k (r s) = ring_add k x y /\
                  ring_matrix_det k (r s) = ring_mul k x y) /\
   (!u. u subgroup_of galois_group (subfield_generated qb {},qb) I /\
        {left_coset (galois_group (subfield_generated qb {},qb) I) s u |
         s | s IN group_carrier
                    (galois_group (subfield_generated qb {},qb) I)}
        HAS_SIZE 2
        ==> absolutely_irreducible_group_module k
              (subgroup_generated
                 (galois_group (subfield_generated qb {},qb) I) u)
              (free_module k {i | i < dimindex(:2)})
              (matrix_action k r)) /\
   ~(N = 0) /\
   ~(p EXP 2 divides
     CARD(IMAGE (matrix_action k r)
            (group_carrier
               (galois_group (subfield_generated qb {},qb) I)))) /\
   (!q. prime q /\ ~(q divides N * p)
        ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
              (general_linear_group k) r q) /\
   (!w. prime w /\ w divides N /\ ~(w = p)
        ==> ~(w EXP 2 divides N) /\
            ~galois_rep_unramified_at (subfield_generated qb {},qb) I
               (general_linear_group k) r w) /\
   residue_map ((l:L ring),k) (pl:L->K) /\ noetherian_ring l /\
   adically_complete l (ring_kernel (l,k) pl) /\
   (!q. q IN (Smin:num->bool) /\ ~(q = p) ==> q divides N) /\
   (!q. prime q /\ q divides N /\ ~(q = p) ==> q IN Smin) /\
   (cp = 0 /\ ~(p divides N) \/
    cp = 1 /\ p divides N /\ ~(p EXP 2 divides N))
        ==> ?rr.
 (!n. 1 <= n
  ==> ?Q. tw_set (qb:A ring) (k:K ring) (r:(A->A)->K^2^2) Sg p n Q /\
          CARD Q = rr /\ DISJOINT Q (sp:num->bool) /\
          !(a:D1 ring) ha pa rho.
              residue_map (a,k) pa /\ finite_algebra ((l:L ring),a) ha /\
              (!c. c IN ring_carrier l ==> pa(ha c) = (pl:L->K) c) /\
              ml_lift_type qb (k,r) p (Smin,Q,{},zl,cp) (a,pa) rho /\
              (!u u'. u IN EXTENSIONAL (ring_carrier a) /\
                      u' IN EXTENSIONAL (ring_carrier a) /\
                      ring_homomorphism (a,dual_numbers_ring k) u /\
                      ring_homomorphism (a,dual_numbers_ring k) u' /\
                      (!y. y IN ring_carrier l ==> u (ha y) = u' (ha y)) /\
                      (!s. s IN group_carrier
                             (galois_group
                                (subfield_generated qb {},qb) I)
                           ==> u (ring_matrix_trace a (rho s)) =
                               u' (ring_matrix_trace a (rho s)))
                      ==> u = u')
              ==> ?x:num->D1.
                    (!i. i < rr ==> x i IN ring_kernel (a,k) pa) /\
                    IMAGE (powser_extend (l,a) (ring_kernel (a,k) pa)
                             ha x)
                          (ring_carrier(powser_ring l {i:num | i < rr})) =
                    ring_carrier a) /\
 (!n. 1 <= n
  ==> ?Q. tw_set (qb:A ring) (k:K ring) (r:(A->A)->K^2^2) Sg p n Q /\
          CARD Q = rr /\ DISJOINT Q (sp:num->bool) /\
          !(a:D2 ring) ha pa rho.
              residue_map (a,k) pa /\ finite_algebra ((l:L ring),a) ha /\
              (!c. c IN ring_carrier l ==> pa(ha c) = (pl:L->K) c) /\
              ml_lift_type qb (k,r) p (Smin,Q,{},zl,cp) (a,pa) rho /\
              (!u u'. u IN EXTENSIONAL (ring_carrier a) /\
                      u' IN EXTENSIONAL (ring_carrier a) /\
                      ring_homomorphism (a,dual_numbers_ring k) u /\
                      ring_homomorphism (a,dual_numbers_ring k) u' /\
                      (!y. y IN ring_carrier l ==> u (ha y) = u' (ha y)) /\
                      (!s. s IN group_carrier
                             (galois_group
                                (subfield_generated qb {},qb) I)
                           ==> u (ring_matrix_trace a (rho s)) =
                               u' (ring_matrix_trace a (rho s)))
                      ==> u = u')
              ==> ?x:num->D2.
                    (!i. i < rr ==> x i IN ring_kernel (a,k) pa) /\
                    IMAGE (powser_extend (l,a) (ring_kernel (a,k) pa)
                             ha x)
                          (ring_carrier(powser_ring l {i:num | i < rr})) =
                    ring_carrier a) /\
 (!n. 1 <= n
  ==> ?Q. tw_set (qb:A ring) (k:K ring) (r:(A->A)->K^2^2) Sg p n Q /\
          CARD Q = rr /\ DISJOINT Q (sp:num->bool) /\
          !(a:D3 ring) ha pa rho.
              residue_map (a,k) pa /\ finite_algebra ((l:L ring),a) ha /\
              (!c. c IN ring_carrier l ==> pa(ha c) = (pl:L->K) c) /\
              ml_lift_type qb (k,r) p (Smin,Q,{},zl,cp) (a,pa) rho /\
              (!u u'. u IN EXTENSIONAL (ring_carrier a) /\
                      u' IN EXTENSIONAL (ring_carrier a) /\
                      ring_homomorphism (a,dual_numbers_ring k) u /\
                      ring_homomorphism (a,dual_numbers_ring k) u' /\
                      (!y. y IN ring_carrier l ==> u (ha y) = u' (ha y)) /\
                      (!s. s IN group_carrier
                             (galois_group
                                (subfield_generated qb {},qb) I)
                           ==> u (ring_matrix_trace a (rho s)) =
                               u' (ring_matrix_trace a (rho s)))
                      ==> u = u')
              ==> ?x:num->D3.
                    (!i. i < rr ==> x i IN ring_kernel (a,k) pa) /\
                    IMAGE (powser_extend (l,a) (ring_kernel (a,k) pa)
                             ha x)
                          (ring_carrier(powser_ring l {i:num | i < rr})) =
                    ring_carrier a)` in
  let wc = conjuncts(lhand(snd(strip_forall stm))) in
  let a3w = el 15 wc and smin2 = el 20 wc in
  let s1,rs,tav,rsS,smin,defs = mlxg_defs () in
  let tp0 = `{}:num->bool` in
  let rs0 = vsubst [`r:(A->A)->K^2^2`,`rb:(A->A)->K^2^2`] rs in
  let asg0 =
   ["rb",`r:(A->A)->K^2^2`; "Tp",tp0; "S1",s1; "r'",rs0; "Smin",smin;
    "Vq",`Vx:num->A->bool`; "Mq",`Mx:num->A->bool`;
    "sgv",`\v:num. (I:A->A)`; "frv",`\v:num. (I:A->A)`] in
  let dth = mlxg_spec MLXG_GEN_DATA [] asg0 in
  let a3b0 = vsubst [`r:(A->A)->K^2^2`,`rb:(A->A)->K^2^2`; tp0,`Tp:num->bool`]
               (el 1 (mlxd_ptms mlxd_a3)) in
  let places = REWRITE_RULE[NOT_IN_EMPTY] (ISPECL
   [`qb:A ring`; tp0; `(\v. {}):num->A->bool`; `(\v. {}):num->A->bool`]
   MLXD_PLACES) in
  let TRIV_TAC =
    FIRST [MLXD_ASM_TAC; REWRITE_TAC[NOT_IN_EMPTY] THEN NO_TAC] in
  (* the last step at the test rings of the type ty *)
  let MLXG_RING_TAC (ty:hol_type) =
    let it tm = inst [ty,`:D`] tm in
    let av = it `a:D ring` and hav = it `ha:L->D` and pav = it `pa:D->K`
    and rhov = it `rho:(A->A)->D^2^2` in
    let cls = conjuncts(rand(concl(GEN_REWRITE_CONV I [ml_lift_type] (it
     `ml_lift_type (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        ((Smin:num->bool),(Q:num->bool),({}:num->bool),(zl:num->K),(cp:num))
        ((a:D ring),(pa:D->K)) (rho:(A->A)->D^2^2)`)))) in
    let tyunr = el 2 cls and tyunip = el 4 cls and tyflat = el 6 cls
    and tystrict = el 7 cls in
    let rth = mlxg_spec MLXG_GEN_RING [ty,`:B`; `:L`,`:C`]
     (asg0 @ ["a",av; "pa",pav; "rhoA",rhov; "lb",`l:L ring`;
              "pb",`pl:L->K`; "kap",hav]) in
    let rc = conjuncts(lhand(concl rth)) in
    let isq s t = is_forall t &&
      (let b = snd(dest_forall t) in is_imp b &&
       can (find_term (fun u -> is_const u && fst(dest_const u) = s))
           (rand b)) in
    let b10 = find (fun t -> isq "galois_rep_unramified_at" t &&
                can (find_term (fun u -> is_const u &&
                       fst(dest_const u) = "cohcarrier_tw_level")) t) rc
    and b12 = find (isq "galois_rep_unipotent_on_inertia_at") rc
    and atp = find is_disj rc in
    MAP_EVERY X_GEN_TAC [av; hav; pav; rhov] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ml_lift_type]) THEN
    SUBGOAL_THEN (it `ring_homomorphism ((l:L ring),(a:D ring)) ha`)
    ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [finite_algebra]);
      ALL_TAC] THEN
    SUBGOAL_THEN (it `noetherian_ring (a:D ring)`) ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`l:L ring`; av; hav]
        NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC FINITE_IMP_FINITE_TYPE_ALGEBRA THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (it `adically_complete (a:D ring) (ring_kernel (a,(k:K ring)) pa)`)
    ASSUME_TAC THENL
     [MP_TAC(ASSUME(it `residue_map ((a:D ring),(k:K ring)) pa`)) THEN
      GEN_REWRITE_TAC LAND_CONV [residue_map] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC(ISPECL
       [`l:L ring`; av; hav; `ring_kernel ((l:L ring),(k:K ring)) pl`]
       ADICALLY_COMPLETE_FINITE_LOCAL_ALGEBRA) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(ISPECL [av; `k:K ring`; pav]
          RESIDUE_MAP_IMP_LOCAL_RING) THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN b10 ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME tyunr) THEN
      MP_TAC(ISPECL
       [`N:num`; `Q:num->bool`; `Smin:num->bool`; `p:num`; `q:num`]
       MLXG_LEVEL_CLAUSE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
      REWRITE_TAC[NOT_IN_EMPTY] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN b12 ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME tyunip) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(ASSUME smin2) THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN atp ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
        check (is_disj o concl)) THENL
       [DISJ1_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC(ASSUME tyflat) THEN FIRST_ASSUM ACCEPT_TAC];
        DISJ2_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC(ASSUME tystrict) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC rth THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRIV_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `CARD (Q:num->bool)`)) THEN
    REWRITE_TAC[CARD_CLAUSES; MULT_CLAUSES; SUB_0; LE_0] THEN
    DISCH_THEN ACCEPT_TAC in
  let MLXG_TYPE_TAC (dat:thm) (ty:hol_type) =
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `n:num` dat) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:num->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `Q:num->bool` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MLXG_RING_TAC ty in
  prove
   (stm,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    SUBGOAL_THEN a3b0 ASSUME_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY] THEN ACCEPT_TAC(ASSUME a3w); ALL_TAC] THEN
    MP_TAC places THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Vx:num->A->bool`
     (X_CHOOSE_TAC `Mx:num->A->bool`)) THEN
    MP_TAC dth THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRIV_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rr:num` (fun dat ->
      EXISTS_TAC `rr:num` THEN REPEAT CONJ_TAC THENL
       [MLXG_TYPE_TAC dat `:D1`; MLXG_TYPE_TAC dat `:D2`;
        MLXG_TYPE_TAC dat `:D3`])));;


the_interface := ml_q_psigen_saved_interface;;
type_invention_error := ml_q_psigen_saved_tie;;
