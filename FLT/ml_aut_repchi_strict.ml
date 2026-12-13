(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE REPRESENTATION OVER THE     *)
(* TRACE RING OF A TAYLOR-WILES LEVEL IS STRICTLY ORDINARY AT p WHEN EVERY   *)
(* POINT OF THE TRACE RING IS NEW AT p.                                      *)
(*                                                                           *)
(* The data and the notation are those of FLT/ml_aut_repchi.ml: the          *)
(* trace ring Tr of a Taylor-Wiles level, its residue map pT onto k, the     *)
(* twisted representation rho over Tr (trace <d> T_l at a Frobenius element  *)
(* at l for every class d with d d l in H, cyclotomic determinant). This     *)
(* file adds the clause at p in the case that p divides the level: the       *)
(* hypothesis NEWP says that every point x of Tr into a complete discrete    *)
(* valuation ring carries a normalized newform f of weight 2 whose level is  *)
(* divisible by p exactly once, with io (a_l(f)) = x <d> x T_l at the good   *)
(* primes l.                                                                 *)
(*                                                                           *)
(*   MLREP_STRICT_ANY        under the setting and                           *)
(*      NEWP, for every residue map pT of the trace ring EVERY               *)
(*      representation over (Tr, kernel of pT) with the twisted traces and   *)
(*      cyclotomic determinant that reduces to rb is strictly ordinary at p  *)
(*      (galois_rep_strict_ordinary_at).                                     *)
(*   ML_REP_CHI_STRICT_GEN   the                                             *)
(*      representation of MLREP_BASE with this clause at p, for every        *)
(*      Tp.                                                                  *)
(*   ML_REP_CHI_STRICT       the same at Tp = {}.                            *)
(*                                                                           *)
(* The statements MLREP_PW_RELATIONS, ML_REDUCED_TQ and MLREP_POINT_TWIST    *)
(* are theorems that FLT/ml_aut_repchi.ml brings. NEWP is an antecedent      *)
(* inside the statements, never a hypothesis. The hypotheses p divides N and *)
(* ~(p EXP 2 divides N) of the statements are not used by the proofs.        *)
(*                                                                           *)
(* How the proof goes. MLREP_CORE_STRICT (with the Hecke ring and            *)
(* the operators as variables, as in the core of FLT/ml_aut_repchi.ml):      *)
(* the points chi i of the family of MLREP_CORE_POINTS are jointly           *)
(* injective local homomorphisms of Tr into complete discrete valuation      *)
(* rings; each maps the kernel of pT into the maximal ideal                  *)
(* (MLREP_LOCAL_POINT_KERNEL), the base change of rho along it is            *)
(* residually absolutely irreducible (MLREP_POINT_BASE_CHANGE), and its      *)
(* traces at the Frobenius elements are the images of the twisted traces,    *)
(* hence the coefficients of the newform that NEWP gives at the point. So    *)
(* ML_ATP_SPLIT_STRICT of FLT/ml_p_split.ml applies, with the sets of        *)
(* the non-units as the maximal ideals of the rings of the points. The       *)
(* theorems on the Hecke ring follow by instantiation and forward rules.     *)
(* ========================================================================= *)

(* Loading. The needs lines with the reason for each; the lines marked
   "order" name a file of the closure of a later line. These files do not
   pin their numeral priorities: the order of the lines and the
   priorities set before them are such that a fresh load of this file reads
   every file of its closure under the priorities of a fresh load of the
   needs line that brings it (with the complex numbers last where that load
   has not met them). *)

let ml_aut_repchi_strict_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* the core of the representation: MLREP_C_POINTS, MLREP_C_TRACES,
   MLREP_C_DESCENT, MLREP_BASE, MLREP_RED,
   MLREP_POINT_BASE_CHANGE, the tactics of the core and the pieces of text
   of the statements *)
needs "FLT/ml_aut_repchi.ml";;
type_invention_error := false;;
(* ML_ATP_SPLIT_STRICT *)
needs "FLT/ml_p_split.ml";;
type_invention_error := true;;

let ml_aut_repchi_strict_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* A LOCAL POINT MAPS THE KERNEL OF THE RESIDUE MAP INTO THE MAXIMAL IDEAL.  *)
(* ========================================================================= *)

let MLREP_LOCAL_POINT_KERNEL = prove
 (`!(tr:E ring) (k:K ring) (pT:E->K) (a:P ring) j (x:E->P).
        residue_map (tr,k) pT /\ ring_homomorphism (tr,a) x /\
        local_ring a /\ maximal_ideal a j /\
        (!t. t IN ring_carrier tr /\ ring_unit a (x t) ==> ring_unit tr t)
        ==> IMAGE x (ring_kernel (tr,k) pT) SUBSET j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MP_TAC(ISPECL [`a:P ring`; `j:P->bool`]
    LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; ring_kernel] THEN
  X_GEN_TAC `t:E` THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`tr:E ring`; `a:P ring`; `x:E->P`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`tr:E ring`; `k:K ring`; `pT:E->K`; `t:E`]
    RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE CORE: STRICTLY ORDINARY AT p WHEN EVERY POINT IS NEW AT p.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* MLREP_CORE_STRICT (in the variables tt, hop, hco of the core): when every *)
(* point of the trace ring carries a normalized newform whose level is       *)
(* divisible by p exactly once, with the twisted traces as its coefficients, *)
(* EVERY representation over the trace ring with the twisted traces and      *)
(* cyclotomic determinant that reduces to rb is strictly ordinary at p:      *)
(* ML_ATP_SPLIT_STRICT at the family of the points of the trace ring, with   *)
(* the sets of the non-units as the maximal ideals J i.                      *)
(* ------------------------------------------------------------------------- *)

let MLREP_CORE_STRICT = prove
 (mlrep_ab (fun () ->
    "!" ^ mlrep_abinders () ^ " (pT:" ^ mlrep_e ^ "->K) " ^
    mlrep_fvars () ^ " (rho:(A->A)->" ^ mlrep_e ^ "^2^2). " ^
    mlrep_core_ring_hyps () ^ " /\\ (" ^ mlrep_tlh () ^ ") /\\ (" ^
    mlrep_fam () ^ ") /\\ " ^
    mlrep_newp true mlrep_pt ^ " /\\ " ^ mlrep_adic true ^ " /\\ " ^
    mlrep_resid ^ " /\\ " ^
    mlrep_traces true (mlrep_tr true) mlrep_wi "rho" ^ " /\\ " ^
    mlrep_detcyc true ^
    " ==> " ^ mlrep_atp true "galois_rep_strict_ordinary_at"),
  let ghr = mlrep_ab (fun () ->
    "group_homomorphism (" ^ mlrep_gq ^ ",general_linear_group " ^
    mlrep_tr true ^ ") (rho:(A->A)->" ^ mlrep_e ^ "^2^2)")
  and mats = mlrep_ab (fun () ->
    "!ga. ga IN group_carrier " ^ mlrep_gq ^ " ==> ring_matrix " ^
    mlrep_tr true ^ " ((rho:(A->A)->" ^ mlrep_e ^ "^2^2) ga)")
  and ker = mlrep_ab (fun () ->
    "ring_kernel (" ^ mlrep_tr true ^ ",(k:K ring)) (pT:" ^ mlrep_e ^
    "->K)")
  and maxm = list_mk_icomb "maximal_ideal" [mlrep_Aii; mlrep_M_v]
  and gqf = mlrep_parse ("(f:A->A) IN group_carrier " ^ mlrep_gq)
  and nl = mlrep_parse ("~(l divides " ^ mlrep_lv ^ ")")
  and fm_v = `fm:complex->complex`
  and io_v = mlrep_parse ("(io:complex->" ^ mlrep_pt ^ ")") in
  (* M = the set of the non-units of the ring of the point i *)
  let nonu = EQ_MP (UNDISCH (ISPECL [mlrep_Aii; mlrep_M_v]
                      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS)) (ASSUME maxm) in
  let jf = mk_abs(`i:num`,rand(concl nonu)) in
  MLREP_CORE_START_MORE_TAC
   ["tl1"; "tl2"; "tl3"; "tl4"; "fam"; "inj"; "newp"; "adic"; "res";
    "rtr"; "dc"] THEN
  MLREP_CORE_GENS_TAC THEN MLREP_CORE_FACTS_TAC THEN MLREP_CORE_RTL_TAC THEN
  SUBGOAL_THEN ghr (LABEL_TAC "ghr") THENL
   [USE_THEN "adic" MP_TAC THEN SIMP_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN mats (LABEL_TAC "mats") THENL
   [USE_THEN "ghr" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
   (ISPECL [`qb:A ring`; mlrep_tr_tm; ker; mlrep_Ai_v; jf; mlrep_chi_v;
            `nf:num`; mlrep_rho_v; `p:num`; `(sp:num->bool) UNION Q`]
     ML_ATP_SPLIT_STRICT)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[IN_UNION];
    MATCH_MP_TAC(ISPECL [mlrep_tr_tm; `k:K ring`; mlrep_pT_v]
      RESIDUE_MAP_IMP_LOCAL_RING) THEN
    USE_THEN "ptr" ACCEPT_TAC;
    MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN USE_THEN "ptr" ACCEPT_TAC;
    X_GEN_TAC `d:num` THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    USE_THEN "hpt" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  (* the point i of the family *)
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN MLREP_CORE_POINT_TAC THEN
  SUBST1_TAC(SYM nonu) THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; mlrep_tr_tm; mlrep_pT_v;
                 mlrep_Aii; mlrep_M_v; mlrep_chii; mlrep_rho_v;
                 `rb:(A->A)->K^2^2`] MLREP_POINT_BASE_CHANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [mlrep_tr_tm; `k:K ring`; mlrep_pT_v; mlrep_Aii; mlrep_M_v;
                 mlrep_chii] MLREP_LOCAL_POINT_KERNEL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the newform of the point *)
  USE_THEN "newp" (MP_TAC o SPECL [mlrep_Aii; mlrep_M_v; mlrep_chii]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mf:num` (X_CHOOSE_THEN fm_v
   (X_CHOOSE_THEN io_v (fun th -> let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (fst(chop_list 7 cs)) THEN
      LABEL_TAC "nio" (el 7 cs))))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY EXISTS_TAC [`mf:num`; fm_v; io_v] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  (* the traces at the point are the coefficients of the newform *)
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN gqf ASSUME_TAC THENL
   [MATCH_MP_TAC MLREP_FROBENIUS_IN_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `l:num`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mats" (ASSUME_TAC o C MATCH_MP (ASSUME gqf)) THEN
  ASM_SIMP_TAC[ISPECL [mlrep_tr_tm; mlrep_Aii; mlrep_chii]
                 RING_MATRIX_TRACE_MAP;
               ISPECL [mlrep_tr_tm; mlrep_Aii; mlrep_chii]
                 RING_MATRIX_DET_MAP] THEN
  USE_THEN "rtl" (MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM)]
  THEN
  SUBGOAL_THEN `~(l IN (sp:num->bool))` ASSUME_TAC THENL
   [UNDISCH_TAC `~(l IN (sp:num->bool) UNION Q)` THEN
    SIMP_TAC[IN_UNION; DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN nl ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "lsup" (MP_TAC o C MATCH_MP (CONJ (ASSUME `prime l`)
      (ASSUME (mlrep_parse ("l divides " ^ mlrep_lv))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "tl4" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  USE_THEN "tl2" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "nio" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  CONJ_TAC THENL
   [USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    USE_THEN "ging" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GS]]);;

(* ========================================================================= *)
(* THE THEOREMS ON THE PORT'S HECKE RING.                                    *)
(* ========================================================================= *)

let MLREP_C_STRICT = mlrep_c MLREP_CORE_STRICT;;

(* ------------------------------------------------------------------------- *)
(* MLREP_STRICT_ANY: the strict condition at p for EVERY representation over *)
(* the trace ring with the twisted traces and cyclotomic determinant that    *)
(* reduces to rb, from the statement ML_REDUCED_TQ (the hypotheses           *)
(* p divides N, ~(p EXP 2 divides N) of the statement are not used: the      *)
(* hypothesis on the points says what is needed).                            *)
(* ------------------------------------------------------------------------- *)

let mlrep_strict_any_text () =
  "!" ^ mlrep_binders true ^ ". " ^
  mlrep_setting true ^ " /\\ p divides N /\\ ~(p EXP 2 divides N) /\\ " ^
  mlrep_newp true mlrep_pt ^ " ==> " ^
  "!pT. " ^ mlrep_pt_hyps true ^ " ==> " ^
  "!rho:(A->A)->" ^ mlrep_e ^ "^2^2. " ^
  mlrep_adic true ^ " /\\ " ^ mlrep_resid ^ " /\\ " ^
  mlrep_traces true (mlrep_tr true) mlrep_wi "rho" ^ " /\\ " ^
  mlrep_detcyc true ^ " ==> " ^
  mlrep_atp true "galois_rep_strict_ordinary_at";;

let MLREP_STRICT_ANY =
  let stm = mlrep_parse (mlrep_strict_any_text ()) in
  let vars,body = strip_forall stm in
  let a2,r2 = dest_imp body in
  let pTv,r3 = dest_forall r2 in
  let a3,r4 = dest_imp r3 in
  let rv,r5 = dest_forall r4 in
  let a4 = lhand r5 in
  let c2 = CONJUNCTS (ASSUME a2) in
  let th_set = mlrep_conj (fst(chop_list 33 c2)) and newp = el 35 c2 in
  let th_pt = CONJUNCTS (ASSUME a3) in
  let th_red = MP (SPEC_ALL MLREP_RED) th_set in
  let d = mlrep_top(lhand(concl MLREP_C_DESCENT)) in
  let ringc = MP (SPEC_ALL MLREP_RING) th_set
  and ringtp =
    MP (SPEC_ALL (INST_TYPE [mlrep_pt_ty,`:P`] MLREP_RING_TP)) th_set in
  let cr = [th_set; ringc; ringtp; th_red] @ th_pt in
  let fam_ex = MP MLREP_C_POINTS (mlrep_conj cr)
  and tl_ex = MP MLREP_C_TRACES (mlrep_conj cr) in
  let th_tl = ASSUME (el 10 d) and th_fam = ASSUME (el 11 d) in
  let st = MP MLREP_C_STRICT (mlrep_conj
    (cr @ [th_tl; th_fam; newp] @ CONJUNCTS (ASSUME a4))) in
  let th = mlrep_choose tl_ex (mlrep_choose fam_ex st) in
  GENL vars (DISCH a2 (GEN pTv (DISCH a3
    (GEN rv (DISCH a4 th)))));;

(* ------------------------------------------------------------------------- *)
(* ML_REP_CHI_STRICT_GEN (an arbitrary Tp) and ML_REP_CHI_STRICT (Tp = {}):  *)
(* the representation of MLREP_BASE is strictly ordinary at p when           *)
(* every point is new at p (MLREP_STRICT_ANY; its determinant is             *)
(* cyclotomic).                                                              *)
(* ------------------------------------------------------------------------- *)

let ML_REP_CHI_STRICT_GEN =
  let stm = mlrep_parse (mlrep_chi_strict true) in
  let vars,body = strip_forall stm in
  let a2,r2 = dest_imp body in
  let pTv,r3 = dest_forall r2 in
  let a3 = lhand r3 in
  (* a2 = the setting (33 conjuncts), the clauses on cj (3), p divides N, *)
  (* ~(p EXP 2 divides N), NEWP                                           *)
  let c2 = CONJUNCTS (ASSUME a2) in
  let base =
    MP (SPEC pTv (MP (SPECL vars MLREP_BASE)
       (mlrep_conj (fst(chop_list 36 c2))))) (ASSUME a3) in
  let sany =
    MP (SPEC pTv (MP (SPECL (fst(chop_list 14 vars))
         MLREP_STRICT_ANY)
       (mlrep_conj (fst(chop_list 33 c2) @ snd(chop_list 36 c2)))))
     (ASSUME a3) in
  let rho,bb = dest_exists(concl base) in
  (* adic, residual, traces, unramified, det cyclotomic, unipotent, REL1, *)
  (* REL2                                                                 *)
  let bs = CONJUNCTS (ASSUME bb) in
  let st = MP (SPEC rho sany)
    (mlrep_conj [el 0 bs; el 1 bs; el 2 bs; el 4 bs]) in
  let body_th =
    mlrep_conj (fst(chop_list 5 bs) @ [st] @ snd(chop_list 5 bs)) in
  let ex = EXISTS (mk_exists(rho,concl body_th),rho) body_th in
  GENL vars (DISCH a2 (GEN pTv (DISCH a3 (CHOOSE (rho,base) ex))));;

(* ML_REP_CHI_STRICT: the case Tp = {} in the letters of the first version. *)
let ML_REP_CHI_STRICT =
  let th = ML_REP_CHI_STRICT_GEN in
  let vs = fst(strip_forall(concl th)) in
  let tp = el 6 vs in
  let th1 = SPECL (map (fun v -> if v = tp then `{}:num->bool` else v) vs)
                  th in
  let th2 = REWRITE_RULE[UNION_EMPTY; NOT_IN_EMPTY] th1 in
  GENL (filter (fun v -> not (v = tp)) vs) th2;;

the_interface := ml_aut_repchi_strict_saved_interface;;
type_invention_error := ml_aut_repchi_strict_saved_tie;;
