(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE CLAUSES OF ONE LEVEL OF A   *)
(* RUNG AT THE DATA OF THE CUT.                                              *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut_ring.ml: the corner                 *)
(* realization of a level N = N0 m^2 with the local Hecke algebra Th acting  *)
(* on Mo by eT, an image ring (Ti, sT, eI) of Th on Mo with a point piTi     *)
(* over O, a family bs with the skew block, THE CUT A of Mo with its image   *)
(* ring                                                                      *)
(*   J = the annihilator of A in Th, TA = quotient_ring Th J,                *)
(*   sA = ring_coset Th J, eA = coset_action eT,                             *)
(*   piA = ring_quotient_lift Th J (\a. piTi (sT a)).                        *)
(* The R = T theorems for a chain of levels ask, for every rung, clauses on  *)
(* the Hecke data                                                            *)
(* (a ring with a structure map, a residue map and a point; a module with a  *)
(* pairing) of its two levels. This file proves, for the data of the cut,    *)
(* those clauses of one level that do not speak of a Galois representation   *)
(* or of the maps of the rung. The letters of a level are, in the notation   *)
(* of FLT/ml_aut_rungln_tside.ml,                                            *)
(*   ThL := TA,   hTL := \c. sA (hT c),   pTL := pTA,   piTL := piA,         *)
(*   MoL := the group of A,   eTL := eA,   BL := \x y. bs N (e x) (e y),     *)
(* where pTA = ring_quotient_lift Th J pT is the residue map of TA (pT the   *)
(* residue map of Th).                                                       *)
(*                                                                           *)
(* ML_CUT_LEVEL: on the hypotheses of the cut with a point, the twenty       *)
(* clauses: TA with pTA is a local ring over O with residue field k,         *)
(* noetherian and complete, and finite free over O; pTA (sA a) = pT a; piA   *)
(* is a point of TA over O that reduces to pTA and whose kernel has an       *)
(* annihilator with nonzero image; A is a module over TA, finite free over   *)
(* O, with the pairing of bs linear in both arguments, self-adjoint for TA,  *)
(* nondegenerate and perfect; the part of A killed by the kernel of piA is   *)
(* not 0, and rank A <= rank (that part) * rank TA. The clauses are taken    *)
(* from the text of the rung of line type (mlrlnt_rung_text) at these        *)
(* letters, so that they are the clauses of the R = T theorems letter for    *)
(* letter.                                                                   *)
(*                                                                           *)
(* How the proof goes. The point of Th under piTi reduces to the residue map *)
(* of Th (MLCV_POINT_RESIDUE: a point of a local algebra over a local ring   *)
(* with the same residue field), and it kills J (ML_CUT_RING_POINT): so pT   *)
(* kills J and pTA exists. The clauses on the ring are those of an image     *)
(* ring (MLRLNT_IMAGE_RING_CLAUSES); TA is finite free as in the proof of    *)
(* ML_CUT_RANK; the clauses on the point are those of ML_CUT_RING_POINT and  *)
(* MLRLNT_POINT_REDUCTION; the clauses on the module are those of            *)
(* ML_CUT_PAIRING and ML_CUT_SPLIT restricted to A, with the action of O     *)
(* through TA in the place of the action through Th (MLRLNT_MODULE_CLAUSES); *)
(* the last two are ML_CUT_RING_POINT and ML_CUT_RANK_POINT.                 *)
(*                                                                           *)
(* The first section holds the general lemma.                                *)
(* The file pins its numeral priorities after its needs lines and            *)
(* restores the interface at its end.                                        *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_level_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_rank.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_rungln_tside.ml";;

let ml_aut_cut_level_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. A point of a local algebra reduces to its residue map: a is a ring     *)
(* with a residue map pa to k, l a ring with a residue map pl to the same    *)
(* field, h : l -> a with pa o h = pl, and pt : a -> l a ring homomorphism   *)
(* with pt o h = identity. Then pl o pt = pa. (An element u of the kernel of *)
(* pa is not a unit of a; were pt u a unit of l, the element                 *)
(* u - h (pt u) would be a unit of a that pt kills.)                         *)
(* ========================================================================= *)

let MLCV_POINT_RESIDUE = prove
 (`!(a:T ring) (l:L ring) (k:K ring) (h:L->T) (pa:T->K) (pl:L->K)
    (pt:T->L).
        residue_map (a,k) pa /\ residue_map (l,k) pl /\
        ring_homomorphism (l,a) h /\
        (!c. c IN ring_carrier l ==> pa (h c) = pl c) /\
        ring_homomorphism (a,l) pt /\
        (!c. c IN ring_carrier l ==> pt (h c) = c)
        ==> !t. t IN ring_carrier a ==> pl (pt t) = pa t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["ra",0; "rl",1; "hh",2; "tie",3; "pth",4; "sec",5]) THEN
  USE_THEN "ra" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [residue_map] th) in
    LABEL_TAC "pah" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (el 0 cs))
    THEN LABEL_TAC "kera" (el 1 cs)) THEN
  USE_THEN "rl" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [residue_map] th) in
    let es = CONJUNCTS(GEN_REWRITE_RULE I [ring_epimorphism] (el 0 cs)) in
    LABEL_TAC "plh" (el 0 es) THEN LABEL_TAC "plsur" (el 1 es) THEN
    LABEL_TAC "kerl" (el 1 cs)) THEN
  SUBGOAL_THEN
   `!u:T. u IN ring_carrier a /\ (pa:T->K) u = ring_0 k
          ==> (pl:L->K) ((pt:T->L) u) = ring_0 k`
  (LABEL_TAC "K") THENL
   [X_GEN_TAC `u:T` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uin") (LABEL_TAC "pu")) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "nz") THEN
    MLRK_USE ["pth"; "uin"] (fun ths -> LABEL_TAC "vin"
      (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
    MLRK_USE ["hh"; "vin"] (fun ths -> LABEL_TAC "hvin"
      (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
    MLRK_USE ["plh"; "vin"] (fun ths -> LABEL_TAC "plv"
      (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
    SUBGOAL_THEN `ring_unit (l:L ring) ((pt:T->L) u)` (LABEL_TAC "vu") THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "nz" MP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(pt:T->L) u IN ring_kernel (l,(k:K ring)) (pl:L->K)`
      MP_TAC THENL
       [USE_THEN "kerl" SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
        REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (a:T ring) (ring_sub a u ((h:L->T) ((pt:T->L) u)))`
    (LABEL_TAC "wu") THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sub a u ((h:L->T) ((pt:T->L) u)) IN
        ring_kernel (a,(k:K ring)) (pa:T->K)`
      MP_TAC THENL
       [USE_THEN "kera" SUBST1_TAC THEN
        ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB];
        ALL_TAC] THEN
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      MLRK_USE ["pah"; "uin"; "hvin"; "tie"; "vin"; "pu"] (fun ths ->
        REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (el 0 ths))
                      (CONJ (el 1 ths) (el 2 ths));
                    MATCH_MP (el 3 ths) (el 4 ths); el 5 ths]) THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MLRK_USE ["plv"] (fun ths ->
        SIMP_TAC[RING_SUB_EQ_0; RING_0; hd ths]) THEN
      DISCH_THEN(MP_TAC o SYM) THEN
      USE_THEN "nz" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    MLRK_USE ["pth"; "wu"] (fun ths -> MP_TAC
      (MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE (end_itlist CONJ ths))) THEN
    MLRK_USE ["pth"; "uin"; "hvin"; "sec"; "vin"] (fun ths ->
      REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (el 0 ths))
                    (CONJ (el 1 ths) (el 2 ths));
                  MATCH_MP (el 3 ths) (el 4 ths);
                  MATCH_MP RING_SUB_REFL (el 4 ths)]) THEN
    DISCH_TAC THEN
    USE_THEN "plh" (MP_TAC o MATCH_MP RING_KERNEL_0) THEN
    USE_THEN "kerl" SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `t:T` THEN DISCH_THEN(LABEL_TAC "tin") THEN
  MLRK_USE ["pah"; "tin"] (fun ths -> MP_TAC
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  USE_THEN "plsur" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:L` (CONJUNCTS_THEN2
   (LABEL_TAC "ceq") (LABEL_TAC "cin"))) THEN
  MLRK_USE ["hh"; "cin"] (fun ths -> LABEL_TAC "hcin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLRK_USE ["pth"; "tin"] (fun ths -> LABEL_TAC "ptin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLRK_USE ["plh"; "cin"] (fun ths -> LABEL_TAC "plc"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  USE_THEN "K" (MP_TAC o SPEC `ring_sub a t ((h:L->T) c)`) THEN
  MLRK_USE ["pah"; "pth"; "tin"; "hcin"; "tie"; "sec"; "cin"; "ceq"]
   (fun ths ->
    let sub f = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB f)
                  (CONJ (el 2 ths) (el 3 ths)) in
    REWRITE_TAC[sub (el 0 ths); sub (el 1 ths);
                MATCH_MP (el 4 ths) (el 6 ths);
                MATCH_MP (el 5 ths) (el 6 ths); el 7 ths]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MLRK_USE ["tin"; "hcin"] (fun ths ->
        ACCEPT_TAC(MATCH_MP RING_SUB (end_itlist CONJ ths)));
      USE_THEN "plc" (ACCEPT_TAC o MATCH_MP RING_SUB_REFL)];
    ALL_TAC] THEN
  MLRK_USE ["plh"; "ptin"; "cin"; "plc"] (fun ths ->
    let plpt = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 0 ths) (el 1 ths)) in
    REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (el 0 ths))
                  (CONJ (el 1 ths) (el 2 ths))] THEN
    SIMP_TAC[RING_SUB_EQ_0; plpt; el 3 ths]));;

(* ========================================================================= *)
(* 2. THE CLAUSES OF A LEVEL AT THE CUT. Texts of the letters: the residue   *)
(* map pT of Th, the residue map pTA of TA, the structure map of TA. The     *)
(* twenty clauses: the clauses 1 to 6, 14 to 24, 27 and 28 of the rung of    *)
(* line type (the clauses of its upper level that do not speak of the        *)
(* representation) at the letters of the cut, and the clause that ties pTA   *)
(* to pT.                                                                    *)
(* ========================================================================= *)

let mlcv_s_pt =
  "(hecke_local_residue O (gamma0_hecke_algebra N sp) k pl theta)";;
let mlcv_s_pta =
  "(ring_quotient_lift " ^ mlcm_s_th ^ " " ^ mlci_s_j ^ " " ^ mlcv_s_pt ^
  ")";;
let mlcv_s_hta = "(\\c. " ^ mlci_s_sa ^ " (" ^ mlcm_s_ht ^ " c))";;

let mlcv_level_clauses =
  let p = mlct_pparse in
  let ta = p mlci_s_ta and hta = p mlcv_s_hta and pta = p mlcv_s_pta
  and pia = p mlci_s_pa and ag = p mlci_s_ag and ea = p mlci_s_ea
  and bsl = p mlct_s_bl and ov = p "O:R ring" in
  let tyz = hd(snd(dest_type(type_of ta)))
  and tyx = hd(snd(dest_type(type_of ag)))
  and tyl = hd(snd(dest_type(type_of ov))) in
  let pick = map (fun i -> el i mlrlnt_rung_text)
                 ((0--5) @ (13--23) @ [26; 27]) in
  let body = inst [tyz,`:Z`; tyx,`:X`; tyl,`:L`] (list_mk_conj pick) in
  let fv = mlrsqt_var (frees body) in
  let at nm = mk_comb(fv nm,mlrlnt_jx) in
  let sub =
    [ta,at "ThL"; hta,at "hTL"; pta,at "pTL"; pia,at "piTL"; ag,at "MoL";
     ea,at "eTL"; bsl,at "BL"] in
  let cl = conjuncts(vsubst [ov,fv "l"] (subst sub body)) in
  let tie = p
   ("!x. x IN ring_carrier " ^ mlcm_s_th ^ " ==> " ^ mlcv_s_pta ^ " (" ^
    mlci_s_sa ^ " x) = " ^ mlcv_s_pt ^ " x") in
  map (fun c -> rand(concl(REDEPTH_CONV BETA_CONV c))) cl @ [tie];;

let mlcv_level_tm =
  list_mk_forall(mlct_pvars,
    mk_imp(list_mk_conj mlct_phyps,list_mk_conj mlcv_level_clauses));;
if not(length mlcv_level_clauses = 20 && frees mlcv_level_tm = [])
then failwith "mlcv: the shape of the statement" else ();;

(* The setting of the cut with a point: the facts of the image ring of the   *)
(* cut ("asub", "amod", "acar", "ri1" to "ri5", "amo", "kin"); TA is finite  *)
(* free over O ("taff"); the clauses of ML_CUT_RING_POINT ("j1", "jh", "js", *)
(* "jv", "ja", "jp", "jn"), of ML_CUT_RANK_POINT ("rkle"), of ML_CUT_PAIRING *)
(* ("bl1", "bl2", "sat") and of ML_CUT_SPLIT ("nda", "pfa", "afree"); the    *)
(* point of Th under piTi ("phom") and the residue map of Th as a            *)
(* homomorphism ("tph").                                                     *)
let mlcv_setup_tac : tactic =
  mlxp_corner_tac mlct_plabs THEN mlci_cut_facts_tac THEN mlci_ring_tac THEN
  mlci_kin_tac THEN mlck_ta_tac_1 THEN mlck_ta_tac_2 THEN
  MP_TAC(SPECL mlct_pvars ML_CUT_RING_POINT) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC;
    DISCH_THEN(MLCM_LABELS ["j1"; "jh"; "js"; "jv"; "ja"; "jp"; "jn"])] THEN
  MP_TAC(SPECL mlct_pvars ML_CUT_RANK_POINT) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "rkle" o CONJUNCT2)] THEN
  MP_TAC(SPECL mlct_vars ML_CUT_PAIRING) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC;
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "bl1" (el 0 cs) THEN LABEL_TAC "bl2" (el 1 cs) THEN
      LABEL_TAC "sat" (el 4 cs))] THEN
  MP_TAC(SPECL mlct_vars ML_CUT_SPLIT) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC;
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "nda" (el 13 cs) THEN LABEL_TAC "pfa" (el 14 cs) THEN
      LABEL_TAC "afree" (el 20 cs))] THEN
  MLCM_USE ["shom"; "pthom"] (fun ths -> LABEL_TAC "phom"
    (REWRITE_RULE[o_DEF]
      (MATCH_MP RING_HOMOMORPHISM_COMPOSE (end_itlist CONJ ths)))) THEN
  USE_THEN "tres" (fun th -> LABEL_TAC "tph"
    (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
      (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th))));;

(* The point of Th reduces to the residue map of Th ("pres"), so the residue *)
(* map kills J ("pkj") and factors through TA ("tie"); the clauses of the    *)
(* ring TA ("ir1" to "ir5", "tafb"); the point piA reduces to pTA ("c16").   *)
let mlcv_ring_tac : tactic =
  MLCM_CTX_TAC [mlcm_s_th; "O"; "k"; mlcm_s_ht; mlcv_s_pt; "pl"] (fun ts ->
    MLCM_USE ["phom"] (fun ths -> MP_TAC(BETA_RULE(ISPECL
      (ts @ [rand(concl(hd ths))]) MLCV_POINT_RESIDUE)))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "pres")] THEN
  MLCM_CTX_TAC
   ["!x. x IN " ^ mlci_s_j ^ " ==> " ^ mlcv_s_pt ^ " x = ring_0 k"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "pkj")) THENL
   [MLCM_CTX_TAC ["a IN ring_carrier " ^ mlcm_s_th] (fun us ->
      X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "aj") THEN
    USE_THEN "aj" (fun th -> LABEL_TAC "ain"
      (CONJUNCT1(REWRITE_RULE[module_annihilator; IN_ELIM_THM] th))) THEN
    MLCM_USE ["pres"; "ain"; "j1"; "aj"; "plhom"] (fun ths ->
      let pa = MATCH_MP (el 0 ths) (el 1 ths) in
      ACCEPT_TAC(TRANS (SYM pa)
        (TRANS (AP_TERM (rator(lhand(concl pa)))
                        (MATCH_MP (el 2 ths) (el 3 ths)))
               (MATCH_MP RING_HOMOMORPHISM_0 (el 4 ths)))));
    ALL_TAC] THEN
  MLCM_CTX_TAC [mlcm_s_th; "k"; mlci_s_j; mlcv_s_pt] (fun ts ->
    MP_TAC(ISPECL ts RING_QUOTIENT_LIFT)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "tie" o CONJUNCT2)] THEN
  MLCM_CTX_TAC
   ["O"; "k"; "pl"; mlcm_s_th; mlcm_s_ht; mlcv_s_pt; mlci_s_ta; mlci_s_sa;
    mlcv_s_pta] (fun ts -> MP_TAC(ISPECL ts MLRLNT_IMAGE_RING_CLAUSES)) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC;
    DISCH_THEN(MLCM_LABELS ["ir1"; "ir2"; "ir3"; "ir4"; "ir5"])] THEN
  USE_THEN "taff" (LABEL_TAC "tafb" o REWRITE_RULE[finite_free_module]) THEN
  MLCM_CTX_TAC
   ["!t. t IN ring_carrier " ^ mlcm_s_th ^ " ==> pl (" ^ mlci_s_pa ^ " (" ^
    mlci_s_sa ^ " t)) = " ^ mlcv_s_pt ^ " t"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "pres2")) THENL
   [MLCM_CTX_TAC ["a IN ring_carrier " ^ mlcm_s_th] (fun us ->
      X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "ain") THEN
    MLCM_USE ["jv"; "pres"; "ain"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (el 2 ths)) THEN
      ACCEPT_TAC(MATCH_MP (el 1 ths) (el 2 ths)));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   [mlcm_s_th; mlci_s_ta; mlci_s_sa; mlcv_s_pt; mlcv_s_pta; mlci_s_pa; "pl"]
   (fun ts -> MP_TAC(ISPECL ts MLRLNT_POINT_REDUCTION)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "c16")];;

(* A module homomorphism on Mo, given for every element of Mo (label lab),   *)
(* restricted to the group of A, at an element of A.                         *)
let mlcv_restr_tac (lab:string) (v:string) : tactic =
  MLCM_CTX_TAC [mlct_s_in v] (fun us -> X_GEN_TAC (rand(rator(hd us)))) THEN
  USE_THEN "acar" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "xa") THEN
  MLCM_CTX_TAC [mlct_s_a] (fun ss -> MLCM_USE [lab; "amo"; "xa"] (fun ths ->
    ACCEPT_TAC(REWRITE_RULE[FST; SND]
     (ISPEC (hd ss) (MATCH_MP MODULE_HOMOMORPHISM_FROM_SUBMODULE
       (MATCH_MP (el 0 ths) (MATCH_MP (el 1 ths) (el 2 ths))))))));;

(* The clauses of the module A over TA: the pairing of bs restricted to A in *)
(* the form of the antecedents of MLRLNT_MODULE_CLAUSES ("bl1A", "bl2A",     *)
(* "satA", "pfA"), its five conclusions for the action of O through TA       *)
(* ("m1" to "m5"), and the nondegeneracy on A ("ndA").                       *)
let mlcv_module_tac : tactic =
  MLCM_CTX_TAC
   ["O"; mlcm_s_th; mlci_s_ta; mlci_s_sa; mlcm_s_ht; mlci_s_ag; "eT";
    mlci_s_ea; mlct_s_bl] (fun ts ->
    let inst = BETA_RULE(ISPECL ts MLRLNT_MODULE_CLAUSES) in
    let cs = conjuncts(lhand(concl inst)) in
    let sub j lab tac =
      SUBGOAL_THEN (el j cs) (LABEL_TAC lab) THENL [tac; ALL_TAC] in
    sub 5 "bl1A" (mlcv_restr_tac "bl1" "x") THEN
    sub 6 "bl2A" (mlcv_restr_tac "bl2" "y") THEN
    sub 7 "satA"
     (USE_THEN "acar" (fun th -> REWRITE_TAC[th]) THEN
      MLCM_CTX_TAC
       ["a IN ring_carrier " ^ mlcm_s_th; mlct_s_in "x"; mlct_s_in "y"]
       (fun us -> MAP_EVERY (fun u -> X_GEN_TAC (rand(rator u))) us) THEN
      DISCH_THEN(MLCM_LABELS ["ain"; "xa"; "ya"]) THEN
      MLCM_USE ["sat"; "amo"; "ain"; "xa"; "ya"] (fun ths ->
        ACCEPT_TAC(MATCH_MP (el 0 ths) (CONJ (el 2 ths)
          (CONJ (MATCH_MP (el 1 ths) (el 3 ths))
                (MATCH_MP (el 1 ths) (el 4 ths))))))) THEN
    sub 8 "pfA"
     (USE_THEN "acar" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pfa" ACCEPT_TAC) THEN
    MP_TAC inst THEN
    ANTS_TAC THENL
     [MLCM_HYPS_TAC;
      DISCH_THEN(MLCM_LABELS ["m1"; "m2"; "m3"; "m4"; "m5"])]) THEN
  W(fun (_,w) -> SUBGOAL_THEN (el 15 (conjuncts w)) (LABEL_TAC "ndA")) THENL
   [USE_THEN "acar" (fun th ->
      REWRITE_TAC[th; CONJUNCT2 SUBGROUP_GENERATED]) THEN
    USE_THEN "nda" ACCEPT_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_LEVEL: the twenty clauses of a level of a rung at the data of the  *)
(* cut: the ring TA with its residue map pTA and its structure map, finite   *)
(* free over O; the point piA; the module A over TA with the pairing of bs;  *)
(* the part of the point and the rank inequality; pTA (sA a) = pT a.         *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_LEVEL = mlxp_prove
 (mlcv_level_tm,
  mlcv_setup_tac THEN mlcv_ring_tac THEN mlcv_module_tac THEN MLCM_HYPS_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_level_saved_interface;;
type_invention_error := ml_aut_cut_level_saved_tie;;
