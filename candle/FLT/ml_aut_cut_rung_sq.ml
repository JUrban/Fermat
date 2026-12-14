(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE INSERT RUNG AT THE DATA OF  *)
(* THE CUT (level N to N q^2 for a prime q that does not divide N).          *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut_level_rho.ml at two levels:         *)
(* the lower level N = N0 m^2 (m the product of the inserted set INs) and    *)
(* the upper level N q^2 with the inserted set q INSERT INs, q = qi kk a     *)
(* prime of sp that does not divide N; at each level the corner realization, *)
(* the cut A of the localized module Mo by the operator of the central       *)
(* element and its adjoint, the image ring TA = quotient_ring Th J of the    *)
(* local Hecke algebra Th on A (J the annihilator of A) with sA, pTA, the    *)
(* point piA, and a representation rT over Th with the six clauses of its    *)
(* datum (adic, residual, the traces and determinants at the Frobenius       *)
(* elements outside sp, unramified outside N p, cyclotomic determinant,      *)
(* unipotent at the primes that divide N once).                              *)
(*                                                                           *)
(* ML_CUT_RUNG_SQ: under the hypotheses of the two levels, the link of the   *)
(* two residual systems (the system of the upper level is 0 at q), equal     *)
(* values of the two points at the T_l, the strict clause at p over TA' and  *)
(* the frame of a chain of inserted primes, there are maps im, jm between    *)
(* the cuts and an element dl of TA with the 56 clauses of an insert rung of *)
(* the R = T theorem for levels that p divides once (the rank clause as an   *)
(* inequality), at the letters                                               *)
(*   ThI := TA, hTI := \c. sA (hT c), pTI := pTA, piTI := piA,               *)
(*   rT := \g. ring_matrix_map sA (rT g), FrI := fr, MoI := the group of A,  *)
(*   eTI := coset_action eT, BI := \x y. bs N (e x) (e y)                    *)
(* of both levels.                                                           *)
(*                                                                           *)
(* How the proof goes. It is a derivation by rules from the conjunction of   *)
(* the hypotheses, with the tools of FLT/ml_aut_rungsq_tside.ml. The         *)
(* clauses of the two levels are ML_CUT_LEVEL and ML_CUT_LEVEL_RHO. The maps *)
(* are those of MLRSQ_RUNG_MAPS_UP; they respect the cuts by                 *)
(* ML_CUT_COMM_SQ, and are linear for the actions through TA, TA'. The       *)
(* element tq of Th that acts as T_q and is the trace of rT at the Frobenius *)
(* elements at q comes from ML_T1_HECKE_AT_Q; dl is the                      *)
(* class of (q - 1) ((q + 1)^2 - tq^2), and jm o im = dl by the rung. The    *)
(* inequality (q - 1) ((piA (sA tq))^2 - (q + 1)^2) <> 0 is                  *)
(* ML_T1_HECKE_AT_Q_NE at the point of Th under piA. The image of the part   *)
(* of the lower point is the part of the upper point by the rung (both parts *)
(* have rank 2 and lie in the cuts). The traces of the two points agree by   *)
(* MLRSQT_TRACES_EQ.                                                         *)
(*                                                                           *)
(* The first section holds two general lemmas.                               *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_rung_sq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_level_rho.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_cut_comm_sq.ml";;
(* MG_ES0_OF_G1_LEVEL: the Galois representations at the points of the Hecke *)
(* algebras, on which ML_T1_HECKE_AT_Q rests.                                *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;

let ml_aut_cut_rung_sq_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* A linear map u between modules G, G1 of two rings a, a1 over l that maps  *)
(* a subgroup sa of G into a subgroup sa1 of G1 is linear between the        *)
(* subgroups, also for the actions through images f, f1 of the rings that    *)
(* act on the subgroups as a, a1 do.                                         *)

let MLCG_RUNG_HOM_CUT = prove
 (`!(l:L ring) (a:T ring) (h:L->T) (f:T->U) (G:M group) (s:T->M->M)
    (s':U->M->M) (sa:M->bool) (a1:T1 ring) (h1:L->T1) (f1:T1->U1)
    (G1:M1 group) (t:T1->M1->M1) (t':U1->M1->M1) (sa1:M1->bool) (u:M->M1).
        ring_homomorphism (l,a) h /\ ring_homomorphism (l,a1) h1 /\
        (!x y. x IN ring_carrier a /\
               y IN group_carrier (subgroup_generated G sa)
               ==> s' (f x) y = s x y) /\
        (!x y. x IN ring_carrier a1 /\
               y IN group_carrier (subgroup_generated G1 sa1)
               ==> t' (f1 x) y = t x y) /\
        group_carrier (subgroup_generated G sa) = sa /\
        (!x. x IN sa ==> u x IN sa1) /\
        module_homomorphism l
         ((G,(\c x. s (h c) x)),(G1,(\c x. t (h1 c) x))) u
        ==> module_homomorphism l
             ((subgroup_generated G sa,(\c x. s' (f (h c)) x)),
              (subgroup_generated G1 sa1,(\c x. t' (f1 (h1 c)) x))) u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["hh",0; "hh1",1; "tie",2; "tie1",3; "car",4; "into",5; "uh",6]) THEN
  MATCH_MP_TAC(ISPECL
   [`l:L ring`; `a:T ring`; `h:L->T`; `f:T->U`;
    `subgroup_generated (G:M group) sa`; `s:T->M->M`; `s':U->M->M`;
    `a1:T1 ring`; `h1:L->T1`; `f1:T1->U1`;
    `subgroup_generated (G1:M1 group) sa1`; `t:T1->M1->M1`;
    `t':U1->M1->M1`; `u:M->M1`] MLRLNT_RUNG_HOM) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "hh" ACCEPT_TAC; USE_THEN "hh1" ACCEPT_TAC;
    USE_THEN "tie" ACCEPT_TAC; USE_THEN "tie1" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `(subgroup_generated (G:M group) sa,
      (\c x. (s:T->M->M) ((h:L->T) c) x))`;
    `((G1:M1 group),(\c x. (t:T1->M1->M1) ((h1:L->T1) c) x))`;
    `sa1:M1->bool`; `u:M->M1`] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:L ring`; `((G:M group),(\c x. (s:T->M->M) ((h:L->T) c) x))`;
      `((G1:M1 group),(\c x. (t:T1->M1->M1) ((h1:L->T1) c) x))`;
      `sa:M->bool`; `u:M->M1`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "uh" ACCEPT_TAC;
    USE_THEN "car" SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "into" ACCEPT_TAC]);;

(* The part of a module G killed by the kernel of a point: for a point pt of *)
(* an image b (by f) of a ring a that acts on G as a does, and for the point *)
(* pt o f of a, the two parts have the same rank over l, each with the       *)
(* action of l through its ring.                                             *)

let MLCG_PART_DIMENSION = prove
 (`!(l:L ring) (a:T ring) (b:U ring) (f:T->U) (h:L->T) (pt:U->L)
    (G:M group) (s:T->M->M) (s':U->M->M).
        ring_epimorphism (a,b) f /\ ring_homomorphism (l,a) h /\
        module a (G,s) /\
        (!x y. x IN ring_carrier a /\ y IN group_carrier G
               ==> s' (f x) y = s x y)
        ==> module_dimension l
             (subgroup_generated G
               {x | x IN group_carrier G /\
                    (!z. z IN ring_kernel (a,l) (\x. pt (f x))
                         ==> s z x = group_id G)},
              (\c x. s (h c) x)) =
            module_dimension l
             (subgroup_generated G
               {x | x IN group_carrier G /\
                    (!z. z IN ring_kernel (b,l) pt ==> s' z x = group_id G)},
              (\c x. s' (f (h c)) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["epi",0; "hh",1; "md",2; "tie",3]) THEN
  MP_TAC(ISPECL
   [`a:T ring`; `b:U ring`; `l:L ring`; `f:T->U`; `pt:U->L`; `G:M group`;
    `s:T->M->M`; `s':U->M->M`] MLRLNT_EIGENSPACE_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "epi" ACCEPT_TAC; USE_THEN "tie" ACCEPT_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `module l (G:M group,(\c x. (s:T->M->M) ((h:L->T) c) x))`
  (LABEL_TAC "ml") THENL
   [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `a:T ring` THEN
    CONJ_TAC THENL [USE_THEN "hh" ACCEPT_TAC; USE_THEN "md" ACCEPT_TAC];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MLCI_MODULE_DIMENSION_SCALAR_CONG THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN
    CONJ_TAC THENL [USE_THEN "ml" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:L ring`; `a:T ring`; `h:L->T`; `G:M group`;
      `\c x. (s:T->M->M) ((h:L->T) c) x`; `s:T->M->M`;
      `ring_kernel ((a:T ring),(l:L ring)) (\x. (pt:U->L) ((f:T->U) x))`]
     MLPR_KERNEL_PART_SUBMODULE)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "hh" ACCEPT_TAC; USE_THEN "ml" ACCEPT_TAC;
        USE_THEN "md" ACCEPT_TAC; REPEAT STRIP_TAC THEN REFL_TAC;
        REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`c:L`; `x:M`] THEN BETA_TAC THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "tie" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "hh" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN th)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]]]);;

(* ========================================================================= *)
(* 2. THE STATEMENT. The letters of the cut of one level, as terms in the 29 *)
(* variables of ML_CUT_LEVEL_RHO; the upper level: the level N * qi kk EXP 2 *)
(* and the set qi kk INSERT INs in the place of N and INs, a prime on the    *)
(* letters that depend on the level (LT and N0 stay).                        *)
(* ========================================================================= *)

let mlcg_p = mlct_pparse;;
let mlcg_fv = mlrsqt_var mlcw_vars;;
let mlcg_th = mlcg_p mlcm_s_th and mlcg_ht = mlcg_p mlcm_s_ht
and mlcg_pt = mlcg_p mlcv_s_pt and mlcg_mo = mlcg_p mlcm_s_mo
and mlcg_ta = mlcg_p mlci_s_ta and mlcg_sa = mlcg_p mlci_s_sa
and mlcg_pta = mlcg_p mlcv_s_pta and mlcg_hta = mlcg_p mlcv_s_hta
and mlcg_pia = mlcg_p mlci_s_pa and mlcg_ag = mlcg_p mlci_s_ag
and mlcg_ea = mlcg_p mlci_s_ea and mlcg_bsl = mlcg_p mlct_s_bl
and mlcg_acut = mlcg_p mlct_s_a;;

(* The representation over TA: the matrices of rT pushed along sA.           *)
let mlcg_ra =
  let gv = mk_var("sg",`:A->A`) in
  mk_abs(gv,list_mk_icomb "ring_matrix_map" [mlcg_sa; mk_comb(mlcw_rt,gv)]);;

(* The types of the elements of TA and of A.                                 *)
let mlcg_tyz = hd(snd(dest_type(type_of mlcg_ta)))
and mlcg_tyx = hd(snd(dest_type(type_of mlcg_ag)));;

(* The index kk of the chain (the quotations write ix for it), the rung      *)
(* prime qi kk, the passage to the upper level.                              *)
let mlcg_kk = mlrsqt_kk;;
let mlcg_at_kk = vsubst [mlcg_kk,`ix:num`];;
let mlcg_qk = mlcg_at_kk `(qi:num->num) ix`;;
let mlcg_prime (v:term) = let n,ty = dest_var v in mk_var(n ^ "'",ty);;
let mlcg_lev_vars =
  map mlcg_fv ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik";
               "e"; "Ti"; "sT"; "eI"; "piTi"] @ [mlcw_rt];;
let mlcg_up : term -> term =
  vsubst ([mlcg_at_kk `(N:num) * (qi:num->num) ix EXP 2`,mlcg_fv "N";
           mlcg_at_kk `(qi:num->num) ix INSERT (INs:num->bool)`,
           mlcg_fv "INs"] @
          map (fun v -> mlcg_prime v,v) mlcg_lev_vars);;

(* The traces and determinants of rT at the Frobenius elements outside sp:   *)
(* the third clause of the conclusion of ML_T1_RHO_STRICT, at its letters    *)
(* k := qb, kf := k, rbar := r, lam := p. With it the hypotheses on one      *)
(* level are 61: the 60 of ML_CUT_LEVEL_RHO and this clause after the        *)
(* second clause of the datum.                                               *)
let mlcg_trace_hyp =
  let vs = fst(strip_forall(concl ML_T1_RHO)) in
  let rt0,cb = dest_exists(rand(snd(strip_forall(concl ML_T1_RHO_STRICT)))) in
  let fv0 = mlrsqt_var vs in
  let ety nm = hd(snd(dest_type(type_of(fv0 nm)))) in
  let tyin = [`:A`,ety "k"; `:R`,ety "O"; `:K`,ety "kf"] in
  let fv nm = inst tyin (fv0 nm) in
  let cls = conjuncts(inst tyin cb) in
  if length cls <> 9 then failwith "mlcg: the conclusion of ML_T1_RHO_STRICT"
  else
    vsubst [mlcw_qb,fv "k"; `O:R ring`,fv "O"; `k:K ring`,fv "kf";
            mlcw_r,fv "rbar"; `p:num`,fv "lam"; mlcw_rt,inst tyin rt0]
           (el 2 cls);;

let mlcg_hyps1 =
  fst(chop_list 55 mlcw_hyps) @ [mlcg_trace_hyp] @
  snd(chop_list 55 mlcw_hyps);;
if not(length mlcg_hyps1 = 61 &&
       subtract (freesl mlcg_hyps1) mlcw_vars = [])
then failwith "mlcg: the hypotheses of one level" else ();;

(* The 56 clauses: the text of an insert rung of the R = T theorems          *)
(* (mlrsqt_rung_text of FLT/ml_aut_rungsq_tside.ml) at the letters of        *)
(* the cut at both levels, the redexes of the lambda letters reduced; clause *)
(* 11 is the strict clause at p over TA', and the rank clause 27 is the      *)
(* inequality. The witnesses im, jm, dl stand for imI kk, jmI kk, dlI kk.    *)
let mlcg_beta (t:term) = rand(concl(REDEPTH_CONV BETA_CONV t));;
let mlcg_lev_terms =
  [mlcg_ta; mlcg_hta; mlcg_pta; mlcg_ra; mlcw_fr; mlcg_pia; mlcg_ag;
   mlcg_ea; mlcg_bsl];;
let mlcg_strict_at (upf:term->term) =
  list_mk_icomb "galois_rep_strict_ordinary_at"
   [`(subfield_generated (qb:A ring) {},qb)`; `I:A->A`; upf mlcg_ta;
    list_mk_icomb "ring_kernel"
      [mk_pair(upf mlcg_ta,`k:K ring`); upf mlcg_pta];
    upf mlcg_ra; `p:num`];;

let mlcg_sq_wit,mlcg_sq_clauses =
  let body =
    inst [mlcg_tyz,`:T`; mlcg_tyx,`:X`; `:R`,`:L`] mlrsqt_rung_text in
  let fv = mlrsqt_var (frees body) in
  let suc = mk_comb(`SUC`,mlcg_kk) in
  let at nm ix = mk_comb(fv nm,ix) in
  let sub = flat (map2 (fun nm tm ->
      [mlcg_up tm,at nm mlcg_kk; tm,at nm suc])
    ["ThI"; "hTI"; "pTI"; "rT"; "FrI"; "piTI"; "MoI"; "eTI"; "BI"]
    mlcg_lev_terms) in
  let ws = map (fun (nm,v) ->
      let t = at nm mlcg_kk in mk_var(v,type_of t),t)
    ["imI","im"; "jmI","jm"; "dlI","dl"] in
  let ov = vsubst [`O:R ring`,fv "l"] in
  let cls = map (fun c -> mlcg_beta(ov(subst (sub @ ws) c)))
                (conjuncts body) in
  if length cls <> 56 then failwith "mlcg: the 56 clauses" else
  let rk = el 26 cls in
  map fst ws,
  map (fun i ->
    if i = 10 then mlcg_strict_at mlcg_up
    else if i = 26 then mk_binop `(<=):num->num->bool` (lhs rk) (rhs rk)
    else el i cls) (0--55);;

(* The link of the two residual systems: the antecedents 17 to 28 (counted   *)
(* from 0) of the rung MLRSQ_RUNG_MAPS_UP at q := qi kk. The equal           *)
(* values of the two points at the T_l.                                      *)
let mlcg_sq_link =
  let vs,b = strip_forall(concl MLRSQ_RUNG_MAPS_UP) in
  let ety nm = hd(snd(dest_type(type_of(mlrsqt_var vs nm)))) in
  let tyin = [`:R`,ety "O"; `:K`,ety "k"] in
  let q = inst tyin (mlrsqt_var vs "q") in
  let a = map (vsubst [mlcg_qk,q]) (conjuncts(lhand(inst tyin b))) in
  if length a <> 67 then failwith "mlcg: the antecedents of the rung"
  else map (fun i -> el i a) (17--28);;
let mlcg_compat =
  let v = mlcg_p
   ("piTi (sT (hecke_local_projection O (gamma0_hecke_algebra N sp) k " ^
    "pl theta (heckerest N (hecke l1 2))))") in
  mk_forall(`l1:num`,mk_imp(`prime l1 /\ ~(l1 IN (sp:num->bool))`,
    mk_eq(mlcg_up v,v)));;

(* A list of terms without repetitions up to alpha (the first stays).        *)
let mlcg_setify (l:term list) =
  rev(itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc)
             (rev l) []);;

(* The statement: for all the letters, the hypotheses (the                   *)
(* setting; the 61 of the lower level; the same at the upper level; the      *)
(* link; the equal values of the points; the strict clause over TA'; the     *)
(* frame of a chain of inserted primes) ==> there are im, jm, dl with the    *)
(* 56 clauses.                                                               *)
let mlcg_sq_vars,mlcg_sq_hyps,mlcg_sq_tm =
  let hyps = mlcg_setify
   ([`qbar_setting (qb:A ring)`; `(p:num) IN sp`] @ mlcg_hyps1 @
    map mlcg_up mlcg_hyps1 @ mlcg_sq_link @
    [mlcg_compat; mlcg_strict_at mlcg_up] @ mlrsqt_frame_strict) in
  let body = mk_imp(list_mk_conj hyps,
    list_mk_exists(mlcg_sq_wit,list_mk_conj mlcg_sq_clauses)) in
  let rest = sort (fun v w -> compare (fst(dest_var v)) (fst(dest_var w)) < 0)
                  (subtract (frees body) mlcw_vars) in
  let vars = mlcw_vars @ rest in
  let tm = list_mk_forall(vars,body) in
  if frees tm <> [] || length hyps <> 126 || length vars <> 50
  then failwith "mlcg: the shape of the statement"
  else vars,hyps,tm;;

(* ========================================================================= *)
(* 3. THE DERIVATION, from the conjunction of the hypotheses: every cited    *)
(* theorem is specialized at the letters and its antecedents are found, up   *)
(* to alpha, among the hypotheses and the facts derived so far (the tools of *)
(* FLT/ml_aut_rungsq_tside.ml and FLT/ml_aut_rungln_tside.ml).               *)
(* ========================================================================= *)

(* A theorem |- !vs. a ==> c at the terms f v for its variables v (f = I:    *)
(* the lower level; f = mlcg_up: the upper level), the antecedent from the   *)
(* pool.                                                                     *)
let mlcg_at (f:term->term) (pool:thm list) (th:thm) =
  mlrsqt_mp pool (SPECL (map f (fst(strip_forall(concl th)))) th);;

(* |- !s. P s ==> Q s where Q s speaks of the matrices r s mapped by the     *)
(* composite \x. pt (f x), for the triples (pt,f,r): the same with the       *)
(* matrices mapped by f and then by pt.                                      *)
let mlcg_split_maps (trs:(term*term*term) list) (th:thm) =
  mlrlnt_under th (fun s _ ths ->
    SUBS (map (fun (pt,f,r) ->
      SYM(ISPECL [pt; f; mk_comb(r,s)] MLRLNT_MATRIX_MAP_MAP)) trs) ths);;

(* Which of the derived clauses differ from the terms asked for.             *)
let mlcg_report (clauses:term list) (ths:thm list) =
  print_string ("@@MLCG clauses: " ^ string_of_int ((length clauses)) ^ " asked, " ^ string_of_int ((length ths)) ^ " derived@@\n");
  let m = min (length clauses) (length ths) in
  do_list (fun i ->
    if not(aconv (el i clauses) (concl(el i ths))) then
      print_string ("@@MLCG clause " ^ string_of_int ((i + 1)) ^ " differs@@\n"))
    (0--(m - 1));;

(* The setting: the clauses of qbar_setting, the facts on the coefficient    *)
(* ring, a place over the rung prime, the frame of the upper level.          *)
let mlcg_sq_setting (pool0:thm list) =
  let ov = mlrsqt_var mlcg_sq_vars in
  let use = mlrsqt_use mlcg_sq_vars in
  let qk = mlcg_qk in
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting]
    (mlrsqt_from_pool pool0 `qbar_setting (qb:A ring)`)) in
  let coeff = CONJUNCTS(use pool0 ["l",ov "O"; "k",ov "k"; "pl",ov "pl"]
                MLRSQT_COEFF_FACTS) in
  let place = MP
    (SPEC qk (mlrsqt_from_pool pool0 (last mlrsqt_frame_strict)))
    (mlrsqt_from_pool pool0 (mk_comb(`prime`,qk))) in
  let d1 = use pool0
    ["N",ov "N"; "Smin",ov "Smin"; "qi",ov "qi"; "ix",mlcg_kk; "ni",ov "ni"]
    MLRSQT_FRAME_UP_PRIMES
  and d2 = use pool0 ["N",ov "N"; "Smin",ov "Smin"; "p",ov "p"; "q",qk]
    MLRSQT_FRAME_UP_ONCE in
  [place; d1; d2] @ coeff @ qbs @ pool0;;

(* The theorems of one level at both levels: the twenty clauses of           *)
(* ML_CUT_LEVEL, the six of ML_CUT_LEVEL_RHO, the eight of ML_CUT_RING, the  *)
(* seven of ML_CUT_RING_POINT, the clauses of ML_T1_RING and the three of    *)
(* ML_T1_CORNER_RANK_LN.                                                     *)
let mlcg_sq_levels (pool0:thm list) =
  let all f =
    CONJUNCTS(mlcg_at f pool0 ML_CUT_LEVEL),
    CONJUNCTS(mlcg_at f pool0 ML_CUT_LEVEL_RHO),
    CONJUNCTS(mlcg_at f pool0 ML_CUT_RING),
    CONJUNCTS(mlcg_at f pool0 ML_CUT_RING_POINT),
    CONJUNCTS(mlcg_at f pool0 ML_T1_RING),
    CONJUNCTS(mlcg_at f pool0 ML_T1_CORNER_RANK_LN) in
  all I,all mlcg_up;;

(* The facts of one level (f the passage to it; pool0 the hypotheses; the    *)
(* six lists of mlcg_sq_levels): sA as a homomorphism and its values; the    *)
(* points \x. piA (sA x) and \x. piTi (sT x) of Th; the part of the point    *)
(* in Mo for Th equals the part for Ti (eig), is not 0 (nz) and has rank 2   *)
(* (d2); the part in A is the part in Mo for Th (pf); the kernel of the      *)
(* residue map is an ideal (kid) that the point under piA maps into the      *)
(* kernel of pl (pk); rT is adic, a homomorphism. Then the letters.          *)
let mlcg_sq_level (f:term->term) (pool0:thm list) (lv,rh,rg,rp,t1,rk) =
  let ov = mlrsqt_var mlcg_sq_vars in
  let use = mlrsqt_use mlcg_sq_vars
  and useb = mlrsqt_use_beta mlcg_sq_vars in
  let pick t = mlrsqt_from_pool pool0 (f t) in
  let oo = ov "O" and k = ov "k" and pl = ov "pl" in
  let th = f mlcg_th and ht = f mlcg_ht and pt = f mlcg_pt
  and mo = f mlcg_mo and sa = f mlcg_sa and pia = f mlcg_pia in
  let ti = f (mlcg_fv "Ti") and st = f (mlcg_fv "sT")
  and ei = f (mlcg_fv "eI") and piti = f (mlcg_fv "piTi")
  and et = f (mlcg_fv "eT") in
  let sth = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (el 4 rg) in
  let sain = MATCH_MP MLRLN_HOM_IN sth in
  let comp_a = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ sth (el 6 lv))) in
  let comp_t = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE
      (CONJ (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
              (pick (hd mlcl_img)))
            (pick (hd mlcl_pti)))) in
  let eig = use pool0
    ["a",th; "b",ti; "l",oo; "f",st; "pt",piti; "G",mo; "s",et; "s'",ei]
    MLRLNT_EIGENSPACE_EQ in
  let nz = SUBS [SYM eig] (el 0 rk) in
  let dim = use (el 1 t1 :: pool0)
    ["l",oo; "a",th; "b",ti; "f",st; "h",ht; "pt",piti; "G",mo; "s",et;
     "s'",ei] MLCG_PART_DIMENSION in
  let d2 = TRANS dim (el 2 rk) in
  let pf = TRANS (el 5 rp) (SYM eig) in
  let kid = MATCH_MP MLRSQT_KERNEL_IDEAL (el 0 t1) in
  let red = mlrlnt_under sain (fun t ha sat ->
    TRANS (MP (SPEC (rand(rator(concl sat))) (el 8 lv)) sat)
          (MP (SPEC t (el 19 lv)) ha)) in
  let pk = useb (comp_a :: red :: pool0)
    ["a",th; "l",oo; "k",k; "rs",pt; "pl",pl; "pt",rand(concl comp_a)]
    MLRSQT_POINT_KERNEL in
  let adic = pick (el 53 mlcw_hyps) in
  let homt = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM adic in
  (sth,sain,comp_a,comp_t,eig,nz,d2,pf,kid,pk,adic,homt),
  (th,ht,pt,mo,sa,pia);;

(* The clauses 1 to 27 (the upper level) and 28 to 47 (the lower level).     *)
(* pool = the pool of mlcg_sq_setting.                                       *)
let mlcg_sq_two_levels (pool:thm list) (lvl,rhl,_,_,_,_) (lvu,rhu,_,_,_,_) =
  let ov = mlrsqt_var mlcg_sq_vars in
  let use = mlrsqt_use mlcg_sq_vars in
  let up = mlcg_up and kkv = mlcg_kk in
  let chain = ["qb",ov "qb"; "p",ov "p"; "Smin",ov "Smin"; "ni",ov "ni";
               "qi",ov "qi"] in
  let c8 = use (el 2 rhu :: pool)
    (["a",up mlcg_ta; "rT",up mlcg_ra; "N",up (ov "N"); "ix",kkv] @ chain)
    MLT1B_UNRAMIFIED_FORM
  and c35 = use (el 2 rhl :: pool)
    (["a",mlcg_ta; "rT",mlcg_ra; "N",ov "N"; "ix",mk_comb(`SUC`,kkv)] @
     chain) MLT1B_UNRAMIFIED_FORM
  and c12 = use (el 4 rhu :: pool)
    ["qb",ov "qb"; "a",up mlcg_ta; "rT",up mlcg_ra; "N",up (ov "N");
     "p",ov "p"; "Smin",ov "Smin"] MLT1B_UNIPOTENT_FORM in
  let strict = mlrsqt_from_pool pool (mlcg_strict_at up)
  and frsub = mlrsqt_from_pool pool (el 58 mlcw_hyps) in
  let seg l i j = map (fun n -> el n l) (i--j) in
  seg lvu 0 5 @ [el 0 rhu; c8; el 1 rhu; el 3 rhu; strict; c12] @
  seg lvu 6 16 @ [frsub; el 5 rhu] @ seg lvu 17 18,
  seg lvl 0 5 @ [el 0 rhl; c35; el 1 rhl] @ seg lvl 6 16;;

(* The rung, first part. The element tq of Th at the rung prime (it acts as  *)
(* T_q and is the trace of rT at the Frobenius elements at q); the trace of  *)
(* the point of TA at these elements is piA (sA tq); the inequality; the     *)
(* element dl = sA of (q - 1) ((q + 1)^2 - tq^2), and the clauses 48, 52,    *)
(* 53, 54. rths = the eleven clauses of the maps of the rung.                *)
let mlcg_sq_rung1 (pool:thm list) (rths:thm list)
                  ((lvl,_,rgl,rpl,t1l,_),lof,lot) =
  let ov = mlrsqt_var mlcg_sq_vars in
  let use = mlrsqt_use mlcg_sq_vars
  and useb = mlrsqt_use_beta mlcg_sq_vars in
  let qk = mlcg_qk and oo = ov "O" in
  let (_,sain,comp_a,comp_t,_,nz,_,_,_,_,_,homt) = lof
  and (th,ht,_,mo,sa,pia) = lot in
  let unr = mlrsqt_mp pool
    (SPEC qk (mlrsqt_from_pool pool (el 55 mlcw_hyps))) in
  let haq = mlrsqt_mp (unr :: pool)
    (mlrsqt_spec mlcg_sq_vars ["qb",ov "qb"; "q",qk] ML_T1_HECKE_AT_Q) in
  let tq0,tqb = dest_exists(concl haq) in
  let tq = mk_var("tq",type_of tq0) in
  let tqths = CONJUNCTS(ASSUME(vsubst [tq,tq0] tqb)) in
  let tq1 = el 0 tqths and tq2 = el 1 tqths and tq3 = el 2 tqths in
  let trf = mlcg_split_maps [pia,sa,ov "rT"]
    (useb ([comp_a; homt; tq3] @ pool)
      ["qb",ov "qb"; "a",th; "l",oo; "pt",rand(concl comp_a); "r1",ov "rT";
       "q",qk; "v",mk_comb(ov "Vq",qk); "m",mk_comb(ov "M",qk); "tq",tq]
      MLRSQT_TRACE_AT_FROBENIUS) in
  let ne = SUBS [SYM(MP (SPEC tq (el 3 rpl)) tq1)]
    (useb ([comp_t; nz; tq1; tq2] @ pool)
      ["q",qk; "tq",tq; "piT",rand(concl comp_t)] ML_T1_HECKE_AT_Q_NE) in
  let dlin = use ([el 1 t1l; tq1] @ pool)
    ["l",oo; "a",th; "hs",ht; "q",qk; "tq",tq] MLRSQT_DELTA_IN_CARRIER in
  let dlx = rand(rator(concl dlin)) in
  let dlt = mk_comb(sa,dlx) in
  let cls = map (vsubst [dlt,el 2 mlcg_sq_wit]) mlcg_sq_clauses in
  let cl i = el (i - 1) cls in
  let c48 = mlrsqt_at_frobenius trf ne (cl 48) in
  let c52 = MP (SPEC dlx sain) dlin in
  let inl = REWRITE_RULE[SUBSET]
    (ISPECL [mo; mlcg_acut] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) in
  let c5 = MP (SPEC tq (el 5 rths)) (CONJ tq1 tq2) in
  let c53 = mlrlnt_under inl (fun x hx xm ->
    TRANS (MP (SPEC x c5) xm)
          (SYM(MP (SPECL [dlx; x] (el 6 rgl)) (CONJ dlin hx)))) in
  let pd = useb ([el 1 t1l; comp_a; el 7 lvl; tq1] @ pool)
    ["l",oo; "a",th; "hs",ht; "pt",rand(concl comp_a); "q",qk; "tq",tq]
    MLRSQT_POINT_DELTA in
  let c54 = mlrsqt_at_frobenius trf pd (cl 54) in
  (tq,haq,dlt),cls,(c48,c52,c53,c54),inl;;

(* The rung, second part: the maps respect the cuts (ML_CUT_COMM_SQ), so     *)
(* they are linear between them (49, 50) and adjoint (51); the image of the  *)
(* part of the lower point (55); the equal traces (56). cl = the clauses by  *)
(* their numbers; inl = the elements of A lie in Mo.                         *)
let mlcg_sq_rung2 (pool:thm list) (rths:thm list) (im,jm) (cl:int->term)
                  (inl:thm) ((_,_,rgl,rpl,t1l,_),lof,lot)
                  ((_,_,rgu,rpu,t1u,_),hif,hit) =
  let ov = mlrsqt_var mlcg_sq_vars in
  let use = mlrsqt_use mlcg_sq_vars
  and useb = mlrsqt_use_beta mlcg_sq_vars in
  let qk = mlcg_qk and oo = ov "O" and up = mlcg_up in
  let (_,_,comp_a,comp_t,_,_,d2l,pfl,kidl,pkl,adicl,_) = lof
  and (_,_,comp_au,comp_tu,_,_,d2u,pfu,kidu,pku,adicu,_) = hif in
  let (th,ht,_,mo,sa,pia) = lot and (th',ht',_,mo',sa',pia') = hit in
  let lo7 = (th,ht,sa,mo,ov "eT",mlcg_ea,mlcg_acut)
  and hi7 = (th',ht',sa',mo',ov "eT'",up mlcg_ea,up mlcg_acut) in
  let comm = CONJUNCTS(use
    ([el 0 rths; el 1 rths; el 9 rths; el 10 rths] @ pool)
    ["q",qk; "im",im; "jm",jm] ML_CUT_COMM_SQ) in
  let names (a,h,f,gr,s,s',sb) (a1,h1,f1,gr1,t,t',sb1) u =
    ["l",oo; "a",a; "h",h; "f",f; "G",gr; "s",s; "s'",s'; "sa",sb;
     "a1",a1; "h1",h1; "f1",f1; "G1",gr1; "t",t; "t'",t'; "sa1",sb1;
     "u",u] in
  let c49 = use
    ([el 1 t1l; el 1 t1u; el 6 rgl; el 6 rgu; el 2 rgl; el 3 comm;
      el 0 rths] @ pool) (names lo7 hi7 im) MLCG_RUNG_HOM_CUT
  and c50 = use
    ([el 1 t1u; el 1 t1l; el 6 rgu; el 6 rgl; el 2 rgu; el 4 comm;
      el 1 rths] @ pool) (names hi7 lo7 jm) MLCG_RUNG_HOM_CUT in
  let inu = REWRITE_RULE[SUBSET]
    (ISPECL [mo'; up mlcg_acut] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) in
  let c51 =
    let y,b1 = dest_forall (cl 51) in
    let x,b2 = dest_forall b1 in
    let y' = genvar(type_of y) and x' = genvar(type_of x) in
    let ha = ASSUME(vsubst [y',y; x',x] (lhand b2)) in
    GENL [y'; x'] (DISCH (concl ha) (MP (SPECL [y'; x'] (el 2 comm))
      (CONJ (MP (SPEC y' inu) (CONJUNCT1 ha))
            (MP (SPEC x' inl) (CONJUNCT2 ha))))) in
  let le = EQ_MP (SYM(MK_COMB(AP_TERM `(<=):num->num->bool` d2u,d2l)))
                 (SPEC `2` LE_REFL) in
  let i8 = mlrsqt_mp ([comp_t; comp_tu; le] @ pool)
    (BETA_RULE(SPECL [rand(concl comp_t); rand(concl comp_tu)]
                     (el 8 rths))) in
  let c55 = TRANS (AP_TERM (list_mk_icomb "IMAGE" [im]) pfl)
                  (TRANS i8 (SYM pfu)) in
  let ttl = mlrsqt_compat_ttl (mlrsqt_from_pool pool mlcg_compat)
              (ov "N") (up (ov "N")) (ov "sp") in
  let ttl_in n t1 pv =
    let car = mlrsqt_mp pool (SPECL [n; ov "sp"; pv] MLT1_TTL_CARRIER) in
    MP (SPEC (rand(rator(concl car))) (MATCH_MP MLRLN_HOM_IN (el 6 t1)))
       car in
  let ttla =
    let pv = genvar `:num` in
    let ha = ASSUME(mk_conj(mk_comb(`prime`,pv),
      mk_neg(mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,pv),ov "sp")))) in
    let il = ttl_in (ov "N") t1l pv and iu = ttl_in (up (ov "N")) t1u pv in
    let jl = MP (SPEC (rand(rator(concl il))) (el 3 rpl)) il
    and ju = MP (SPEC (rand(rator(concl iu))) (el 3 rpu)) iu in
    GEN pv (DISCH (concl ha)
      (TRANS ju (TRANS (MP (SPEC pv ttl) ha) (SYM jl)))) in
  let lam_of th0 =
    let vs,bod = strip_forall(concl th0) in
    mk_abs(hd vs,rand(lhand(rand bod))) in
  let c56 = mlcg_split_maps [pia',sa',ov "rT'"; pia,sa,ov "rT"]
    (useb ([kidl; kidu; pkl; pku; ttla; comp_a; comp_au; adicl; adicu] @ pool)
      ["qb",ov "qb"; "a1",th'; "j1",rand(concl kidu); "a2",th;
       "j2",rand(concl kidl); "l",oo; "jl",rand(concl pkl);
       "pt1",rand(concl comp_au); "pt2",rand(concl comp_a);
       "r1",ov "rT'"; "r2",ov "rT"; "sx",ov "sp";
       "t1",lam_of (mlrsqt_from_pool pool (up mlcg_trace_hyp));
       "t2",lam_of (mlrsqt_from_pool pool mlcg_trace_hyp)]
      MLRSQT_TRACES_EQ) in
  c49,c50,c51,c55,c56;;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_RUNG_SQ: the insert rung at the data of the cut. For all the       *)
(* letters: the hypotheses of the two levels, the link,                      *)
(* the equal values of the points, the strict clause over TA' and the frame  *)
(* ==> there are im, jm, dl with the 56 clauses of the rung.                 *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_RUNG_SQ =
  let vars = mlcg_sq_vars in
  let hyp_tm = list_mk_conj mlcg_sq_hyps in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let pool = mlcg_sq_setting pool0 in
  let lo,hi = mlcg_sq_levels pool0 in
  let lof,lot = mlcg_sq_level I pool0 lo
  and hif,hit = mlcg_sq_level mlcg_up pool0 hi in
  let upper,lower = mlcg_sq_two_levels pool lo hi in
  (* the maps of the rung *)
  let maps = mlrsqt_use vars pool ["q",mlcg_qk] MLRSQ_RUNG_MAPS_UP in
  let ims,rbody = strip_exists(concl maps) in
  let im = el 0 ims and jm = el 1 ims in
  let rths = CONJUNCTS(ASSUME rbody) in
  (* the clauses of the rung *)
  let (tq,haq,dlt),cls,(c48,c52,c53,c54),inl =
    mlcg_sq_rung1 pool rths (lo,lof,lot) in
  let c49,c50,c51,c55,c56 =
    mlcg_sq_rung2 pool rths (im,jm) (fun i -> el (i - 1) cls) inl
                  (lo,lof,lot) (hi,hif,hit) in
  (* the assembly *)
  let all_ths =
    upper @ lower @ [c48; c49; c50; c51; c52; c53; c54; c55; c56] in
  let cbody = list_mk_conj cls in
  let all = end_itlist CONJ all_ths in
  if not(aconv (concl all) cbody) then
    (mlcg_report cls all_ths; failwith "ML_CUT_RUNG_SQ: the clauses") else
  let e3 = mk_exists(el 2 mlcg_sq_wit,list_mk_conj mlcg_sq_clauses) in
  let e2 = mk_exists(jm,e3) in
  let e1 = mk_exists(im,e2) in
  let th1 = EXISTS (e1,im) (EXISTS (e2,jm) (EXISTS (e3,dlt)
              (EQ_MP (ALPHA (concl all) cbody) all))) in
  let th2 = CHOOSE (jm,ASSUME(mk_exists(jm,rbody))) th1 in
  let th3 = CHOOSE (im,maps) th2 in
  let th4 = CHOOSE (tq,haq) th3 in
  let th5 = GENL vars (DISCH hyp_tm th4) in
  if hyp th5 = [] && aconv (concl th5) mlcg_sq_tm then th5
  else failwith "ML_CUT_RUNG_SQ: the statement";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_rung_sq_saved_interface;;
type_invention_error := ml_aut_cut_rung_sq_saved_tie;;
