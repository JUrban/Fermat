(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE LINE RUNG AT THE DATA OF    *)
(* THE CUT (level N to N q at a prime q = tl jx that does not divide N).     *)
(*                                                                           *)
(* The two levels carry the setting of FLT/ml_aut_cut_level_rho.ml: the      *)
(* local Hecke algebra Th of the level N with its representation rT, the cut *)
(* A in the localized classes Mo (the stable image of Xs o X for the         *)
(* inserted set INs, the same at both levels), the quotient TA of Th that    *)
(* acts faithfully on A, with its residue map pTA, its point piA and the     *)
(* representation sA o rT; the same with a prime at the level N q, where q   *)
(* joins the set LT of the primes of line type.                              *)
(*                                                                           *)
(* ML_CUT_RUNG_LN: the sixty clauses of a rung of line type of the R = T     *)
(* theorems (the text of FLT/ml_aut_rungln_tside.ml) hold at these           *)
(* data: the clauses of the two levels, an element al of the coefficient     *)
(* ring over zl jx that is a root of X^2 - (trace of Frobenius at q) X + q,  *)
(* with al^2 not 1; maps io : A -> A' and jo : A' -> A, linear and adjoint   *)
(* for the pairings of bs; jo o io is the action of an element dl of TA      *)
(* whose value at the point generates the ideal of al^2 - 1; io maps the     *)
(* part of the lower point onto the part of the upper point; the two points  *)
(* have the same traces.                                                     *)
(*                                                                           *)
(* The element tq of Th that acts as T_q and is the trace of rT at the       *)
(* Frobenius elements at q is that of ML_T1_HECKE_AT_Q.                      *)
(* The element a of Th over zl jx with a a + q = tq a on Mo comes from       *)
(* the line of the upper representation at q (its residual representation is *)
(* that of the lower level) by MLRLNT_RESIDUAL_ROOT and MLRLNT_HECKE_ROOT;   *)
(* the maps are those of MLRLN_RUNG_MAPS_UP for a; they respect the cuts by  *)
(* ML_CUT_COMM_LN (FLT/ml_aut_cut_comm_ln.ml). The derivation is by          *)
(* rules from the conjunction of the hypotheses, with the tools of           *)
(* FLT/ml_aut_rungsq_tside.ml, FLT/ml_aut_rungln_tside.ml and                *)
(* FLT/ml_aut_cut_rung_sq.ml.                                                *)
(*                                                                           *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_rung_ln_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_rung_sq.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_cut_comm_ln.ml";;
(* MG_ES0_OF_G1_LEVEL: the Galois representations at the points of the Hecke *)
(* algebras, on which ML_T1_HECKE_AT_Q rests.                                *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;

let ml_aut_cut_rung_ln_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE STATEMENT. The letters of the cut of one level are those of        *)
(* FLT/ml_aut_cut_rung_sq.ml; the upper level: the level N * tl jx, the      *)
(* set tl jx INSERT LT and the number N0 * tl jx in the place of N, LT and   *)
(* N0, a prime on the letters that depend on the level (INs stays).          *)
(* ========================================================================= *)

(* The index jx of the chain (the quotations write ix for it), the rung      *)
(* prime tl jx, the passage to the upper level.                              *)
let mlch_jx = mlrlnt_jx;;
let mlch_at_jx = vsubst [mlch_jx,`ix:num`];;
let mlch_tj = mlch_at_jx `(tl:num->num) ix`;;
let mlch_up : term -> term =
  vsubst ([mlch_at_jx `(N:num) * (tl:num->num) ix`,mlcg_fv "N";
           mlch_at_jx `(tl:num->num) ix INSERT (LT:num->bool)`,mlcg_fv "LT";
           mlch_at_jx `(N0:num) * (tl:num->num) ix`,mlcg_fv "N0"] @
          map (fun v -> mlcg_prime v,v) mlcg_lev_vars);;

(* The 60 clauses: the text of a line rung of the R = T theorems             *)
(* (mlrlnt_rung_text of FLT/ml_aut_rungln_tside.ml) at the letters of        *)
(* the cut at both levels, the redexes of the lambda letters reduced; clause *)
(* 11 is the strict clause at p over TA'. The witnesses io, jo, dl, al stand *)
(* for ioL jx, joL jx, dlL jx, alL jx.                                       *)
let mlch_wit,mlch_clauses =
  let cls0 = map (inst [mlcg_tyz,`:Z`; mlcg_tyx,`:X`; `:R`,`:L`])
                 mlrlnt_rung_text in
  let fv = mlrsqt_var (freesl cls0) in
  let suc = mk_comb(`SUC`,mlch_jx) in
  let at nm ix = mk_comb(fv nm,ix) in
  let sub = flat (map2 (fun nm tm ->
      [mlch_up tm,at nm mlch_jx; tm,at nm suc])
    ["ThL"; "hTL"; "pTL"; "rL"; "FrL"; "piTL"; "MoL"; "eTL"; "BL"]
    mlcg_lev_terms) in
  let ws = map (fun (nm,v) ->
      let t = at nm mlch_jx in mk_var(v,type_of t),t)
    ["ioL","io"; "joL","jo"; "dlL","dl"; "alL","al"] in
  let ov = vsubst [`O:R ring`,fv "l"] in
  let cls = map (fun c -> mlcg_beta(ov(subst (sub @ ws) c))) cls0 in
  if length cls <> 60 then failwith "mlch: the 60 clauses" else
  map fst ws,
  map (fun i -> if i = 10 then mlcg_strict_at mlch_up else el i cls) (0--59);;

(* The link of the two residual systems: the antecedents 17 to 26 (counted   *)
(* from 0) of the rung MLRLN_RUNG_MAPS_UP at q := tl jx. The equal values of *)
(* the two points at the T_l; the value of the upper system at tl jx; the    *)
(* frame of a chain of primes of line type.                                  *)
let mlch_link =
  let vs,b = strip_forall(concl MLRLN_RUNG_MAPS_UP) in
  let ety nm = hd(snd(dest_type(type_of(mlrsqt_var vs nm)))) in
  let tyin = [`:R`,ety "O"; `:K`,ety "k"] in
  let q = inst tyin (mlrsqt_var vs "q") in
  let a = map (vsubst [mlch_tj,q]) (conjuncts(lhand(inst tyin b))) in
  if length a <> 70 then failwith "mlch: the antecedents of the rung"
  else map (fun i -> el i a) (17--26);;
let mlch_compat =
  let v = mlcg_p
   ("piTi (sT (hecke_local_projection O (gamma0_hecke_algebra N sp) k " ^
    "pl theta (heckerest N (hecke l1 2))))") in
  mk_forall(`l1:num`,mk_imp(`prime l1 /\ ~(l1 IN (sp:num->bool))`,
    mk_eq(mlch_up v,v)));;
let mlch_zl =
  mlch_at_jx
   `(thetabar':num+int->K) (INL ((tl:num->num) ix)) = (zl:num->K) ix`;;
let mlch_frame =
  filter (fun c -> not(c = `~((p:num) divides N)`)) mlrlnt_frame;;

(* The statement: for all the letters, the hypotheses (the                   *)
(* setting; the 61 of the lower level; the same at the upper level; the      *)
(* link; the equal values of the points; the value at tl jx; the strict      *)
(* clause and the lines over TA'; the frame) ==> there are io, jo, dl, al    *)
(* with the 60 clauses.                                                      *)
let mlch_vars,mlch_hyps,mlch_tm =
  let hyps = mlcg_setify
   ([`qbar_setting (qb:A ring)`; `(p:num) IN sp`] @ mlcg_hyps1 @
    map mlch_up mlcg_hyps1 @ mlch_link @
    [mlch_compat; mlch_zl; mlcg_strict_at mlch_up; el 12 mlch_clauses] @
    mlch_frame) in
  let body = mk_imp(list_mk_conj hyps,
    list_mk_exists(mlch_wit,list_mk_conj mlch_clauses)) in
  let rest = sort (fun v w -> compare (fst(dest_var v)) (fst(dest_var w)) < 0)
                  (subtract (frees body) mlcw_vars) in
  let vars = mlcw_vars @ rest in
  let tm = list_mk_forall(vars,body) in
  if frees tm <> [] || length hyps <> 125 || length vars <> 53
  then failwith "mlch: the shape of the statement"
  else vars,hyps,tm;;

(* ========================================================================= *)
(* 2. THE TWO LEVELS, from the conjunction of the hypotheses: every cited    *)
(* theorem is specialized at the letters and its antecedents are found, up   *)
(* to alpha, among the hypotheses and the facts derived so far.              *)
(* ========================================================================= *)

(* The setting: the clauses of qbar_setting, the facts on the coefficient    *)
(* ring, a place over the rung prime, the frame of the upper level, and      *)
(* tl jx IN tl jx INSERT LT.                                                 *)
let mlch_setting (pool0:thm list) =
  let ov = mlrsqt_var mlch_vars in
  let use = mlrsqt_use mlch_vars in
  let tj = mlch_tj in
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting]
    (mlrsqt_from_pool pool0 `qbar_setting (qb:A ring)`)) in
  let coeff = CONJUNCTS(use pool0 ["l",ov "O"; "k",ov "k"; "pl",ov "pl"]
                MLRSQT_COEFF_FACTS) in
  let place = MP
    (SPEC tj (mlrsqt_from_pool pool0 (last mlch_frame)))
    (mlrsqt_from_pool pool0 (mk_comb(`prime`,tj))) in
  let d1 = use pool0 ["jx",mlch_jx] MLRLNT_FRAME_UP_PRIMES
  and d2 = use pool0 ["t",tj] MLRLNT_FRAME_UP_ONCE in
  let lin = EQT_ELIM(REWRITE_CONV[IN_INSERT]
    (list_mk_icomb "IN" [tj; mlch_up (ov "LT")])) in
  [place; d1; d2; lin] @ coeff @ qbs @ pool0;;

(* The theorems of one level at both levels: the clauses of ML_CUT_LEVEL,    *)
(* ML_CUT_LEVEL_RHO, ML_CUT_RING, ML_CUT_RING_POINT, ML_T1_RING and          *)
(* ML_T1_CORNER_RANK_LN.                                                     *)
let mlch_levels (pool0:thm list) =
  let all f =
    CONJUNCTS(mlcg_at f pool0 ML_CUT_LEVEL),
    CONJUNCTS(mlcg_at f pool0 ML_CUT_LEVEL_RHO),
    CONJUNCTS(mlcg_at f pool0 ML_CUT_RING),
    CONJUNCTS(mlcg_at f pool0 ML_CUT_RING_POINT),
    CONJUNCTS(mlcg_at f pool0 ML_T1_RING),
    CONJUNCTS(mlcg_at f pool0 ML_T1_CORNER_RANK_LN) in
  all I,all mlch_up;;

(* The clauses 1 to 28 (the upper level) and 29 to 48 (the lower level).     *)
(* pool = the pool of mlch_setting.                                          *)
let mlch_two_levels (pool:thm list) (lvl,rhl,_,_,_,_) (lvu,rhu,_,_,_,_) =
  let ov = mlrsqt_var mlch_vars in
  let use = mlrsqt_use mlch_vars in
  let up = mlch_up and jx = mlch_jx in
  let c8 = use (el 2 rhu :: pool)
    ["a",up mlcg_ta; "rT",up mlcg_ra; "N",up (ov "N"); "ix",jx]
    MLRLNT_UNRAMIFIED_FORM
  and c36 = use (el 2 rhl :: pool)
    ["a",mlcg_ta; "rT",mlcg_ra; "ix",mk_comb(`SUC`,jx)]
    MLRLNT_UNRAMIFIED_FORM
  and c12 = use (el 4 rhu :: pool)
    ["a",up mlcg_ta; "rT",up mlcg_ra; "N",up (ov "N")]
    MLT1B_UNIPOTENT_FORM in
  let strict = mlrsqt_from_pool pool (mlcg_strict_at up)
  and line = mlrsqt_from_pool pool (el 12 mlch_clauses)
  and frsub = mlrsqt_from_pool pool (el 58 mlcw_hyps) in
  let seg l i j = map (fun n -> el n l) (i--j) in
  seg lvu 0 5 @ [el 0 rhu; c8; el 1 rhu; el 3 rhu; strict; c12; line] @
  seg lvu 6 16 @ [frsub; el 5 rhu] @ seg lvu 17 18,
  seg lvl 0 5 @ [el 0 rhl; c36; el 1 rhl] @ seg lvl 6 16;;

(* ========================================================================= *)
(* 3. THE RUNG. pool = the pool of mlch_setting; a level is given by its six *)
(* lists of mlch_levels and the facts and letters of mlcg_sq_level.          *)
(* ========================================================================= *)

(* The element tq of Th at the rung prime (it acts as T_q and is the trace   *)
(* of rT at the Frobenius elements at q). The line of the residual           *)
(* representation at q: the upper representation over TA' has a line at q    *)
(* over zl jx, and pTA' carries it to the residual representation of the     *)
(* upper cut, which is that of rT; so zl jx lies in k and is a root of       *)
(* X^2 - (pT tq) X + q (the element z of TA' is discharged).                 *)
let mlch_hecke (pool:thm list) ((_,_,_,_,t1l,_),lof,lot)
               (lvu,rhu,_,_,_,_) =
  let ov = mlrsqt_var mlch_vars in
  let use = mlrsqt_use mlch_vars and useb = mlrsqt_use_beta mlch_vars in
  let tj = mlch_tj and jx = mlch_jx and up = mlch_up in
  let k = ov "k" and qb = ov "qb" in
  let (_,_,_,_,_,_,_,_,_,_,_,homt) = lof and (th,_,pt,_,_,_) = lot in
  let unr = mlrsqt_mp pool
    (SPEC tj (mlrsqt_from_pool pool (el 55 mlcw_hyps))) in
  let haq = mlrsqt_mp (unr :: pool)
    (mlrsqt_spec mlch_vars ["qb",qb; "q",tj] ML_T1_HECKE_AT_Q) in
  let tq0,tqb = dest_exists(concl haq) in
  let tq = mk_var("tq",type_of tq0) in
  let tqths = CONJUNCTS(ASSUME(vsubst [tq,tq0] tqb)) in
  let ljx = MP (SPEC jx (mlrsqt_from_pool pool (el 12 mlch_clauses)))
    (CONJ (SPEC jx LE_REFL) (mlrsqt_from_pool pool (hd mlch_frame))) in
  let z,zb = dest_exists(concl ljx) in
  let zths = CONJUNCTS(ASSUME zb) in
  let ptah = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
    (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] (el 0 lvu))) in
  let rhom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (el 0 rhu) in
  let line = SUBS [el 1 zths] (BETA_RULE(mlrsqt_mp
    [ptah; rhom; el 0 zths; el 2 zths]
    (ISPECL [`subfield_generated (qb:A ring) {}`; qb; `I:A->A`;
             up mlcg_ta; k; up mlcg_pta; up mlcg_ra; tj; z]
            ML_GALOIS_REP_LINE_AT_BASE_CHANGE))) in
  let zin = CHOOSE (z,ljx) (SUBS [el 1 zths]
    (MP (SPEC z (MATCH_MP MLRLN_HOM_IN ptah)) (el 0 zths))) in
  let roots = use pool ["qb",qb; "p",ov "p"] MLRLNT_ROOTS_OF_UNITY in
  let req = mlrlnt_under (mlrsqt_from_pool pool (el 54 mlcg_hyps1))
    (fun g hg e -> TRANS e (SYM(MP (SPEC g (el 1 rhu)) hg))) in
  let root_eq = CHOOSE (z,ljx)
    (useb ([roots; req; line; zin; homt] @ t1l @ tqths @ pool)
      ["qb",qb; "k",k; "a",th; "pa",pt; "rT",ov "rT";
       "r",el 3 (snd(strip_comb(concl line))); "p",ov "p"; "t",tj;
       "z0",rand(concl line); "v",mk_comb(ov "Vq",tj);
       "m",mk_comb(ov "M",tj); "tq",tq] MLRLNT_RESIDUAL_ROOT) in
  (tq,haq,tqths),(zin,root_eq);;

(* The element a of Th over zl jx with a a + q = tq a on Mo                  *)
(* (MLRLNT_HECKE_ROOT: zl jx is a simple root, because zl jx is the value of *)
(* the upper system at q and its square is not q). Result: a, the theorem    *)
(* that there is such an element, its three clauses, the residue of a as the *)
(* value of the upper system at q; then zl jx is not 0 and its square is not *)
(* q.                                                                        *)
let mlch_root (pool:thm list) (tq,tqths) (zin,root_eq)
              ((_,_,_,_,t1l,_),_,lot) =
  let ov = mlrsqt_var mlch_vars in
  let use = mlrsqt_use mlch_vars in
  let tj = mlch_tj and up = mlch_up and oo = ov "O" in
  let (th,ht,pt,mo,_,_) = lot in
  let lin = mlrsqt_from_pool pool (list_mk_icomb "IN" [tj; up (ov "LT")]) in
  let ltc = CONJUNCTS(MP
    (SPEC tj (mlrsqt_from_pool pool (up (el 22 mlcg_hyps1)))) lin) in
  let zl = mlrsqt_from_pool pool mlch_zl in
  let nsq = SUBS [zl]
    (MP (el 4 ltc) (mlrsqt_from_pool pool (el 2 mlch_frame)))
  and nz = SUBS [zl] (el 3 ltc) in
  let bas = mlrsqt_from_pool pool (el 24 mlcg_hyps1) in
  let fg =
    let c = mk_var("c",hd(snd(dest_type(type_of oo)))) in
    let fgt = list_mk_icomb "finitely_generated_module"
      [oo; mk_pair(mo,mk_abs(c,mk_comb(ov "eT",mk_comb(ht,c))))] in
    MP (prove(mk_imp(concl bas,fgt),
        REWRITE_TAC[ETA_AX] THEN
        MESON_TAC[MODULE_BASIS_IMP_FINITELY_GENERATED])) bas in
  let ntriv = REWRITE_RULE[GSYM trivial_group] (el 8 t1l) in
  let rt = use ([fg; ntriv; root_eq; nsq; zin] @ t1l @ tqths @ pool)
    ["l",oo; "k",ov "k"; "pl",ov "pl"; "a",th; "pa",pt; "h",ht; "G",mo;
     "s",ov "eT"; "t",tj; "z0",rand(rator(concl zin)); "tq",tq]
    MLRLNT_HECKE_ROOT in
  let x0,xb = dest_exists(concl rt) in
  let av = mk_var("a",type_of x0) in
  let xths = CONJUNCTS(ASSUME(vsubst [av,x0] xb)) in
  (av,rt,xths,TRANS (el 1 xths) (SYM zl)),(nz,nsq);;

(* The clauses 49 to 52: al = piA (sA a) lies in O over zl jx, is a root of  *)
(* X^2 - (the trace at the Frobenius elements at q) X + q, and al^2 is not   *)
(* 1. Also: the quadratic relation at the point (quadp) and A inside Mo      *)
(* (inl).                                                                    *)
let mlch_alpha (pool:thm list) (tq,tqths) (av,xths)
               ((lvl,_,rgl,rpl,_,_),lof,lot) =
  let ov = mlrsqt_var mlch_vars in
  let use = mlrsqt_use mlch_vars and useb = mlrsqt_use_beta mlch_vars in
  let tj = mlch_tj and oo = ov "O" in
  let (_,sain,comp_a,comp_t,_,nz,_,_,_,_,_,homt) = lof
  and (th,_,_,mo,sa,pia) = lot in
  let ain = el 0 xths and tq1 = el 0 tqths in
  let alt = mk_comb(pia,mk_comb(sa,av)) in
  let hin = MATCH_MP MLRLN_HOM_IN comp_a in
  let c49 = BETA_RULE(MP (SPEC av hin) ain)
  and tin = BETA_RULE(MP (SPEC tq hin) tq1) in
  let red = mlrlnt_under sain (fun t ha sat ->
    TRANS (MP (SPEC (rand(rator(concl sat))) (el 8 lvl)) sat)
          (MP (SPEC t (el 19 lvl)) ha)) in
  let c50 = TRANS (MP (SPEC av red) ain) (el 1 xths) in
  let inl = REWRITE_RULE[SUBSET]
    (ISPECL [mo; mlcg_acut] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) in
  let quada = mlrlnt_under inl (fun y _ ym -> MP (SPEC y (el 2 xths)) ym) in
  let quadp = use
    ([el 4 rgl; el 6 lvl; el 1 rgl; el 5 rgl; ain; tq1; quada] @ pool)
    ["a",th; "b",mlcg_ta; "l",oo; "f",sa; "pt",pia; "G",mlcg_ag;
     "s",ov "eT"; "x",av; "tq",tq; "q",tj] MLRLNT_POINT_QUADRATIC in
  let nin = ISPECL [oo; tj] RING_OF_NUM in
  let spec4 = ISPECL [oo; alt; rand(rator(concl tin)); rand(rator(concl nin))]
  and four = [c49; tin; nin; quadp] in
  let q51 = MP (spec4 MLRLNT_QUAD_ROOT_FORM) (end_itlist CONJ four) in
  let trf = mlcg_split_maps [pia,sa,ov "rT"]
    (useb ([comp_a; homt; el 2 tqths] @ pool)
      ["qb",ov "qb"; "a",th; "l",oo; "pt",rand(concl comp_a); "r1",ov "rT";
       "q",tj; "v",mk_comb(ov "Vq",tj); "m",mk_comb(ov "M",tj); "tq",tq]
      MLRSQT_TRACE_AT_FROBENIUS) in
  let c51 = mlrsqt_at_frobenius trf q51
    (vsubst [alt,el 3 mlch_wit] (el 50 mlch_clauses)) in
  let ne = SUBS [SYM(MP (SPEC tq (el 3 rpl)) tq1)]
    (useb ([comp_t; nz; tq1; el 1 tqths] @ pool)
      ["q",tj; "tq",tq; "piT",rand(concl comp_t)] ML_T1_HECKE_AT_Q_NE) in
  let c52 = MP (spec4 MLRLNT_ALPHA_NE) (end_itlist CONJ (four @ [ne])) in
  alt,[c49; c50; c51; c52],quadp,inl;;

(* The clauses 53 to 58. The maps respect the cuts (ML_CUT_COMM_LN), so they *)
(* are linear between them (53, 54) and adjoint (55); dl = sA of the element *)
(* a tq a - a (q + 1) - ((q + 1) a - tq) of Th (56); jo o io is its action   *)
(* (57); the ideal of its value at the point (58: al and al^2 - q are units  *)
(* of O). rths = the twelve clauses of the maps; four = the results of       *)
(* mlch_alpha; nzs = the two facts on zl jx. Result: dl and the six clauses. *)
let mlch_maps (pool:thm list) (rths:thm list) (aop,io,jo) (tq,tqths)
              (av,xths) (alt,acls,quadp,inl) (nz,nsq)
              ((_,_,rgl,_,t1l,_),lof,lot) ((_,_,rgu,_,t1u,_),_,hit) =
  let ov = mlrsqt_var mlch_vars in
  let use = mlrsqt_use mlch_vars in
  let tj = mlch_tj and oo = ov "O" and up = mlch_up in
  let (_,sain,comp_a,_,_,_,_,_,_,_,_,_) = lof in
  let (th,ht,_,mo,sa,_) = lot and (th',ht',_,mo',sa',_) = hit in
  let ain = el 0 xths and tq1 = el 0 tqths in
  let c49 = el 0 acls and c50 = el 1 acls in
  let comm = CONJUNCTS(use
    ([el 0 rths; el 1 rths; el 3 rths; el 4 rths; el 10 rths; el 11 rths;
      ain] @ pool)
    ["q",tj; "a",av; "A",aop; "io",io; "jo",jo] ML_CUT_COMM_LN) in
  let lo7 = (th,ht,sa,mo,ov "eT",mlcg_ea,mlcg_acut)
  and hi7 = (th',ht',sa',mo',ov "eT'",up mlcg_ea,up mlcg_acut) in
  let names (a,h,f,gr,s,s',sb) (a1,h1,f1,gr1,t,t',sb1) u =
    ["l",oo; "a",a; "h",h; "f",f; "G",gr; "s",s; "s'",s'; "sa",sb;
     "a1",a1; "h1",h1; "f1",f1; "G1",gr1; "t",t; "t'",t'; "sa1",sb1;
     "u",u] in
  let c53 = use
    ([el 1 t1l; el 1 t1u; el 6 rgl; el 6 rgu; el 2 rgl; el 3 comm;
      el 3 rths] @ pool) (names lo7 hi7 io) MLCG_RUNG_HOM_CUT
  and c54 = use
    ([el 1 t1u; el 1 t1l; el 6 rgu; el 6 rgl; el 2 rgu; el 4 comm;
      el 4 rths] @ pool) (names hi7 lo7 jo) MLCG_RUNG_HOM_CUT in
  let inu = REWRITE_RULE[SUBSET]
    (ISPECL [mo'; up mlcg_acut] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) in
  let c55 =
    let y,b1 = dest_forall (el 54 mlch_clauses) in
    let x,b2 = dest_forall b1 in
    let y' = genvar(type_of y) and x' = genvar(type_of x) in
    let ha = ASSUME(vsubst [y',y; x',x] (lhand b2)) in
    GENL [y'; x'] (DISCH (concl ha) (MP (SPECL [y'; x'] (el 2 comm))
      (CONJ (MP (SPEC y' inu) (CONJUNCT1 ha))
            (MP (SPEC x' inl) (CONJUNCT2 ha))))) in
  let dlin = MP (ISPECL [th; av; tq; tj] MLRLNT_DL_CARRIER) (CONJ ain tq1) in
  let dlx = rand(rator(concl dlin)) in
  let c56 = MP (SPEC dlx sain) dlin in
  let c57 = mlrlnt_under inl (fun x hx xm ->
    TRANS (MP (SPEC x (el 7 rths)) xm)
          (SYM(MP (SPECL [dlx; x] (el 6 rgl)) (CONJ dlin hx)))) in
  let units = CONJUNCTS(MP
    (ISPECL [oo; ov "k"; ov "pl"; alt; tj] MLRLNT_UNITS)
    (end_itlist CONJ
      [mlrsqt_from_pool pool (el 6 mlcg_hyps1); c49; SUBS [SYM c50] nz;
       SUBS [SYM c50] nsq])) in
  let c58 = MP
    (BETA_RULE(ISPECL [th; oo; rand(concl comp_a); av; tq; tj]
                      MLRLN_DELTA_IDEAL))
    (end_itlist CONJ [comp_a; ain; tq1; quadp; el 0 units; el 1 units]) in
  mk_comb(sa,dlx),[c53; c54; c55; c56; c57; c58];;

(* Clause 59. For the image rings Ti, Ti' of the two levels (letters of the  *)
(* front): io maps the part of Mo killed by the kernel of piTi onto the part *)
(* of Mo' killed by the kernel of piTi' (mlrlnt_eigen of                     *)
(* FLT/ml_aut_rungln_tside.ml with its thirty facts, here from the           *)
(* hypotheses of the two fronts and the clauses of the maps; that function   *)
(* writes l for the coefficient ring, on the type L: the facts are moved     *)
(* there and the result is moved back). The parts of the cuts for the points *)
(* piA, piA' are these parts (ML_CUT_RING_POINT).                            *)
let mlch_eigen (pool:thm list) (pool0:thm list) (rths:thm list) (io:term)
               ((_,_,_,rpl,t1l,rkl),_,lot) ((_,_,_,rpu,t1u,rku),_,hit) =
  let ov = mlrsqt_var mlch_vars in
  let use = mlrsqt_use mlch_vars in
  let oo = ov "O" and up = mlch_up in
  let (th,ht,_,mo,_,_) = lot and (th',ht',_,mo',_,_) = hit in
  let ti = mlcg_fv "Ti" and st = mlcg_fv "sT" and ei = mlcg_fv "eI"
  and piti = mlcg_fv "piTi" in
  let imf f = CONJUNCTS(mlcg_at f pool0 MLCL_IMAGE_RING_FACTS) in
  let imfl = imf I and imfu = imf up in
  let mc f t1 = CONJUNCTS(use (el 1 t1 :: pool)
    ["l",oo; "a",f mlcg_th; "b",f ti; "f",f st; "h",f mlcg_ht;
     "G",f mlcg_mo; "s",f (mlcg_fv "eT"); "s'",f ei; "B",f (mlcg_fv "bT")]
    MLRLNT_MODULE_CLAUSES) in
  let ioh = use ([el 3 rths; el 1 t1l; el 1 t1u] @ pool)
    ["l",oo; "a",th; "h",ht; "f",st; "G",mo; "s",ov "eT"; "s'",ei;
     "a1",th'; "h1",ht'; "f1",up st; "G1",mo'; "t",ov "eT'"; "t'",up ei;
     "u",io] MLRLNT_RUNG_HOM in
  let hy i = mlrsqt_from_pool pool (el i mlcg_hyps1)
  and hy' i = mlrsqt_from_pool pool (up (el i mlcg_hyps1)) in
  let facts =
   [hy 4; hy 6; hy 7; el 0 imfl; el 0 imfu; el 4 imfl; el 4 imfu;
    el 0 (mc I t1l); el 0 (mc up t1u); ioh; hy 47; hy' 47; hy 48; hy' 48;
    el 8 rths; hy 46; hy' 46; el 1 t1l; el 1 t1u; el 3 imfu;
    mlrsqt_from_pool pool mlch_compat; el 6 rths; hy 44; hy' 44;
    el 6 t1l; el 6 t1u; el 2 rkl; el 2 rku; hy 3; hy' 3] in
  let image = list_mk_icomb "IMAGE" [io] in
  let c59u_tm = mk_eq(mk_comb(image,rand(concl(el 5 rpl))),
                      rand(concl(el 5 rpu))) in
  let lv = `l:L ring` and ol = `O:L ring` in
  let to_l th = INST [lv,ol] (INST_TYPE [`:L`,`:R`] th)
  and to_lt tm = vsubst [lv,ol] (inst [`:L`,`:R`] tm)
  and from_l th = INST_TYPE [`:R`,`:L`] (INST [ol,lv] th) in
  let seven f =
    let l = map (to_lt o f) [mlcg_th; mlcg_ht; mlcg_mo; ti; st; ei; piti] in
    (el 0 l,el 1 l,el 2 l,el 3 l,el 4 l,el 5 l,el 6 l) in
  let c59u = from_l (mlrlnt_eigen [lv; `k:K ring`; to_lt (ov "pl")]
    (map to_l facts) (to_lt c59u_tm) (seven I) (seven up) (to_lt io)) in
  TRANS (AP_TERM image (el 5 rpl)) (TRANS c59u (SYM (el 5 rpu)));;

(* Clause 60: the two points have the same traces (MLRSQT_TRACES_EQ: both    *)
(* representations are adic, their traces at the Frobenius elements outside  *)
(* sp are the values at the T_l, and there the two points agree).            *)
let mlch_traces (pool:thm list) ((_,_,_,rpl,t1l,_),lof,lot)
                ((_,_,_,rpu,t1u,_),hif,hit) =
  let ov = mlrsqt_var mlch_vars in
  let useb = mlrsqt_use_beta mlch_vars in
  let oo = ov "O" and up = mlch_up in
  let (_,_,comp_a,_,_,_,_,_,kidl,pkl,adicl,_) = lof
  and (_,_,comp_au,_,_,_,_,_,kidu,pku,adicu,_) = hif in
  let (th,_,_,_,sa,pia) = lot and (th',_,_,_,sa',pia') = hit in
  let ttl = mlrsqt_compat_ttl (mlrsqt_from_pool pool mlch_compat)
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
  mlcg_split_maps [pia',sa',ov "rT'"; pia,sa,ov "rT"]
    (useb ([kidl; kidu; pkl; pku; ttla; comp_a; comp_au; adicl; adicu] @ pool)
      ["qb",ov "qb"; "a1",th'; "j1",rand(concl kidu); "a2",th;
       "j2",rand(concl kidl); "l",oo; "jl",rand(concl pkl);
       "pt1",rand(concl comp_au); "pt2",rand(concl comp_a);
       "r1",ov "rT'"; "r2",ov "rT"; "sx",ov "sp";
       "t1",lam_of (mlrsqt_from_pool pool (up mlcg_trace_hyp));
       "t2",lam_of (mlrsqt_from_pool pool mlcg_trace_hyp)]
      MLRSQT_TRACES_EQ);;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_RUNG_LN: the line rung at the data of the cut. For all the         *)
(* letters: the hypotheses of the two levels, the link,                      *)
(* the equal values of the points, the value of the upper system at tl jx,   *)
(* the strict clause and the lines over TA' and the frame ==> there are io,  *)
(* jo, dl, al with the 60 clauses of the rung.                               *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_RUNG_LN =
  let vars = mlch_vars in
  let hyp_tm = list_mk_conj mlch_hyps in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let pool = mlch_setting pool0 in
  let lo,hi = mlch_levels pool0 in
  let lof,lot = mlcg_sq_level I pool0 lo
  and hif,hit = mlcg_sq_level mlch_up pool0 hi in
  let upper,lower = mlch_two_levels pool lo hi in
  let lev = (lo,lof,lot) and lev' = (hi,hif,hit) in
  (* the Hecke element at tl jx, the root a, the maps of the rung *)
  let (tq,haq,tqths),zs = mlch_hecke pool lev hi in
  let (av,rt,xths,ares),nzs = mlch_root pool (tq,tqths) zs lev in
  let maps = mlrsqt_use vars
    ([el 0 xths; el 2 xths; ares] @ tqths @ pool)
    ["q",mlch_tj; "a",av; "tq",tq] MLRLN_RUNG_MAPS_UP in
  let ws,rbody = strip_exists(concl maps) in
  let aop = el 0 ws and io = el 1 ws and jo = el 2 ws in
  let rths = CONJUNCTS(ASSUME rbody) in
  (* the clauses of the rung *)
  let (alt,acls,_,_) as four = mlch_alpha pool (tq,tqths) (av,xths) lev in
  let dlt,mcls = mlch_maps pool rths (aop,io,jo) (tq,tqths) (av,xths) four
                           nzs lev lev' in
  let c59 = mlch_eigen pool pool0 rths io lev lev'
  and c60 = mlch_traces pool lev lev' in
  (* the assembly *)
  let wdl = el 2 mlch_wit and wal = el 3 mlch_wit in
  let cls = map (vsubst [dlt,wdl; alt,wal]) mlch_clauses in
  let all_ths = upper @ lower @ acls @ mcls @ [c59; c60] in
  let cbody = list_mk_conj cls in
  let all = end_itlist CONJ all_ths in
  if not(aconv (concl all) cbody) then
    (mlcg_report cls all_ths; failwith "ML_CUT_RUNG_LN: the clauses") else
  let body = list_mk_conj mlch_clauses in
  let e4 = mk_exists(wal,vsubst [dlt,wdl] body) in
  let e3 = mk_exists(wdl,mk_exists(wal,body)) in
  let e2 = mk_exists(jo,e3) in
  let e1 = mk_exists(io,e2) in
  let th1 = EXISTS (e1,io) (EXISTS (e2,jo) (EXISTS (e3,dlt)
              (EXISTS (e4,alt) (EQ_MP (ALPHA (concl all) cbody) all)))) in
  let th2 = CHOOSE (jo,ASSUME(mk_exists(jo,rbody))) th1 in
  let th3 = CHOOSE (io,ASSUME(list_mk_exists([io; jo],rbody))) th2 in
  let th4 = CHOOSE (aop,maps) th3 in
  let th5 = CHOOSE (av,rt) th4 in
  let th6 = CHOOSE (tq,haq) th5 in
  let th7 = GENL vars (DISCH hyp_tm th6) in
  if hyp th7 = [] && aconv (concl th7) mlch_tm then th7
  else failwith "ML_CUT_RUNG_LN: the statement";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_rung_ln_saved_interface;;
type_invention_error := ml_aut_cut_rung_ln_saved_tie;;
