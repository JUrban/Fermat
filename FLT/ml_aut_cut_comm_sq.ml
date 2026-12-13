(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE CUT AND THE MAPS OF AN      *)
(* INSERT RUNG (level N to N q^2 at a prime q that does not divide N).       *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut.ml at the two levels: the           *)
(* corner realizations (eT,bT,n,es,ms,i0,pik,e) of the level N = N0 m^2 and  *)
(* (eT',..,e') of the level N q^2 = N0 (q m)^2, m the product of INs, the    *)
(* inserted set of the upper level being q INSERT INs; one family bs with    *)
(* the skew block; X, X' the operators of the central elements on Mo, Mo',   *)
(* Xs, Xs' their adjoints for the pairings of bs, and A, A' the cuts (the    *)
(* stable images of Xs o X and Xs' o X'). The maps im : Mo -> Mo' and        *)
(* jm : Mo' -> Mo are those of the rung (FLT/ml_aut_rungsq_up.ml):           *)
(* e' (im x) = up (e x) and e (jm y) = es i0 (down (e' y)) with              *)
(* up = mlrsq_up O N q and down = mlrsq_down O N q. With the scalar          *)
(* u = CARD (ml_xi_units p q) * (q + 1) of O:                                *)
(*                                                                           *)
(* ML_CUT_COMM_SQ: X' (im x) = u im (X x) on Mo; jm (X' y) = u X (jm y) on   *)
(* Mo'; jm is adjoint to im for the pairings of bs; im maps A into A' and    *)
(* jm maps A' into A.                                                        *)
(*                                                                           *)
(* How the proof goes. The operator of q INSERT INs after up is u times up   *)
(* after the operator of INs, and down after it is u times the operator of   *)
(* INs after down (ML_XI_LEVEL_UP, ML_XI_LEVEL_DOWN of FLT/                  *)
(* ml_aut_cut_comm.ml). The idempotents: es' i0' o up = up o es i0 on the    *)
(* classes of the level N (MLCSQ_UP_CORNER_GEN there), hence, by the         *)
(* adjunction of up and down for the forms of bs, down o es' i0' =           *)
(* es i0 o down on the parabolic classes of the level N q^2                  *)
(* (ML_CUT_SQ_DOWN_CORNER). The two commutations follow through the          *)
(* embeddings e, e' (ML_CUT_SQ_C1, ML_CUT_SQ_C2); the adjointness of jm and  *)
(* im is that of down and up (ML_CUT_SQ_ADJ). Then the adjoints Xs, Xs'      *)
(* pass im and jm with the same scalar, the composites with u^2              *)
(* (MLCF_RUNG_ADJOINTS), and u^2 is a unit of O because q = 1 mod p and p    *)
(* is odd, so im and jm respect the stable images (MLCF_RUNG_CUT).           *)
(*                                                                           *)
(* The statement is built from the lists of FLT/ml_aut_cut.ml (the 24        *)
(* variables and 49 conditions of its three theorems) at the lower level     *)
(* and, by one substitution, at the upper level; the facts of one level      *)
(* that its tactics derive are made a theorem (MLCSQ_FACTS) and used at      *)
(* both levels.                                                              *)
(*                                                                           *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_comm_sq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_comm.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_rungsq_up.ml";;

let ml_aut_cut_comm_sq_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE STATEMENT. The upper level: the level N * q EXP 2 and the set      *)
(* q INSERT INs in the place of N and INs, a prime on the letters that       *)
(* depend on the level; LT and N0 stay.                                      *)
(* ========================================================================= *)

let mlcsq_q = `q:num`;;
let mlcsq_var (s:string) =
  find (fun v -> fst(dest_var v) = s) mlct_vars;;
let mlcsq_prime (v:term) = let n,ty = dest_var v in mk_var(n ^ "'",ty);;
let mlcsq_lev_vars =
  map mlcsq_var ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0";
                "pik"; "e"; "Ti"; "sT"; "eI"];;
let mlcsq_up : term -> term =
  vsubst ([`(N:num) * q EXP 2`,mlcsq_var "N";
           `(q:num) INSERT (INs:num->bool)`,mlcsq_var "INs"] @
          map (fun v -> mlcsq_prime v,v) mlcsq_lev_vars);;

(* A list of terms without repetitions up to alpha (the first stays).        *)
let mlcsq_setify (l:term list) =
  rev(itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc)
             (rev l) []);;

(* The link of the two systems and the four clauses on the maps, from the    *)
(* statement of the rung (antecedents 17 to 19 and 22 to 24; the first two   *)
(* and the last two of the eleven clauses under its two witnesses).          *)
let mlcsq_link,mlcsq_im,mlcsq_jm,mlcsq_maps =
  let b = snd(strip_forall(concl MLRSQ_RUNG_MAPS_UP)) in
  let ants = conjuncts(lhand b) in
  let wit,cb = strip_exists(rand b) in
  let cl = conjuncts cb in
  if length ants <> 67 || length wit <> 2 || length cl <> 11
  then failwith "mlcsq: the shape of the rung statement" else
  map (fun i -> el i ants) [17; 18; 19; 22; 23; 24],
  el 0 wit,el 1 wit,[el 0 cl; el 1 cl; el 9 cl; el 10 cl];;

(* The pieces of the two levels: the membership in Mo, the operator X, the   *)
(* structure map, the pairing and the cut, below and (by mlcsq_up) above.    *)
let mlcsq_beta (t:term) = rand(concl(REDEPTH_CONV BETA_CONV t));;
let mlcsq_xin = mlct_parse (mlct_s_in "x");;
let mlcsq_x = rand(rator mlcsq_xin);;
let mlcsq_y = mk_var("y",type_of mlcsq_x);;
let mlcsq_in (lev:term->term) (v:term) =
  vsubst [v,mlcsq_x] (lev mlcsq_xin);;
let mlcsq_xop = mlct_parse mlct_s_x
and mlcsq_ht = mlct_parse mlcm_s_ht
and mlcsq_bl = mlct_parse mlct_s_bl
and mlcsq_a = mlct_parse mlct_s_a;;
let mlcsq_u =
  `ring_of_num (O:R ring) (CARD (ml_xi_units p q) * (q + 1))`;;

(* The statement: the 49 conditions at each of the two levels (what both     *)
(* share stands once), the link, the four clauses on im and jm; then: the    *)
(* two commutations X' o im = u im o X and jm o X' = u X o jm (u the scalar  *)
(* above, acting through the structure maps), jm is adjoint to im for the    *)
(* pairings of bs, im maps the cut into the cut and jm maps it back.         *)
let mlcsq_comm_vars,mlcsq_comm_hyps,mlcsq_comm_clauses =
  let up = mlcsq_up in
  let im = mlcsq_im and jm = mlcsq_jm and x = mlcsq_x and y = mlcsq_y in
  let xop = mlcsq_xop and xop' = up mlcsq_xop in
  let et = mlcsq_var "eT" and et' = mlcsq_prime (mlcsq_var "eT") in
  let sc lev = mk_comb(lev mlcsq_ht,mlcsq_u) in
  let mem v s = list_mk_icomb "IN" [v; s] in
  let c1 = mk_forall(x,mk_imp(mlcsq_in I x,
             mk_eq(mk_comb(xop',mk_comb(im,x)),
                   list_mk_comb(et',[sc up; mk_comb(im,mk_comb(xop,x))]))))
  and c2 = mk_forall(y,mk_imp(mlcsq_in up y,
             mk_eq(mk_comb(jm,mk_comb(xop',y)),
                   list_mk_comb(et,[sc I; mk_comb(xop,mk_comb(jm,y))]))))
  and adj = list_mk_forall([y; x],
             mk_imp(mk_conj(mlcsq_in up y,mlcsq_in I x),
               mk_eq(mlcsq_beta(list_mk_comb(mlcsq_bl,[mk_comb(jm,y); x])),
                     mlcsq_beta(list_mk_comb(up mlcsq_bl,
                                             [y; mk_comb(im,x)])))))
  and i1 = mk_forall(x,mk_imp(mem x mlcsq_a,
             mem (mk_comb(im,x)) (up mlcsq_a)))
  and i2 = mk_forall(y,mk_imp(mem y (up mlcsq_a),
             mem (mk_comb(jm,y)) mlcsq_a)) in
  let hyps = mlcsq_setify
   (mlct_hyps @ map up mlct_hyps @ mlcsq_link @ mlcsq_maps) in
  let vars = mlct_vars @ map mlcsq_prime mlcsq_lev_vars @
             [mlcsq_q; im; jm] in
  let cls = [c1; c2; adj; i1; i2] in
  let body = mk_imp(list_mk_conj hyps,list_mk_conj cls) in
  if subtract (frees body) vars <> []
  then failwith "mlcsq: free variables of the statement" else
  vars,hyps,cls;;

(* The whole statement, and the statement of clause i alone (from 0).        *)
let mlcsq_comm_tm =
  list_mk_forall(mlcsq_comm_vars,
    mk_imp(list_mk_conj mlcsq_comm_hyps,list_mk_conj mlcsq_comm_clauses));;
let mlcsq_clause_tm (i:int) =
  list_mk_forall(mlcsq_comm_vars,
    mk_imp(list_mk_conj mlcsq_comm_hyps,el i mlcsq_comm_clauses));;

(* ========================================================================= *)
(* 2. THE FACTS OF ONE LEVEL. The tactics of FLT/ml_aut_cut.ml label         *)
(* facts of the corner of one level among the assumptions; those of the      *)
(* labels below are read off by applying the tactics to the conditions of    *)
(* the level and made the clauses of one theorem (the level equation is      *)
(* not among them: the tactics rewrite the goal with it).                    *)
(* ========================================================================= *)

let mlcsq_fact_labs =
  ["n0"; "n00"; "insf"; "ipr"; "insp"; "pp"; "pnu"; "oloc"; "onoe";
   "omax"; "cpl"; "kfld"; "plhom"; "plsur"; "h1mO"; "cpar"; "ein"; "einj";
   "elin"; "esfix"; "csubs"; "eshom"; "xiO"; "momod"; "esin"];;

let mlcsq_fact_tac : tactic =
  REPEAT GEN_TAC THEN
  mlxp_corner_tac mlct_labs THEN mlct_block_tac THEN mlct_pairing_tac THEN
  mlct_operator_tac;;

let mlcsq_fact_tm =
  let gl = list_mk_forall(mlct_vars,
             mk_imp(list_mk_conj mlct_hyps,mk_var("mlcsq_goal",bool_ty))) in
  let _,gls,_ = mlcsq_fact_tac ([],gl) in
  let asl = fst(hd gls) in
  list_mk_forall(mlct_vars,
    mk_imp(list_mk_conj mlct_hyps,
      list_mk_conj(map (fun l -> concl(assoc l asl)) mlcsq_fact_labs)));;

let MLCSQ_FACTS = mlxp_prove
 (mlcsq_fact_tm,
  mlcsq_fact_tac THEN
  MLCM_USE mlcsq_fact_labs (fun ths -> ACCEPT_TAC(end_itlist CONJ ths)));;

(* ========================================================================= *)
(* 3. THE TWO LEVELS. After the conditions are split: each of them is an     *)
(* assumption; the facts of MLCSQ_FACTS carry their labels at the lower      *)
(* level and the labels with a prime at the upper level; the clauses of      *)
(* ML_CUT_SPLIT are s0, s1, .. (primed above), those of ML_CUT_PAIRING g0,   *)
(* g1, ..; the level equations are lev, lev'; the link is k0 to k5, the      *)
(* clauses on im and jm are m0 to m3; Mo and Mo' are finitely generated      *)
(* over O (mofg, mofg'); p is odd (pne2); the whole antecedent is hyp.       *)
(* ========================================================================= *)

let mlcsq_setup_tac : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    let cs = CONJUNCTS hyp in
    let pick t = find (fun th -> aconv (concl th) t) cs in
    let picks tms = end_itlist CONJ (map pick tms) in
    let uvars = map mlcsq_up mlct_vars in
    let lo = picks mlct_hyps and hi = picks (map mlcsq_up mlct_hyps) in
    let lab s ths =
      MAP_EVERY (fun (i,th) -> LABEL_TAC (s (string_of_int i)) th)
                (zip (0--(length ths - 1)) ths) in
    LABEL_TAC "hyp" hyp THEN MAP_EVERY ASSUME_TAC cs THEN
    MAP_EVERY (fun (l,th) -> LABEL_TAC l th)
      (zip mlcsq_fact_labs
           (CONJUNCTS(MP (SPECL mlct_vars MLCSQ_FACTS) lo))) THEN
    MAP_EVERY (fun (l,th) -> LABEL_TAC (l ^ "'") th)
      (zip mlcsq_fact_labs
           (CONJUNCTS(MP (SPECL uvars MLCSQ_FACTS) hi))) THEN
    lab (fun i -> "s" ^ i)
        (CONJUNCTS(MP (SPECL mlct_vars ML_CUT_SPLIT) lo)) THEN
    lab (fun i -> "s" ^ i ^ "'")
        (CONJUNCTS(MP (SPECL uvars ML_CUT_SPLIT) hi)) THEN
    LABEL_TAC "lev" (pick mlxp_lev) THEN
    LABEL_TAC "lev'" (pick (mlcsq_up mlxp_lev)) THEN
    lab (fun i -> "k" ^ i) (map pick mlcsq_link) THEN
    lab (fun i -> "m" ^ i) (map pick mlcsq_maps) THEN
    lab (fun i -> "g" ^ i)
        (CONJUNCTS(MP (SPECL mlct_vars ML_CUT_PAIRING) lo)) THEN
    lab (fun i -> "g" ^ i ^ "'")
        (CONJUNCTS(MP (SPECL uvars ML_CUT_PAIRING) hi)) THEN
    (let cb = el (index "cbas" mlct_labs) mlct_hyps in
     let fg th = MATCH_MP FINITE_FREE_MODULE_IMP_FINITELY_GENERATED
                  (REWRITE_RULE[GSYM finite_free_module] th) in
     LABEL_TAC "mofg" (fg (pick cb)) THEN
     LABEL_TAC "mofg'" (fg (pick (mlcsq_up cb)))) THEN
    LABEL_TAC "pne2" (pick (el (index "p2" mlct_labs) mlct_hyps)));;

(* The terms of the scalar: O, its additive group and product as a module,  *)
(* u as an element of O.                                                    *)
let mlcsq_o = mlcsq_var "O";;
let mlcsq_rm =
  [mlcsq_o; list_mk_icomb "ring_additive_group" [mlcsq_o];
   list_mk_icomb "ring_mul" [mlcsq_o]];;
let mlcsq_u_in = ISPECL [mlcsq_o; rand mlcsq_u] RING_OF_NUM;;

(* Antecedents that are assumptions, clauses of MLRSQ_LEVEL_LE_SQ, the ring *)
(* as a module, or the weaker form of the first clause of the link.         *)
let mlcsq_ants_tac : tactic =
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   MATCH_ACCEPT_TAC MODULE_RING_MODULE ORELSE
   (USE_THEN "n0" (fun th ->
      REWRITE_TAC[MATCH_MP MLRSQ_LEVEL_LE_SQ th]) THEN NO_TAC) ORELSE
   (GEN_TAC THEN STRIP_TAC THEN USE_THEN "k3" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

(* q does not divide N0 and is not in INs; the operator of q INSERT INs     *)
(* after up ("r1"); the separation ("sep"); up maps classes to classes      *)
(* ("uph").                                                                 *)
let mlcsq_rung_tac : tactic =
  SUBGOAL_THEN `~(q divides N0) /\ ~(q IN INs)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "k1" MP_TAC THEN USE_THEN "lev" (SUBST1_TAC o SYM) THEN
      MESON_TAC[DIVIDES_RMUL];
      DISCH_TAC THEN
      SUBGOAL_THEN `(q:num) INSERT INs = INs` ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
      USE_THEN "lev'" MP_TAC THEN POP_ASSUM SUBST1_TAC THEN
      USE_THEN "lev" SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP
       (NUM_RING `n = n * m ==> n = 0 \/ m = 1`)) THEN
      REWRITE_TAC[EXP_EQ_1; ARITH_EQ] THEN
      USE_THEN "n0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "k0" MP_TAC THEN MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [mlcsq_var "N0"; mlcsq_var "INs"; mlcsq_o; mlcsq_var "p"; mlcsq_q]
   ML_XI_LEVEL_UP) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "r1")] THEN
  MP_TAC(REWRITE_RULE[GSYM ring_module] (ISPECL
   (mlcsq_rm @ map mlcsq_var ["k"; "pl"; "N"] @ [mlcsq_q] @
    map mlcsq_var ["sp"; "thetabar"] @
    [mlcsq_prime(mlcsq_var "thetabar")] @
    map mlcsq_var ["n"; "es"; "ms"; "i0"; "pik"] @
    map (mlcsq_prime o mlcsq_var) ["n"; "es"; "ms"; "i0"; "pik"])
   MLCSQ_UP_SEPARATION)) THEN
  ANTS_TAC THENL [mlcsq_ants_tac; DISCH_THEN(LABEL_TAC "sep")] THEN
  MP_TAC(REWRITE_RULE[GSYM ring_module] (ISPECL
   (mlcsq_rm @ [mlcsq_var "N"; mlcsq_q]) MLRSQ_UP_HOMOMORPHISM)) THEN
  ANTS_TAC THENL
   [mlcsq_ants_tac;
    DISCH_THEN(LABEL_TAC "uph" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)];;

(* ========================================================================= *)
(* 4. THE FIRST COMMUTATION: X' (im x) = u im (X x). Through e':             *)
(* e' (X' (im x)) = es' i0' (XI' (up (e x))) = u es' i0' (up (XI (e x))) =   *)
(* u es' i0' (up (es i0 (XI (e x)))) = u es' i0' (e' (im (X x))) =           *)
(* e' (u im (X x)), XI and XI' the operators of INs and of q INSERT INs.     *)
(* ========================================================================= *)

let mlcsq_c1_tm = mlcsq_clause_tm 0;;

let ML_CUT_SQ_C1 = prove
 (mlcsq_c1_tm,
  mlcsq_setup_tac THEN mlcsq_rung_tac THEN
  X_GEN_TAC mlcsq_x THEN DISCH_THEN(LABEL_TAC "xin") THEN
  MLCM_USE ["ein"; "csubs"; "xin"] (fun ths ->
    LABEL_TAC "ex" (MATCH_MP (el 1 ths) (MATCH_MP (el 0 ths) (el 2 ths)))) THEN
  MLCM_USE ["xiO"; "ex"] (fun ths -> LABEL_TAC "xex"
    (MATCH_MP (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths))
              (el 1 ths))) THEN
  MLCM_USE ["uph"; "xex"] (fun ths ->
    LABEL_TAC "uxex" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["s1"; "xin"] (fun ths ->
    let t = MATCH_MP (el 0 ths) (el 1 ths) in
    LABEL_TAC "xx" (CONJUNCT1 t) THEN LABEL_TAC "exx" (CONJUNCT2 t)) THEN
  MLCM_USE ["m0"; "xin"; "xx"] (fun ths ->
    let mem = REWRITE_RULE[FST]
               (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths)) in
    LABEL_TAC "imx" (MATCH_MP mem (el 1 ths)) THEN
    LABEL_TAC "imxx" (MATCH_MP mem (el 2 ths))) THEN
  USE_THEN "einj'" MATCH_MP_TAC THEN
  MLCM_USE ["s1'"; "imx"] (fun ths ->
    let t = MATCH_MP (el 0 ths) (el 1 ths) in
    CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1 t); ALL_TAC] THEN
    LABEL_TAC "ex'" (CONJUNCT2 t)) THEN
  CONJ_TAC THENL
   [MLCM_USE ["momod'"; "imxx"] (fun ths -> ACCEPT_TAC
     (MATCH_MP (BETA_RULE(MATCH_MP MODULE_SMUL (el 0 ths)))
               (CONJ mlcsq_u_in (el 1 ths))));
    ALL_TAC] THEN
  MLCM_USE ["ex'"; "m2"; "xin"; "xx"; "r1"; "ex"; "eshom'"; "uxex"; "sep";
            "xex"; "exx"; "esfix'"; "ein'"; "imxx"; "elin'"] (fun ths ->
    let t i = el i ths in
    let lin = MATCH_MP (CONJUNCT2(GEN_REWRITE_RULE I
                [MODULE_HOMOMORPHISM_GEN] (t 6))) (CONJ mlcsq_u_in (t 7)) in
    let eqs =
     [MATCH_MP (t 1) (t 2); MATCH_MP (t 4) (t 5); lin;
      MATCH_MP (t 8) (t 9); SYM (t 10); SYM(MATCH_MP (t 1) (t 3));
      MATCH_MP (t 11) (MATCH_MP (t 12) (t 13));
      SYM(MATCH_MP (t 14) (CONJ mlcsq_u_in (t 13)))] in
    ACCEPT_TAC(itlist (fun eq th ->
      CONV_RULE(RAND_CONV(SUBS_CONV[eq])) th) (rev eqs) (t 0))));;

(* ========================================================================= *)
(* 5. THE IDEMPOTENTS AND THE MAP DOWN. On the parabolic classes of the      *)
(* level N q^2: down (es' i0' z) = es i0 (down z). The forms of bs are left  *)
(* nondegenerate on the parabolic classes, up and down preserve these        *)
(* classes and are adjoint, the idempotents preserve them and are            *)
(* self-adjoint, and es' i0' o up = up o es i0 (MLSEP_ADJOINT_INTERTWINE).   *)
(* ========================================================================= *)

(* The parabolic classes of the two levels, the maps up and down, the two   *)
(* idempotents and the forms of bs at the two levels, as terms.             *)
let mlcsq_w0 = mlct_parse mlct_s_pph;;
let mlcsq_upm,mlcsq_dnm,mlcsq_es0 =
  let r2 = rhs(rand(snd(dest_forall(el 2 mlcsq_maps))))
  and r3 = rhs(rand(snd(dest_forall(el 3 mlcsq_maps)))) in
  rator r2,rator(rand r3),rator r3;;
let mlcsq_bsn = mk_comb(mlct_bs,mlcsq_var "N");;
let mlcsq_cls =
  mk_var("z",type_of(rand(rhs(rand(snd(dest_forall(el 3 mlcsq_maps)))))));;

(* down o es' i0' = es i0 o down on the parabolic classes of the upper      *)
(* level.                                                                   *)
let mlcsq_ds_tm =
  let z = mlcsq_cls and dn = mlcsq_dnm in
  list_mk_forall(mlcsq_comm_vars,
    mk_imp(list_mk_conj mlcsq_comm_hyps,
      mk_forall(z,mk_imp(list_mk_icomb "IN" [z; mlcsq_up mlcsq_w0],
        mk_eq(mk_comb(dn,mk_comb(mlcsq_up mlcsq_es0,z)),
              mk_comb(mlcsq_es0,mk_comb(dn,z)))))));;

let ML_CUT_SQ_DOWN_CORNER = prove
 (mlcsq_ds_tm,
  mlcsq_setup_tac THEN mlcsq_rung_tac THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [USE_THEN "k0" MP_TAC THEN MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if aconv (concl th) mlct_skb
    then LABEL_TAC "bsb" (CONJUNCT1
           (GEN_REWRITE_RULE I [cusp_form_bfam0_skew_block] th))
    else failwith "not the block") THEN
  MP_TAC(REWRITE_RULE[GSYM ring_module; GSYM mlrsq_up] (ISPECL
   (mlcsq_rm @ map mlcsq_var ["k"; "pl"; "N"] @ [mlcsq_q] @
    map mlcsq_var ["sp"; "thetabar"] @
    [mlcsq_prime(mlcsq_var "thetabar")] @
    map mlcsq_var ["n"; "es"; "ms"; "i0"; "pik"] @
    map (mlcsq_prime o mlcsq_var) ["n"; "es"; "ms"; "i0"; "pik"])
   MLCSQ_UP_CORNER_GEN)) THEN
  ANTS_TAC THENL [mlcsq_ants_tac; DISCH_THEN(LABEL_TAC "s1f")] THEN
  MP_TAC(ISPECL
   [mlcsq_bsn; mlcsq_up mlcsq_bsn; mlcsq_w0; mlcsq_up mlcsq_w0;
    mlcsq_upm; mlcsq_dnm; mlcsq_es0; mlcsq_up mlcsq_es0]
   MLSEP_ADJOINT_INTERTWINE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MLCM_USE ["bsb"; "n0"] (fun ths ->
      let b1 = CONJUNCT1(GEN_REWRITE_RULE I [cusp_form_bfam0_block]
                 (el 0 ths)) in
      let top = mlct_parse mlcm_s_top
      and h1 = mlct_parse (mlcm_s_h1 "O") in
      let ts = [mlcsq_var "N"; top; mk_icomb(`FST:A#B->A`,h1);
                mk_icomb(`SND:A#B->B`,h1); mlcsq_w0] in
      let ant = CONJ (el 1 ths) (CONJ (REFL top)
                 (CONJ (ISPEC h1 PAIR) (REFL mlcsq_w0))) in
      ACCEPT_TAC(el 2 (CONJUNCTS (MP (SPECL ts b1) ant))));
    GEN_TAC THEN DISCH_TAC THEN
    W(fun (asl,w) ->
      MP_TAC(REWRITE_RULE[GSYM ring_module; GSYM mlrsq_up] (ISPECL
       (mlcsq_rm @ [mlcsq_var "N"; mlcsq_q; rand(rand(rator w))])
       MLRCOMB_COMB_MEM_PARABOLIC_HOMS))) THEN
    ANTS_TAC THENL [mlcsq_ants_tac; DISCH_THEN ACCEPT_TAC];
    GEN_TAC THEN DISCH_TAC THEN
    W(fun (asl,w) ->
      MP_TAC(REWRITE_RULE[GSYM ring_module; GSYM mlrsq_down] (ISPECL
       (mlcsq_rm @ [mlcsq_var "N"; mlcsq_q; rand(rand(rator w))])
       MLRCOMB_COMB_ADJ_MEM_PARABOLIC_HOMS))) THEN
    ANTS_TAC THENL [mlcsq_ants_tac; DISCH_THEN ACCEPT_TAC];
    MLCM_USE ["bsb"; "n0"; "esin"] (fun ths -> ACCEPT_TAC(CONJUNCT1
     (MATCH_MP MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT
       (end_itlist CONJ ths))));
    MLCM_USE ["bsb"; "n0'"; "esin'"] (fun ths -> ACCEPT_TAC(CONJUNCT1
     (MATCH_MP MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT
       (end_itlist CONJ ths))));
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[mlrsq_up; mlrsq_down] THEN
    MATCH_MP_TAC MLRCOMB_COMB_ADJOINT THEN mlcsq_ants_tac;
    MLCM_USE ["bsb"; "n0"; "esin"] (fun ths -> ACCEPT_TAC(CONJUNCT2
     (MATCH_MP MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT
       (end_itlist CONJ ths))));
    MLCM_USE ["bsb"; "n0'"; "esin'"] (fun ths -> ACCEPT_TAC(CONJUNCT2
     (MATCH_MP MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT
       (end_itlist CONJ ths))));
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "s1f" MATCH_MP_TAC THEN
    MATCH_MP_TAC MLT1_PARABOLIC_IN_H1 THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* 6. THE SECOND COMMUTATION: jm (X' y) = u X (jm y). The operator of a      *)
(* level preserves the parabolic classes; through e, with d = down (e' y),   *)
(* which es i0 fixes: e (jm (X' y)) = es i0 (down (es' i0' (XI' (e' y)))) =  *)
(* es i0 (es i0 (down (XI' (e' y)))) = u es i0 (XI d) = e (u X (jm y)).      *)
(* ========================================================================= *)

let ML_XI_LEVEL_PARABOLIC = prove
 (`!N sq (k:A ring) p.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N))
     ==> !z. z IN period_parabolic_homs
                (cohcarrier_gamma_h (N * nproduct sq (\r. r) EXP 2)
                  (group_carrier(unit_group(integer_mod_ring
                    (N * nproduct sq (\r. r) EXP 2)))))
                (ring_module k)
             ==> ml_xi_level k p N sq z IN
                 period_parabolic_homs
                  (cohcarrier_gamma_h (N * nproduct sq (\r. r) EXP 2)
                    (group_carrier(unit_group(integer_mod_ring
                      (N * nproduct sq (\r. r) EXP 2)))))
                  (ring_module k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(nproduct sq (\r:num. r) = 0) /\ coprime(nproduct sq (\r. r),N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_xi_level] THEN
  MATCH_MP_TAC ML_XI_PARABOLIC THEN ASM_REWRITE_TAC[]);;

let mlcsq_c2_tm = mlcsq_clause_tm 1;;

let ML_CUT_SQ_C2 = prove
 (mlcsq_c2_tm,
  mlcsq_setup_tac THEN mlcsq_rung_tac THEN
  USE_THEN "hyp" (fun h -> LABEL_TAC "ds"
    (MP (SPECL mlcsq_comm_vars ML_CUT_SQ_DOWN_CORNER) h)) THEN
  MP_TAC(ISPECL
   [mlcsq_var "N0"; mlcsq_var "INs"; mlcsq_o; mlcsq_var "p"; mlcsq_q]
   ML_XI_LEVEL_DOWN) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "r2")] THEN
  MP_TAC(ISPECL
   [mlcsq_var "N0"; mlcsq_up(mlcsq_var "INs"); mlcsq_o; mlcsq_var "p"]
   ML_XI_LEVEL_PARABOLIC) THEN
  USE_THEN "lev'" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "xip")] THEN
  MP_TAC(REWRITE_RULE[GSYM ring_module] (ISPECL
   (mlcsq_rm @ [mlcsq_var "N"; mlcsq_q]) MLRSQ_DOWN_HOMOMORPHISM)) THEN
  ANTS_TAC THENL
   [mlcsq_ants_tac;
    DISCH_THEN(LABEL_TAC "dnh" o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)] THEN
  X_GEN_TAC mlcsq_y THEN DISCH_THEN(LABEL_TAC "yin") THEN
  MLCM_USE ["ein'"; "yin"] (fun ths ->
    LABEL_TAC "ey" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["csubs'"; "ey"] (fun ths ->
    LABEL_TAC "eyh" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["cpar'"; "ey"] (fun ths -> LABEL_TAC "eyp"
    (MATCH_MP (REWRITE_RULE[SUBSET] (el 0 ths)) (el 1 ths))) THEN
  MLCM_USE ["xip"; "eyp"] (fun ths ->
    LABEL_TAC "xeyp" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["dnh"; "eyh"] (fun ths ->
    LABEL_TAC "d" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["xiO"; "d"] (fun ths -> LABEL_TAC "xd"
    (MATCH_MP (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths))
              (el 1 ths))) THEN
  MLCM_USE ["eshom"; "xd"] (fun ths -> LABEL_TAC "exd"
    (MATCH_MP (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths))
              (el 1 ths))) THEN
  MLCM_USE ["s1'"; "yin"] (fun ths ->
    let t = MATCH_MP (el 0 ths) (el 1 ths) in
    LABEL_TAC "xy" (CONJUNCT1 t) THEN LABEL_TAC "exy" (CONJUNCT2 t)) THEN
  MLCM_USE ["m1"; "yin"; "xy"] (fun ths ->
    let mem = REWRITE_RULE[FST]
               (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths)) in
    LABEL_TAC "jy" (MATCH_MP mem (el 1 ths)) THEN
    LABEL_TAC "jxy" (MATCH_MP mem (el 2 ths))) THEN
  MLCM_USE ["s1"; "jy"] (fun ths ->
    let t = MATCH_MP (el 0 ths) (el 1 ths) in
    LABEL_TAC "xjy" (CONJUNCT1 t) THEN LABEL_TAC "exjy" (CONJUNCT2 t)) THEN
  USE_THEN "einj" MATCH_MP_TAC THEN
  CONJ_TAC THENL [USE_THEN "jxy" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MLCM_USE ["momod"; "xjy"] (fun ths -> ACCEPT_TAC
     (MATCH_MP (BETA_RULE(MATCH_MP MODULE_SMUL (el 0 ths)))
               (CONJ mlcsq_u_in (el 1 ths))));
    ALL_TAC] THEN
  MLCM_USE ["m3"; "xy"; "exy"; "ds"; "xeyp"; "r2"; "eyh"; "eshom"; "xd";
            "exd"; "esfix"; "elin"; "xjy"; "exjy"; "yin"; "eyp"; "esfix'";
            "ey"] (fun ths ->
    let t i = el i ths in
    let lin a = MATCH_MP (CONJUNCT2(GEN_REWRITE_RULE I
                  [MODULE_HOMOMORPHISM_GEN] (t 7))) (CONJ mlcsq_u_in a) in
    let fixth = MATCH_MP (t 10)
                 (ISPEC mlcsq_es0 (MATCH_MP FUN_IN_IMAGE (t 8))) in
    let sub eqs th = itlist (fun eq th ->
      CONV_RULE(RAND_CONV(SUBS_CONV[eq])) th) (rev eqs) th in
    let lth = sub
     [t 2; MATCH_MP (t 3) (t 4); MATCH_MP (t 5) (t 6); lin (t 8);
      lin (t 9); fixth] (MATCH_MP (t 0) (t 1)) in
    let dfix = SYM(CONV_RULE(LAND_CONV(SUBS_CONV[MATCH_MP (t 16) (t 17)]))
                 (MATCH_MP (t 3) (t 15))) in
    let rth = sub [t 13; MATCH_MP (t 0) (t 14); dfix]
               (MATCH_MP (t 11) (CONJ mlcsq_u_in (t 12))) in
    ACCEPT_TAC(TRANS lth (SYM rth))));;

(* ========================================================================= *)
(* 7. THE ADJOINTNESS AND THE CUT. bs N (e (jm y)) (e x) =                   *)
(* bs (N q^2) (e' y) (e' (im x)): e (jm y) = down (e' y) and e' (im x) =     *)
(* up (e x), and down is adjoint to up. Then the theorem.                    *)
(* ========================================================================= *)

let mlcsq_adj_tm = mlcsq_clause_tm 2;;

let ML_CUT_SQ_ADJ = prove
 (mlcsq_adj_tm,
  mlcsq_setup_tac THEN mlcsq_rung_tac THEN
  USE_THEN "hyp" (fun h -> LABEL_TAC "ds"
    (MP (SPECL mlcsq_comm_vars ML_CUT_SQ_DOWN_CORNER) h)) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [USE_THEN "k0" MP_TAC THEN MESON_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if aconv (concl th) mlct_skb
    then LABEL_TAC "bsb" (CONJUNCT1
           (GEN_REWRITE_RULE I [cusp_form_bfam0_skew_block] th))
    else failwith "not the block") THEN
  MAP_EVERY X_GEN_TAC [mlcsq_y; mlcsq_x] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "xin")) THEN
  MLCM_USE ["ein'"; "yin"] (fun ths ->
    LABEL_TAC "ey" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["cpar'"; "ey"] (fun ths -> LABEL_TAC "eyp"
    (MATCH_MP (REWRITE_RULE[SUBSET] (el 0 ths)) (el 1 ths))) THEN
  MLCM_USE ["ein"; "cpar"; "xin"] (fun ths -> LABEL_TAC "exp"
    (MATCH_MP (REWRITE_RULE[SUBSET] (el 1 ths))
              (MATCH_MP (el 0 ths) (el 2 ths)))) THEN
  MLCM_USE ["m3"; "yin"; "ds"; "eyp"; "esfix'"; "ey"; "m2"; "xin"]
   (fun ths ->
    let t i = el i ths in
    let dfix = SYM(CONV_RULE(LAND_CONV(SUBS_CONV[MATCH_MP (t 4) (t 5)]))
                 (MATCH_MP (t 2) (t 3))) in
    SUBST1_TAC(TRANS (MATCH_MP (t 0) (t 1)) dfix) THEN
    SUBST1_TAC(MATCH_MP (t 6) (t 7))) THEN
  REWRITE_TAC[mlrsq_up; mlrsq_down] THEN
  MATCH_MP_TAC MLRCOMB_COMB_ADJOINT THEN mlcsq_ants_tac);;

let ML_CUT_COMM_SQ = prove
 (mlcsq_comm_tm,
  mlcsq_setup_tac THEN
  USE_THEN "hyp" (fun h ->
    let f th = MP (SPECL mlcsq_comm_vars th) h in
    LABEL_TAC "c1" (f ML_CUT_SQ_C1) THEN LABEL_TAC "c2" (f ML_CUT_SQ_C2) THEN
    LABEL_TAC "c3" (f ML_CUT_SQ_ADJ)) THEN
  CONJ_TAC THENL [USE_THEN "c1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "c2" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "c3" ACCEPT_TAC; ALL_TAC] THEN
  ASSUME_TAC mlcsq_u_in THEN
  SUBGOAL_THEN (list_mk_icomb "ring_unit" [mlcsq_o; mlcsq_u])
  (LABEL_TAC "uu") THENL
   [MP_TAC(ISPECL [mlcsq_o; rand mlcsq_u; mlcsq_var "p"]
      LOCAL_RING_UNIT_OF_NUM_COPRIME) THEN
    MLCM_USE ["oloc"; "pnu"] (fun ths -> REWRITE_TAC ths) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPECL [mlcsq_var "p"; `{q:num}`] MLXP_SCALAR_COPRIME) THEN
    REWRITE_TAC[NPRODUCT_SING; FINITE_SING; IN_SING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MLCM_USE ["pp"; "pne2"; "k0"] (fun ths -> REWRITE_TAC ths) THEN
    USE_THEN "insp'" (MP_TAC o SPEC mlcsq_q) THEN
    REWRITE_TAC[IN_INSERT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_icomb "ring_unit"
     [mlcsq_o; list_mk_icomb "ring_mul" [mlcsq_o; mlcsq_u; mlcsq_u]])
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN
    USE_THEN "uu" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (let mo = mlct_parse mlcm_s_mo and eo = mlct_parse mlct_s_eo
   and xs = mlct_parse mlct_s_xs and s = mlct_parse mlct_s_s
   and mx = mlct_parse mlct_s_mx and up = mlcsq_up in
   MP_TAC(BETA_RULE(ISPECL
    [mlcsq_o; mo; eo; mlcsq_bl; mlcsq_xop; xs; up mo; up eo; up mlcsq_bl;
     up mlcsq_xop; up xs; mlcsq_im; mlcsq_jm; mlcsq_u]
    MLCF_RUNG_ADJOINTS)) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th ->
     let cs = CONJUNCTS th in
     ASSUME_TAC(el 3 cs) THEN ASSUME_TAC(el 4 cs)) THEN
   MP_TAC(BETA_RULE(ISPECL
    [mlcsq_o; mx; mo; eo; s; up mo; up eo; up s; mlcsq_im; mlcsq_jm;
     list_mk_icomb "ring_mul" [mlcsq_o; mlcsq_u; mlcsq_u]]
    MLCF_RUNG_CUT)) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th ->
     let cs = CONJUNCTS th in ACCEPT_TAC(CONJ (el 0 cs) (el 2 cs)))));;

the_interface := ml_aut_cut_comm_sq_saved_interface;;
type_invention_error := ml_aut_cut_comm_sq_saved_tie;;
