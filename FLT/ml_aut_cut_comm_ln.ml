(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE CUT AND THE MAPS OF A RUNG  *)
(* OF LINE TYPE (level N to N q at a prime q that does not divide N).        *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut.ml at the two levels: the           *)
(* corner realizations (eT,bT,n,es,ms,i0,pik,e) of the level N = N0 m^2 and  *)
(* (eT',..,e') of the level N q = (N0 q) m^2, m the product of INs (the same *)
(* inserted set at both levels; q joins the set LT of the primes of line     *)
(* type); one family bs with the skew block; X, X' the operators of the      *)
(* central elements on Mo, Mo', Xs, Xs' their adjoints for the pairings of   *)
(* bs, and A, A' the cuts (the stable images of Xs o X and Xs' o X'). The    *)
(* maps io : Mo -> Mo' and jo : Mo' -> Mo are those of the rung of line type *)
(* (FLT/ml_aut_rungln.ml): for an operator Aq of the operator algebra        *)
(* of the level N that acts on the corner as an element a of the local       *)
(* Hecke algebra, e' (io x) = up (e x) and e (jo y) = es i0 (down (e' y))    *)
(* with up = mlrln_up N q Aq = i_1 o Aq - i_q and down = mlrln_down N q Aq = *)
(* Aq o j_q - j_1.                                                           *)
(*                                                                           *)
(* ML_CUT_COMM_LN: X' (io x) = io (X x) on Mo; jo (X' y) = X (jo y) on Mo';  *)
(* jo is adjoint to io for the pairings of bs; io maps A into A' and jo maps *)
(* A' into A.                                                                *)
(*                                                                           *)
(* How the proof goes. The operator of INs passes the degeneracy maps i_d    *)
(* and j_d, d = 1, q (ML_XI_LEVEL_LEGS). The idempotents: es' i0' o i_d =    *)
(* es' i0' o i_d o es i0 on the classes of the level N (MLCLN_LEG_           *)
(* SEPARATION, by MLSEP_CORNER_SEPARATION of FLT/ml_aut_cut_sep.ml: a        *)
(* generator T_l of the level N has the partner T_l of the level N q with    *)
(* the same residue, a diamond the partner 1); so es' i0' o up = up o es i0, *)
(* because up maps the corner into the corner (the equation of io), and by   *)
(* the adjunctions of the block (j_q is adjoint to i_1, down to up)          *)
(* down o es' i0' = es i0 o down and j_q maps the corner into the corner, on *)
(* the parabolic classes. On the corner Aq passes es i0 o XI because X       *)
(* passes the action of a (ML_CUT_HECKE). The two commutations follow        *)
(* through the embeddings e, e'; then the adjoints and the cuts as for the   *)
(* insert rung (MLCF_RUNG_ADJOINTS, MLCF_RUNG_CUT with the scalar 1).        *)
(*                                                                           *)
(* The first section holds a general lemma.                                  *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_comm_ln_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_comm_sq.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_rungln.ml";;

let ml_aut_cut_comm_ln_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. The operator of a level passes the degeneracy maps: for a finite set   *)
(* sq of primes not dividing N, m their product, and e prime to m, at        *)
(* coefficients ring_module k: for d dividing e the maps i_d and j_d         *)
(* between the levels N m^2 and (N e) m^2 intertwine the operators of sq of  *)
(* the levels N and N e.                                                     *)
(* ========================================================================= *)

let ML_XI_LEVEL_LEGS = prove
 (`!N sq (k:A ring) p e.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     ~(e = 0) /\ coprime(nproduct sq (\r. r),e)
     ==> (!d z. d divides e /\
                z IN group_carrier(FST(cohcarrier_h1
                       (N * nproduct sq (\r. r) EXP 2)
                       (group_carrier(unit_group(integer_mod_ring
                         (N * nproduct sq (\r. r) EXP 2))))
                       (ring_module k)))
                ==> ml_xi_level k p (N * e) sq
                      (cohcarrier_i_deg ((N * e) * nproduct sq (\r. r) EXP 2)
                        (group_carrier(unit_group(integer_mod_ring
                          ((N * e) * nproduct sq (\r. r) EXP 2)))) d z) =
                    cohcarrier_i_deg ((N * e) * nproduct sq (\r. r) EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        ((N * e) * nproduct sq (\r. r) EXP 2)))) d
                      (ml_xi_level k p N sq z)) /\
         (!d z. d divides e /\
                z IN group_carrier(FST(cohcarrier_h1
                       ((N * e) * nproduct sq (\r. r) EXP 2)
                       (group_carrier(unit_group(integer_mod_ring
                         ((N * e) * nproduct sq (\r. r) EXP 2))))
                       (ring_module k)))
                ==> cohcarrier_j_deg (N * nproduct sq (\r. r) EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (N * nproduct sq (\r. r) EXP 2))))
                      ((N * e) * nproduct sq (\r. r) EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        ((N * e) * nproduct sq (\r. r) EXP 2))))
                      d (ring_module k) (ml_xi_level k p (N * e) sq z) =
                    ml_xi_level k p N sq
                      (cohcarrier_j_deg (N * nproduct sq (\r. r) EXP 2)
                        (group_carrier(unit_group(integer_mod_ring
                          (N * nproduct sq (\r. r) EXP 2))))
                        ((N * e) * nproduct sq (\r. r) EXP 2)
                        (group_carrier(unit_group(integer_mod_ring
                          ((N * e) * nproduct sq (\r. r) EXP 2))))
                        d (ring_module k) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(nproduct sq (\r:num. r) = 0) /\ coprime(nproduct sq (\r. r),N * e)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[COPRIME_RMUL] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gmh" o CONJUNCT1) THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(LABEL_TAC "tor")] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ml_xi_level] THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ML_XI_IDEG;
    MATCH_MP_TAC ML_XI_JDEG] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. THE UPPER IDEMPOTENT AFTER A DEGENERACY MAP FORGETS THE COMPLEMENT OF  *)
(* THE LOWER ONE. In the setting of the rung of line type (the common        *)
(* antecedent, the link of the two systems and the two corner realizations,  *)
(* in the letters of FLT/ml_aut_rungln.ml): for every class z of the         *)
(* level N and d = 1, q,                                                     *)
(*   es' i0' (i_d z) = es' i0' (i_d (es i0 z)).                              *)
(* MLSEP_CORNER_SEPARATION at w = i_d: a generator T_l of the level N has    *)
(* the partner T_l of the level N q (l is not q), with the same residue      *)
(* because the two systems agree at l; a diamond has the partner 1, both     *)
(* with the residue 1.                                                       *)
(* ========================================================================= *)

let mlcln_s_leg d =
  "(cohcarrier_i_deg (N * q) " ^ mlrln_s_top "(N * q)" ^ " " ^ d ^ ")";;

let mlcln_sep_tm =
  let vs = mlrln_card_vs in
  let con d = mlrk_parse_ctx vs
   ("!z. z IN group_carrier (FST " ^ mlrln_s_h1 "N" ^ ") ==> es' i0' (" ^
    mlcln_s_leg d ^ " z) = es' i0' (" ^ mlcln_s_leg d ^ " (es i0 z))") in
  list_mk_forall(vs,mk_imp(list_mk_conj
    (mlrln_ant0 @ mlrln_link @ mlrln_corner @ mlrln_corner'),
    mk_conj(con "1",con "q")));;

(* The partners of the generators of the level N, with their residues.       *)
let MLCLN_PARTNER_TAC : tactic =
  X_GEN_TAC `gn:num+int` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[MLRCOMB_GENS_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lp") (LABEL_TAC "ldj"))))
   (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
  THENL
   [SUBGOAL_THEN
     `~(l:num = q) /\ INL l IN cohcarrier_gens (N * q) sp /\
      (thetabar':num+int->K) (INL l) = (thetabar:num+int->K) (INL l)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum";
                  distinctness "sum"; UNWIND_THM1] THEN
      MLRK_USE ["pq"; "qn"; "qsp"; "tbo"; "tbn"; "lp"; "ldj"]
       (fun ths -> MP_TAC(end_itlist CONJ ths)) THEN
      MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; DIVIDES_RMUL];
      ALL_TAC] THEN
    MLRK_CTX_TAC
     ["RESTRICTION (group_carrier (FST " ^ mlrln_s_h1 "(N * q)" ^
      ")) (cohcarrier_op_family (N * q) " ^ mlrln_s_top "(N * q)" ^
      " (ring_module O) (INL l))"] (fun tms -> EXISTS_TAC (hd tms)) THEN
    USE_THEN "gnt'" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "pikg" (fun th -> USE_THEN "pikg'" (fun th' ->
      ASM_SIMP_TAC[th; th'])) THEN
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "tl" (fun th ->
      ASM_SIMP_TAC[RESTRICTION; COHCARRIER_OP_FAMILY; th]);
    MLRK_CTX_TAC ["ring_1 " ^ mlrln_s_tb "(N * q)"]
     (fun tms -> EXISTS_TAC (hd tms)) THEN
    REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
      USE_THEN "dia" (fun th -> USE_THEN "o1'" (fun o1 ->
        ASM_SIMP_TAC[th; o1]));
      ALL_TAC] THEN
    MLRK_CTX_TAC
     ["O"; "N"; "sp"; "FST(ring_module O)"; "SND(ring_module O)"; "d"]
     (fun tms -> MLRLN_USE_TAC []
       (REWRITE_RULE[PAIR; MODULE_RING_MODULE]
         (ISPECL tms COHCARRIER_OP_FAMILY_DIAMOND_EQ_RING_1))) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "chi" (fun th -> USE_THEN "chi'" (fun th' -> REWRITE_TAC
     [BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th);
      BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th')]))];;

(* The instance of the separation lemma at one leg.                          *)
let mlcln_leg_tac (d:string) : tactic =
  MLRK_CTX_TAC
   ["O"; "FST " ^ mlrln_s_h1 "N"; "SND " ^ mlrln_s_h1 "N";
    "cohcarrier_gens N sp";
    "cohcarrier_op_family N " ^ mlrln_s_top "N" ^ " (ring_module O)";
    "FST " ^ mlrln_s_h1 "(N * q)"; "SND " ^ mlrln_s_h1 "(N * q)";
    "cohcarrier_gens (N * q) sp";
    "cohcarrier_op_family (N * q) " ^ mlrln_s_top "(N * q)" ^
    " (ring_module O)";
    "k"; "pl"; mlcln_s_leg d ^ ":(int^2^2->R)->(int^2^2->R)";
    "n"; "es"; "ms"; "i0"; "pik"; "n'"; "es'"; "ms'"; "i0'"; "pik'"]
   (fun tms ->
      let th = REWRITE_RULE[PAIR] (ISPECL tms MLSEP_CORNER_SEPARATION) in
      SUBGOAL_THEN (el 18 (conjuncts(lhand(concl th)))) ASSUME_TAC THENL
       [MLCLN_PARTNER_TAC; ALL_TAC] THEN
      MLRLN_USE_TAC [] th) THEN
  DISCH_THEN ACCEPT_TAC;;

let MLCLN_LEG_SEPARATION = prove
 (mlcln_sep_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_ant0 @ mlrln_lab_link @ mlhk_lab_corner @ mlrln_lab_corner')) THEN
  MLRLN_TWO_LEVELS_TAC THEN
  CONJ_TAC THENL [mlcln_leg_tac "1"; mlcln_leg_tac "q"]);;

(* ========================================================================= *)
(* 3. THE STATEMENT. The upper level: the level N * q, the set q INSERT LT   *)
(* and the number N0 * q in the place of N, LT and N0, a prime on the        *)
(* letters that depend on the level; INs stays.                              *)
(* ========================================================================= *)

let mlcln_q = `q:num`;;
let mlcln_var (s:string) =
  find (fun v -> fst(dest_var v) = s) mlct_vars;;
let mlcln_prime (v:term) = let n,ty = dest_var v in mk_var(n ^ "'",ty);;
let mlcln_lev_vars =
  map mlcln_var ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0";
                "pik"; "e"; "Ti"; "sT"; "eI"];;
let mlcln_up : term -> term =
  vsubst ([`(N:num) * q`,mlcln_var "N";
           `(q:num) INSERT (LT:num->bool)`,mlcln_var "LT";
           `(N0:num) * q`,mlcln_var "N0"] @
          map (fun v -> mlcln_prime v,v) mlcln_lev_vars);;

(* The link of the two systems (q is a prime of sp that does not divide N;   *)
(* the systems agree outside sp and on the primes of N), the element a of    *)
(* the local Hecke algebra and its operator on the classes, the two maps,    *)
(* from the statement of the rung MLRLN_RUNG_MAPS_UP: its antecedents 17,    *)
(* 18, 19, 21, 22 and 65 (counted from 0); its three witnesses; the clauses  *)
(* 1, 2 (the operator), 4, 5 (the maps are linear) and 11, 12 (what the maps *)
(* are) of the twelve under them.                                            *)
let mlcln_link,mlcln_ain,mlcln_wit,mlcln_maps =
  let b = snd(strip_forall(concl MLRLN_RUNG_MAPS_UP)) in
  let ants = conjuncts(lhand b) in
  let wit,cb = strip_exists(rand b) in
  let cl = conjuncts cb in
  if length ants <> 70 || length wit <> 3 || length cl <> 12
  then failwith "mlcln: the shape of the rung statement" else
  map (fun i -> el i ants) [17; 18; 19; 21; 22],el 65 ants,wit,
  map (fun i -> el i cl) [0; 1; 3; 4; 10; 11];;
let mlcln_aop = el 0 mlcln_wit and mlcln_io = el 1 mlcln_wit
and mlcln_jo = el 2 mlcln_wit;;
let mlcln_a = rand(rator mlcln_ain);;

(* The pieces of the two levels, as in the statement for the insert rung.    *)
let mlcln_setify (l:term list) =
  rev(itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc)
             (rev l) []);;
let mlcln_beta (t:term) = rand(concl(REDEPTH_CONV BETA_CONV t));;
let mlcln_xin = mlct_parse (mlct_s_in "x");;
let mlcln_x = rand(rator mlcln_xin);;
let mlcln_y = mk_var("y",type_of mlcln_x);;
let mlcln_in (lev:term->term) (v:term) =
  vsubst [v,mlcln_x] (lev mlcln_xin);;
let mlcln_xop = mlct_parse mlct_s_x
and mlcln_bl = mlct_parse mlct_s_bl
and mlcln_cut = mlct_parse mlct_s_a;;

(* The statement: the 49 conditions at each of the two levels (what both     *)
(* share stands once), the link, a in the local Hecke algebra, the six       *)
(* clauses on its operator and on io, jo; then: X' o io = io o X and         *)
(* jo o X' = X o jo, jo is adjoint to io for the pairings of bs, io maps the *)
(* cut into the cut and jo maps it back.                                     *)
let mlcln_comm_vars,mlcln_comm_hyps,mlcln_comm_clauses =
  let up = mlcln_up in
  let io = mlcln_io and jo = mlcln_jo and x = mlcln_x and y = mlcln_y in
  let xop = mlcln_xop and xop' = up mlcln_xop in
  let mem v s = list_mk_icomb "IN" [v; s] in
  let c1 = mk_forall(x,mk_imp(mlcln_in I x,
             mk_eq(mk_comb(xop',mk_comb(io,x)),mk_comb(io,mk_comb(xop,x)))))
  and c2 = mk_forall(y,mk_imp(mlcln_in up y,
             mk_eq(mk_comb(jo,mk_comb(xop',y)),mk_comb(xop,mk_comb(jo,y)))))
  and adj = list_mk_forall([y; x],
             mk_imp(mk_conj(mlcln_in up y,mlcln_in I x),
               mk_eq(mlcln_beta(list_mk_comb(mlcln_bl,[mk_comb(jo,y); x])),
                     mlcln_beta(list_mk_comb(up mlcln_bl,
                                             [y; mk_comb(io,x)])))))
  and i1 = mk_forall(x,mk_imp(mem x mlcln_cut,
             mem (mk_comb(io,x)) (up mlcln_cut)))
  and i2 = mk_forall(y,mk_imp(mem y (up mlcln_cut),
             mem (mk_comb(jo,y)) mlcln_cut)) in
  let hyps = mlcln_setify
   (mlct_hyps @ map up mlct_hyps @ mlcln_link @ [mlcln_ain] @ mlcln_maps) in
  let vars = mlct_vars @ map mlcln_prime mlcln_lev_vars @
             [mlcln_q; mlcln_a; mlcln_aop; io; jo] in
  let cls = [c1; c2; adj; i1; i2] in
  let body = mk_imp(list_mk_conj hyps,list_mk_conj cls) in
  if subtract (frees body) vars <> []
  then failwith "mlcln: free variables of the statement" else
  vars,hyps,cls;;

(* The whole statement, and the statement of clause i alone (from 0).        *)
let mlcln_comm_tm =
  list_mk_forall(mlcln_comm_vars,
    mk_imp(list_mk_conj mlcln_comm_hyps,list_mk_conj mlcln_comm_clauses));;
let mlcln_clause_tm (i:int) =
  list_mk_forall(mlcln_comm_vars,
    mk_imp(list_mk_conj mlcln_comm_hyps,el i mlcln_comm_clauses));;

(* ========================================================================= *)
(* 4. THE TWO LEVELS. One more fact of the corner of one level, read off as  *)
(* the facts of MLCSQ_FACTS are: e maps Mo onto the corner ("esur"). After   *)
(* the conditions are split: each of them is an assumption; the facts of     *)
(* MLCSQ_FACTS and "esur" carry their labels at the lower level and the      *)
(* labels with a prime at the upper level; the clauses of ML_CUT_SPLIT are   *)
(* s0, s1, .. (primed above), those of ML_CUT_PAIRING g0, g1, .., those of   *)
(* ML_CUT_HECKE of the lower level h0, h1, ..; the level equations are lev,  *)
(* lev'; the link is k0 to k4; "ain" says that a lies in the local Hecke     *)
(* algebra; the clauses on its operator and on io, jo are m0 to m5; Mo and   *)
(* Mo' are finitely generated over O (mofg, mofg'); the whole antecedent is  *)
(* hyp.                                                                      *)
(* ========================================================================= *)

let mlcln_fact_tm =
  let gl = list_mk_forall(mlct_vars,
             mk_imp(list_mk_conj mlct_hyps,mk_var("mlcln_goal",bool_ty))) in
  let _,gls,_ = mlcsq_fact_tac ([],gl) in
  list_mk_forall(mlct_vars,
    mk_imp(list_mk_conj mlct_hyps,concl(assoc "esur" (fst(hd gls)))));;

let MLCLN_FACTS = mlxp_prove
 (mlcln_fact_tm,
  mlcsq_fact_tac THEN USE_THEN "esur" ACCEPT_TAC);;

let mlcln_setup_tac : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    let cs = CONJUNCTS hyp in
    let pick t = find (fun th -> aconv (concl th) t) cs in
    let picks tms = end_itlist CONJ (map pick tms) in
    let uvars = map mlcln_up mlct_vars in
    let lo = picks mlct_hyps and hi = picks (map mlcln_up mlct_hyps) in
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
    LABEL_TAC "esur" (MP (SPECL mlct_vars MLCLN_FACTS) lo) THEN
    lab (fun i -> "s" ^ i)
        (CONJUNCTS(MP (SPECL mlct_vars ML_CUT_SPLIT) lo)) THEN
    lab (fun i -> "s" ^ i ^ "'")
        (CONJUNCTS(MP (SPECL uvars ML_CUT_SPLIT) hi)) THEN
    LABEL_TAC "lev" (pick mlxp_lev) THEN
    LABEL_TAC "lev'" (pick (mlcln_up mlxp_lev)) THEN
    lab (fun i -> "k" ^ i) (map pick mlcln_link) THEN
    LABEL_TAC "ain" (pick mlcln_ain) THEN
    lab (fun i -> "m" ^ i) (map pick mlcln_maps) THEN
    lab (fun i -> "g" ^ i)
        (CONJUNCTS(MP (SPECL mlct_vars ML_CUT_PAIRING) lo)) THEN
    lab (fun i -> "g" ^ i ^ "'")
        (CONJUNCTS(MP (SPECL uvars ML_CUT_PAIRING) hi)) THEN
    lab (fun i -> "h" ^ i)
        (CONJUNCTS(MP (SPECL mlct_vars ML_CUT_HECKE) lo)) THEN
    (let cb = el (index "cbas" mlct_labs) mlct_hyps in
     let fg th = MATCH_MP FINITE_FREE_MODULE_IMP_FINITELY_GENERATED
                  (REWRITE_RULE[GSYM finite_free_module] th) in
     LABEL_TAC "mofg" (fg (pick cb)) THEN
     LABEL_TAC "mofg'" (fg (pick (mlcln_up cb)))));;

(* Terms: the coefficient ring as a module, the classes of the level N, the  *)
(* maps up and down, the idempotent es i0, a class.                          *)
let mlcln_o = mlcln_var "O";;
let mlcln_rm = mlct_parse "ring_module O";;
let mlcln_h1c = mlct_parse ("group_carrier (FST " ^ mlcm_s_h1 "O" ^ ")");;
let mlcln_upm,mlcln_dnm,mlcln_es0 =
  let r4 = rhs(rand(snd(dest_forall(el 4 mlcln_maps))))
  and r5 = rhs(rand(snd(dest_forall(el 5 mlcln_maps)))) in
  rator r4,rator(rand r5),rator r5;;
let mlcln_cls =
  mk_var("z",type_of(rand(rhs(rand(snd(dest_forall(el 5 mlcln_maps)))))));;

(* q is not 0 ("q0") and is prime to the product of INs; the operator        *)
(* algebra of the level N: its product is the composition ("tml"), its       *)
(* elements map classes to classes ("tin") and are linear ("thm"); the       *)
(* levels N and N q are comparable at 1 and at q ("le1", "leq"); the         *)
(* degeneracy maps ("i1", "iq", "j1", "jq"); the two separations ("sep1",    *)
(* "sepq"); the operator of INs passes i_d and j_d for d dividing q ("r1",   *)
(* "r2").                                                                    *)
let mlcln_rung_tac : tactic =
  SUBGOAL_THEN `~(q = 0) /\ coprime(nproduct INs (\r:num. r),q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "k0" MP_TAC THEN MESON_TAC[PRIME_0];
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      USE_THEN "k0" (fun th -> REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]) THEN
      USE_THEN "k1" MP_TAC THEN USE_THEN "lev" (SUBST1_TAC o SYM) THEN
      MESON_TAC[DIVIDES_LMUL; DIVIDES_REXP; ARITH_RULE `~(2 = 0)`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [mlcln_o; mlcln_var "N"; mlcln_var "sp"]
    MLRSQ_LEVEL_FACTS) THEN
  ANTS_TAC THENL [USE_THEN "n0" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "tml" (el 9 cs) THEN LABEL_TAC "tin" (el 10 cs) THEN
    LABEL_TAC "thm" (el 11 cs)) THEN
  MLRLN_USE_TAC []
   (REWRITE_RULE[PAIR; MODULE_RING_MODULE] (ISPECL
     [mlcln_o; mlct_parse "FST(ring_module O)";
      mlct_parse "SND(ring_module O)"; mlcln_var "N"; mlcln_q;
      mlct_parse mlcm_s_top; mlcln_up (mlct_parse mlcm_s_top)]
     MLRLN_LEGS)) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["q0",0; "le1",2; "leq",3; "i1",6; "iq",7; "j1",8; "jq",9]) THEN
  MLRLN_USE_TAC [] (SPECL mlrln_card_vs MLCLN_LEG_SEPARATION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep1") (LABEL_TAC "sepq")) THEN
  MP_TAC(ISPECL
   [mlcln_var "N0"; mlcln_var "INs"; mlcln_o; mlcln_var "p"; mlcln_q]
   ML_XI_LEVEL_LEGS) THEN
  USE_THEN "lev" (fun th -> USE_THEN "lev'" (fun th' ->
    REWRITE_TAC[th; th'])) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2"))];;

(* es i0 (A z) = A (es i0 z) for a class z: both lie in the operator         *)
(* algebra, which is commutative and whose product is the composition.       *)
let mlcln_comm_rule (esin:thm) (ain:thm) (tml:thm) (zin:thm) =
  let tb = rand(rand(concl esin)) in
  let es = rand(rator(concl esin)) and a = rand(rator(concl ain)) in
  let z = rand(rator(concl zin)) in
  let sym = MP (ISPECL [tb; es; a] RING_MUL_SYM) (CONJ esin ain) in
  let l1 = MP (SPECL [es; a; z] tml) zin
  and l2 = MP (SPECL [a; es; z] tml) zin in
  TRANS (SYM l1) (TRANS (AP_THM sym z) l2);;

(* ========================================================================= *)
(* 5. THE IDEMPOTENTS AND THE MAP UP: es' i0' (up z) = up (es i0 z) for      *)
(* every class z of the level N. The upper idempotent after each leg forgets *)
(* the complement of the lower one, the operator of a commutes with es i0,   *)
(* and up (es i0 z) lies in the upper corner: es i0 z = e x for an x of Mo,  *)
(* and up (e x) = e' (io x).                                                 *)
(* ========================================================================= *)

let mlcln_s1_tm =
  let z = mlcln_cls in
  list_mk_forall(mlcln_comm_vars,
    mk_imp(list_mk_conj mlcln_comm_hyps,
      mk_forall(z,mk_imp(list_mk_icomb "IN" [z; mlcln_h1c],
        mk_eq(mk_comb(mlcln_up mlcln_es0,mk_comb(mlcln_upm,z)),
              mk_comb(mlcln_upm,mk_comb(mlcln_es0,z)))))));;

(* A definition at terms for its first variables, given by their names (the  *)
(* last variable stays). The definition of the map up at the letters.        *)
let mlcln_def_at (th:thm) (l:(string*term) list) =
  let vs = fst(strip_forall(concl th)) in
  ISPECL (map (fun v -> assoc (fst(dest_var v)) l)
              (fst(chop_list (length l) vs))) th;;
let mlcln_rung_letters =
  ["N",mlcln_var "N"; "q",mlcln_q; "am",mlcln_rm; "A",mlcln_aop];;
let mlcln_updef = mlcln_def_at mlrln_up mlcln_rung_letters;;

(* A chain of equations: the right side of the first is rewritten by the     *)
(* others in turn.                                                           *)
let mlcln_chain (th:thm) (eqs:thm list) =
  itlist (fun eq th -> CONV_RULE(RAND_CONV(SUBS_CONV[eq])) th) (rev eqs) th;;

let ML_CUT_LN_UP_CORNER = prove
 (mlcln_s1_tm,
  mlcln_setup_tac THEN mlcln_rung_tac THEN
  X_GEN_TAC mlcln_cls THEN DISCH_THEN(LABEL_TAC "zin") THEN
  USE_THEN "esur" (MP_TAC o SPEC (mk_comb(mlcln_es0,mlcln_cls))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "zin" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlcln_x
    (CONJUNCTS_THEN2 (LABEL_TAC "win") (LABEL_TAC "weq"))) THEN
  MLCM_USE ["zin"; "esin"; "m0"; "tml"; "tin"; "eshom"; "eshom'"; "i1";
            "iq"; "sep1"; "sepq"; "win"; "weq"; "m4"; "m2"; "ein'";
            "esfix'"] (fun ths ->
    let t i = el i ths in
    let z = mlcln_cls in
    let car th = MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th in
    let az = MATCH_MP (t 4) (CONJ (t 2) (t 0)) in
    let ez = MATCH_MP (car (t 5)) (t 0) in
    let aez = MATCH_MP (t 4) (CONJ (t 2) ez) in
    let i1 x = MATCH_MP (car (t 7)) x and iq x = MATCH_MP (car (t 8)) x in
    let esd = el 2 (mlrln_homfacts (t 6)) in
    let iow = MATCH_MP (REWRITE_RULE[FST] (car (t 14))) (t 11) in
    let fix = SUBS [t 12] (SUBS [MATCH_MP (t 13) (t 11)]
                (MATCH_MP (t 16) (MATCH_MP (t 15) iow))) in
    ACCEPT_TAC(mlcln_chain
     (REFL (mk_comb(mlcln_up mlcln_es0,mk_comb(mlcln_upm,z))))
     [SPEC z mlcln_updef;
      MATCH_MP esd (CONJ (i1 az) (iq (t 0)));
      MATCH_MP (t 9) az; MATCH_MP (t 10) (t 0);
      mlcln_comm_rule (t 1) (t 2) (t 3) (t 0);
      SYM(MATCH_MP esd (CONJ (i1 aez) (iq ez)));
      SYM(SPEC (mk_comb(mlcln_es0,z)) mlcln_updef); fix])));;

(* ========================================================================= *)
(* 6. THE FIRST COMMUTATION: X' (io x) = io (X x). Through e', with XI, XI'  *)
(* the operators of INs at the two levels and A the operator of a:           *)
(* e' (X' (io x)) = es' i0' (XI' (up (e x))) =                               *)
(* es' i0' (i_1 (XI (A (e x)))) - es' i0' (i_q (XI (e x))) =                 *)
(* es' i0' (i_1 (es i0 (XI (A (e x))))) - es' i0' (i_q (es i0 (XI (e x)))),  *)
(* and es i0 (XI (A (e x))) = A (e (X x)) because X passes the action of a;  *)
(* so it is es' i0' (up (e (X x))) = es' i0' (e' (io (X x))) = e' (io (X     *)
(* x)).                                                                      *)
(* ========================================================================= *)

let mlcln_cmod = el (index "cmod" mlct_labs) mlct_hyps;;

let ML_CUT_LN_C1 = prove
 (mlcln_clause_tm 0,
  mlcln_setup_tac THEN mlcln_rung_tac THEN
  USE_THEN "hyp" (fun h -> LABEL_TAC "cmod"
    (find (fun th -> aconv (concl th) mlcln_cmod) (CONJUNCTS h))) THEN
  X_GEN_TAC mlcln_x THEN DISCH_THEN(LABEL_TAC "xin") THEN
  MLCM_USE ["ein"; "csubs"; "xin"] (fun ths ->
    LABEL_TAC "ex" (MATCH_MP (el 1 ths) (MATCH_MP (el 0 ths) (el 2 ths)))) THEN
  MLCM_USE ["s1"; "xin"] (fun ths ->
    let t = MATCH_MP (el 0 ths) (el 1 ths) in
    LABEL_TAC "xx" (CONJUNCT1 t) THEN LABEL_TAC "exx" (CONJUNCT2 t)) THEN
  MLCM_USE ["m2"; "xin"; "xx"] (fun ths ->
    let mem = REWRITE_RULE[FST]
               (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths)) in
    LABEL_TAC "iox" (MATCH_MP mem (el 1 ths)) THEN
    LABEL_TAC "ioxx" (MATCH_MP mem (el 2 ths))) THEN
  USE_THEN "einj'" MATCH_MP_TAC THEN
  MLCM_USE ["s1'"; "iox"] (fun ths ->
    let t = MATCH_MP (el 0 ths) (el 1 ths) in
    CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1 t); ALL_TAC] THEN
    LABEL_TAC "ex'" (CONJUNCT2 t)) THEN
  CONJ_TAC THENL [USE_THEN "ioxx" ACCEPT_TAC; ALL_TAC] THEN
  MLCM_USE ["ex'"; "m4"; "xin"; "xx"; "exx"; "ex"; "m0"; "tin"; "xiO";
            "xiO'"; "eshom'"; "i1"; "iq"; "r1"; "sep1"; "sepq"; "ain";
            "cmod"; "s1"; "m1"; "h0"; "ein"; "csubs"; "ein'"; "esfix'";
            "ioxx"] (fun ths ->
    let t i = el i ths in
    let car th = MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th in
    let ex = t 5 in
    let aex = MATCH_MP (t 7) (CONJ (t 6) ex) in
    let xiex = MATCH_MP (car (t 8)) ex
    and xiaex = MATCH_MP (car (t 8)) aex in
    let exxh = MATCH_MP (t 22) (MATCH_MP (t 21) (t 3)) in
    let aexx = MATCH_MP (t 7) (CONJ (t 6) exxh) in
    let i1 x = MATCH_MP (car (t 11)) x and iq x = MATCH_MP (car (t 12)) x in
    let xid = el 2 (mlrln_homfacts (t 9))
    and esd = el 2 (mlrln_homfacts (t 10)) in
    let tm th = rand(rator(concl th)) in
    let leg d dv z = MP (SPECL [d; tm z] (t 13)) (CONJ dv z) in
    (* es i0 (XI (A (e x))) = A (e (X x)) *)
    let ax = MATCH_MP (MATCH_MP MODULE_SMUL (t 17)) (CONJ (t 16) (t 2)) in
    let la = SYM(SUBS [MATCH_MP (t 19) (t 3)]
              (SUBS [MATCH_MP (t 20) (CONJ (t 16) (t 2))]
                (SUBS [MATCH_MP (t 19) (t 2)]
                  (CONJUNCT2(MATCH_MP (t 18) ax))))) in
    ACCEPT_TAC(mlcln_chain (t 0)
     [MATCH_MP (t 1) (t 2);
      SPEC (tm ex) mlcln_updef;
      MATCH_MP xid (CONJ (i1 aex) (iq ex));
      leg `1` (SPEC mlcln_q DIVIDES_1) aex;
      leg mlcln_q (SPEC mlcln_q DIVIDES_REFL) ex;
      MATCH_MP esd (CONJ (i1 xiaex) (iq xiex));
      MATCH_MP (t 14) xiaex; MATCH_MP (t 15) xiex;
      la; SYM (t 4);
      SYM(MATCH_MP esd (CONJ (i1 aexx) (iq exxh)));
      SYM(SPEC (tm exxh) mlcln_updef);
      SYM(MATCH_MP (t 1) (t 3));
      MATCH_MP (t 24) (MATCH_MP (t 23) (t 25))])));;

(* ========================================================================= *)
(* 7. THE IDEMPOTENTS AND THE MAP DOWN. On the parabolic classes of the      *)
(* level N q: down (es' i0' z) = es i0 (down z). The forms of bs are left    *)
(* nondegenerate on the parabolic classes, up and down preserve these        *)
(* classes and are adjoint (MLRLN_UP_DOWN_ADJOINT), the idempotents preserve *)
(* them and are self-adjoint, and es' i0' o up = up o es i0                  *)
(* (MLSEP_ADJOINT_INTERTWINE).                                               *)
(* ========================================================================= *)

(* The parabolic classes and the full unit group of the level N, the form of *)
(* bs at the level N; the definition of the map down and the four            *)
(* degeneracy maps, as terms.                                                *)
let mlcln_w0 = mlct_parse mlct_s_pph;;
let mlcln_top = mlct_parse mlcm_s_top;;
let mlcln_bsn = mk_comb(mlct_bs,mlcln_var "N");;
let mlcln_dndef = mlcln_def_at mlrln_down mlcln_rung_letters;;
let mlcln_i1,mlcln_iq =
  let r = rhs(snd(strip_forall(concl mlcln_updef))) in
  rator(lhand r),rator(rand r);;
let mlcln_jq,mlcln_j1 =
  let r = rhs(snd(strip_forall(concl mlcln_dndef))) in
  rator(rand(lhand r)),rator(rand r);;

(* The block of bs ("bsb"); its forms are left nondegenerate on the          *)
(* parabolic classes of the level N ("nd"); the idempotents preserve the     *)
(* parabolic classes ("esp", "esp'") and are self-adjoint on them ("essa",   *)
(* "essa'"); up and down preserve them and are adjoint ("upp", "dnp",        *)
(* "adj"); i_1 and j_q preserve them and are adjoint ("ip", "jp", "deg").    *)
let mlcln_par_tac : tactic =
  let up = mlcln_up and nn = mlcln_var "N" in
  let sa l1 l2 ths =
    let th = MATCH_MP MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT
              (end_itlist CONJ ths) in
    LABEL_TAC l1 (CONJUNCT1 th) THEN LABEL_TAC l2 (CONJUNCT2 th) in
  FIRST_ASSUM(fun th ->
    if aconv (concl th) mlct_skb
    then LABEL_TAC "bsb" (CONJUNCT1
           (GEN_REWRITE_RULE I [cusp_form_bfam0_skew_block] th))
    else failwith "not the block") THEN
  MLCM_USE ["bsb"; "n0"] (fun ths ->
    let b1 = CONJUNCT1(GEN_REWRITE_RULE I [cusp_form_bfam0_block]
               (el 0 ths)) in
    let h1 = mlct_parse (mlcm_s_h1 "O") in
    let ts = [nn; mlcln_top; mk_icomb(`FST:A#B->A`,h1);
              mk_icomb(`SND:A#B->B`,h1); mlcln_w0] in
    let ant = CONJ (el 1 ths) (CONJ (REFL mlcln_top)
               (CONJ (ISPEC h1 PAIR) (REFL mlcln_w0))) in
    LABEL_TAC "nd" (el 2 (CONJUNCTS (MP (SPECL ts b1) ant)))) THEN
  MLCM_USE ["bsb"; "n0"; "esin"] (sa "esp" "essa") THEN
  MLCM_USE ["bsb"; "n0'"; "esin'"] (sa "esp'" "essa'") THEN
  MLRLN_USE_TAC
   [REFL mlcln_top; REFL (up mlcln_top); REFL mlcln_w0; REFL (up mlcln_w0)]
   (ISPECL
     [mlcln_o; mlct_bs; nn; mlcln_q; mlcln_var "sp"; mlcln_aop; mlcln_top;
      up mlcln_top; mlcln_w0; up mlcln_w0] MLRLN_UP_DOWN_ADJOINT) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "upp" (el 0 cs) THEN LABEL_TAC "dnp" (el 1 cs) THEN
    LABEL_TAC "adj" (el 2 cs)) THEN
  MLCM_USE ["le1"; "leq"; "n0'"; "q0"; "n0"; "bsb"] (fun ths ->
    let t i = el i ths in
    let fm = mk_icomb(`FST:A#B->A`,mlcln_rm)
    and sm = mk_icomb(`SND:A#B->B`,mlcln_rm) in
    let rw = REWRITE_RULE
     [PAIR; MODULE_RING_MODULE; CARRIER_SUBGROUP_OF; ARITH_EQ; MULT_CLAUSES;
      t 0; t 1; t 2; t 3; MP (SPECL [nn; mlcln_q] DIV_MULT) (t 4)] in
    LABEL_TAC "ip" (rw (ISPECL
     [mlcln_o; nn; up nn; mlcln_top; up mlcln_top; `1`; fm; sm]
     MLRCOMB_I_DEG_MEM_PARABOLIC_HOMS)) THEN
    LABEL_TAC "jp" (rw (ISPECL
     [mlcln_o; nn; mlcln_top; up nn; up mlcln_top; mlcln_q; fm; sm]
     COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS)) THEN
    LABEL_TAC "deg" (rw (SPECL
     [nn; up nn; mlcln_top; up mlcln_top; `1`; mlcln_q; mlcln_w0;
      up mlcln_w0]
     (CONJUNCT2(GEN_REWRITE_RULE I [cusp_form_bfam0_block] (t 5))))));;

(* down o es' i0' = es i0 o down on the parabolic classes of the upper       *)
(* level.                                                                    *)
let mlcln_ds_tm =
  let z = mlcln_cls and dn = mlcln_dnm in
  list_mk_forall(mlcln_comm_vars,
    mk_imp(list_mk_conj mlcln_comm_hyps,
      mk_forall(z,mk_imp(list_mk_icomb "IN" [z; mlcln_up mlcln_w0],
        mk_eq(mk_comb(dn,mk_comb(mlcln_up mlcln_es0,z)),
              mk_comb(mlcln_es0,mk_comb(dn,z)))))));;

let ML_CUT_LN_DOWN_CORNER = prove
 (mlcln_ds_tm,
  mlcln_setup_tac THEN mlcln_rung_tac THEN mlcln_par_tac THEN
  USE_THEN "hyp" (fun h -> LABEL_TAC "s1f"
    (MP (SPECL mlcln_comm_vars ML_CUT_LN_UP_CORNER) h)) THEN
  MP_TAC(ISPECL
   [mlcln_bsn; mlcln_up mlcln_bsn; mlcln_w0; mlcln_up mlcln_w0;
    mlcln_upm; mlcln_dnm; mlcln_es0; mlcln_up mlcln_es0]
   MLSEP_ADJOINT_INTERTWINE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "nd" ACCEPT_TAC;
    USE_THEN "upp" ACCEPT_TAC;
    USE_THEN "dnp" ACCEPT_TAC;
    USE_THEN "esp" ACCEPT_TAC;
    USE_THEN "esp'" ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "adj" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "essa" ACCEPT_TAC;
    USE_THEN "essa'" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "s1f" MATCH_MP_TAC THEN
    MATCH_MP_TAC MLT1_PARABOLIC_IN_H1 THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* 8. j_q MAPS THE UPPER CORNER INTO THE LOWER: for a parabolic class z of   *)
(* the level N q, j_q (es' i0' z) = es i0 (j_q (es' i0' z)). The map         *)
(* es' i0' o i_1 has the adjoint j_q o es' i0' (the block: j_q is adjoint to *)
(* i_1; es' i0' is self-adjoint), and es' i0' o i_1 = es' i0' o i_1 o es i0  *)
(* (the separation): MLSEP_ADJOINT_INTERTWINE with the identity above.       *)
(* ========================================================================= *)

let mlcln_jc_tm =
  let z = mlcln_cls in
  let jz = mk_comb(mlcln_jq,mk_comb(mlcln_up mlcln_es0,z)) in
  list_mk_forall(mlcln_comm_vars,
    mk_imp(list_mk_conj mlcln_comm_hyps,
      mk_forall(z,mk_imp(list_mk_icomb "IN" [z; mlcln_up mlcln_w0],
        mk_eq(jz,mk_comb(mlcln_es0,jz))))));;

let ML_CUT_LN_JQ_CORNER = prove
 (mlcln_jc_tm,
  mlcln_setup_tac THEN mlcln_rung_tac THEN mlcln_par_tac THEN
  (let z = mlcln_cls and es' = mlcln_up mlcln_es0 in
   let f = mk_abs(z,mk_comb(es',mk_comb(mlcln_i1,z)))
   and j = mk_abs(z,mk_comb(mlcln_jq,mk_comb(es',z))) in
   MP_TAC(BETA_RULE(ISPECL
    [mlcln_bsn; mlcln_up mlcln_bsn; mlcln_w0; mlcln_up mlcln_w0;
     f; j; mlcln_es0; mk_abs(z,z)] MLSEP_ADJOINT_INTERTWINE))) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "nd" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "esp'" MATCH_MP_TAC THEN
    USE_THEN "ip" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "jp" MATCH_MP_TAC THEN
    USE_THEN "esp'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "esp" ACCEPT_TAC;
    REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [mlcln_cls; mk_var("z1",type_of mlcln_cls)] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "xin")) THEN
    MLCM_USE ["deg"; "ip"; "jp"; "esp'"; "essa'"; "yin"; "xin"] (fun ths ->
      let t i = el i ths in
      let ey = MATCH_MP (t 3) (t 5) and ix = MATCH_MP (t 1) (t 6) in
      let d = MATCH_MP (t 0)
               (CONJ (t 6) (CONJ ey (CONJ ix (MATCH_MP (t 2) ey)))) in
      ACCEPT_TAC(TRANS d (MATCH_MP (t 4) (CONJ (t 5) ix))));
    USE_THEN "essa" ACCEPT_TAC;
    REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "sep1" MATCH_MP_TAC THEN
    MATCH_MP_TAC MLT1_PARABOLIC_IN_H1 THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* 9. THE SECOND COMMUTATION: jo (X' y) = X (jo y). Through e. With c =      *)
(* e' y, a class of the upper corner: j_q c lies in the lower corner, so     *)
(* j_q c = e w for a w of Mo, and down c is fixed by es i0. Then             *)
(* e (jo (X' y)) = es i0 (down (es' i0' (XI' c))) =                          *)
(* es i0 (down (XI' c)) = es i0 (Aq (XI (j_q c))) - es i0 (XI (j_1 c)) and   *)
(* e (X (jo y)) = es i0 (XI (down c)) =                                      *)
(* es i0 (XI (Aq (j_q c))) - es i0 (XI (j_1 c)); the first terms agree:      *)
(* es i0 (Aq (XI (e w))) = Aq (e (X w)) = es i0 (XI (Aq (e w))).             *)
(* ========================================================================= *)

(* The setup of the proof: the two lemmas on the map down ("ds", "jc"), the  *)
(* operator of INs of the upper level preserves the parabolic classes        *)
(* ("xip"); then, for y in Mo': the class c = e' y ("ey", "eyh", "eyp"),     *)
(* XI' c is parabolic ("xeyp"), j_q c and j_1 c are classes ("jqc", "j1c"),  *)
(* j_q c = e w with w in Mo ("win", "weq"), and the facts on X' y, jo y,     *)
(* jo (X' y), X (jo y) ("xy", "exy", "jy", "jxy", "xjy", "exjy").            *)
let mlcln_c2_setup_tac : tactic =
  USE_THEN "hyp" (fun h ->
    let f th = MP (SPECL mlcln_comm_vars th) h in
    LABEL_TAC "ds" (f ML_CUT_LN_DOWN_CORNER) THEN
    LABEL_TAC "jc" (f ML_CUT_LN_JQ_CORNER) THEN
    LABEL_TAC "cmod"
     (find (fun th -> aconv (concl th) mlcln_cmod) (CONJUNCTS h))) THEN
  MP_TAC(ISPECL
   [mlcln_up(mlcln_var "N0"); mlcln_var "INs"; mlcln_o; mlcln_var "p"]
   ML_XI_LEVEL_PARABOLIC) THEN
  USE_THEN "lev'" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "xip")] THEN
  X_GEN_TAC mlcln_y THEN DISCH_THEN(LABEL_TAC "yin") THEN
  MLCM_USE ["ein'"; "yin"] (fun ths ->
    LABEL_TAC "ey" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["csubs'"; "ey"] (fun ths ->
    LABEL_TAC "eyh" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["cpar'"; "ey"] (fun ths -> LABEL_TAC "eyp"
    (MATCH_MP (REWRITE_RULE[SUBSET] (el 0 ths)) (el 1 ths))) THEN
  MLCM_USE ["xip"; "eyp"] (fun ths ->
    LABEL_TAC "xeyp" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["jq"; "j1"; "eyh"] (fun ths ->
    let car th = MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th in
    LABEL_TAC "jqc" (MATCH_MP (car (el 0 ths)) (el 2 ths)) THEN
    LABEL_TAC "j1c" (MATCH_MP (car (el 1 ths)) (el 2 ths))) THEN
  MLCM_USE ["jc"; "eyp"; "esfix'"; "ey"] (fun ths ->
    LABEL_TAC "jfix" (SUBS [MATCH_MP (el 2 ths) (el 3 ths)]
                           (MATCH_MP (el 0 ths) (el 1 ths)))) THEN
  USE_THEN "jqc" (fun th -> USE_THEN "esur"
    (MP_TAC o SPEC (mk_comb(mlcln_es0,rand(rator(concl th)))))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "jqc" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlcln_x
    (CONJUNCTS_THEN2 (LABEL_TAC "win") (LABEL_TAC "weq0"))) THEN
  MLCM_USE ["weq0"; "jfix"] (fun ths ->
    LABEL_TAC "weq" (TRANS (el 0 ths) (SYM (el 1 ths)))) THEN
  MLCM_USE ["s1'"; "yin"] (fun ths ->
    let t = MATCH_MP (el 0 ths) (el 1 ths) in
    LABEL_TAC "xy" (CONJUNCT1 t) THEN LABEL_TAC "exy" (CONJUNCT2 t)) THEN
  MLCM_USE ["m3"; "yin"; "xy"] (fun ths ->
    let mem = REWRITE_RULE[FST]
               (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths)) in
    LABEL_TAC "jy" (MATCH_MP mem (el 1 ths)) THEN
    LABEL_TAC "jxy" (MATCH_MP mem (el 2 ths))) THEN
  MLCM_USE ["s1"; "jy"] (fun ths ->
    let t = MATCH_MP (el 0 ths) (el 1 ths) in
    LABEL_TAC "xjy" (CONJUNCT1 t) THEN LABEL_TAC "exjy" (CONJUNCT2 t));;

let ML_CUT_LN_C2 = prove
 (mlcln_clause_tm 1,
  mlcln_setup_tac THEN mlcln_rung_tac THEN mlcln_c2_setup_tac THEN
  USE_THEN "einj" MATCH_MP_TAC THEN
  CONJ_TAC THENL [USE_THEN "jxy" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "xjy" ACCEPT_TAC; ALL_TAC] THEN
  MLCM_USE ["m5"; "xy"; "exy"; "ds"; "xeyp"; "r2"; "eyh"; "eshom"; "xiO";
            "esfix"; "jqc"; "j1c"; "tin"; "m0"; "esin"; "tml"; "exjy";
            "yin"; "eyp"; "esfix'"; "ey"; "win"; "weq"; "s1"; "m1"; "h0";
            "ain"; "cmod"] (fun ths ->
    let t i = el i ths in
    let car th = MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th in
    let tm th = rand(rator(concl th)) in
    let esc = car (t 7) and xic = car (t 8) in
    let esd = el 2 (mlrln_homfacts (t 7))
    and xid = el 2 (mlrln_homfacts (t 8)) in
    let leg d dv z = MP (SPECL [d; tm z] (t 5)) (CONJ dv z) in
    let xjq = MATCH_MP xic (t 10) and xj1 = MATCH_MP xic (t 11) in
    let axjq = MATCH_MP (t 12) (CONJ (t 13) xjq)
    and ajq = MATCH_MP (t 12) (CONJ (t 13) (t 10)) in
    let idem z = MATCH_MP (t 9)
                  (ISPEC mlcln_es0 (MATCH_MP FUN_IN_IMAGE z)) in
    (* e (jo (X' y)) = es i0 (Aq (XI (j_q c))) - es i0 (XI (j_1 c)) *)
    let lth = mlcln_chain (MATCH_MP (t 0) (t 1))
     [t 2; MATCH_MP (t 3) (t 4); SPEC (tm (t 4)) mlcln_dndef;
      leg mlcln_q (SPEC mlcln_q DIVIDES_REFL) (t 6);
      leg `1` (SPEC mlcln_q DIVIDES_1) (t 6);
      MATCH_MP esd (CONJ axjq xj1);
      MATCH_MP esd (CONJ (MATCH_MP esc axjq) (MATCH_MP esc xj1));
      idem axjq; idem xj1] in
    (* e (X (jo y)) = es i0 (XI (Aq (j_q c))) - es i0 (XI (j_1 c)) *)
    let dfix = SYM(CONV_RULE(LAND_CONV(SUBS_CONV[MATCH_MP (t 19) (t 20)]))
                 (MATCH_MP (t 3) (t 18))) in
    let rth = mlcln_chain (t 16)
     [MATCH_MP (t 0) (t 17); dfix; SPEC (tm (t 6)) mlcln_dndef;
      MATCH_MP xid (CONJ ajq (t 11));
      MATCH_MP esd (CONJ (MATCH_MP xic ajq) xj1)] in
    (* Aq (e (X w)) = es i0 (XI (Aq (e w))) *)
    let xw = MATCH_MP (t 23) (t 21) in
    let aw = MATCH_MP (MATCH_MP MODULE_SMUL (t 27)) (CONJ (t 26) (t 21)) in
    let law = SUBS [MATCH_MP (t 24) (CONJUNCT1 xw)]
               (SUBS [MATCH_MP (t 25) (CONJ (t 26) (t 21))]
                 (SUBS [MATCH_MP (t 24) (t 21)]
                   (CONJUNCT2(MATCH_MP (t 23) aw)))) in
    (* es i0 (Aq (XI (j_q c))) = es i0 (XI (Aq (j_q c))) *)
    let mid = mlcln_chain (mlcln_comm_rule (t 14) (t 13) (t 15) xjq)
     [SYM (t 22); SYM(CONJUNCT2 xw); law; t 22] in
    ACCEPT_TAC(TRANS (mlcln_chain lth [mid]) (SYM rth))));;

(* ========================================================================= *)
(* 10. THE ADJOINTNESS AND THE CUT. bs N (e (jo y)) (e x) =                  *)
(* bs (N q) (e' y) (e' (io x)): e (jo y) = down (e' y) and e' (io x) =       *)
(* up (e x), and down is adjoint to up. Then the theorem: the adjoints and   *)
(* the cuts as for the insert rung, with the scalar 1.                       *)
(* ========================================================================= *)

let ML_CUT_LN_ADJ = prove
 (mlcln_clause_tm 2,
  mlcln_setup_tac THEN mlcln_rung_tac THEN mlcln_par_tac THEN
  USE_THEN "hyp" (fun h -> LABEL_TAC "ds"
    (MP (SPECL mlcln_comm_vars ML_CUT_LN_DOWN_CORNER) h)) THEN
  MAP_EVERY X_GEN_TAC [mlcln_y; mlcln_x] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "xin")) THEN
  MLCM_USE ["ein'"; "yin"] (fun ths ->
    LABEL_TAC "ey" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["cpar'"; "ey"] (fun ths -> LABEL_TAC "eyp"
    (MATCH_MP (REWRITE_RULE[SUBSET] (el 0 ths)) (el 1 ths))) THEN
  MLCM_USE ["ein"; "cpar"; "xin"] (fun ths -> LABEL_TAC "exp"
    (MATCH_MP (REWRITE_RULE[SUBSET] (el 1 ths))
              (MATCH_MP (el 0 ths) (el 2 ths)))) THEN
  MLCM_USE ["m5"; "yin"; "ds"; "eyp"; "esfix'"; "ey"; "m4"; "xin"]
   (fun ths ->
    let t i = el i ths in
    let dfix = SYM(CONV_RULE(LAND_CONV(SUBS_CONV[MATCH_MP (t 4) (t 5)]))
                 (MATCH_MP (t 2) (t 3))) in
    SUBST1_TAC(TRANS (MATCH_MP (t 0) (t 1)) dfix) THEN
    SUBST1_TAC(MATCH_MP (t 6) (t 7))) THEN
  USE_THEN "adj" MATCH_MP_TAC THEN
  CONJ_TAC THENL [USE_THEN "exp" ACCEPT_TAC; USE_THEN "eyp" ACCEPT_TAC]);;

(* The two commutations with the scalar 1 in front, as the lemma on the      *)
(* adjoints wants them: v = 1 v in a module.                                 *)
let mlcln_one = list_mk_icomb "ring_1" [mlcln_o];;
let mlcln_one_tac (v:term) (c:string) (hom:string) (md:string) : tactic =
  X_GEN_TAC v THEN DISCH_THEN(LABEL_TAC "vin") THEN
  MLCM_USE [c; "vin"; "s1"; hom; md] (fun ths ->
    let t i = el i ths in
    let mem = REWRITE_RULE[FST]
               (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (t 3)) in
    let one = BETA_RULE(MATCH_MP MODULE_1_SMUL (t 4)) in
    let eq = MATCH_MP (t 0) (t 1) in
    let u = rand(concl eq) in
    let uin =
      if is_comb u && rator u = mlcln_io
      then MATCH_MP mem (CONJUNCT1(MATCH_MP (t 2) (t 1)))
      else CONJUNCT1(MATCH_MP (t 2) (MATCH_MP mem (t 1))) in
    ACCEPT_TAC(TRANS eq (SYM(MATCH_MP one uin))));;

let ML_CUT_COMM_LN = prove
 (mlcln_comm_tm,
  mlcln_setup_tac THEN
  USE_THEN "hyp" (fun h ->
    let f th = MP (SPECL mlcln_comm_vars th) h in
    LABEL_TAC "c1" (f ML_CUT_LN_C1) THEN LABEL_TAC "c2" (f ML_CUT_LN_C2) THEN
    LABEL_TAC "c3" (f ML_CUT_LN_ADJ)) THEN
  CONJ_TAC THENL [USE_THEN "c1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "c2" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "c3" ACCEPT_TAC; ALL_TAC] THEN
  ASSUME_TAC(ISPEC mlcln_o RING_1) THEN
  SUBGOAL_THEN
   (list_mk_icomb "ring_unit"
     [mlcln_o; list_mk_icomb "ring_mul" [mlcln_o; mlcln_one; mlcln_one]])
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
  (let mo = mlct_parse mlcm_s_mo and eo = mlct_parse mlct_s_eo
   and xs = mlct_parse mlct_s_xs and s = mlct_parse mlct_s_s
   and mx = mlct_parse mlct_s_mx and up = mlcln_up in
   let adj = BETA_RULE(ISPECL
    [mlcln_o; mo; eo; mlcln_bl; mlcln_xop; xs; up mo; up eo; up mlcln_bl;
     up mlcln_xop; up xs; mlcln_io; mlcln_jo; mlcln_one]
    MLCF_RUNG_ADJOINTS) in
   let ants = conjuncts(lhand(concl adj)) in
   let n = length ants in
   SUBGOAL_THEN (el (n - 2) ants) ASSUME_TAC THENL
    [mlcln_one_tac mlcln_x "c1" "m2" "momod'"; ALL_TAC] THEN
   SUBGOAL_THEN (el (n - 1) ants) ASSUME_TAC THENL
    [mlcln_one_tac mlcln_y "c2" "m3" "momod"; ALL_TAC] THEN
   MP_TAC adj THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th ->
     let cs = CONJUNCTS th in
     ASSUME_TAC(el 3 cs) THEN ASSUME_TAC(el 4 cs)) THEN
   MP_TAC(BETA_RULE(ISPECL
    [mlcln_o; mx; mo; eo; s; up mo; up eo; up s; mlcln_io; mlcln_jo;
     list_mk_icomb "ring_mul" [mlcln_o; mlcln_one; mlcln_one]]
    MLCF_RUNG_CUT)) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th ->
     let cs = CONJUNCTS th in ACCEPT_TAC(CONJ (el 0 cs) (el 2 cs)))));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_comm_ln_saved_interface;;
type_invention_error := ml_aut_cut_comm_ln_saved_tie;;
