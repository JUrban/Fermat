(* ========================================================================= *)
(* Modularity lifting on rings of traces: THE MINIMAL LEVEL OF THE STRICT    *)
(* CHAIN on the side of the Hecke rings, at the letters of the cut, with the *)
(* Taylor-Wiles datum in Hecke form.                                         *)
(*                                                                           *)
(* THE LEVEL (FLT/ml_rt_chain2_strict_min.ml) is N0 * p, N0 squarefree       *)
(* and prime to p, for a curve that is multiplicative at p and not           *)
(* residually modular of any squarefree level prime to p. The levels of the  *)
(* strict chain carry the cut of their module by the operator of the central *)
(* element, whose ring TA is a quotient of the local Hecke algebra; the      *)
(* minimal level stands at the letters of a cut too: the cut with no         *)
(* inserted prime, which is the whole module.                                *)
(*                                                                           *)
(* MAIN STATEMENT. CHAIN3_MIN_STRICT: under the hypotheses of the minimal    *)
(* level of the strict chain (the frame of the lift, the front of the cut    *)
(* with a point at the level N, the six clauses of the representation over   *)
(* the local Hecke algebra, no inserted prime, p of line type, the strict    *)
(* clause over the ring of the cut, the system at Smin, the level and the    *)
(* set of the chain against Smin), at ThI ni := TA, hTI ni := \c. sA (hT c), *)
(* pTI ni := pTA, rT ni := \g. ring_matrix_map sA (rT g), FrI ni := the      *)
(* Frobenius elements outside sp, MoI ni := AG, eTI ni := the action of TA:  *)
(* the ring is a complete noetherian local O-algebra with residue field k,   *)
(* finite free over O; the module is not zero and finite free over O; the    *)
(* representation is adic, unramified outside Smin, reduces to r, has        *)
(* cyclotomic determinant, is strictly ordinary at p and unipotent on        *)
(* inertia at the primes of Smin other than p; the traces at the Frobenius   *)
(* elements generate the ring; FOR EVERY TAYLOR-WILES SET Q OF A LEVEL       *)
(* n >= 1 AWAY FROM Smin THERE IS A TAYLOR-WILES DATUM (ml_tw_datum of       *)
(* FLT/ml_rt_defs.ml, with a lift of the type (Smin,Q,{},zl,1)), for         *)
(* every family zl of scalars; the type of the rings is infinite. These are  *)
(* the nineteen clauses of CHAIN2_MIN_STRICT with the Taylor-Wiles datum in  *)
(* the place of the Taylor-Wiles antecedent of the universal rings. ONE      *)
(* ANTECEDENT stands in front of the hypotheses: the clause on the newforms  *)
(* of the Taylor-Wiles levels (every point of the trace ring carries a       *)
(* newform new at p), kept as an antecedent as in CHAIN2_MIN_STRICT.         *)
(*                                                                           *)
(* HOW THE PROOF GOES: as mlc4_min_derive of FLT/                            *)
(* ml_rt_chain2_strict_min.ml, by rules, from the same pools (the facts of   *)
(* the level, the forms of the clauses of the representation, the            *)
(* isomorphism psi of MLJP_CORNER_SP at the letters of the cut), with        *)
(* ML_T3H_STRICT at Th := TA, hT := \c. sA (hT c), rhoT := the pushed        *)
(* representation, Mo := AG, N the level, sp := Smin, sp' := the set of the  *)
(* chain.                                                                    *)
(*                                                                           *)
(* The statement is built by code. No constant is defined. The file pins the *)
(* numeral priorities after its needs lines and restores the interface at    *)
(* its end.                                                                  *)
(* ========================================================================= *)

let ml_rt_chain3_min_strict_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The letters of the cut (mlc4_o, mlc4_ta, mlc4_hta, mlc4_pta, mlc4_ra,     *)
(* mlc4_ag, mlc4_ea, mlc4_th, mlc4_ht, mlc4_tyz, mlc4_tyx), the hypotheses   *)
(* (mlc4_min_hyps), the facts and forms of the level (mlc4_min_facts,        *)
(* mlc4_min_forms, mlc4_min_psi), mlc4_beta, MLC4_INFINITE_POWERSET; in its  *)
(* closure the cut (mlcw_vars, mlct_phyps), MLJP_CORNER_SP, the tools of the *)
(* minimal level of a chain (FLT/ml_rt_chain_min.ml).                        *)
needs "FLT/ml_rt_chain2_strict_min.ml";;
type_invention_error := false;;
(* mlc7_t3h_at, mlc7_zl; in its closure ML_T3H_STRICT (FLT/                  *)
(* ml_aut_t3h.ml), mlc7_min_clauses (FLT/ml_rt_chain3_fold.ml).              *)
needs "FLT/ml_rt_chain3_min.ml";;
type_invention_error := true;;

let ml_rt_chain3_min_strict_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* Section 1. The statement.                                                 *)
(* ========================================================================= *)

(* The letters of the minimal level at the cut, in the letters of the texts. *)

let mlc7s_letters =
  ["Th",mlc4_ta; "hT",mlc4_hta; "pT",mlc4_pta; "rhoT",mlc4_ra;
   "Fr",mlrsqt_frobset; "Mo",mlc4_ag; "eT",mlc4_ea];;

(* The seventeen texts of the minimal level at these letters, at the types   *)
(* of the cut and with O for the coefficient ring, in beta normal form.      *)

let mlc7s_texts =
  let tyin = [mlc4_tyz,`:T`; mlc4_tyx,`:X`; `:R`,`:L`] in
  map (fun c ->
    let c' = vsubst [mlc4_o,`l:R ring`] (inst tyin c) in
    let fv = frees c' in
    mlc4_beta
     (vsubst (mapfilter (fun (s,t) -> t,mlrsqt_var fv s) mlc7s_letters) c'))
    (mlc7_min_clauses false);;

(* The Taylor-Wiles theorem in Hecke form at the letters of the cut; psi =   *)
(* the isomorphism of the modules at the two sets of primes.                 *)

let mlc7s_t3h_at (vars:term list) (more:(string*term) list) =
  let fv = mlrsqt_var mlcw_vars in
  mlc7_t3h_at vars mlc7s_letters
   (["l",mlc4_o; "N",fv "N"; "sp",mlc4_smin; "thetabar",fv "thetabar";
     "sp'",fv "sp"; "zl",mlc7_zl] @ more) ML_T3H_STRICT;;

let mlc7s_is_newp (t:term) =
  can (find_term (fun u ->
    is_const u && fst(dest_const u) = "ia_tw_alpha")) t;;

(* The nineteen conclusions; the variables; the clause on the newforms of    *)
(* the Taylor-Wiles levels.                                                  *)

let mlc7s_targets,mlc7s_vars0,mlc7s_newp =
  let t3i = mlc7s_t3h_at mlcw_vars [] in
  let t3c = mk_forall(mlc7_zl,mlc4_beta(rand(concl t3i))) in
  let inf = mk_comb(mk_const("INFINITE",[mlc4_tyz,`:A`]),
                    mk_const("UNIV",[mlc4_tyz,`:A`])) in
  let targets = mlc7s_texts @ [t3c; inf] in
  let fvs = frees(list_mk_conj(mlc4_min_hyps @ targets)) in
  let vars0 = mlcw_vars @
    sort (fun a b -> compare (fst(dest_var a)) (fst(dest_var b)) < 0)
         (subtract fvs mlcw_vars) in
  let newp = find mlc7s_is_newp
    (conjuncts(lhand(concl(mlc7s_t3h_at vars0 [])))) in
  if length targets <> 19 then failwith "mlc7s: nineteen clauses"
  else targets,vars0,newp;;

let mlc7s_stm =
  let body = mk_imp(mlc7s_newp,
    mk_imp(list_mk_conj mlc4_min_hyps,list_mk_conj mlc7s_targets)) in
  let vars = mlc7s_vars0 @ subtract (frees body) mlc7s_vars0 in
  list_mk_forall(vars,body),vars;;

(* ========================================================================= *)
(* Section 2. The derivation: the nineteen conclusions from the conjunction  *)
(* of the hypotheses and the clause on the newforms of the Taylor-Wiles      *)
(* levels as hypotheses.                                                     *)
(* ========================================================================= *)

let mlc7s_derive () =
  let _,vars = mlc7s_stm in
  let fv = mlrsqt_var vars and fromp = mlrsqt_from_pool in
  let pool,lv,rg,lr,_,hom,sth = mlc4_min_facts vars in
  let forms = mlc4_min_forms vars pool lv lr in
  let inth = [ASSUME mlc7s_newp] in
  let hth = fromp pool (list_mk_icomb "ring_homomorphism"
              [mk_pair(mlc4_o,mlc4_th); mlc4_ht]) in
  (* the isomorphism of the modules at the two sets of primes *)
  let values =
    fromp pool `!t. (thetabar:num+int->K) t IN ring_carrier (k:K ring)` in
  let gens = mljm_weaken values mljm_gens_tm in
  let csi = mlrsqt_spec vars ["l",mlc4_o; "sm",mlc4_smin]
              (INST_TYPE [`:R`,`:L`] MLJP_CORNER_SP) in
  let cs_ex = mlrsqt_mp (gens :: pool) csi in
  let psiv,psib = dest_exists(concl cs_ex) in
  (* the Taylor-Wiles theorem in Hecke form at the letters; psi at the       *)
  (* letters of the cut                                                      *)
  let t3i = mlc7s_t3h_at vars ["psi",psiv] in
  let ants = conjuncts(lhand(concl t3i)) in
  let na = length ants in
  let psi_cut,p3_cut =
    mlc4_min_psi vars pool rg hom sth hth cs_ex
      (mlc4_beta(el (na - 2) ants)) (mlc4_beta(el (na - 1) ants)) in
  (* p divides the level once: p is of line type *)
  let ltp = CONJUNCTS(MP (SPEC (fv "p") (fromp pool (el 22 mlct_phyps)))
                         (fromp pool `(p:num) IN LT`)) in
  (* the ideals of the primes of Smin; Smin against itself; the primes of   *)
  (* Smin other than p are primes that divide the level exactly once        *)
  let a24f = fromp pool (el 23 mlc4_min_frame) in
  let ideals = mljm_weaken a24f mljm_ideals_tm in
  let refl = ISPEC mlc4_smin SUBSET_REFL in
  let tie3 =
    let q = `q:num` and a = `q IN (Smin:num->bool) /\ ~(q = p)` in
    let ha = ASSUME a in
    let pr = CONJUNCT1(MP (SPEC q a24f) (CONJUNCT1 ha))
    and ti = MP (SPEC q (fromp pool mljm_tie_tm)) ha in
    GEN q (DISCH a (CONJ pr ti)) in
  let pool8 = map mljm_beta_rule
    ([psi_cut; p3_cut; ideals; refl; tie3] @ inth @ forms @ ltp @
     pool) in
  let t3 = GEN mlc7_zl (mljm_mp pool8 t3i) in
  (* the type of the rings of cosets is infinite *)
  let ty0 = hd(snd(dest_type mlc4_tyz)) in
  let inf = MATCH_MP MLC4_INFINITE_POWERSET
    (PART_MATCH I MLJM_HECKE_TYPE_INFINITE
       (mk_comb(mk_const("INFINITE",[ty0,`:A`]),mk_const("UNIV",[ty0,`:A`]))))
  in
  let all = mljm_from_pool (mljm_beta_rule t3 :: inf :: pool8)
                           (list_mk_conj mlc7s_targets) in
  CHOOSE (psiv,cs_ex) all;;

(* ========================================================================= *)
(* Section 3. THE THEOREM.                                                   *)
(* ========================================================================= *)

let CHAIN3_MIN_STRICT =
  let stm,vars = mlc7s_stm in
  let th = mlc7s_derive () in
  let th1 = GENL vars
    (DISCH mlc7s_newp (DISCH (list_mk_conj mlc4_min_hyps) th)) in
  if aconv (concl th1) stm && hyp th1 = []
  then th1
  else failwith "CHAIN3_MIN_STRICT: hypotheses or the statement";;

the_interface := ml_rt_chain3_min_strict_saved_interface;;
type_invention_error := ml_rt_chain3_min_strict_saved_tie;;
