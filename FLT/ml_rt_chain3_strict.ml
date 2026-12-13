(* ========================================================================= *)
(* Modularity lifting on rings of traces: THE HECKE SIDE OF THE R = T        *)
(* THEOREM FOR THE STRICT CHAIN, for a curve that is multiplicative at p and *)
(* not residually modular of any squarefree level prime to p, in the folded  *)
(* vocabulary and with the Taylor-Wiles datum in Hecke form.                 *)
(*                                                                           *)
(* THE FRAME (FLT/ml_rt_chain2_strict_data.ml): the curve, its               *)
(* squarefree level N0 prime to p, the residual representation r with the    *)
(* character chi of the decomposition group at p, the set Smin, the chains   *)
(* qi and tl, the scalars zl j, the coefficient ring O; and ONE CLAUSE MORE: *)
(* p^2 does not divide the order of the image of r.                          *)
(*                                                                           *)
(* MAIN STATEMENT. ML_LIFT3_HECKE_NEW: under the frame there are the         *)
(* twenty-six Hecke objects of the two chains (the rings of the cuts of the  *)
(* levels with their maps, points, representations, modules and pairings,    *)
(* the maps and elements of the rungs), scalars zlp on the primes with       *)
(* zlp (tl j) = zl j and a number rr such that the clauses of                *)
(* ML_LIFT3_GOOD_HECKE (FLT/ml_rt_chain3_flat.ml) hold at the condition      *)
(* "strictly ordinary" at p (the types (Smin,..,zlp,1)), with the minimal    *)
(* level N0 * p for the generators, and the strong tie of the strict chain   *)
(* (the level of the eigenform is squarefree; it may be divisible by p).     *)
(* These are the antecedents on the Hecke side of the R = T theorem on rings *)
(* of traces for the two chains at the condition "strictly ordinary" at p,   *)
(* in its letters, and the tie.                                              *)
(*                                                                           *)
(* HOW THE PROOF GOES. By rules, from the theorem on the rungs of the two    *)
(* chains (CHAIN2_RUNGS_STRICT), as the derivation of the present statement  *)
(* of the lift in FLT/ml_rt_chain2_strict.ml: the minimal level is           *)
(* CHAIN3_MIN_STRICT at the letters of the index ni, its strict clause over  *)
(* the ring of the cut by MLC4B_CUT_STRICT and its clause on the newforms of *)
(* the Taylor-Wiles levels by ML_IA_PN (the module of the level N0 is zero); *)
(* every clause of the folded statement at the witnesses is brought to its   *)
(* normal form (the predicates unfolded, the types written on the indices,   *)
(* beta reduction), in which its conjuncts are clauses of the minimal level  *)
(* and of the two conjuncts on the rungs; the junction holds by the          *)
(* equations of the data; the tie is that of the present statement; the      *)
(* generators are CHAIN3_GEN at the level N0 * p.                            *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain3_strict_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The rules and terms of the top of the strict chain (mlc4b_enter,          *)
(* mlc4b_frame_facts, mlc4b_witnesses, mlc4b_at_index, mlc4b_undisch_all,    *)
(* mlc4b_nolow, mlc4b_junction, mlc4b_tie_top, mlc4b_tie_tm,                 *)
(* mlc4b_frame_names, mlc4b_chooses, mlc4b_beta), in its closure             *)
(* CHAIN2_RUNGS_STRICT, MLC4B_CUT_STRICT (FLT/                               *)
(* ml_rt_chain2_strict_rungs.ml), ML_IA_PN (FLT/ml_aut_newat.ml),            *)
(* MLJS_LEVEL_IDEALS (FLT/ml_rt_chain_strict.ml).                            *)
needs "FLT/ml_rt_chain2_strict.ml";;
type_invention_error := false;;
(* CHAIN3_MIN_STRICT; in its closure MLT3_COEFF_RING (FLT/                   *)
(* ml_aut_t3h.ml).                                                           *)
needs "FLT/ml_rt_chain3_min_strict.ml";;
type_invention_error := false;;
(* mlc7_chains_body, mlc7_frame_h, mlc7_scalars, mlc7_residual_unramified,   *)
(* mlc7_generators, mlc7_det_clause; in its closure the rules of FLT/        *)
(* ml_rt_chain3_fold.ml and CHAIN3_GEN.                                      *)
needs "FLT/ml_rt_chain3_flat.ml";;
type_invention_error := true;;

let ml_rt_chain3_strict_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The clause newp on the newforms of the Taylor-Wiles levels (a term: the   *)
(* antecedent of CHAIN3_MIN_STRICT at the letters), from ML_IA_PN at the     *)
(* minimal level NI ni = N0 * p, the set Smin, the system tbI ni and the     *)
(* empty set Tp. Of the setting of ML_IA_PN: the clauses on the coefficient  *)
(* ring are MLT3_COEFF_RING, the ideals of the primes of the level           *)
(* MLJS_LEVEL_IDEALS, the level facts those of MLJR_MIN_LEVEL_P; x2 = "the   *)
(* module of the level NI ni DIV p is zero"; the others are in the pool.     *)
(* (The derivation of FLT/ml_rt_chain2_strict.ml, with the clause "the       *)
(* elements of Smin are primes, their ideals are in Sp" found in the pool by *)
(* its text.)                                                                *)
(* ------------------------------------------------------------------------- *)

let mlc7s_newp_derive (dflt:term list) (ev:string->term) (pool0:thm list)
                      (x2:thm) (newp:term) =
  let fromp = mlrsqt_from_pool pool0 in
  let ni = `ni:num` and smin = `Smin:num->bool` and p = `p:num`
  and spv = `Sp:(A->bool)->bool` and pl = mlc4b_fv "pl" in
  let nn = mk_comb(ev "NI",ni) in
  let eq = fromp (mk_eq(nn,mlc4b_n0p)) in
  let a24f = mljm_find_first pool0
               `!q. q IN (Smin:num->bool) ==> prime q` in
  let a24 = mlrsqt_first_consequent a24f in
  let pool1 =
    map (SUBS [SYM eq]) (mljm_min_strict (a24 :: pool0)) @
    [eq; a24] @ pool0 in
  let coeff = CONJUNCTS(mlrsqt_use [] pool1
    ["l",mlc4_o; "k",mlc4b_fv "k"; "pl",pl; "p",p] MLT3_COEFF_RING) in
  let ideals = mljm_weaken a24f mljm_ideals_tm in
  let nps = mlrsqt_use [] (ideals :: pool1)
    ["qb",mlcw_qb; "Sp",spv; "sp",smin; "N",nn; "p",p] MLJS_LEVEL_IDEALS in
  let sf = mljm_strict_facts dflt ["N",nn] I pool1 in
  let pool2 = [x2; ideals; nps] @ sf @ coeff @ pool1 in
  let nvs,nb = strip_forall newp in
  let ia = mlrsqt_spec dflt
    (["rb",mlcw_r; "Sg",spv; "r",mlc4_o; "N",nn; "Tp",`{}:num->bool`;
      "sp",smin; "alg",pl; "thetabar",mk_comb(ev "tbI",ni)] @
     map (fun v -> fst(dest_var v),v) nvs) ML_IA_PN in
  let triv = map (fun h -> prove(h,REWRITE_TAC[NOT_IN_EMPTY]))
    (filter (free_in `{}:num->bool`) (conjuncts(lhand(concl ia)))) in
  let tw = CONJUNCTS(ASSUME(lhand nb)) in
  let th1 = PURE_REWRITE_RULE[UNION_EMPTY]
              (mlrsqt_mp (triv @ tw @ pool2) ia) in
  let tyin = type_match (type_of(fst(dest_forall(concl th1))))
                        (type_of(fst(dest_forall(rand nb)))) [] in
  let th2 = GENL nvs (DISCH (lhand nb) (INST_TYPE tyin th1)) in
  if aconv (concl th2) newp then th2
  else failwith "mlc7s_newp_derive: not the clause";;

(* ------------------------------------------------------------------------- *)
(* THE MINIMAL LEVEL at the index ni of the first chain: the nineteen        *)
(* clauses of CHAIN3_MIN_STRICT at the letters of that index. Its three      *)
(* antecedents that are not conjuncts of the frame or of the data: the       *)
(* strict clause over the ring of the cut (MLC4B_CUT_STRICT), the clause on  *)
(* the newforms of the Taylor-Wiles levels (ML_IA_PN) and for it "the module *)
(* of the level N0 at the set Smin is zero" (MLC4_NOLOW_MODULE). dflt = the  *)
(* variables of the frame and the letters of the data, ev = the letters by   *)
(* name; the pool holds the conjuncts of the frame and of the data, the      *)
(* clauses of the level of index ni and the facts of mlc4b_frame_facts.      *)
(* Result: the nineteen clauses (one conjunction), the closed inputs and the *)
(* open inputs, which are assumed.                                           *)
(* ------------------------------------------------------------------------- *)

let mlc7s_min_level (dflt:term list) (ev:string->term) (pool:thm list) =
  let names = mlc4b_level_names ev true "" `ni:num` @ ["sp",mlc4b_sp2] in
  let si,cls = mlc4b_at_index dflt names MLC4B_CUT_STRICT in
  let s1,sants = mlc4b_undisch_all si in
  let strict = PROVE_HYP (mlrsqt_from_pool pool (last sants)) s1 in
  let mi,clm = mlc4b_at_index dflt names CHAIN3_MIN_STRICT in
  let m1,mants = mlc4b_undisch_all mi in
  let nm = length mants in
  let x2 = mlc4b_nolow ev pool in
  let newp = mlc7s_newp_derive dflt ev pool x2 (el (nm - 2) mants) in
  let m2 = PROVE_HYP newp
    (PROVE_HYP (mlrsqt_from_pool (strict :: pool) (last mants)) m1) in
  m2,mljf_setify (cls @ clm),
  mljf_setify (butlast sants @ fst(chop_list (nm - 2) mants));;

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION. rungs_th = the theorem on the rungs of the two chains     *)
(* (its conjuncts 40 and 41 are the rungs of the inserted primes and the     *)
(* rungs of line type; 6 the levels of the first chain; 2, 4 and 25 to 39    *)
(* the equations of the junction). Result: closed inputs ==> !the variables. *)
(* open inputs ==> the frame with the clause on the image of r ==> ?the 26   *)
(* Hecke variables, zlp, rr. the clauses of mlc7_chains_body at the          *)
(* condition 1 at p and the level N0 * p.                                    *)
(* ------------------------------------------------------------------------- *)

let mlc7s_lift_derive (rungs_th:thm) =
  let exD,cl,fvs,op,frame = mlc4b_enter rungs_th in
  let frame3,f2th,hth = mlc7_frame_h frame in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) and f2 = CONJUNCTS(ASSUME frame) in
  if length dths <> 42 then failwith "mlc7s_lift_derive: the data" else
  let ev = mlrsqt_var evs and d i = el i dths in
  let fv = mlrsqt_var fvs in
  let dflt = fvs @ evs and ni = `ni:num` and smin = fv "Smin" in
  let _,lf0,lev,common = mlc4b_frame_facts f2 dths ev in
  let wit = mlc4b_witnesses evs in
  let w = vsubst wit in
  let hvs = map snd wit in
  let tie,clt = mlc4b_tie_top dflt ev f2 dths lf0 lev common wit in
  let bcl,gi = mlc7_chains_body fvs hvs mlc4b_n0p `1` ML_T3H_STRICT 3 []
                 mlc4b_tie_tm in
  let b i = el (3 + i) bcl in
  (* the scalars on the primes; the types; the normal forms *)
  let zex,zth = mlc7_scalars fvs f2 in
  let tyL = MP (ISPECL
    [fv "qb"; fv "k"; fv "r"; fv "p"; smin; fv "qi"; ni; fv "tl"; `nl:num`;
     fv "zl"; mlc7_zlp] MLC7_TYPE_LINE) zth in
  let nfI = mlc7_nf [MLC7_TYPE_INSERT] mlc4b_beta
  and nfL = mlc7_nf [tyL] mlc4b_beta in
  let bta = CONV_RULE mlc4b_beta in
  (* the pools: the minimal level, the rungs of the two chains *)
  let lvn = CONJUNCTS(MP (SPEC ni (d 6)) (SPEC ni LE_REFL)) in
  let minth,clm,opm = mlc7s_min_level dflt ev (lvn @ common @ dths @ f2) in
  let pmin = map bta (CONJUNCTS minth) in
  let rungs = bta (d 40) and lines = bta (d 41) in
  let rungI (ix:term) (h:thm) = CONJUNCTS(MP (SPEC ix rungs) h) @ f2 in
  let rungL (jx:term) (h:thm) =
    let cj = CONJUNCTS(MP (SPEC jx lines) h) in
    let zj = SYM(MP (SPEC jx zth) h) in
    mapfilter (fun c ->
      let _,rt = dest_eq(concl c) in
      if aconv rt (lhs(concl zj)) then TRANS c zj
      else failwith "rungL") cj @ cj @ f2 in
  (* the generators at the level N0 * p *)
  let a24 = mlrsqt_first_consequent
    (mljm_find_first f2 `!q. q IN (Smin:num->bool) ==> prime q`) in
  let mf = mljm_min_strict (a24 :: f2) in
  let unr = mlc7_residual_unramified smin (el 0 pmin) (el 10 pmin)
                                     (el 11 pmin) in
  let dv = SPECL [`N0:num`; fv "p"]
             (NUMBER_RULE `!a b:num. b divides a * b`)
  and sq = MP (SPEC (fv "p") (el 2 mf))
              (mlrsqt_from_pool f2 `prime (p:num)`) in
  let cpc = DISJ2 (lhand(last(conjuncts(lhand(concl gi)))))
                  (CONJ (REFL `1`) (CONJ dv sq)) in
  let gex,gths = mlc7_generators f2 hth mf unr cpc gi in
  (* the clauses at the witnesses *)
  let p_t = mlc3_via mlc4b_beta mlc4b_beta (SPEC mlc7_zlp (el 17 pmin))
                     (w (b 2)) in
  let p_dI = mlc7_via nfI (mlc7_all_le (pmin @ f2) rungI) (w (b 3))
  and p_rI = mlc7_via nfI (mlc7_all rungI) (w (b 4))
  and p_det = mlc7_det_clause fvs f2 zth (b 5) in
  let jeqs = d 2 :: d 4 :: map d (25--39) in
  let p_jn = end_itlist CONJ
    (map (mlc4b_junction jeqs) (conjuncts(w (b 6)))) in
  let p_dL = mlc7_via nfL (mlc7_all rungL) (w (b 7))
  and p_rL = mlc7_via nfL (mlc7_all rungL) (w (b 8)) in
  let all = end_itlist CONJ
    ([zth; ISPEC smin SUBSET_REFL] @ gths @
     [p_t; p_dI; p_rI; p_det; p_jn; p_dL; p_rL; tie]) in
  (* the Hecke variables, the scalars, the number; the letters, the frame    *)
  (* and the inputs again                                                    *)
  let ex2 = list_mk_exists([mlc7_zlp; mlc7_rr],list_mk_conj bcl) in
  let th2 = SIMPLE_EXISTS mlc7_zlp (SIMPLE_EXISTS mlc7_rr all) in
  let thB = mljf_exists_list hvs (map fst wit) ex2 th2 in
  let res = mlc4b_chooses evs exD
    (CHOOSE (mlc7_zlp,zex) (CHOOSE (mlc7_rr,gex) thB)) in
  let fnamed = map (mlrsqt_var fvs) mlc4b_frame_names in
  let vars = fnamed @ subtract (frees(mk_imp(frame3,concl thB))) fnamed in
  let th = itlist DISCH (mljf_setify (cl @ clm @ clt))
    (GENL vars (itlist DISCH (mljf_setify (op @ opm))
                             (DISCH frame3 (PROVE_HYP f2th res)))) in
  if mlc7_no_hyps th && frees(concl th) = [] then th
  else failwith "mlc7s_lift_derive: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* ML_LIFT3_HECKE_NEW. THE HECKE SIDE OF THE R = T THEOREM ON RINGS OF       *)
(* TRACES WITH TWO KINDS OF RUNGS FOR A CURVE MULTIPLICATIVE AT p THAT IS    *)
(* NOT RESIDUALLY MODULAR OF ANY SQUAREFREE LEVEL PRIME TO p, with the       *)
(* strong tie at the top ring.                                               *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT3_HECKE_NEW = mlc7s_lift_derive CHAIN2_RUNGS_STRICT;;

the_interface := ml_rt_chain3_strict_saved_interface;;
type_invention_error := ml_rt_chain3_strict_saved_tie;;
