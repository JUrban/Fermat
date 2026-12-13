(* ========================================================================= *)
(* Modularity lifting on rings of traces: THE MINIMAL LEVEL OF A CHAIN OF    *)
(* INSERTED PRIMES on the side of the Hecke rings, with the Taylor-Wiles     *)
(* datum in Hecke form.                                                      *)
(*                                                                           *)
(* THE CHAIN (FLT/ml_rt_chain_rungs.ml). Inserted primes qi 0, ..,           *)
(* qi (ni - 1); levels NI ix for ix <= ni with NI ni the minimal level; ONE  *)
(* set of primes Smin UNION {qi j | j < ni} for all indices; the DATA are,   *)
(* for every index, the objects of the level NI ix (the systems thI ix,      *)
(* tbI ix, a corner realization, a representation rT ix, a point piTI ix),   *)
(* the links of consecutive levels, and the system of the minimal level at   *)
(* the set Smin. The Hecke rings, their structure and residue maps, the sets *)
(* of Frobenius elements and the modules are lambda terms in the index.      *)
(*                                                                           *)
(* MAIN STATEMENTS. CHAIN3_MIN_FLAT: under the frame of the lift for a curve *)
(* good at p and the DATA with NI ni = N0, at the lambda terms at the index  *)
(* ni: the Hecke ring of the minimal level is a complete noetherian local    *)
(* l-algebra with residue field k, finite free over l; its module is not     *)
(* zero and finite free over l; rT ni is adic, unramified outside Smin,      *)
(* reduces to r, has cyclotomic determinant, is flat at p and unipotent on   *)
(* inertia at the primes of Smin other than p; the traces at the Frobenius   *)
(* elements outside the set of primes generate the Hecke ring; FOR EVERY     *)
(* TAYLOR-WILES SET Q OF A LEVEL n >= 1 AWAY FROM Smin THERE IS A            *)
(* TAYLOR-WILES DATUM (ml_tw_datum of FLT/ml_rt_defs.ml: a Hecke ring        *)
(* TQ of operators on a module MQ with a lift of r of the type               *)
(* (Smin,Q,{},zl,0), the diamond elements, the map of MQ onto the module of  *)
(* the minimal level and the freeness of MQ modulo the n-th power of the     *)
(* maximal ideal of l over the group ring), for every family zl of scalars.  *)
(* CHAIN3_MIN_ORD: the same under the frame of the lift for a curve          *)
(* multiplicative at p whose minimal level is prime to p. These are eighteen *)
(* clauses: the seventeen clauses of the minimal level (mlc7_min_clauses of  *)
(* FLT/ml_rt_chain3_fold.ml), then the Taylor-Wiles datum.                   *)
(*                                                                           *)
(* HOW THE PROOFS GO: as in FLT/ml_rt_chain_min.ml, by rules: every          *)
(* cited theorem is specialized at the letters of the level of the index ni  *)
(* by the names of its variables, and its antecedents are found, up to       *)
(* alpha, in a pool of theorems. The ring clauses are ML_T1_RING, the module *)
(* clauses are clauses of the corner realization, the clauses of the         *)
(* representation are those of the DATA in the forms MLT1B_UNRAMIFIED_FORM   *)
(* and MLT1B_UNIPOTENT_FORM, the generation by traces is                     *)
(* MLT1_RHO_TRACES_GENERATE. The Taylor-Wiles datum is ML_T3H at N := NI ni, *)
(* sp := Smin, thetabar := tbI ni, sp' := the set of the chain and the       *)
(* isomorphism psi of MLJP_CORNER_SP.                                        *)
(*                                                                           *)
(* The statements are built by code: the binders, the frame and the DATA are *)
(* those of the statements of the rungs of the chain; the clauses are the    *)
(* texts mlc7_min_clauses of FLT/ml_rt_chain3_fold.ml at the lambda          *)
(* terms. No constant is defined. The file pins the numeral priorities after *)
(* its needs lines and restores the interface at its end.                    *)
(* ========================================================================= *)

let ml_rt_chain3_min_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The tools of the minimal level of a chain (mljm_from_pool, mljm_mp,       *)
(* mljm_weaken, mljm_find_first, mljm_forward, mljm_headed, mljm_beta_rule,  *)
(* the terms mljm_ideals_tm, mljm_tie_tm, mljm_gens_tm, mljm_values_tm,      *)
(* MLJM_INSERTED_OUTSIDE, MLJM_FROB_TRACE_INSERTED); in its closure the      *)
(* statements of the rungs (mljr_flat_stm, mljr_ord_stm), mljr_rung_parts,   *)
(* mljr_lv_pairs, mljr_lams, mljr_blocks, mljr_min_flat, MLJR_LEVELS_FRAME,  *)
(* MLJR_SP_HEAD (FLT/ml_rt_chain_rungs.ml), ML_RUNG_SQ_TSIDE, the tools      *)
(* mlrsqt_var, mlrsqt_from_pool, mlrsqt_mp, mlrsqt_spec, mlrsqt_use,         *)
(* mlrsqt_first_consequent (FLT/ml_aut_rungsq_tside.ml), ML_T1_RING,         *)
(* MLT1_RHO_TRACES_GENERATE, MLT1B_UNRAMIFIED_FORM, MLT1B_UNIPOTENT_FORM,    *)
(* MLJP_CORNER_SP (FLT/ml_aut_cornersp.ml).                                  *)
needs "FLT/ml_rt_chain_min.ml";;
type_invention_error := false;;
(* ML_T3H.                                                                   *)
needs "FLT/ml_aut_t3h.ml";;
type_invention_error := false;;
(* mlc7_min_clauses, mlc7_from.                                              *)
needs "FLT/ml_rt_chain3_fold.ml";;
type_invention_error := true;;

let ml_rt_chain3_min_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* Section 1. The statement.                                                 *)
(* ========================================================================= *)

(* The scalars of the type of the Taylor-Wiles datum: a variable that the    *)
(* frames of the chains of inserted primes do not have; the clause on the    *)
(* datum is closed over it.                                                  *)

let mlc7_zl = `zl:num->K`;;

(* The letters of the minimal level in the letters Th, hT, pT, rhoT, Fr, Mo, *)
(* eT of the texts: the lambda terms of the chain at the index ni (for the   *)
(* Hecke ring, its two maps, the Frobenius elements and the module) and the  *)
(* letters rT ni, eTI ni of the DATA. outer = the outer variables of the     *)
(* rung theorem of the family.                                               *)

let mlc7_min_letters (outer:term list) =
  let ni = mljr_ni in
  let lams = mljr_lams outer in
  let lam s = mk_comb(assoc s lams,ni) in
  let pairs = mljr_lv_pairs outer ni in
  let at nm = fst(find (fun (_,v) -> fst(dest_var v) = nm) pairs) in
  ["Th",lam "ThI"; "hT",lam "hTI"; "pT",lam "pTI"; "rhoT",at "rT";
   "Fr",lam "FrI"; "Mo",lam "MoI"; "eT",at "eT"];;

(* The texts of the minimal level at these letters: the seventeen clauses    *)
(* of mlc7_min_clauses at the types of the Hecke data.                       *)

let mlc7_min_texts (flat:bool) (letters:(string*term) list) =
  let tyin = [mlrsqt_ty_th,`:T`; mlrsqt_ty_x,`:X`] in
  map (fun c ->
    let c' = inst tyin c in
    let fv = frees c' in
    vsubst (mapfilter (fun (s,t) -> t,mlrsqt_var fv s) letters) c')
    (mlc7_min_clauses flat);;

(* The Taylor-Wiles theorem t3h_th at the letters (the Hecke ring Th, its    *)
(* structure map hT, the representation rhoT, the module Mo and its action   *)
(* eT; the types of the theorem follow them) and at the further letters more *)
(* by name (the level N, the system thetabar, the sets sp, sp', the          *)
(* isomorphism psi, the scalars zl); the variables of the frame by name from *)
(* dflt.                                                                     *)

let mlc7_t3h_at (dflt:term list) (letters:(string*term) list)
                (more:(string*term) list) (t3h_th:thm) =
  let pick = filter (fun (s,_) -> mem s ["Th"; "hT"; "rhoT"; "Mo"; "eT"])
                    letters in
  mlrsqt_spec dflt (pick @ more) t3h_th;;

(* ------------------------------------------------------------------------- *)
(* THE STATEMENT of the minimal level of a chain. rung_th = the rung theorem *)
(* of the family (for the letters of a level); rparts = the parts of the     *)
(* statement of the rungs of the family (its binders, frame and DATA are     *)
(* those of this statement); flat = the condition at p of the family is      *)
(* "flat"; t3h_th = the Taylor-Wiles theorem in Hecke form. Result: the      *)
(* statement and its parts (the binders, the frame, the DATA, the eighteen   *)
(* conclusions).                                                             *)
(* ------------------------------------------------------------------------- *)

let mlc7_min_statement (rung_th:thm) (rparts) (flat:bool) (t3h_th:thm) =
  let outer,_,_,_ = mljr_rung_parts rung_th in
  let (bvs,frame,data,_,_) = rparts in
  let bv = mlrsqt_var bvs in
  let letters = mlc7_min_letters outer in
  let texts = mlc7_min_texts flat letters in
  let pairs = mljr_lv_pairs outer mljr_ni in
  let at nm = fst(find (fun (_,v) -> fst(dest_var v) = nm) pairs) in
  let t3i = mlc7_t3h_at bvs letters
    ["N",at "N"; "sp",bv "Smin"; "thetabar",at "thetabar";
     "sp'",mljr_sp; "zl",mlc7_zl] t3h_th in
  let t3c = mk_forall(mlc7_zl,rand(concl t3i)) in
  let targets = texts @ [t3c] in
  let stm = list_mk_forall(bvs,
    mk_imp(list_mk_conj(frame :: data),list_mk_conj targets)) in
  if length targets <> 18 then failwith "mlc7_min_statement: 18 clauses"
  else if frees stm <> [] then
    failwith ("mlc7_min_statement: free " ^ fst(dest_var(hd(frees stm))))
  else (stm,(bvs,frame,data,targets));;

(* ========================================================================= *)
(* Section 2. The derivation, by rules, in the manner of mljm_min_derive of  *)
(* FLT/ml_rt_chain_min.ml: the pools are those of that derivation; the       *)
(* Taylor-Wiles theorem in Hecke form asks no complex conjugation and no     *)
(* fact on flatness at p of the residual representation.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION of the minimal level of a chain. rung_th, t3h_th and the   *)
(* parts of the statement as in mlc7_min_statement; cs_th = the theorem on   *)
(* the corner at two sets of primes (the isomorphism of the modules of the   *)
(* minimal level at the set Smin and at the set of the chain); nrho = the    *)
(* number of clauses of the representations of the rung theorem; n0 = the    *)
(* minimal level; minf pool = the facts on n0 (those of MLJR_MIN_LEVEL and   *)
(* whatever else the family knows of n0) from the conjuncts of the frame and *)
(* of the DATA and the clause "the elements of Smin are primes"; xf bvs      *)
(* names lvs pool = further facts of the family from the facts of the level  *)
(* (for the levels divisible by p: mljm_strict_facts). Result: the           *)
(* conjunction of the conclusions from the antecedent as hypothesis.         *)
(* ------------------------------------------------------------------------- *)

let mlc7_min_derive (rung_th:thm) (nrho:int) (n0:term)
      (minf:thm list -> thm list)
      (xf:term list -> (string*term) list -> (term->term) -> thm list ->
          thm list)
      (t3h_th:thm) (cs_th:thm) (bvs,frame,data,targets) =
  let outer,hyps,_,_ = mljr_rung_parts rung_th in
  let _,_,_,_,_,rho,_,_,_ = mljr_blocks hyps nrho in
  let bv = mlrsqt_var bvs in
  let ni = mljr_ni and smin = bv "Smin" in
  let use = mlrsqt_use bvs in
  let ant = list_mk_conj(frame :: data) in
  let pool0 = CONJUNCTS(ASSUME ant) in
  (* the DATA of the level of the index ni *)
  let eq = mlrsqt_from_pool pool0 (el 0 data)
  and lv_th = mlrsqt_from_pool pool0 (el 2 data) in
  let le = SPEC ni LE_REFL in
  let lv = CONJUNCTS(MP (SPEC ni lv_th) le) in
  let nn = mk_comb(mljr_NI,ni) in
  let pairs = mljr_lv_pairs outer ni in
  let lvs = vsubst pairs in
  let names = map (fun (t,v) -> fst(dest_var v),t) pairs @ ["O",bv "l"] in
  let tb = assoc "thetabar" names in
  let at_n = vsubst [nn,`N:num`; tb,`thetabar:num+int->K`] in
  (* the frame, the minimal level, the set of primes *)
  let a24f = mljm_find_first pool0 `!q. q IN (Smin:num->bool) ==> prime q` in
  let a24 = mlrsqt_first_consequent a24f in
  let mf = minf (a24 :: pool0) in
  let pool1 = mf @ [a24] @ pool0 in
  let fr =
    CONJUNCTS(MP (SPEC ni (use pool1 ["n0",n0] MLJR_LEVELS_FRAME)) le) in
  let head = CONJUNCTS(use pool1 [] MLJR_SP_HEAD) in
  let pool2 = map (SUBS [SYM eq]) mf @ fr @ lv @ head @ pool1 in
  (* the ring, the module and the representation of the level *)
  let ring = CONJUNCTS(use pool2 names ML_T1_RING) in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM
                     (hd(mljm_headed "galois_rep_adic" lv)) in
  let tr = mlrsqt_first_consequent (mlrsqt_from_pool lv (lvs (el 2 rho))) in
  let places = use pool2 ["pv",bv "Vq"; "pm",bv "M"; "sp",mljr_sp]
                   MLRSQT_PLACES in
  let coeff = CONJUNCTS(use pool2 [] MLRSQT_COEFF_FACTS) in
  let iam = map (PURE_REWRITE_RULE[ia_modular_level])
                (mljm_headed "ia_modular_level" lv) in
  let pool3 = [hom; tr; places] @ coeff @ iam @ ring @ pool2 in
  let pool4 = mljm_forward pool3 @ pool3 in
  (* the clauses of the representation in the forms of the R = T theorems *)
  let th = lvs mlrsqt_th_n in
  let c_unr = use pool4 (names @ ["a",th; "ix",ni]) MLT1B_UNRAMIFIED_FORM
  and c_unip = use pool4 (names @ ["a",th]) MLT1B_UNIPOTENT_FORM
  and gen = CONJUNCTS(use pool4 (names @ ["k",bv "qb"; "kf",bv "k"])
                          MLT1_RHO_TRACES_GENERATE) in
  let pool5 = [c_unr; c_unip] @ gen @ pool4 in
  let pool6 = xf bvs names lvs pool5 @ pool5 in
  (* the system at Smin and the inserted primes *)
  let xfacts =
    [mljm_weaken a24f mljm_ideals_tm;
     mljm_weaken (el 2 fr) (at_n mljm_tie_tm);
     mljm_weaken (mlrsqt_from_pool pool6 (at_n mljm_values_tm))
                 (at_n mljm_gens_tm);
     use pool6 [] MLJM_INSERTED_OUTSIDE;
     use pool6 ["tb",tb] MLJM_FROB_TRACE_INSERTED;
     ISPECL [smin; rand mljr_sp] (CONJUNCT1 SUBSET_UNION);
     ISPEC smin SUBSET_REFL] in
  let pool7 = xfacts @ pool6 in
  (* the isomorphism psi of the modules at the two sets of primes *)
  let cs_ex = use pool7 (names @ ["sm",smin]) cs_th in
  let psiv,psib = dest_exists(concl cs_ex) in
  (* the Taylor-Wiles datum *)
  let t3i = mlc7_t3h_at bvs (mlc7_min_letters outer)
    ["N",nn; "sp",smin; "thetabar",tb; "sp'",mljr_sp; "psi",psiv;
     "zl",mlc7_zl] t3h_th in
  let pool8 = map mljm_beta_rule (CONJUNCTS(ASSUME psib) @ pool7) in
  let t3 = GEN mlc7_zl (mljm_mp pool8 t3i) in
  (* the conclusions at the lambda terms *)
  let all = mljm_from_pool (mljm_beta_rule t3 :: pool8)
                           (list_mk_conj targets) in
  CHOOSE (psiv,cs_ex) all;;

(* THE THEOREM of the minimal level of a chain: the derivation, the          *)
(* antecedent discharged, the binders generalized; stm and its parts as      *)
(* mlc7_min_statement gives them.                                            *)

let mlc7_min_prove (rung_th:thm) (nrho:int) (n0:term)
      (minf:thm list -> thm list)
      (xf:term list -> (string*term) list -> (term->term) -> thm list ->
          thm list)
      (t3h_th:thm) (cs_th:thm)
      (stm,((bvs,frame,data,_) as parts)) =
  let th = mlc7_min_derive rung_th nrho n0 minf xf t3h_th cs_th parts in
  let ant = list_mk_conj(frame :: data) in
  let th1 = GENL bvs (DISCH ant th) in
  if hyp th1 = [] && aconv (concl th1) stm then th1
  else failwith "mlc7_min_prove: the statement";;

(* No further fact of the family is asked (the levels prime to p).           *)

let mlc7_no_facts (bvs:term list) (names:(string*term) list)
                  (lvs:term->term) (pool:thm list) : thm list = [];;

(* ========================================================================= *)
(* Section 3. The two theorems.                                              *)
(* ========================================================================= *)

(* The flat chain: the frame of the lift for a curve good at p.              *)

let mlc7_min_flat_stm =
  mlc7_min_statement ML_RUNG_SQ_TSIDE (snd mljr_flat_stm) true ML_T3H;;

let CHAIN3_MIN_FLAT =
  mlc7_min_prove ML_RUNG_SQ_TSIDE 8 `N0:num` mljr_min_flat mlc7_no_facts
    ML_T3H MLJP_CORNER_SP mlc7_min_flat_stm;;

(* The flat chain below the rung at p: the frame of the lift for a curve     *)
(* multiplicative at p.                                                      *)

let mlc7_min_ord_stm =
  mlc7_min_statement ML_RUNG_SQ_TSIDE (snd mljr_ord_stm) true ML_T3H;;

let CHAIN3_MIN_ORD =
  mlc7_min_prove ML_RUNG_SQ_TSIDE 8 `N0:num` mljr_min_flat mlc7_no_facts
    ML_T3H MLJP_CORNER_SP mlc7_min_ord_stm;;

the_interface := ml_rt_chain3_min_saved_interface;;
type_invention_error := ml_rt_chain3_min_saved_tie;;
