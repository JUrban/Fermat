(* ========================================================================= *)
(* Modularity lifting on rings of traces: THE HECKE SIDE OF THE R = T        *)
(* THEOREM WITH TWO KINDS OF RUNGS FOR A CURVE GOOD AT p, in the folded      *)
(* vocabulary and with the Taylor-Wiles datum in Hecke form.                 *)
(*                                                                           *)
(* THE FRAME (FLT/ml_rt_chain2_data.ml): a semistable curve good at p        *)
(* with irreducible p-torsion and its squarefree minimal level N0, the       *)
(* residual representation r, the set Smin, the chain qi of the bad primes   *)
(* with unramified p-torsion that are 1 modulo p, the chain tl of those that *)
(* are not, the scalars zl j of the lines of r at the tl j, the coefficient  *)
(* ring l; and ONE CLAUSE MORE: p^2 does not divide the order of the image   *)
(* of r.                                                                     *)
(*                                                                           *)
(* MAIN STATEMENT. ML_LIFT3_GOOD_HECKE: under the frame there are the        *)
(* twenty-six Hecke objects of the two chains (ThI, hTI, pTI, rT, FrI, piTI, *)
(* MoI, eTI, BI, imI, jmI, dlI for the chain of inserted primes; sJ; ThL,    *)
(* hTL, pTL, rL, FrL, piTL, MoL, eTL, BL, ioL, joL, dlL, alL for the chain   *)
(* of primes with a line), scalars zlp on the primes with zlp (tl j) = zl j  *)
(* and a number rr such that:                                                *)
(*  - for every n >= 1 there is a Taylor-Wiles set Q of level n with rr      *)
(*    primes, away from Smin, at which every finite local l-algebra with a   *)
(*    lift of r of the type (Smin,Q,{},zlp,0) whose traces separate the      *)
(*    points in the dual numbers is a quotient of the power series ring in   *)
(*    rr variables (for test rings of three types);                          *)
(*  - every Taylor-Wiles set away from Smin has a Taylor-Wiles datum over    *)
(*    the minimal level (ml_tw_datum);                                       *)
(*  - every level ki <= ni of the first chain is a Hecke datum of the type   *)
(*    (Smin,{qi j | ki <= j < ni},{},zlp,0) (ml_hecke_datum), and every rung *)
(*    ki < ni has a point with its pairing at the level ki, a point with its *)
(*    pairing in the weak sense at the level SUC ki, the link of the two     *)
(*    levels with the constant (q - 1)(a^2 - (q + 1)^2) at a Frobenius       *)
(*    element at q = qi ki, and equal traces of the two points;              *)
(*  - the determinant of r at a Frobenius element at tl j is not the square  *)
(*    of zlp (tl j);                                                         *)
(*  - the junction of the two chains;                                        *)
(*  - every level jx < nl of the second chain is a Hecke datum of the type   *)
(*    (Smin,{qi j | j < ni},{tl j | jx <= j < nl},zlp,0), and every rung has *)
(*    its two points, the root alL jx over zlp (tl jx), the link with the    *)
(*    constant alL jx ^ 2 - 1 and equal traces;                              *)
(*  - the strong tie: if the top module has a finite basis over the top      *)
(*    ring, every point of the top ring with trace 2 on the inertia groups   *)
(*    at the qi j is the system of an eigenform of a squarefree level prime  *)
(*    to p.                                                                  *)
(* These are the antecedents on the Hecke side of the R = T theorem on rings *)
(* of traces for the two chains at the condition "flat" at p (with the set   *)
(* Sp of ideals and the set Smin of primes for its sets Sg and sp), in its   *)
(* letters, and the tie.                                                     *)
(*                                                                           *)
(* HOW THE PROOF GOES. The chain of inserted primes with the Taylor-Wiles    *)
(* datum at its minimal level (CHAIN3_FLAT: the data of CHAIN_DATA_FLAT, the *)
(* minimal level CHAIN3_MIN_FLAT, the rungs CHAIN_RUNGS_FLAT); on it the     *)
(* derivations of the two chains (the data of the line chain, its levels,    *)
(* the junction, the points of the image rings, the rungs of line type, the  *)
(* strong tie) as they stand in FLT/ml_rt_chain2_data.ml and the files       *)
(* above it. Then every clause of the folded statement at the witnesses is   *)
(* brought to a normal form (the predicates unfolded, the types written on   *)
(* the indices, beta reduction and the shift of the indices) in which its    *)
(* conjuncts are clauses of the levels and of the rungs (the rules of        *)
(* FLT/ml_rt_chain3_fold.ml); the generators are CHAIN3_GEN at the           *)
(* level N0, with "r is unramified outside Smin" from the Hecke ring of the  *)
(* minimal level.                                                            *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain3_flat_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The derivations of the two chains (mlc2_chain2_data, mlc2_levels_derive,  *)
(* mlc2_junction_derive, mlc3_points_derive, mlc3_rungs_derive,              *)
(* mlc5_tie_derive), the witnesses and the normal forms of the top           *)
(* (mlc3_witnesses, mlc3_norm, mlc3_norm0, mlc3_beta, mlc3_via, mlc3_hvs,    *)
(* mlc3_tie_tm), the frames (mljd_flat_frame, mlc2_flat_vars,                *)
(* mlc2_flat_frame), CHAIN_DATA_FLAT, CHAIN_RUNGS_FLAT, mljf_flat_parts,     *)
(* mljf_enter, mljf_setify, mljf_chooses, mljf_exists_list, mlc2_enter,      *)
(* mlc2_chooses, mljr_min_flat, mljr_first_of.                               *)
needs "FLT/ml_rt_chain2_tie.ml";;
type_invention_error := false;;
(* CHAIN3_MIN_FLAT, mlc7_min_flat_stm, mlc7_t3h_at; ML_T3H.                  *)
needs "FLT/ml_rt_chain3_min.ml";;
type_invention_error := false;;
(* CHAIN3_GEN.                                                               *)
needs "FLT/ml_rt_chain3_gen.ml";;
type_invention_error := true;;

let ml_rt_chain3_flat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* Section 1. The chain of inserted primes with the Taylor-Wiles datum, and  *)
(* the two chains on it.                                                     *)
(* ========================================================================= *)

(* THE CHAIN OF INSERTED PRIMES: under the frame there are DATA of a chain   *)
(* with NI ni = N0 and maps imI, jmI, dlI such that the eighteen clauses of  *)
(* the minimal level and the clauses of the rungs hold at the lambda terms.  *)
(* rparts = the parts of the statement of the rungs of the family (the       *)
(* binders, the frame, the DATA, the three maps, the clauses of the rungs);  *)
(* targets = the clauses of the minimal level; data_th, min_th, rungs_th =   *)
(* the theorems on the DATA, on the minimal level and on the rungs. The      *)
(* inputs of the three statements are assumed, the conclusions are derived,  *)
(* and the inputs are put back: the closed ones in front, the others after   *)
(* the binders.                                                              *)

let mlc7_chain_derive (rparts) (targets:term list) (data_th:thm)
                      (min_th:thm) (rungs_th:thm) =
  let (bvs,frame,data,wit,target) = rparts in
  let outer,_,_,_ = mljr_rung_parts ML_RUNG_SQ_TSIDE in
  let dv = mljr_data_vars outer in
  let vs = fst(chop_list (length bvs - length dv) bvs) in
  let fd = list_mk_conj(frame :: data) in
  let hecke = targets @ [snd(strip_exists target)] in
  let thD,clD,opD = mljf_enter data_th vs frame in
  let thM,clM,opM = mljf_enter min_th bvs fd in
  let thR,clR,opR = mljf_enter rungs_th bvs fd in
  let cl = mljf_setify (clR @ clM @ clD)
  and op = mljf_setify (opR @ opD @ opM) in
  let thf = ASSUME frame in
  let exD = MP thD thf in
  let thd =
    let xs,b = strip_exists(concl exD) in ASSUME (vsubst (zip dv xs) b) in
  let fdth = mlrsqt_from_pool (thf :: CONJUNCTS thd) fd in
  let exR = MP thR fdth in
  let thr =
    let xs,b = strip_exists(concl exR) in ASSUME (vsubst (zip wit xs) b) in
  let cb = list_mk_conj(data @ hecke) in
  let thb = mlrsqt_from_pool
    (thr :: CONJUNCTS(MP thM fdth) @ CONJUNCTS thd) cb in
  let thC = mljf_chooses dv exD
    (mljf_chooses wit exR (itlist SIMPLE_EXISTS (dv @ wit) thb)) in
  let th1 = itlist DISCH cl (GENL vs (itlist DISCH op (DISCH frame thC))) in
  if hyp th1 = [] && frees(concl th1) = [] then th1
  else failwith "mlc7_chain_derive: hypotheses or variables";;

let mlc7_targets (_,(_,_,_,(targets:term list))) = targets;;

let CHAIN3_FLAT =
  mlc7_chain_derive (snd mljr_flat_stm) (mlc7_targets mlc7_min_flat_stm)
    CHAIN_DATA_FLAT CHAIN3_MIN_FLAT CHAIN_RUNGS_FLAT;;

(* THE TWO CHAINS on it: the data of the line chain, its levels, the         *)
(* junction, the points of the image rings, the rungs of line type, the      *)
(* strong tie.                                                               *)

let CHAIN3_DATA_FLAT =
  mlc2_chain2_data CHAIN3_FLAT mljd_flat_frame mlc2_flat_vars
                   mlc2_flat_frame;;

let CHAIN3_LEVELS_FLAT =
  mlc2_levels_derive CHAIN3_DATA_FLAT mljd_flat_frame mlc2_flat_vars
                     mlc2_flat_frame;;

let CHAIN3_JUNCTION_FLAT =
  mlc2_junction_derive CHAIN3_LEVELS_FLAT mlc2_flat_vars mlc2_flat_frame;;

let CHAIN3_POINTS_FLAT =
  mlc3_points_derive CHAIN3_JUNCTION_FLAT mlc2_flat_vars mlc2_flat_frame;;

let CHAIN3_RUNGS_FLAT =
  mlc3_rungs_derive CHAIN3_POINTS_FLAT mljd_flat_frame mlc2_flat_vars
                    mlc2_flat_frame;;

let CHAIN3_TIE_FLAT =
  mlc5_tie_derive CHAIN3_RUNGS_FLAT mljd_flat_frame mlc2_flat_vars
                  mlc2_flat_frame;;

(* ========================================================================= *)
(* Section 2. The statement in the folded vocabulary.                        *)
(* ========================================================================= *)

(* The variables for the scalars on the primes and for the number of the     *)
(* generators.                                                               *)

let mlc7_zlp = `zlp:num->K` and mlc7_rr = `rr:num`;;

(* The type of the elements of the Taylor-Wiles modules: that of the module  *)
(* MQ in the conclusion of the Taylor-Wiles theorem in Hecke form.           *)

let mlc7_tw_type =
  let c = rand(snd(strip_forall(concl ML_T3H))) in
  let vs,_ = strip_exists(rand(snd(strip_forall c))) in
  hd(snd(dest_type(type_of(mlrsqt_var vs "MQ"))));;

(* The coefficient ring among the variables of a frame (named l, or O in the *)
(* frame of the strict chain), and the type of its elements.                 *)

let mlc7_ring (fvs:term list) =
  let ring = try mlrsqt_var fvs "l" with Failure _ -> mlrsqt_var fvs "O" in
  ring,hd(snd(dest_type(type_of ring)));;

(* The three types of the test rings of the generators, for Hecke rings of   *)
(* the type ty over a coefficient ring of the type lty.                      *)

let mlc7_gen_types (ty:hol_type) (lty:hol_type) =
  map (fun t -> type_subst [lty,`:L`]
                  (type_subst [mlc7_tw_type,`:Y`; ty,`:T`] t))
   [`:(Y->Y)#T`; `:(Y->Y)#(((L->bool)#(L->bool))#T)`; `:(Y->Y)#(L#T)`];;

(* CHAIN3_GEN at the level n0, the sets Sp and Smin, the scalars zlp and the *)
(* condition cp, for test rings of the types tys (one, two or three of the   *)
(* three types of the theorem; the others stay).                             *)

let mlc7_gen_at (fvs:term list) (n0:term) (cp:term) (tys:hol_type list) =
  let dvs = [`:D1`; `:D2`; `:D3`] in
  let tyin = map2 (fun t d -> t,d) tys (fst(chop_list (length tys) dvs)) in
  mlrsqt_spec fvs
   ["N",n0; "Sg",mlrsqt_var fvs "Sp"; "sp",mlrsqt_var fvs "Smin"; "cp",cp;
    "zl",mlc7_zlp; "l",fst(mlc7_ring fvs)] (INST_TYPE tyin CHAIN3_GEN);;

(* The conclusion of the Taylor-Wiles theorem in Hecke form at the Hecke     *)
(* variables hvs of the minimal level (ThI ni, hTI ni, rT ni, MoI ni,        *)
(* eTI ni), the set Smin and the scalars zlp.                                *)

let mlc7_t3h_clause (fvs:term list) (hvs:term list) (t3h_th:thm) =
  let hv s = mk_comb(mlrsqt_var hvs s,`ni:num`) in
  let t3i = mlc7_t3h_at fvs
    ["Th",hv "ThI"; "hT",hv "hTI"; "rhoT",hv "rT"; "Mo",hv "MoI";
     "eT",hv "eTI"]
    ["sp",mlrsqt_var fvs "Smin"; "zl",mlc7_zlp; "l",fst(mlc7_ring fvs)]
    t3h_th in
  rand(concl t3i);;

(* The clauses of the statement at the Hecke variables hvs: the scalars;     *)
(* Smin against itself; the generators at the first ngen of the three types  *)
(* of test rings; the Taylor-Wiles datum; the two chains with the junction   *)
(* at the condition cp at p; the further clauses xcls; the tie. n0 = the     *)
(* minimal level; t3h_th = the Taylor-Wiles theorem in Hecke form of the     *)
(* family. Result: the clauses and the instance of CHAIN3_GEN.               *)

let mlc7_chains_body (fvs:term list) (hvs:term list) (n0:term) (cp:term)
      (t3h_th:thm) (ngen:int) (xcls:term list) (tie:term) =
  let fv = mlrsqt_var fvs in
  let zl = fv "zl" and smin = fv "Smin" and jv = `j:num` in
  let ring,lty = mlc7_ring fvs in
  let ty = hd(snd(dest_type(snd(dest_fun_ty
             (type_of(mlrsqt_var hvs "ThI")))))) in
  let zeq = mk_forall(jv,mk_imp(mk_binary "<" (jv,`nl:num`),
    mk_eq(mk_comb(mlc7_zlp,mk_comb(fv "tl",jv)),mk_comb(zl,jv)))) in
  let sub = mk_comb(mk_comb(`(SUBSET):(num->bool)->(num->bool)->bool`,
                            smin),smin) in
  let gi = mlc7_gen_at fvs n0 cp
             (fst(chop_list ngen (mlc7_gen_types ty lty))) in
  let rv,gb = dest_exists(rand(concl gi)) in
  let gens = fst(chop_list ngen (conjuncts(vsubst [mlc7_rr,rv] gb))) in
  let t3c = mlc7_t3h_clause fvs hvs t3h_th in
  let at_ring (c:term) =
    vsubst [ring,mk_var("l",type_of ring)] (inst [lty,`:L`] c) in
  let cls = map (vsubst [mlc7_zlp,zl])
    (mlc7_at_types (hvs @ fvs)
       (map at_ring (mlc7_tops_clauses cp @ xcls))) in
  (zeq :: sub :: gens @ [t3c] @ cls @ [tie]),gi;;

(* ========================================================================= *)
(* Section 3. The derivation.                                                *)
(* ========================================================================= *)

(* The frame with the clause on the image of r as its last conjunct, and the *)
(* frame from it.                                                            *)

let mlc7_frame_h (frame2:term) =
  let frame3 = mlc7_snoc_conj frame2 mlc7_h_tm in
  let cj = CONJUNCTS(ASSUME frame3) in
  frame3,mlrsqt_from_pool cj frame2,last cj;;

(* The scalars on the primes: the theorem "there are zlp with zlp (tl j) =   *)
(* zl j" from the conjuncts f2 of the frame, and its clause for the variable *)
(* zlp, assumed.                                                             *)

let mlc7_scalars (fvs:term list) (f2:thm list) =
  let fv = mlrsqt_var fvs in
  let zex = MP (ISPECL [fv "zl"; fv "tl"; `nl:num`] MLC7_ZL_BY_PRIME)
    (mlrsqt_from_pool f2
      (vsubst [fv "tl",`tl:num->num`]
        `!i j. i < j /\ j < nl ==> ~((tl:num->num) i = tl j)`)) in
  let zv,zb = dest_exists(concl zex) in
  zex,ASSUME(vsubst [mlc7_zlp,zv] zb);;

(* "r is unramified at the primes outside Smin" from three clauses of the    *)
(* minimal level in normal form (the residue map, "unramified outside Smin   *)
(* and the inserted primes of index at least ni", "reduces to r").           *)

let mlc7_residual_unramified (smin:term) (c_res:thm) (c_unr:thm)
                             (c_red:thm) =
  let q = `q:num` in
  let hq = ASSUME(mk_conj(mk_comb(`prime`,q),
    mk_neg(mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,q),smin)))) in
  let u0 = SPEC q c_unr in
  let vac = prove(last(conjuncts(lhand(concl u0))),
    REWRITE_TAC[ARITH_RULE `~(ni <= j /\ j < ni)`]) in
  let u1 = MP u0 (CONJ (CONJUNCT1 hq) (CONJ (CONJUNCT2 hq) vac)) in
  let hom = MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM c_res in
  GEN q (DISCH (concl hq)
    (MATCH_MP MLC7_RESIDUAL_UNRAMIFIED (CONJ hom (CONJ c_red u1))));;

(* The generators: the instance gi of CHAIN3_GEN (its hypotheses are the     *)
(* frame, the clause hth on the image of r, the facts mf on the minimal      *)
(* level, "r is ramified at the primes of Smin other than p", "r is          *)
(* unramified outside Smin", and the clause cpc on cp, p and the level).     *)
(* Result: the theorem "there is rr .." and its clauses for the variable rr, *)
(* assumed.                                                                  *)

let mlc7_generators (f2:thm list) (hth:thm) (mf:thm list) (unr:thm)
                    (cpc:thm) (gi:thm) =
  let a25 = mljr_first_of f2
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> ~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
              I (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q` in
  let gex = mlrsqt_mp (cpc :: unr :: a25 :: hth :: mf @ f2) gi in
  let rv,gb = dest_exists(concl gex) in
  gex,CONJUNCTS(ASSUME(vsubst [mlc7_rr,rv] gb));;

(* The clause on the determinant of r at the primes with a line, for the     *)
(* scalars zlp: the clause of the frame for zl, with zlp (tl j) = zl j.      *)

let mlc7_det_clause (fvs:term list) (f2:thm list) (zth:thm) (tm:term) =
  let fv = mlrsqt_var fvs in
  let j,b = dest_forall tm in
  let hj = ASSUME(lhand b) in
  let zj = MP (SPEC j zth) hj in
  let old = mk_forall(j,subst
    [mk_comb(fv "zl",j),mk_comb(mlc7_zlp,mk_comb(fv "tl",j))] b) in
  let th = GEN j (DISCH (lhand b)
    (SUBS [SYM zj] (MP (SPEC j (mlrsqt_from_pool f2 old)) hj))) in
  if aconv (concl th) tm then th else failwith "mlc7_det_clause";;

(* The junction (the six clauses jcs at the witnesses), as in the derivation *)
(* of the top of FLT/ml_rt_chain2_flat.ml: the isomorphism is the            *)
(* conjunct iso of the DATA; the others hold by the equations eqs of the     *)
(* DATA at the index nl and the two clauses lv2 of the level nl.             *)

let mlc7_junction_derive (iso:thm) (eqs:thm list) (lv2:thm list)
                         (jcs:term list) =
  let nfe = mlc3_beta THENC PURE_REWRITE_CONV eqs in
  let pool = map (CONV_RULE nfe) lv2 in
  let junction (tm:term) =
    let e = (mlc3_norm0 THENC PURE_REWRITE_CONV eqs) tm in
    let t' = rand(concl e) in
    let th' = try find (fun x -> aconv (concl x) t') pool
              with Failure _ -> prove(t',REPEAT STRIP_TAC THEN REFL_TAC) in
    EQ_MP (SYM e) th' in
  end_itlist CONJ
    (mlc3_via mlc3_beta mlc3_norm0 iso (hd jcs) :: map junction (tl jcs));;

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION for two chains at the condition "flat" at p above the      *)
(* minimal level N0. th = the theorem on the two chains (the DATA; the       *)
(* minimal level with the Taylor-Wiles datum in Hecke form at the conjuncts  *)
(* 10 to 27, the datum at 27; the rungs of the inserted primes at 28; the    *)
(* equations of the junction at 29 and 34 to 37; the levels of the line      *)
(* chain at 38; the isomorphism of the junction at 103; the rungs of line    *)
(* type at 105); fvs and frame2 = the variables and the frame of the two     *)
(* chains; witf evs dths = the witnesses of the Hecke variables (pairs       *)
(* witness, variable) from the letters and the conjuncts of th; ngen = the   *)
(* number of types of test rings of the generators; xcls = further clauses   *)
(* of the statement and xpf dths f2 zth tms = their proofs at the witnesses  *)
(* (f2 the conjuncts of the frame, zth the clause of the scalars zlp); tie = *)
(* the tie and tiepf dths tm = its proof at the witnesses. Result: closed    *)
(* inputs ==> !fvs. open inputs ==> frame2 with the clause on the image of r *)
(* ==> ?the Hecke variables, zlp, rr. the clauses of mlc7_chains_body.       *)
(* ------------------------------------------------------------------------- *)

let mlc7_chains_derive (th:thm) (fvs:term list) (frame2:term)
      (witf:term list -> thm list -> (term * term) list)
      (ngen:int) (xcls:term list)
      (xpf:thm list -> thm list -> thm -> term list -> thm list)
      (tie:term) (tiepf:thm list -> term -> thm) =
  let fv = mlrsqt_var fvs in
  let nl = `nl:num` and smin = fv "Smin" in
  let frame3,f2th,hth = mlc7_frame_h frame2 in
  let f2 = CONJUNCTS(ASSUME frame2) in
  let exD,cl,op = mlc2_enter th frame2 in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) in
  let wit = witf evs dths in
  let w = vsubst wit in
  let hvs = map snd wit in
  let bcl,gi = mlc7_chains_body fvs hvs `N0:num` `0` ML_T3H ngen xcls tie in
  let b i = el (ngen + i) bcl in
  (* the scalars on the primes; the types *)
  let zex,zth = mlc7_scalars fvs f2 in
  let tyL = MP (ISPECL
    [fv "qb"; fv "k"; fv "r"; fv "p"; smin; fv "qi"; `ni:num`; fv "tl"; nl;
     fv "zl"; mlc7_zlp] MLC7_TYPE_LINE) zth in
  let nfI = mlc7_nf [MLC7_TYPE_INSERT] mlc3_norm
  and nfL = mlc7_nf [tyL] mlc3_beta in
  let nrm = CONV_RULE mlc3_norm and bta = CONV_RULE mlc3_beta in
  (* the pools: the minimal level, the rung ix of the inserted primes (at    *)
  (* the index nl + ix of the combined chain), the rung jx of the primes     *)
  (* with a line                                                             *)
  let pmin = map (fun i -> nrm (el i dths)) (10--27) in
  let rungI (ix:term) (h:thm) =
    CONJUNCTS(MP (nrm (SPEC (mk_binop `(+):num->num->num` nl ix)
                            (el 28 dths))) h) @ f2 in
  let lines = bta (el 105 dths) in
  let rungL (jx:term) (h:thm) =
    let cj = CONJUNCTS(MP (SPEC jx lines) h) in
    let zj = SYM(MP (SPEC jx zth) h) in
    mapfilter (fun c ->
      let _,rt = dest_eq(concl c) in
      if aconv rt (lhs(concl zj)) then TRANS c zj
      else failwith "rungL") cj @ cj @ f2 in
  (* the generators *)
  let a24 = mlrsqt_first_consequent
    (mljm_find_first f2 `!q. q IN (Smin:num->bool) ==> prime q`) in
  let mf = mljr_min_flat (a24 :: f2) in
  let unr = mlc7_residual_unramified smin (el 0 pmin) (el 10 pmin)
                                     (el 11 pmin) in
  let cpc = DISJ1 (CONJ (REFL `0`) (el 0 mf))
                  (rand(last(conjuncts(lhand(concl gi))))) in
  let gex,gths = mlc7_generators f2 hth mf unr cpc gi in
  (* the clauses at the witnesses *)
  let p_t = mlc3_via mlc3_norm mlc3_norm (SPEC mlc7_zlp (el 27 dths))
                     (w (b 2)) in
  let p_dI = mlc7_via nfI (mlc7_all_le (pmin @ f2) rungI) (w (b 3))
  and p_rI = mlc7_via nfI (mlc7_all rungI) (w (b 4))
  and p_det = mlc7_det_clause fvs f2 zth (b 5) in
  let eqs = map (fun i -> el i dths) [29; 34; 35; 36; 37] in
  let lvl = CONJUNCTS(MP (SPEC nl (el 38 dths)) (SPEC nl LE_REFL)) in
  let p_jn = mlc7_junction_derive (el 103 dths) eqs [el 38 lvl; el 39 lvl]
               (conjuncts(w (b 6))) in
  let p_dL = mlc7_via nfL (mlc7_all rungL) (w (b 7))
  and p_rL = mlc7_via nfL (mlc7_all rungL) (w (b 8)) in
  let nx = length xcls in
  let p_x = xpf dths f2 zth (map (fun i -> w (b (9 + i))) (0--(nx - 1)))
  and p_tie = tiepf dths (w (last bcl)) in
  let all = end_itlist CONJ
    ([zth; ISPEC smin SUBSET_REFL] @ fst(chop_list ngen gths) @
     [p_t; p_dI; p_rI; p_det; p_jn; p_dL; p_rL] @ p_x @ [p_tie]) in
  (* the Hecke variables, the scalars, the number; the letters, the frame    *)
  (* and the inputs again                                                    *)
  let ex2 = list_mk_exists([mlc7_zlp; mlc7_rr],list_mk_conj bcl) in
  let th2 = SIMPLE_EXISTS mlc7_zlp (SIMPLE_EXISTS mlc7_rr all) in
  let thB = mljf_exists_list hvs (map fst wit) ex2 th2 in
  let res = mlc2_chooses evs exD
    (CHOOSE (mlc7_zlp,zex) (CHOOSE (mlc7_rr,gex) thB)) in
  let th1 = itlist DISCH cl (GENL fvs (itlist DISCH op
    (DISCH frame3 (PROVE_HYP f2th res)))) in
  if mlc7_no_hyps th1 && frees(concl th1) = [] then th1
  else failwith "mlc7_chains_derive: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* ML_LIFT3_GOOD_HECKE. THE HECKE SIDE OF THE R = T THEOREM ON RINGS OF      *)
(* TRACES WITH TWO KINDS OF RUNGS FOR A CURVE GOOD AT p, with the strong     *)
(* tie: the witnesses are those of FLT/ml_rt_chain2_flat.ml; the tie is      *)
(* the conjunct 106 of the theorem on the two chains.                        *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT3_GOOD_HECKE =
  mlc7_chains_derive CHAIN3_TIE_FLAT mlc2_flat_vars mlc2_flat_frame
    (fun evs _ -> mlc3_witnesses evs) 3 []
    (fun _ _ _ _ -> []) mlc3_tie_tm
    (fun dths tm -> mlc3_via mlc3_beta mlc3_beta (el 106 dths) tm);;

the_interface := ml_rt_chain3_flat_saved_interface;;
type_invention_error := ml_rt_chain3_flat_saved_tie;;
