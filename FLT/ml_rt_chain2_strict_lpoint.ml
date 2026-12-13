(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE DATA OF THE   *)
(* STRICT CHAIN on the side of the Hecke rings, sixth part: THE POINTS OF    *)
(* THE IMAGE RINGS OF THE CHAIN OF THE PRIMES INSERTED ONCE.                 *)
(*                                                                           *)
(* STATEMENT.                                                                *)
(*  CHAIN2_LINE_POINTS_STRICT   under the frame of the lift: the letters of  *)
(*    both chains with all the clauses of the statement of the data but the  *)
(*    lines over the rings of the cuts: the levels; at every level of either *)
(*    chain the 65 clauses of a level; the clauses of every rung; the        *)
(*    fourteen clauses of the minimal level; the letters of the second chain *)
(*    at its last index are those of the first chain at the index 0.         *)
(*                                                                           *)
(* HOW THE PROOF GOES. By rules, in the context of CHAIN2_LINE_LEVELS_STRICT *)
(* (FLT/ml_rt_chain2_strict_line.ml), whose objects of the levels are        *)
(* functions of the index. The image ring of every level jx <= nl has a      *)
(* point with the values e1 (a_l1 f1) of the newform of the frame, which is  *)
(* the point piI 0 of the first chain when jx = nl: by induction downwards.  *)
(* At nl it is that point. For jx < nl the newform gives a point piU of the  *)
(* local Hecke algebra of NL jx (MLJD_LEVEL_POINT); the point of the image   *)
(* ring of the index SUC jx has a nonzero eigenspace (ML_T1_CORNER_RANK_LN), *)
(* so piU kills the annihilator of the module of NL jx = NL (SUC jx) * tl jx *)
(* (MLC3_POINT_STEP) and factors through the map to the                      *)
(* image ring (MLC3_IMAGE_POINT_EXISTS); the clause on the annihilator of    *)
(* the factor is MLT1B_POINT_CLAUSES with MLRLNT_IMAGE_ANNIHILATOR. The      *)
(* newform of the points is that of the first chain: its level divides N0 *  *)
(* p, which divides every level and is prime to the inserted primes.         *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs line and restores the interface of the parser and the flag          *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* CHAIN2_LINE_LEVELS_STRICT with its rules (mlsl_first_chain, mlsl_second_  *)
(* chain, mlsl_theorem, mlsl_sub, mlsl_names); in its closure the statement  *)
(* of the data, the rules of the points of the first chain (mlsd_pt_val,     *)
(* mlsd_ring_parts) and MLJD_LEVEL_POINT, ML_T1_RING, ML_T1_CORNER_RANK_LN,  *)
(* MLC3_POINT_STEP, MLC3_IMAGE_POINT_EXISTS, MLT1B_POINT_CLAUSES, MLRLNT_    *)
(* IMAGE_ANNIHILATOR, MLT1_TTL, MLT1_TTL_CARRIER.                            *)

let ml_rt_chain2_strict_lpoint_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_line.ml";;

let ml_rt_chain2_strict_lpoint_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. THE POINT OF ONE LEVEL OF THE SECOND CHAIN, by rules.          *)
(* ========================================================================= *)

(* A term of a level at the letters of the second chain at the index ix (the *)
(* point of the image ring stays the variable piTi); the letters by the      *)
(* names of the variables of the theorems on one level; the four clauses on  *)
(* the point (a homomorphism to O, the identity on O, the clause on its      *)
(* annihilator, its values e1 (a_l1 f1) at the T_l1); the statement "the     *)
(* image ring has a point, which is pi0 when ix = nl".                       *)

let mlsp_at (l0:term) (ix:term) (tm:term) =
  vsubst (map2 (fun f v -> mk_comb(f,ix),v) mlsl_nopoint_letters
               mlsl_obj_vars)
         (mlsl_sub l0 ix tm);;

let mlsp_names (l0:term) (ix:term) =
  mlsl_names l0 ix @
  map2 (fun f v -> fst(dest_var v),mk_comb(f,ix))
       (fst(chop_list 8 mlsl_nopoint_letters)) mlsl_corner_vars;;

let mlsp_pt_clauses (l0:term) (ix:term) =
  map (mlsp_at l0 ix)
      (map (fun i -> el i mlsd_level_clauses) [47; 48; 49] @ [mlsd_pt_val]);;

let mlsp_point_tm (l0:term) (pi0:term) (ix:term) =
  mk_exists(mlsd_pt_piti,
    mk_conj(mk_imp(mk_eq(ix,`nl:num`),mk_eq(mlsd_pt_piti,pi0)),
            list_mk_conj(mlsp_pt_clauses l0 ix)));;

(* The facts of the level of index ix under le = |- ix <= nl: its clauses    *)
(* (lth: the theorem of the levels), the clauses of ML_T1_RING, the point    *)
(* piU of the local Hecke algebra with the eigenvalues of the newform (tw:   *)
(* the clauses of the line chain; cx: the clauses of its context).           *)

let mlsp_level (pool:thm list) (cvs:term list) (tw:thm list)
      (cx:string->thm) (lth:thm) (ix:term) (le:thm) =
  let l0 = mlrsqt_var cvs "l0" in
  let names = mlsp_names l0 ix in
  let lvp = CONJUNCTS(CONJUNCT2 (MP (SPEC ix lth) le)) in
  let ring = CONJUNCTS(mlrsqt_use [] (lvp @ pool) names ML_T1_RING) in
  let dvk = MP (SPEC ix (el 14 tw)) le in
  let c11 = mlrsqt_from_pool lvp (mlsp_at l0 ix (el 10 mlsd_level_clauses)) in
  let l1,vb = dest_forall(concl c11) in
  let hv = ASSUME(lhand vb) in
  let veq = GEN l1 (DISCH (concl hv)
    (TRANS (MP (SPEC l1 (cx "nf3")) hv)
           (SYM (TRANS (MP (SPEC l1 c11) hv)
                       (MP (SPECL [ix; l1] (el 4 tw)) (CONJUNCT2 hv)))))) in
  let pi = mlrsqt_spec []
    (["M0",mlsd_n0p; "l",mlsd_o; "e1",mlsd_e1; "f1",`f1:complex->complex`] @
     names) MLJD_LEVEL_POINT in
  let pex = mlrsqt_mp ([dvk; veq; cx "nf2"] @ lvp @ pool) pi in
  let p0,pb = dest_exists(concl pex) in
  let piu = mk_var("piU",type_of p0) in
  let pths = CONJUNCTS(ASSUME(vsubst [piu,p0] pb)) in
  (names,lvp,ring,pex,piu,pths);;

(* The point of the image ring of the index ix < nl (lt): kill = |- "piU     *)
(* kills the annihilator of the module of the level". The point of the local *)
(* algebra factors through the map to the image ring; the factor is the      *)
(* identity on O and has the values of piU; the clause on its annihilator is *)
(* that of the composition.                                                  *)

let mlsp_point_down (pool:thm list) (l0:term) (pi0:term) (ix:term)
      (names,lvp,ring,pex,piu,pths) (kill:thm) (lt:thm) =
  let ti = mk_comb(el 10 mlsd_ln_letters,ix)
  and st = mk_comb(el 11 mlsd_ln_letters,ix) in
  let (th,ht,pj,mo) = mlsd_ring_parts ring in
  let nik = assoc "N" names in
  let fex = mlrsqt_use [] (kill :: pths @ lvp)
    ["a",th; "b",ti; "l",mlsd_o; "f",st; "pt",piu; "G",mo;
     "s",assoc "eT" names] MLC3_IMAGE_POINT_EXISTS in
  let q0,qb = dest_exists(concl fex) in
  let pbv = mk_var("piB",type_of q0) in
  let qths = CONJUNCTS(ASSUME(vsubst [pbv,q0] qb)) in
  let fac = el 1 qths in
  let car hom tm inth = MP (SPEC tm (MATCH_MP MLJD_HOM_CARRIER hom)) inth in
  (* the identity on O *)
  let c,cb = dest_forall(concl(el 1 pths)) in
  let hc = ASSUME(lhand cb) in
  let c49 = GEN c (DISCH (concl hc)
    (TRANS (MP (SPEC (mk_comb(ht,c)) fac) (car (el 1 ring) c hc))
           (MP (SPEC c (el 1 pths)) hc))) in
  (* the reduction to the character *)
  let t,rb = dest_forall(concl(el 2 pths)) in
  let ht1 = ASSUME(lhand rb) in
  let red = GEN t (DISCH (lhand rb)
    (TRANS (AP_TERM `pl:R->K`
              (MP (SPEC (mk_comb(pj,t)) fac) (car (el 6 ring) t ht1)))
           (MP (SPEC t (el 2 pths)) ht1))) in
  (* the values at the T_l1 *)
  let l1,vb = dest_forall(concl(el 3 pths)) in
  let h3 = ASSUME(lhand vb) in
  let teq = MP (SPECL [nik; mlsd_sp2; l1] MLT1_TTL) h3 in
  let tcar = SUBS [teq]
    (mlrsqt_mp lvp (SPECL [nik; mlsd_sp2; l1] MLT1_TTL_CARRIER)) in
  let tl1 = rand(rator(concl tcar)) in
  let vals = GEN l1 (DISCH (lhand vb)
    (TRANS (MP (SPEC (mk_comb(pj,tl1)) fac) (car (el 6 ring) tl1 tcar))
           (MP (SPEC l1 (el 3 pths)) h3))) in
  (* the clause on the annihilator *)
  let epi = mlrsqt_from_pool lvp
    (mlsp_at l0 ix (el 44 mlsd_level_clauses)) in
  let sth = CONJUNCT1(GEN_REWRITE_RULE I [ring_epimorphism] epi) in
  let comp = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ sth (el 0 qths))) in
  let pc = CONJUNCTS(mlrsqt_use_beta [] ([comp; c49; red] @ lvp @ pool)
    (names @ ["piT",rand(concl comp)]) MLT1B_POINT_CLAUSES) in
  let c50 = mlrsqt_use [] [el 1 pc; epi; el 0 qths]
    ["a",th; "b",ti; "l",mlsd_o; "f",st; "pt",pbv]
    MLRLNT_IMAGE_ANNIHILATOR in
  let all = mlrsqt_from_pool [el 0 qths; c49; c50; vals]
    (vsubst [pbv,mlsd_pt_piti] (list_mk_conj(mlsp_pt_clauses l0 ix))) in
  let jn = mlsd_prove(mk_imp(mk_eq(ix,`nl:num`),mk_eq(pbv,pi0)),
    DISCH_THEN(fun th -> MP_TAC lt THEN REWRITE_TAC[th; LT_REFL])) in
  CHOOSE (piu,pex)
    (CHOOSE (pbv,fex) (EXISTS (mlsp_point_tm l0 pi0 ix,pbv) (CONJ jn all)));;

(* ========================================================================= *)
(* Section 2. THE POINTS OF THE IMAGE RINGS OF THE SECOND CHAIN, by rules.   *)
(* ========================================================================= *)

(* THE STEP from the level of index SUC jx to the level of index jx (under   *)
(* jx < nl): the image ring of SUC jx has a point piTi with the four         *)
(* clauses. Its eigenspace in the module of its level is not zero; the point *)
(* piU of the local Hecke algebra of the level jx, written NL (SUC jx)       *)
(* * tl jx, has the values of piTi, so it kills the annihilator of the       *)
(* module of its level (MLC3_POINT_STEP), and the image ring of jx has a     *)
(* point.                                                                    *)

let mlsp_point_step (pool:thm list) (cvs:term list) (tw:thm list)
      (cx:string->thm) (lth:thm) (pi0:term) =
  let jx = mlsd_jx and nl = `nl:num` in
  let sj = mk_comb(`SUC`,jx) in
  let l0 = mlrsqt_var cvs "l0" in
  let hlt = ASSUME (vsubst [jx,`ix:num`] `ix < nl`) in
  let hle = MP (SPECL [jx; nl] LT_IMP_LE) hlt in
  let sle = EQ_MP (SYM(SPECL [jx; nl] LE_SUC_LT)) hlt in
  let level = mlsp_level pool cvs tw cx lth in
  let (namesS,lvpS,_,_,_,_) = level sj sle in
  let (namesJ,lvpJ,_,_,piu,pthsJ) as lvJ = level jx hle in
  let piti = mlsd_pt_piti in
  let at i ix = mk_comb(el i mlsd_ln_letters,ix) in
  (* the point of the image ring of SUC jx; its eigenspace *)
  let itm = mlsp_point_tm l0 pi0 sj in
  let iths = CONJUNCTS(CONJUNCT2(ASSUME(snd(dest_exists itm)))) in
  let eig = CONJUNCT1(mlrsqt_use [] (iths @ lvpS @ pool)
    (namesS @ ["LT",mlsd_lt_at sj; "Ti",at 10 sj; "sT",at 11 sj;
               "eI",at 12 sj; "piTi",piti]) ML_T1_CORNER_RANK_LN) in
  (* the facts of the line prime tl jx and of the link *)
  let chJ = CONJUNCTS(MP (SPEC jx (cx "ch")) hlt)
  and lnJ = CONJUNCTS(MP (SPEC jx (cx "ln")) hlt)
  and lkJ = CONJUNCTS(MP (SPEC jx (el 10 tw)) hlt) in
  let poolS = chJ @ lnJ @ lkJ @ lvpS @ pool in
  (* the level jx written NL (SUC jx) * tl jx; the values of its point *)
  let eqJ = MP (SPEC jx (el 1 tw)) hlt in
  let lvpU = map (SUBS [eqJ]) lvpJ and pU = map (SUBS [eqJ]) pthsJ in
  let l1 = `l1:num` in
  let h3 = ASSUME(lhand(concl(SPEC l1 (el 3 pU)))) in
  let pv = GEN l1 (DISCH (concl h3)
    (TRANS (MP (SPEC l1 (el 3 pU)) h3)
           (SYM(MP (SPEC l1 (el 3 iths)) h3)))) in
  let fz = MP (SPEC jx (el 16 tw)) hlt
  and ftp = MP (SPEC jx (el 15 tw)) hlt in
  (* the point of the local algebra of the index jx kills the annihilator *)
  let primed = map (fun (s,t) -> s ^ "'",t)
    (filter (fun (s,_) -> not(mem s ["N"; "sp"; "O"; "k"; "pl"; "l0"; "p"]))
            namesJ) in
  let st = mlrsqt_spec []
    (["l",mlsd_o; "jx",jx] @ namesS @ primed @
     ["Ti",at 10 sj; "sT",at 11 sj; "eI",at 12 sj; "piTi",piti;
      "rT",at 14 sj; "piU",piu]) MLC3_POINT_STEP in
  let res = mlrsqt_mp ([eig; pv; fz; ftp] @ pU @ iths @ lvpU @ poolS) st in
  let pj = mlsp_point_down pool l0 pi0 jx lvJ (SUBS [SYM eqJ] res) hlt in
  let hc = ASSUME(mk_conj(concl hlt,itm)) in
  GEN jx (DISCH (concl hc)
    (PROVE_HYP (CONJUNCT1 hc)
      (PROVE_HYP (CONJUNCT2 hc) (CHOOSE (piti,ASSUME itm) pj))));;

(* At the index nl the point is the point pi0 = piI 0 of the first chain     *)
(* (pk0: its four clauses; eqs: the letters of the second chain at nl are    *)
(* those of the first chain at 0).                                           *)

let mlsp_point_base (l0:term) (pi0:term) (pk0:thm list) (eqs:thm list) =
  let nl = `nl:num` in
  let clause c =
    let g = vsubst [pi0,mlsd_pt_piti] c in
    let eq = PURE_REWRITE_CONV eqs g in
    EQ_MP (SYM eq) (mlrsqt_from_pool pk0 (rand(concl eq))) in
  let jn = prove(mk_imp(mk_eq(nl,nl),mk_eq(pi0,pi0)),REWRITE_TAC[]) in
  EXISTS (mlsp_point_tm l0 pi0 nl,pi0)
    (CONJ jn (end_itlist CONJ (map clause (mlsp_pt_clauses l0 nl))));;

(* THE POINTS: for every jx <= nl the image ring of the level jx has a point *)
(* with the four clauses, and it is pi0 when jx = nl.                        *)

let mlsp_points_all (pool:thm list) (cvs:term list) (tw:thm list)
      (cx:string->thm) (lth:thm) (pi0:term) (pk0:thm list) =
  let jx = mlsd_jx and nl = `nl:num` in
  let l0 = mlrsqt_var cvs "l0" in
  let jn12 = CONJUNCTS(MP (CONJUNCT1 (MP (SPEC nl lth) (SPEC nl LE_REFL)))
                          (REFL nl)) in
  let base = mlsp_point_base l0 pi0 pk0
               ([el 0 tw; el 7 tw; el 6 tw] @ jn12) in
  let step = mlsp_point_step pool cvs tw cx lth pi0 in
  let pabs = mk_abs(jx,mlsp_point_tm l0 pi0 jx) in
  let ind = mlc2_beta_at [pabs] (ISPECL [pabs; nl] MLJD_DOWN_INDUCT) in
  MP ind (CONJ base step);;

(* The clause on the newform of the point of the image ring of the level of  *)
(* index ix (le: ix <= nl; nths: the six clauses of the newform ws of the    *)
(* points of the first chain; cop0: N0 * p is prime to the inserted primes;  *)
(* dvk: N0 * p divides the level; vl: the values of the point pit).          *)

let mlsp_point_newp (l0:term) (ws:term list) (nths:thm list) (cop0:thm)
      (dvk:thm) (pit:term) (vl:thm) (ix:term) =
  let tm = vsubst [pit,mlsd_pt_piti]
             (mlsp_at l0 ix (el 50 mlsd_level_clauses)) in
  let evs,body = strip_exists tm in
  let dvx = MATCH_MP DIVIDES_TRANS (CONJ (el 0 nths) dvk) in
  let copx = MATCH_MP
    (NUMBER_RULE `!a b c:num. a divides b /\ coprime(b,c) ==> coprime(a,c)`)
    (CONJ (el 0 nths) cop0) in
  let l1,vb = dest_forall(concl(el 5 nths)) in
  let hv = ASSUME(lhand vb) in
  let valx = GEN l1 (DISCH (concl hv)
    (TRANS (MP (SPEC l1 (el 5 nths)) hv) (SYM(MP (SPEC l1 vl) hv)))) in
  mljt_exists_list evs ws body
    (mlrsqt_from_pool ([dvx; copx; valx] @ nths)
                      (vsubst (zip ws evs) body));;

(* ------------------------------------------------------------------------- *)
(* THE SECOND CHAIN WITH ITS POINTS, in the context of the first chain (its  *)
(* points g2 and their newform nws, nths). Result: the facts for the lines   *)
(* (the clauses of the line chain and of its context, the theorem of the     *)
(* levels and the points at the letters); the letters; the clauses as terms  *)
(* with the theorems from which they follow (the levels NL, NZ; the 65       *)
(* clauses of every level; the seven clauses of every rung; the letters at   *)
(* nl are those of the first chain at 0); the rule that discharges the       *)
(* choices.                                                                  *)
(* ------------------------------------------------------------------------- *)

let mlsp_second_chain (pool:thm list) (cvs:term list) (sks:term list)
      (bths:thm list) (cths:thm list) (ml:thm list) (lfr:thm) (ss:thm)
      (lth2:thm) (g2:thm) (nws:term list) (nths:thm list) (piI:term) =
  let (tw,lv0,frk0,lth,(z1,z2,zlev,scale),(d1,d2,dv0),cx),_,_,inner =
    mlsl_second_chain pool cvs sks bths cths ml lfr ss lth2 in
  let zero = `0` and nl = `nl:num` and jx = mlsd_jx in
  let sj = mk_comb(`SUC`,jx) in
  let l0 = mlrsqt_var cvs "l0" in
  let le0 = SPEC `ni:num` LE_0 in
  let pi0 = mk_comb(piI,zero) in
  let pk0 = CONJUNCTS(MP (SPEC zero g2) le0) in
  let allp = mlsp_points_all pool cvs tw cx lth pi0 pk0 in
  let piL = el 13 mlsd_ln_letters in
  let sk = mljd_skolem1 allp in
  let g2L = (let fv,fb = dest_exists(concl sk) in
             ASSUME(vsubst [piL,fv] fb)) in
  (* the clauses of a level and of a rung at the letters *)
  let le = ASSUME (vsubst [jx,`ix:num`] `ix <= nl`)
  and lt = ASSUME (vsubst [jx,`ix:num`] `ix < nl`) in
  let pk = CONJUNCTS(CONJUNCT2 (MP (SPEC jx g2L) le)) in
  let lvk = CONJUNCTS(CONJUNCT2 (MP (SPEC jx lth) le)) in
  let cop0 = mlrsqt_from_pool lv0
    (mlsd_lev_sub cvs zero (mlsd_z (el 63 mlsd_level_clauses))) in
  let c51 = mlsp_point_newp l0 nws nths cop0 (MP (SPEC jx (el 14 tw)) le)
              (mk_comb(piL,jx)) (el 3 pk) jx in
  let lev_tm = list_mk_conj (map (mlsd_at_ln jx) mlsd_level_clauses) in
  let lev66 = GEN jx (DISCH (concl le)
    (mlrsqt_from_pool (c51 :: pk @ lvk)
       (vsubst [l0,mlsd_fv "l0"] lev_tm))) in
  let hle = MP (SPECL [jx; nl] LT_IMP_LE) lt
  and sle = EQ_MP (SYM(SPECL [jx; nl] LE_SUC_LT)) lt in
  let vJ = el 3 (CONJUNCTS(CONJUNCT2 (MP (SPEC jx g2L) hle)))
  and vS = el 3 (CONJUNCTS(CONJUNCT2 (MP (SPEC sj g2L) sle))) in
  let l1,vb = dest_forall(concl vJ) in
  let hv = ASSUME(lhand vb) in
  let r6 = GEN l1 (DISCH (concl hv)
    (TRANS (MP (SPEC l1 vJ) hv) (SYM(MP (SPEC l1 vS) hv)))) in
  let rung_tm = list_mk_conj (map (mlsd_rung_ln jx) mlsd_ln_link) in
  let rg7 = GEN jx (DISCH (concl lt) (mlrsqt_from_pool
    (r6 :: MP (SPEC jx (el 16 tw)) lt :: CONJUNCTS(MP (SPEC jx (el 10 tw)) lt))
    rung_tm)) in
  let top = MP (SPEC nl g2L) (SPEC nl LE_REFL) in
  let jn12 = MP (CONJUNCT1 (MP (SPEC nl lth) (SPEC nl LE_REFL))) (REFL nl) in
  let terms =
    map (fun i -> el i mlsd_levels) [2; 3; 4; 5] @
    [mlsd_all jx `ix <= nl` lev_tm; mlsd_all jx `ix < nl` rung_tm] @
    mlsd_junction
  and thms = [el 0 tw; el 1 tw; z1; z2; lev66; rg7; el 7 tw; el 6 tw;
              MP (CONJUNCT1 top) (REFL nl)] @ CONJUNCTS jn12 in
  (tw,cx,lth,g2L,lv0,frk0),([mlsd_NL; mlsd_NZ] @ mlsd_ln_letters),
  (terms,thms),(fun th -> inner (CHOOSE (piL,sk) th));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_lpoint_saved_interface;;
type_invention_error := ml_rt_chain2_strict_lpoint_saved_tie;;
