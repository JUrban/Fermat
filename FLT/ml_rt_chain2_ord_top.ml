(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE HECKE SIDE OF THE R = T     *)
(* THEOREM WITH TWO KINDS OF RUNGS FOR A CURVE MULTIPLICATIVE AT p, the      *)
(* ordinary case (the antecedents 44 to 63 and 68 to 129 of ML_RT_TOP2_ORD,  *)
(* the R = T theorem on universal deformation rings whose statement is the   *)
(* term ml_rt_top2_ord_text of FLT/ml_rt_chain2_texts.ml, at the Hecke       *)
(* data of the two chains and of the rung at p), with the strong tie at the  *)
(* top ring.                                                                 *)
(*                                                                           *)
(* THE FRAME (mlc5_ord_frame of FLT/ml_rt_chain2_ord.ml): the                *)
(* antecedents 1 to 29, 31 to 36, 38 to 43 and 64 to 67 of ML_RT_TOP2_ORD, a *)
(* semistable curve bad at p with irreducible p-torsion and its squarefree   *)
(* minimal level N0 prime to p, the set Smin, the chain qi of the bad primes *)
(* with unramified p-torsion that are 1 modulo p, the chain tl of those that *)
(* are not, the scalars zl of the lines of the residual representation at    *)
(* the tl j, and the coefficient ring l.                                     *)
(*                                                                           *)
(* THE STATEMENTS that the two rules of this file give.                      *)
(*  mlc6_tie_derive: the theorem on the rung at p (its argument) with one    *)
(*    conjunct more, the strong tie at the level NL 0 * p: if the module of  *)
(*    that level has a finite basis over its image ring Ti', every point x   *)
(*    of Ti' over l whose composition with the representation has trace 2 on *)
(*    the inertia groups at the qi j is the system of an eigenform of a      *)
(*    squarefree level whose primes are in Smin or are qi j or tl j.         *)
(*  mlc6_top_derive: under the frame there are the forty-one Hecke           *)
(*    variables of ML_RT_TOP2_ORD (those of the two chains, and Tho, hTo,    *)
(*    pTo, rTo, Fro, piTo, Moo, eTo, Bo, im, jm, dl, P0, alpha, sg for the   *)
(*    level at p) with its antecedents 44 to 63 (the minimal level and the   *)
(*    insert rungs), 68 to 73 (the junction), 74 (the rungs of line type),   *)
(*    75 to 129 (the rung at p) and the strong tie at Tho.                   *)
(*                                                                           *)
(* How the proofs go. By rules. The tie: MLC5_TIE_PUSH (FLT/                 *)
(* ml_rt_chain2_tie.ml) at the letters of the level NL 0 * p with the set of *)
(* the qi j; its point is the point of the image ring of NL 0 * p with the   *)
(* eigenvalues of the newform of the minimal level (MLC6_POINT_P above the   *)
(* second point of ThL 0), whose level divides N0; the level of the newform  *)
(* of a point x divides NL 0 * p DIV m, which is squarefree (MLC4B_TIE_      *)
(* ARITH). The top: each antecedent at the witnesses is brought to a normal  *)
(* form by beta reduction, as for a curve good at p (FLT/                    *)
(* ml_rt_chain2_flat.ml); 75 to 129 are the clauses of the rung at p.        *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_ord_top_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* mlc6_rungp_derive, the letters of the level NL 0 (mlc6_names0, mlc6_at0,  *)
(* mlc6_level0_facts); in its closure MLC6_POINT_P (FLT/                     *)
(* ml_rt_chain2_ordp.ml), the tools of the tie for a curve good at p         *)
(* (FLT/ml_rt_chain2_tie.ml: MLC5_TIE_PUSH, mlc5_min_newform,                *)
(* mlc5_second_point, mlc5_top_levels, the lemmas on the set of the qi j),   *)
(* the normal forms of the top (FLT/ml_rt_chain2_flat.ml), the term          *)
(* ml_rt_top2_ord_text (FLT/ml_rt_chain2_texts.ml).                          *)
needs "FLT/ml_rt_chain2_ord_rungp.ml";;
type_invention_error := false;;
(* MLC4B_TIE_ARITH.                                                          *)
needs "FLT/ml_rt_chain2_tiearith.ml";;

let ml_rt_chain2_ord_top_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The Hecke side of ML_RT_TOP2_ORD at the types of the Hecke     *)
(* data: its variables, its antecedents by number; the strong tie.           *)
(* ========================================================================= *)

let mlc6_tvs,mlc6_ants =
  let tvs,tbody = strip_forall(inst mlc2_tyin ml_rt_top2_ord_text) in
  tvs,conjuncts(lhand tbody);;

let mlc6_hvs =
  subtract mlc6_tvs (map (mlrsqt_var mlc6_tvs) mlc2_frame_names);;

if not(length mlc6_ants = 129 && length mlc6_hvs = 41)
then failwith "mlc6: the antecedents of ML_RT_TOP2_ORD" else ();;

(* THE STRONG TIE of the boundary statement of the lift for a curve          *)
(* multiplicative at p, at the Hecke variables: if the module Moo of the     *)
(* level at p has a finite basis over its ring Tho, then every homomorphism  *)
(* x of Tho to l over l whose composition with the representation rTo has    *)
(* trace 2 on the inertia groups at the qi j is the system of an eigenform   *)
(* of a squarefree level supported on Smin, the qi and the tl, with the      *)
(* traces of x at the Frobenius elements outside these primes. It is the tie *)
(* of a curve good at p (mlc3_tie_tm of FLT/ml_rt_chain2_flat.ml) at         *)
(* the letters of the level at p, without its clause "p does not divide the  *)
(* level".                                                                   *)

let mlc6_tie_tm =
  let hv = mlrsqt_var mlc6_hvs and fv = mlrsqt_var mlc3_hvs in
  let at0 s = mk_comb(fv s,mlc6_zero) in
  let tm = subst [hv "Tho",at0 "ThL"; hv "hTo",at0 "hTL"; hv "rTo",at0 "rL";
                  hv "Moo",at0 "MoL"; hv "eTo",at0 "eTL"] mlc3_tie_tm in
  let blk,rest = dest_imp tm in
  let x,xb = dest_forall rest in
  let hx,ex = dest_imp xb in
  let evs3,cb = strip_exists ex in
  let cs = conjuncts cb in
  if length cs <> 6 || not(is_neg(el 1 cs))
  then failwith "mlc6_tie_tm: the six clauses of the tie" else
  mk_imp(blk,mk_forall(x,mk_imp(hx,
    list_mk_exists(evs3,list_mk_conj(hd cs :: tl(tl cs))))));;

(* ========================================================================= *)
(* Section 2. The witnesses.                                                 *)
(* ========================================================================= *)

(* The witnesses of the forty-one Hecke variables, from the letters evs of   *)
(* the theorem on the rung at p and its fifty-five clauses rcls: pairs       *)
(* (witness, variable) in the order of the variables. For the two chains:    *)
(* the witnesses of a curve good at p (mlc3_witnesses). For the level at p:  *)
(* the image ring Ti' with its structure map \c. sT' (structure c), its      *)
(* residue map pTi' and its point piTi', the pushed representation           *)
(* \sg. ring_matrix_map sT' (rT' sg), the Frobenius elements outside the set *)
(* of primes, the localized module of NL 0 * p with the action eI' and the   *)
(* pairing bT', the maps ioP, joP, the matrix PlP and the element sgP; dl    *)
(* and alpha are the terms of the clauses "dl is in ThL 0" and "alpha is in  *)
(* l" of the rung (the 43rd and the 53rd).                                   *)

let mlc6_witnesses (evs:term list) (rcls:thm list) =
  let v = mlc2_ov in
  let ev = mlrsqt_var evs and hv = mlrsqt_var mlc6_hvs in
  let at0 = mlc6_at0 evs in
  let cv = `c:L` and sv = `sg:A->A` in
  let arg i = rand(rator(concl(el i rcls))) in
  let wit =
    mlc3_witnesses evs @
    [v "Ti'",hv "Tho";
     mk_abs(cv,mk_comb(v "sT'",mk_comb(at0 (mlc6_upt mlrsqt_ht_n),cv))),
     hv "hTo";
     v "pTi'",hv "pTo";
     mk_abs(sv,list_mk_icomb "ring_matrix_map"
       [v "sT'"; mk_comb(v "rT'",sv)]),hv "rTo";
     vsubst [mlc2_sp2,v "sp"] mlrsqt_frobset,hv "Fro";
     v "piTi'",hv "piTo";
     at0 (mlc6_upt mlrsqt_mo_n),hv "Moo";
     v "eI'",hv "eTo"; v "bT'",hv "Bo";
     ev "ioP",hv "im"; ev "joP",hv "jm"; arg 42,hv "dl";
     ev "PlP",hv "P0"; arg 52,hv "alpha"; ev "sgP",hv "sg"] in
  map (fun x ->
    fst(find (fun (_,y) -> fst(dest_var y) = fst(dest_var x)) wit),x)
    mlc6_hvs;;

(* ========================================================================= *)
(* Section 3. THE STRONG TIE AT THE LEVEL NL 0 * p.                          *)
(* ========================================================================= *)

(* The points for the tie. f2 and dths = the conjuncts of the frame and of   *)
(* the theorem on the rung at p at the letters evs. The newform (M1J, f1J,   *)
(* e1J) of the point of the minimal level and the second point piTi of ThL 0 *)
(* with its eigenvalues (FLT/ml_rt_chain2_tie.ml); above it the point        *)
(* piTi2 of the image ring of NL 0 * p with the same eigenvalues             *)
(* (MLC6_POINT_P; the context facts of the newform at the system of NL 0).   *)

let mlc6_tie_points (landed:term) (f2:thm list) (dths:thm list)
                    (evs:term list) =
  let v = mlc2_ov in
  let zero = mlc6_zero in
  let nfex,nths,nfs = mlc5_min_newform dths evs f2 in
  let pt2 = mlc5_second_point dths evs nfs in
  let pv,pb = dest_exists(concl pt2) in
  let piTi = v "piTi" in
  let p2 = CONJUNCTS(ASSUME(vsubst [piTi,pv] pb)) in
  let ((lvl0,lev4,_),(ml,lfn,lev0,pn0),(tr0,_,_),_) =
    mlc6_level0_facts landed f2 dths evs in
  let lv,lb = dest_forall(concl(el 3 nfs)) in
  let h3 = ASSUME(lhand lb) in
  let nf3 = GEN lv (DISCH (lhand lb)
    (TRANS (MP (SPEC lv (el 3 nfs)) h3)
           (SYM(MP (SPECL [zero; lv] (el 33 dths)) (CONJUNCT2 h3))))) in
  let nf0 = MATCH_MP DIVIDES_TRANS (CONJ (hd nfs) (el 1 lev0)) in
  let names1 = mlc3_names (mlc2_lv_pairs zero) @
    ["M0",el 0 mlc5_nvs; "f0",el 1 mlc5_nvs; "e0",el 2 mlc5_nvs] in
  let ex2 = mlrsqt_mp
    ([nf0; nf3; el 1 nfs; el 2 nfs] @ p2 @ lev4 @ lvl0 @ dths @ f2)
    (mlrsqt_spec mlc2_outer names1 MLC6_POINT_P) in
  let qv,qb0 = dest_exists(concl ex2) in
  let piT2 = mk_var("piTi2",type_of qv) in
  let q2 = CONJUNCTS(ASSUME(vsubst [piT2,qv] qb0)) in
  ((nfex,nths,nfs),(piTi,pt2),(piT2,ex2,q2),(ml,lfn,lev0,pn0),tr0);;

(* The facts on the set INs = {qi j | j < ni} at the level NL 0 * p: its     *)
(* clause (the squares of the qi j divide NI nl, which divides NL 0 * p),    *)
(* and "a prime whose square divides NL 0 * p is in INs" (such a square      *)
(* divides NL 0, p being prime to NL 0, hence NI nl).                        *)

let mlc6_tie_ins (f2:thm list) (evs:term list) (lfn,lev0,pn0) (nU:term) =
  let v = mlc2_ov in
  let ev = mlrsqt_var evs in
  let nl = `nl:num` and ni = `ni:num` and p = v "p" in
  let qi = `qi:num->num` in
  let nN = mk_comb(ev "NL",mlc6_zero) and nI = mk_comb(ev "NI",nl) in
  let pqi = mlc2_all_rule f2 `!j. j < ni ==> prime ((qi:num->num) j)`
  and cqi = mlc2_all_rule f2
    `!j. j < ni ==> ((qi:num->num) j == 1) (mod p)` in
  let dvU = MP (SPECL [nI; nN; p] DIVIDES_RMUL) (el 1 lev0) in
  let isub = ["NI",ev "NI"; "qi",qi; "tl",v "tl"; "nl",nl; "ni",ni;
              "N",nU; "p",p] in
  let i45 = mlrsqt_use [] (pqi :: cqi :: dvU :: lfn) isub MLC5_INS_LEVEL in
  let tv = `t:num` in
  let ht = ASSUME(vsubst [nU,`m:num`] `t * t divides (m:num)`) in
  let sqU = GEN tv (DISCH (concl ht)
    (MP (SPEC tv (el 5 lev0))
        (MP (SPECL [nN; p; tv] MLC2_SQUARE_DIVIDES_MUL)
            (CONJ (mlrsqt_from_pool f2 `prime (p:num)`) (CONJ pn0 ht))))) in
  let sqi = mlrsqt_use [] (sqU :: lfn) isub MLC5_SQUARES_INS in
  (dvU,i45,sqi);;

(* THE TIE AT THE LEVEL NL 0 * p. MLC5_TIE_PUSH at the letters of that level *)
(* (the primed letters, LT := p INSERT LT0, the point piTi2, the set INs);   *)
(* its hypotheses are clauses of the level and of the point, the facts on    *)
(* INs, the newform of the point (the newform of the minimal level: its      *)
(* level divides N0, which no qi j divides), the traces of r in the values   *)
(* of the character of NL 0 * p, and the hypothesis of the tie (the module   *)
(* has a finite basis over the image ring), which is assumed. Result: the    *)
(* tie (for every point x a newform with seven clauses), the assumed         *)
(* hypothesis, the points, the newform of the minimal level, and six facts   *)
(* for the arithmetic of the level.                                          *)

let mlc6_tie_levelp (landed:term) (f2:thm list) (dths:thm list)
                    (evs:term list) =
  let v = mlc2_ov in
  let ni = `ni:num` and qi = `qi:num->num` in
  let ((nfex,nths,nfs),pt2,(piT2,ex2,q2),(ml,lfn,lev0,pn0),tr0) =
    mlc6_tie_points landed f2 dths evs in
  let at0 = mlc6_at0 evs in
  let pP tm = mlrsqt_from_pool dths (at0 tm) in
  let nU = at0 (mlc6_upt (v "N")) in
  let ins = `{(qi:num->num) j | j | j < ni}` in
  let instP = mlrsqt_spec mlc2_outer
    (["N",nU; "sp",mlc2_sp2; "LT",mlc6_ltp0; "piTi",piT2; "INs",ins] @
     map (fun s -> s,v (s ^ "'"))
      ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e";
       "Ti"; "sT"; "eI"; "rT"])
    MLC5_TIE_PUSH in
  let hyP = conjuncts(lhand(concl instP)) in
  if length hyP <> 60 then failwith "mlc6_tie_levelp: 60 hypotheses" else
  let fin = SPECL [qi; ni] MLC5_FINITE_INS in
  let (dvU,i45,sqi) = mlc6_tie_ins f2 evs (lfn,lev0,pn0) nU in
  (* the newform of the point piTi2 *)
  let oqi = mlc2_all_rule f2
    `!j. j < ni ==> prime ((qi:num->num) j) /\ ~(qi j IN (Smin:num->bool))`
  in
  let cop = mlrsqt_use [] (SUBS [el 0 dths] (el 0 nths) :: oqi :: ml)
    ["qi",qi; "ni",ni; "Smin",`Smin:num->bool`; "n0",`N0:num`;
     "M",hd mlc5_nvs] MLC5_MIN_COPRIME in
  let d0 = MATCH_MP DIVIDES_TRANS (CONJ (hd nfs) dvU) in
  let lv,lb = dest_forall(concl(el 3 q2)) in
  let vals = GEN lv (DISCH (lhand lb)
    (SYM(MP (SPEC lv (el 3 q2)) (ASSUME(lhand lb))))) in
  let newp = mlc2_exists_intro (el 51 hyP) mlc5_nvs (end_itlist CONJ
    [d0; cop; el 1 nths; el 2 nths; el 3 nths; el 4 nths; vals]) in
  (* the traces of r *)
  let avs,b = strip_forall(el 54 hyP) in
  let cj = CONJUNCTS(ASSUME(lhand b)) in
  let trq = mlrsqt_mp cj (SPECL avs tr0) in
  let pq = CONJ (el 0 cj) (el 2 cj) in
  let e1 = MP (SPEC (hd avs) (pP (el 8 mlc6_ant0'))) pq
  and e2 = MP (SPEC (hd avs) (pP (el 4 mlc6_link))) pq in
  let tr56 = GENL avs (DISCH (lhand b)
    (CONJ (TRANS (CONJUNCT1 trq) (SYM(TRANS e1 e2))) (CONJUNCT2 trq))) in
  (* the tie; no cube of a prime divides NL 0 * p *)
  let blk = el 48 hyP in
  let tieP = mlrsqt_mp
    ([fin; i45; newp; tr56; ASSUME blk] @ q2 @ dths @ f2) instP in
  let l1U = pP (el 0 mlc6_levcl') in
  let tv,tb = dest_forall(concl l1U) in
  let cu = GEN tv (DISCH (lhand tb)
    (CONJUNCT1(MP (SPEC tv l1U) (ASSUME(lhand tb))))) in
  (tieP,blk,pt2,(piT2,ex2),nfex,(nU,ins),
   [pP (el 0 mlc6_ant0'); fin; i45; cu; sqi; pP (el 1 mlc6_ant0')]);;

(* THE DERIVATION. rp_th = the theorem on the rung at p of the family,       *)
(* landed = the frame of its chain of inserted primes, fvs and frame2 = the  *)
(* variables and the frame of the two chains. Result: that theorem with one  *)
(* conjunct more, the strong tie at the level NL 0 * p in the text of the    *)
(* boundary statement of the lift (the beta normal form of mlc6_tie_tm at    *)
(* the witnesses). The hypothesis on the inertia groups passes from the      *)
(* qi j to the set INs (MLC5_INS_FORALL); the clauses of the tie are those   *)
(* of MLC4B_TIE_ARITH at the level NL 0 * p.                                 *)

let mlc6_tie_derive (rp_th:thm) (landed:term) (fvs:term list)
                    (frame2:term) =
  let v = mlc2_ov in
  let f2 = CONJUNCTS(ASSUME frame2) in
  let exD,cl,op = mlc2_enter rp_th frame2 in
  let evs,eb = strip_exists(concl exD) in
  let dths = CONJUNCTS(ASSUME eb) in
  let ni = `ni:num` and qi = `qi:num->num` in
  let (tieP,blk,(piTi,pt2),(piT2,ex2),nfex,(nU,ins),facts) =
    mlc6_tie_levelp landed f2 dths evs in
  (* the hypothesis on the inertia groups: from the qi j to the set INs *)
  let x0,xb0 = dest_forall(concl tieP) in
  let hxs = conjuncts(lhand xb0) in
  let avsI,bI = strip_forall(el 2 hxs) in
  let qI = hd avsI and rest = tl avsI and j = `j:num` in
  let rI = rand(lhand bI) and cI = rand bI in
  let rJ = vsubst [mk_comb(qi,j),qI] rI and hjt = mk_binary "<" (j,ni) in
  let xj = list_mk_forall(j :: rest,mk_imp(mk_conj(hjt,rJ),cI)) in
  let pl0 = mk_abs(qI,list_mk_forall(rest,mk_imp(rI,cI))) in
  let th1 = GEN j (DISCH hjt (GENL rest (DISCH rJ
    (MP (SPECL (j :: rest) (ASSUME xj))
        (CONJ (ASSUME hjt) (ASSUME rJ)))))) in
  let th2 = MP (mlc2_beta_at [pl0] (ISPECL [qi; ni; pl0] MLC5_INS_FORALL))
               th1 in
  let hI = ASSUME(lhand bI) in
  let xi_th = GENL avsI (DISCH (lhand bI)
    (MP (SPECL rest (MP (SPEC qI th2) (CONJUNCT1 hI))) (CONJUNCT2 hI))) in
  let exth = MP (SPEC x0 tieP)
    (end_itlist CONJ [ASSUME(el 0 hxs); ASSUME(el 1 hxs); xi_th]) in
  (* the newform of x: the clauses of the tie *)
  let evs3,eb3 = strip_exists(concl exth) in
  let cs = CONJUNCTS(ASSUME eb3) in
  let avs7,b7 = strip_forall(concl(el 6 cs)) in
  let trl = mk_abs(last avs7,lhs(rand b7)) in
  let cset = SPECL [`nl:num`; ni; v "tl"; qi; `Smin:num->bool`]
               MLC5_COMBINED_SET in
  let ar = CONJUNCTS(mlrsqt_mp (cset :: facts @ cs)
    (mlc2_beta_at [trl] (mlrsqt_spec []
      ["qb",v "qb"; "l",v "l"; "p",v "p"; "Smin",`Smin:num->bool`;
       "ni",ni; "qi",qi; "nl",`nl:num`; "tl",v "tl"; "sp",mlc2_sp2;
       "N",nU; "INs",ins; "M0",el 0 evs3; "f0",el 1 evs3; "e0",el 2 evs3;
       "tr",trl] MLC4B_TIE_ARITH))) in
  (* the tie in the text of the boundary statement *)
  let n = length dths in
  let wit = mlc6_witnesses evs
              (map (fun i -> el i dths) ((n - 55)--(n - 1))) in
  let tgt = rand(concl(mlc3_beta(vsubst wit mlc6_tie_tm))) in
  let xt,xtb = dest_forall(rand tgt) in
  let tvs,tbody = strip_exists(vsubst [x0,xt] (rand xtb)) in
  let th_ex = mlc2_exists_intro (list_mk_exists(tvs,tbody)) evs3
    (mlrsqt_from_pool ar (vsubst (zip evs3 tvs) tbody)) in
  let hxj = list_mk_conj [el 0 hxs; el 1 hxs; xj] in
  let th_x = GEN x0 (DISCH hxj (itlist PROVE_HYP (CONJUNCTS(ASSUME hxj))
    (mlc6_chooses evs3 exth th_ex))) in
  let th_n = mlc6_chooses mlc5_nvs nfex
    (mlc6_choose (piTi,pt2) (mlc6_choose (piT2,ex2) (DISCH blk th_x))) in
  let ctie = mlc3_via mlc3_beta mlc3_beta th_n tgt in
  (* the letters and the inputs again *)
  let res = mlc6_chooses evs exD
    (itlist SIMPLE_EXISTS evs (CONJ (ASSUME eb) ctie)) in
  let th = itlist DISCH (mljf_setify cl)
    (GENL fvs (itlist DISCH (mljf_setify op) (DISCH frame2 res))) in
  if hyp th = [] && frees(concl th) = [] then th
  else failwith "mlc6_tie_derive: hypotheses or free variables";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_ord_top_saved_interface;;
type_invention_error := ml_rt_chain2_ord_top_saved_tie;;
