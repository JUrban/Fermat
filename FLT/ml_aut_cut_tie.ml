(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE LEVEL OF A POINT OF THE     *)
(* IMAGE RING OF THE CUT WHOSE REPRESENTATION IS UNIPOTENT AT THE INSERTED   *)
(* PRIMES (the strong tie at the ring of the cut).                           *)
(*                                                                           *)
(* The setting is the front with a point of FLT/ml_aut_cut.ml (25            *)
(* variables, 53 hypotheses): the corner of the localized cohomology Mo of   *)
(* Gamma_0(N) at a level N = N0 m^2 with primes of line type, m the product  *)
(* of a finite set INs of primes q = 1 mod p with q^2 | N; the local Hecke   *)
(* algebra Th; a family bs of pairings with the skew block; THE CUT A of Mo  *)
(* by the operator of the central element and its adjoint; J the annihilator *)
(* of A in Th, TA = quotient_ring Th J the image ring of the cut and         *)
(* sA = ring_coset Th J (FLT/ml_aut_cut_ring.ml).                            *)
(*                                                                           *)
(*   ML_CUT_TIE_LEVEL  In this setting: for every point x of TA over O and   *)
(*       every adic representation rw over O that reduces to rbar, has the   *)
(*       traces x (sA (T_l)) and the determinants l at the Frobenius         *)
(*       elements outside sp, and trace 2, determinant 1 on the inertia      *)
(*       groups at the primes of INs, there is a newform f0 of a level M0    *)
(*       that divides N DIV m, with an embedding e0 of its ring of           *)
(*       coefficients into O that takes a_l(f0) to x (sA (T_l)) for the      *)
(*       primes l outside sp.                                                *)
(*                                                                           *)
(* It is the statement of ML_XI_TIE_LEVEL (FLT/ml_aut_xi_tie.ml) with        *)
(* the front of the cut in the place of the hypotheses of the corner with a  *)
(* basis over its image ring, and with the ring TA and the map sA in the     *)
(* place of the image ring of the whole module and its map in the clauses on *)
(* the point. No basis of Mo over an image ring is asked.                    *)
(*                                                                           *)
(* How the proof goes. The composite of sA and x is a point of Th over O, so *)
(* a member i of the family of points of Th, and the cut is occupied at it:  *)
(* ML_CUT_OPOINT_POSITIVE of FLT/ml_aut_cut_opoint.ml gives a class          *)
(* z <> 0 of Hom(Gamma_H(N DIV m), pa i), H the units modulo N DIV m of      *)
(* order prime to p modulo every prime of INs, with <d> T_l z = chi i (T_l)  *)
(* z for the primes l outside sp and the unit classes d with d d l in H, and *)
(* chi i (T_l) is the image of x (sA (T_l)) under the structure map of the   *)
(* point. By MLXT_TWISTED_CLASS_POINT of FLT/ml_aut_xi_tw.ml the system      *)
(* of x is that of a point of the Hecke algebra of Gamma_0(N DIV m) over O,  *)
(* and MLPT_POINT_NEWFORM at the level N DIV m gives the newform. The last   *)
(* two steps are those of the proof of ML_XI_TIE_LEVEL.                      *)
(*                                                                           *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface and the type invention flag at its end.  *)
(* ========================================================================= *)

let ml_aut_cut_tie_saved_tie = !type_invention_error;;

(* The files that this file needs, in the order of a fresh load.             *)
(* ml_aut_cut_opoint.ml: ML_CUT_OPOINT_POSITIVE; in its closure              *)
(* ml_aut_cut_ring.ml (ML_CUT_RING, the texts of TA and sA), ml_aut_cut.ml   *)
(* (the front with a point), ml_aut_xi_tw.ml (MLXT_TWISTED_CLASS_POINT,      *)
(* MLXT_NPRODUCT_LEVEL, MLXT_AT) and the files of the corner.                *)
type_invention_error := false;;
needs "FLT/ml_aut_cut_opoint.ml";;
(* ml_aut_xi_tie.ml: ML_XI_TIE_LEVEL (the statement is built from its        *)
(* conclusion), the type of the points and the injection into it.            *)
type_invention_error := false;;
needs "FLT/ml_aut_xi_tie.ml";;

let ml_aut_cut_tie_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The statement. It is built from the conclusion of ML_XI_TIE_LEVEL: its    *)
(* variables qb and rbar around the 25 of the front with a point of FLT/     *)
(* FLT/ml_aut_cut.ml; qbar_setting qb, the 53 hypotheses of                  *)
(* that front and its three clauses on rbar; then its part on the point x    *)
(* and the representation rw (six clauses and the conclusion) at the type of *)
(* the elements of TA, with TA for the image ring and sA for its map.        *)
(* ------------------------------------------------------------------------- *)

let mlcz_ta = mlct_pparse mlci_s_ta and mlcz_sa = mlct_pparse mlci_s_sa;;
let mlcz_tyz = hd(snd(dest_type(type_of mlcz_ta)));;
let mlcz_v = mlcl_var mlct_pvars;;
let mlcz_xv = mk_var("x",mk_fun_ty mlcz_tyz mlcl_tyo);;

let mlcz_tie_tm =
  let vs,b1 = strip_forall(concl ML_XI_TIE_LEVEL) in
  let h,b2 = dest_imp b1 in
  let hs = conjuncts h in
  let xs,b3 = strip_forall b2 in
  if not(length vs = 25 && length hs = 56 && length xs = 2)
  then failwith "mlcz: the shape of ML_XI_TIE_LEVEL" else
  let rb = snd(chop_list (length hs - 3) hs) in
  let fv = mlcl_var vs in
  let tz = inst [mlcz_tyz,`:Z`] in
  let xpart = vsubst [mlcz_ta,tz(fv "Ti"); mlcz_sa,tz(fv "sT")] (tz b3) in
  let body = mk_imp(list_mk_conj([hd hs] @ mlct_phyps @ rb),
                    list_mk_forall(map tz xs,xpart)) in
  list_mk_forall([hd vs] @ mlct_pvars @ [last vs],body);;

if not(frees mlcz_tie_tm = [] &&
       aconv (hd(fst(strip_forall(rand(snd(strip_forall
                mlcz_tie_tm)))))) mlcz_xv)
then failwith "mlcz: the statement" else ();;

(* The labels of the 57 hypotheses: qbar_setting qb ("qs"); the 42 of the    *)
(* corner of a level with primes of line type (the labels of                 *)
(* FLT/ml_aut_cornermult_ln.ml); INs is finite ("fins") and its primes       *)
(* are 1 mod p with squares dividing N ("insc"); the image ring of the whole *)
(* module ("sepi", "sker", "seI") and its point ("pthom", "ptstr", "ann",    *)
(* "newp"); the level equation ("lev"); the skew block ("skb"); the three    *)
(* clauses on rbar ("rb1", "rb2", "rb3").                                    *)

let mlcz_labs =
  ["qs"] @ mlcl_lab_core @
  ["fins"; "insc"; "sepi"; "sker"; "seI"; "pthom"; "ptstr"; "ann"; "newp";
   "lev"; "skb"; "rb1"; "rb2"; "rb3"];;

(* Terms of the proof, read in the variables of the front, the family of     *)
(* points np, pa, ha, chi of Th, an index i and the point x: the system      *)
(* lam l = x (sA (T_l)) and the statement that the member i of the family    *)
(* has the values ha i (lam l) at the T_l.                                   *)

let mlcz_sav = mk_var("sAv",type_of mlcz_sa);;
let mlcz_parse (s:string) =
  vsubst [mlcz_sa,mlcz_sav]
   (mlcm_parse_ctx
     (mlct_pvars @ [mlhk_np; mlhk_pa; mlhk_ha; mlhk_chi; `i:num`; mlcz_xv;
                    mlcz_sav]) s);;
let mlcz_lam = mlcz_parse ("\\l. x (sAv " ^ mlxt_s_pjtl ^ ")");;
let mlcz_chx = mlcz_parse
 ("!l. prime l /\\ ~(l IN sp) ==> chi i " ^ mlxt_s_pjtl ^
  " = ha i (x (sAv " ^ mlxt_s_pjtl ^ "))");;

(* ------------------------------------------------------------------------- *)
(* The setting: the hypotheses, the point x and the                          *)
(* representation rw with their six clauses ("xh" x is a homomorphism of TA  *)
(* to O, "xs" x is the identity on the scalars, "rwa" rw is adic, "rwr" it   *)
(* reduces to rbar, "rwi" trace 2 and determinant 1 on inertia at INs, "rwf" *)
(* the traces and determinants at the Frobenius elements); the context of    *)
(* the corner; O is a domain ("domo"); the points np, pa, ha, chi of the     *)
(* local algebra ("pts1", "pts2", "pts3"); sA is a homomorphism of Th to TA  *)
(* ("sah"). Then the member i of the family that is x up to the structure    *)
(* map ("ilt", "xfam") and the class z of the cut at it ("zin", "znz",       *)
(* "zeq"), by ML_CUT_OPOINT_POSITIVE; the nine clauses of the point i.       *)
(* ------------------------------------------------------------------------- *)

let mlcz_t_tac_1 : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS mlcz_labs) THEN
  MLRK_X_GEN_TAC "x" THEN MLRK_X_GEN_TAC "rw" THEN
  DISCH_THEN(MLHK_LABELS ["xh"; "xs"; "rwa"; "rwr"; "rwi"; "rwf"]) THEN
  MLHK_CORNER_SETUP_TAC THEN
  USE_THEN "dvro" (fun th ->
    LABEL_TAC "domo" (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
      (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)))) THEN
  MLCM_CTX_TAC ["O"; "k"; "pl"; "N"; "sp"; "theta"] (fun ts ->
    MP_TAC(ISPECL ts GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlhk_np (X_CHOOSE_THEN mlhk_pa
   (X_CHOOSE_THEN mlhk_ha (X_CHOOSE_THEN mlhk_chi
     (MLHK_LABELS ["pts1"; "pts2"; "pts3"]))))) THEN
  MP_TAC(SPECL mlct_vars ML_CUT_RING) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sah" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
      (el 4 (CONJUNCTS th)))) THEN
  MP_TAC(SPECL
   (mlct_vars @ [mlhk_np; mlhk_pa; mlhk_ha; mlhk_chi; mlcz_xv])
   ML_CUT_OPOINT_POSITIVE) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "ilt")
   (CONJUNCTS_THEN2 (LABEL_TAC "xfam") (MLRK_X_CHOOSE_THEN "z" (fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "zin" (el 0 cs) THEN LABEL_TAC "znz" (el 1 cs) THEN
      LABEL_TAC "zeq" (el 2 cs)))))) THEN
  MLXT_AT "pts1" [`i:num`] (MLHK_LABELS mlhk_lab_point);;

(* ------------------------------------------------------------------------- *)
(* The level N DIV m: m divides N ("mdn"), N DIV m is not 0 ("lev0"), its    *)
(* divisors divide N ("levd"), a prime of INs divides it exactly once        *)
(* ("levv"). The member i takes at a T_l the image of x (sA (T_l)) under its *)
(* structure map ("chx").                                                    *)
(* ------------------------------------------------------------------------- *)

let mlcz_t_tac_2 : tactic =
  MP_TAC(SPECL [mlcz_v "N"; mlcz_v "INs"] MLXT_NPRODUCT_LEVEL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "n0" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "fins" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MLXT_AT "insc" [`q:num`] STRIP_ASSUME_TAC THEN
    MLXT_AT "lv1" [`q:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "mdn" (el 0 cs) THEN LABEL_TAC "lev0" (el 1 cs) THEN
    LABEL_TAC "levd" (el 2 cs) THEN LABEL_TAC "levv" (el 3 cs)) THEN
  SUBGOAL_THEN mlcz_chx (LABEL_TAC "chx") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "xfam" MATCH_MP_TAC THEN
    USE_THEN "pjin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* MLXT_TWISTED_CLASS_POINT at the level N DIV m, the set INs, the point     *)
(* (pa i, ha i), the system lam l = x (sA (T_l)), the class z and rw, rbar.  *)
(* Four of its hypotheses are proved here: the primes of N DIV m lie in sp;  *)
(* a prime of INs divides N DIV m exactly once and is not p; lam l lies in   *)
(* O; the eigenvalue of <d> T_l on z is the image of lam l. The others are   *)
(* among the assumptions. It gives a point y of the Hecke algebra of level   *)
(* N DIV m with the values lam l ("yh", "yv"); MLPT_POINT_NEWFORM gives its  *)
(* newform, whose values ("ev") are those of the statement.                  *)
(* ------------------------------------------------------------------------- *)

let mlcz_t_tac_3 : tactic =
  MLCM_CTX_TAC
   ["qb"; "O"; "k"; "pl"; "p"; "N DIV " ^ mlxt_s_m; "sp"; "INs"; "pa i";
    "ha i"; "z"; "rw"; "rbar"]
   (fun ts ->
    let ts1,ts2 = chop_list 10 ts in
    let ith = REWRITE_RULE[]
     (ISPECL (ts1 @ [mlcz_lam] @ ts2)
       (INST_TYPE [mlxt_pt_ty,`:Q`] MLXT_TWISTED_CLASS_POINT)) in
    let a = conjuncts(lhand(concl ith)) in
    ASSUME_TAC mlxt_inj THEN
    SUBGOAL_THEN (el 9 a) ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      USE_THEN "primes" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "levd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (el 11 a) ASSUME_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MLXT_AT "insc" [`v:num`] STRIP_ASSUME_TAC THEN
      MLXT_AT "lv1" [`v:num`] STRIP_ASSUME_TAC THEN
      MLXT_AT "levv" [`v:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 18 a) ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC mlcz_ta THEN
      CONJ_TAC THENL [USE_THEN "xh" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      MLCM_CTX_TAC [mlcm_s_th] (fun us -> EXISTS_TAC (hd us)) THEN
      CONJ_TAC THENL [USE_THEN "sah" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "pjin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 21 a) ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
      MLXT_AT "chx" [`l:num`] (SUBST1_TAC o SYM) THEN
      USE_THEN "zeq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC ith) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "y"
   (CONJUNCTS_THEN2 (LABEL_TAC "yh") (LABEL_TAC "yv"))) THEN
  MLCM_CTX_TAC ["N DIV " ^ mlxt_s_m; "sp"; "O"; "y"] (fun ts ->
    MP_TAC(ISPECL ts MLPT_POINT_NEWFORM)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M0:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f0:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN MLRK_X_GEN_TAC "e0" THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "ev" (last cs)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MLXT_AT "ev" [`l:num`] SUBST1_TAC THEN
  MLXT_AT "yv" [`l:num`] ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* THE LEVEL OF A POINT OF THE IMAGE RING OF THE CUT. In the setting of the  *)
(* front with a point of FLT/ml_aut_cut.ml, with TA the image ring of        *)
(* the cut and sA its map from the local Hecke algebra, INs the set of       *)
(* primes q = 1 mod p whose squares divide N and m their product: for every  *)
(* point x of TA over O and every adic representation rw over O that reduces *)
(* to rbar, has trace x (sA (T_l)) and determinant l at the Frobenius        *)
(* elements outside sp, and trace 2 and determinant 1 on the inertia groups  *)
(* at the primes of INs, there is a newform f0 of a level M0 that divides    *)
(* N DIV m, with an embedding e0 of its ring of coefficients into O that     *)
(* takes a_l(f0) to x (sA (T_l)) for the primes l outside sp.                *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_TIE_LEVEL = prove
 (mlcz_tie_tm,
  mlcz_t_tac_1 THEN mlcz_t_tac_2 THEN mlcz_t_tac_3);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_tie_saved_interface;;
type_invention_error := ml_aut_cut_tie_saved_tie;;
