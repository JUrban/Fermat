(* ========================================================================= *)
(* Modularity lifting, the automorphic side: A POINT OVER O OF THE IMAGE     *)
(* RING OF THE CUT IS A MEMBER OF THE FAMILY OF POINTS OF THE LOCAL HECKE    *)
(* ALGEBRA, AND THE CUT IS OCCUPIED AT THAT MEMBER.                          *)
(*                                                                           *)
(* The setting is the front of FLT/ml_aut_cut.ml without a point (24         *)
(* variables, 49 hypotheses): the local Hecke algebra Th with its structure  *)
(* map hT, the cut A of the corner module Mo, J the annihilator of A in Th,  *)
(* TA = quotient_ring Th J the image ring of the cut and sA = ring_coset Th  *)
(* J; a family (np, pa, ha, chi) of points of Th, as                         *)
(* GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS gives one; and a point x of TA over O:  *)
(* a ring homomorphism of TA to O with x (sA (hT c)) = c.                    *)
(*                                                                           *)
(*   ML_CUT_OPOINT_MEMBER    some member i of the family is x up to the      *)
(*        structure map: chi i y = ha i (x (sA y)) for y in Th; and it kills *)
(*        J (this is the last hypothesis of ML_CUT_OCC_NONZERO and of        *)
(*        ML_CUT_POSITIVE_POINT of FLT/ml_aut_cut_occ.ml at i).              *)
(*   ML_CUT_OPOINT_POSITIVE  at such a member i the conclusion of            *)
(*        ML_CUT_POSITIVE_POINT holds: a nonzero class in the cohomology of  *)
(*        the level N DIV m with the twisted units and the coefficients pa i *)
(*        on which the operators <d> T_l act through chi i (m the product of *)
(*        the inserted primes).                                              *)
(*                                                                           *)
(* How the proofs go. The composite of sA and x is a point of Th over O; Th  *)
(* is finite, hence integral, over the domain O                              *)
(* (GAMMA0_HECKE_LOCAL_ALGEBRA_REDUCED_FINITE), so the composite is a member *)
(* of the family (MLXT_POINT_IN_FAMILY of FLT/ml_aut_xi_tw.ml). The map      *)
(* sA kills J (ML_CUT_RING), and ring homomorphisms send 0 to 0, so the      *)
(* member kills J. The second statement is ML_CUT_POSITIVE_POINT at the      *)
(* member, with the fraction ring of pa i as its field of fractions. The     *)
(* family of points of TA (FLT/ml_aut_cut_points.ml) is not used.            *)
(*                                                                           *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface and the type invention flag at its end.  *)
(* ========================================================================= *)

let ml_aut_cut_opoint_saved_tie = !type_invention_error;;
(* ml_aut_cut_occ.ml: ML_CUT_OCC_NONZERO, ML_CUT_POSITIVE_POINT; in its      *)
(* closure ml_aut_cut_ring.ml (ML_CUT_RING, mlci_s_ta, mlci_s_sa),           *)
(* ml_aut_cut.ml (mlct_vars, mlct_hyps, mlct_labs, mlct_parse) and           *)
(* ml_aut_cornermult_ln.ml (mlcl_pti, mlcl_tyo, mlcl_tyth).                  *)
type_invention_error := false;;
needs "FLT/ml_aut_cut_occ.ml";;
(* ml_aut_xi_tw.ml: MLXT_POINT_IN_FAMILY. *)
type_invention_error := false;;
needs "FLT/ml_aut_xi_tw.ml";;

let ml_aut_cut_opoint_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The statements. The variables are the 24 of the front, the family np, pa, *)
(* ha, chi and the point x. The hypotheses are the 49 of the front, the      *)
(* three clauses of the family, and the two clauses of a point of an image   *)
(* ring over O (mlcl_pti of FLT/ml_aut_cornermult_ln.ml) at the ring TA      *)
(* and the map sA with x for the point. The clause "the member i kills J" is *)
(* the hypothesis 55 of ML_CUT_OCC_NONZERO.                                  *)
(* ------------------------------------------------------------------------- *)

let mlcy_ta = mlct_parse mlci_s_ta and mlcy_sa = mlct_parse mlci_s_sa;;
let mlcy_tyz = hd(snd(dest_type(type_of mlcy_ta)));;
let mlcy_x = mk_var("x",mk_fun_ty mlcy_tyz mlcl_tyo);;
let mlcy_xcl =
  let at t =
    let t' = inst [mlcy_tyz,`:Z`] t in
    let pick n = find (fun v -> fst(dest_var v) = n) (frees t') in
    let sub n tm = try [tm,pick n] with Failure _ -> [] in
    vsubst (sub "Ti" mlcy_ta @ sub "sT" mlcy_sa @ sub "piTi" mlcy_x) t' in
  map at mlcl_pti;;
let mlcy_vars = mlct_vars @ [mlhk_np; mlhk_pa; mlhk_ha; mlhk_chi];;
let mlcy_hyps = mlct_hyps @ [mlhk_pts] @ mlcy_xcl;;
let mlcy_y = mk_var("y",mlcl_tyth);;
let mlcy_comp = mk_abs(mlcy_y,mk_comb(mlcy_x,mk_comb(mlcy_sa,mlcy_y)));;
let mlcy_ilt = mk_binary "<" (`i:num`,mlhk_np);;
let mlcy_xfam =
  let th = mlct_parse mlcm_s_th and iv = `i:num` in
  mk_forall(mlcy_y,mk_imp(
    list_mk_icomb "IN" [mlcy_y; list_mk_icomb "ring_carrier" [th]],
    mk_eq(list_mk_comb(mlhk_chi,[iv; mlcy_y]),
          list_mk_comb(mlhk_ha,
            [iv; mk_comb(mlcy_x,mk_comb(mlcy_sa,mlcy_y))]))));;
let mlcy_kills =
  el 54 (conjuncts(lhand(snd(strip_forall(concl ML_CUT_OCC_NONZERO)))));;
let mlcy_pos =
  let t = rand(snd(strip_forall(concl ML_CUT_POSITIVE_POINT))) in
  if subset (frees t) (`i:num` :: mlcy_vars) then t
  else failwith "mlcy_pos: the conclusion of ML_CUT_POSITIVE_POINT";;
let mlcy_statement (c:term) =
  list_mk_forall(mlcy_vars @ [mlcy_x],
    mk_imp(list_mk_conj mlcy_hyps,
      mk_exists(`i:num`,list_mk_conj [mlcy_ilt; mlcy_xfam; c])));;
let mlcy_member_tm = mlcy_statement mlcy_kills;;
let mlcy_positive_tm = mlcy_statement mlcy_pos;;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_OPOINT_MEMBER. The instance of MLXT_POINT_IN_FAMILY at O, Th, hT,  *)
(* the composite of sA and x, and the family of Th.                          *)
(* ------------------------------------------------------------------------- *)

let mlcy_member_inst =
  REWRITE_RULE[]
   (ISPECL
     [mlct_parse "O"; mlct_parse mlcm_s_th; mlct_parse mlcm_s_ht;
      mlcy_comp; mlhk_np; mlhk_pa; mlhk_ha; mlhk_chi]
     MLXT_POINT_IN_FAMILY);;

let ML_CUT_OPOINT_MEMBER = prove
 (mlcy_member_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLCM_LABELS
   (mlct_labs @ ["pts1"; "pts2"; "pts3"; "xh"; "xs"])) THEN
  (* O is a domain ("odom"); Th is integral over O ("tint") *)
  USE_THEN "dvr" (fun th -> LABEL_TAC "odom"
    (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
      (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)))) THEN
  MLCM_USE ["dvr"; "res"; "cpl"; "fk"; "ch0"; "n0"; "prS"; "thom"]
   (fun ths ->
     let cl = CONJUNCTS(MATCH_MP GAMMA0_HECKE_LOCAL_ALGEBRA_REDUCED_FINITE
                (end_itlist CONJ ths)) in
     LABEL_TAC "tint"
      (MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION (el 3 cl))) THEN
  (* sA is a homomorphism of Th to TA ("sah") with the kernel J ("sak") *)
  MP_TAC(SPECL mlct_vars ML_CUT_RING) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "sah" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (el 4 cs))
    THEN LABEL_TAC "sak" (el 5 cs)) THEN
  (* the clauses of the family that the member lemma reads ("ptd") *)
  SUBGOAL_THEN (el 4 (conjuncts(lhand(concl mlcy_member_inst))))
  (LABEL_TAC "ptd") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ilt") THEN
    MLCM_USE ["pts1"; "ilt"] (fun ths ->
      let cs = CONJUNCTS(MATCH_MP (el 0 ths) (el 1 ths)) in
      let dom = MATCH_MP PID_IMP_INTEGRAL_DOMAIN
                 (CONJUNCT1(GEN_REWRITE_RULE I [DVR] (el 0 cs))) in
      ACCEPT_TAC(CONJ dom (CONJ (el 6 cs) (el 7 cs))));
    ALL_TAC] THEN
  (* the composite of sA and x is a homomorphism, so a member ("xfam") *)
  MLCM_USE ["tint"; "odom"; "sah"; "xh"; "xs"; "ptd"; "pts2"] (fun ths ->
    let xo = REWRITE_RULE[o_DEF]
              (MATCH_MP RING_HOMOMORPHISM_COMPOSE
                (CONJ (el 2 ths) (el 3 ths))) in
    MP_TAC(MP mlcy_member_inst
      (mlcm_prove_conj
        [el 0 ths; el 1 ths; xo; el 4 ths; el 5 ths; el 6 ths]
        (lhand(concl mlcy_member_inst))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "ilt") (LABEL_TAC "xfam"))) THEN
  EXISTS_TAC `i:num` THEN
  CONJ_TAC THENL [USE_THEN "ilt" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "xfam" ACCEPT_TAC; ALL_TAC] THEN
  (* the member kills J: sA a = 0, and x and ha i send 0 to 0 *)
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "ak")) THEN
  MLCM_USE ["xfam"; "ain"; "sak"; "ak"; "xh"; "pts1"; "ilt"] (fun ths ->
    let e1 = MATCH_MP (el 0 ths) (el 1 ths) in
    let e2 = EQ_MP (SYM(MATCH_MP (el 2 ths) (el 1 ths))) (el 3 ths) in
    let hah = el 3 (CONJUNCTS(MATCH_MP (el 5 ths) (el 6 ths))) in
    SUBST1_TAC e1 THEN SUBST1_TAC e2 THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 (el 4 ths);
                MATCH_MP RING_HOMOMORPHISM_0 hah]));;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_OPOINT_POSITIVE. The hypotheses: 0 to 48 the front, 49 to 51 the   *)
(* family, 52 and 53 the point x. With the member i of ML_CUT_OPOINT_MEMBER: *)
(* pa i is a domain, so its fraction ring with the map of fractions is a     *)
(* field of fractions of it, and ML_CUT_POSITIVE_POINT applies at i.         *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_OPOINT_POSITIVE = prove
 (mlcy_positive_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(fun hth ->
    let hs = CONJUNCTS hth in
    if length hs <> 54 then failwith "ML_CUT_OPOINT_POSITIVE: the hypotheses"
    else
    X_CHOOSE_THEN `i:num` (fun ith ->
      let cs = CONJUNCTS ith in
      let pt = CONJUNCTS(MATCH_MP (el 49 hs) (el 0 cs)) in
      let dom = MATCH_MP PID_IMP_INTEGRAL_DOMAIN
                 (CONJUNCT1(GEN_REWRITE_RULE I [DVR] (el 0 pt))) in
      let frac = EQ_MP (SYM(ISPEC (rand(concl dom))
                   FIELD_OF_FRACTIONS_FRACTION_RING)) dom in
      let fr = rand(rand(rator(concl frac))) and jf = rand(concl frac) in
      let inst = ISPECL (mlcy_vars @ [`i:num`; fr; jf])
                   ML_CUT_POSITIVE_POINT in
      let pos = MP inst (mlcm_prove_conj (hs @ [el 0 cs; frac; el 2 cs])
                           (lhand(concl inst))) in
      EXISTS_TAC `i:num` THEN
      ACCEPT_TAC(CONJ (el 0 cs) (CONJ (el 1 cs) pos)))
     (MP (SPECL (mlcy_vars @ [mlcy_x]) ML_CUT_OPOINT_MEMBER) hth)));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_opoint_saved_interface;;
type_invention_error := ml_aut_cut_opoint_saved_tie;;
