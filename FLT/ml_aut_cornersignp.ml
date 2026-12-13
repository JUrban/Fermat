(* ========================================================================= *)
(* Modularity lifting, the automorphic side: AT A LEVEL N THAT THE RESIDUE   *)
(* CHARACTERISTIC p DIVIDES EXACTLY ONCE, EVERY NEWFORM OF THE RESIDUAL      *)
(* CLASS IS NEW AT p, AND ITS SIGN AT p IS THE RESIDUAL EIGENVALUE OF U_p.   *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cornerhecke.ml: a corner                *)
(* realization (eT, bT, n, es, ms, i0, pik, e) of the localized H^1 of       *)
(* Gamma_0(N) over a complete discrete valuation ring O with residue field k *)
(* of characteristic p; Th = hecke_local_algebra O (gamma0_hecke_algebra N   *)
(* sp) k pl theta is the local anemic Hecke algebra; thetabar gives the      *)
(* residual eigenvalues of the operators of the level, thetabar (INL p) that *)
(* of U_p when p divides N. A point (Ap, hAp, chp) of Th is a homomorphism   *)
(* chp of Th into a complete discrete valuation ring Ap over O that reflects *)
(* units; the newform data of a point are a level M0 dividing N, a           *)
(* normalized newform f0 of level M0 and an embedding e0 of the ring of its  *)
(* coefficients a_l (l outside sp) into Ap with e0 (a_l) = chp (T_l).        *)
(*                                                                           *)
(* THE MAIN STATEMENT.                                                       *)
(* ML_T1_LEVEL_L3_AT_P: let rbar be a residual representation of the         *)
(*   absolute Galois group over k, absolutely irreducible, with the traces   *)
(*   theta (T_q) and the determinants q at the Frobenius elements at the     *)
(*   primes q outside sp, and suppose that no normalized newform of a level  *)
(*   M0 dividing N and prime to p has a homomorphism e0 of the ring of its   *)
(*   coefficients into a complete discrete valuation ring over O that is     *)
(*   congruent to thetabar (for every such e0 some prime l outside sp has    *)
(*   e0 (a_l) - hAp c a unit, c a lift of thetabar (INL l)). If p divides N  *)
(*   exactly once then, for the newform data (M0, f0, e0) of every point of  *)
(*   Th: p divides M0, thetabar (INL p) = 1 if a_p(f0) = 1, and thetabar     *)
(*   (INL p) = -1 if a_p(f0) = -1.                                           *)
(*                                                                           *)
(* HOW THE PROOF GOES. (1) MLSGP_POINT_LEVEL: p divides the level M0 of the  *)
(* newform of a point. Otherwise the hypothesis gives a prime l outside sp   *)
(* and a lift c of thetabar (INL l) with e0 (a_l) - hAp c = chp (T_l - c) a  *)
(* unit; the point reflects units, so T_l - c is a unit of Th; but its       *)
(* residue is theta (T_l) - pl c = 0 (ML_T1_RING). (2) MLSGP_POINT_LINE: at  *)
(* a point whose newform has p exactly once in its level, p odd, rbar has at *)
(* a place over p a line with unramified quotient on which the Frobenius     *)
(* elements act by the residue of the sign a_p(f0) (MLRMI_POINT_NEW_LINE of  *)
(* FLT/ml_p_refine_occ.ml, for the embedding into                            *)
(* a field of fractions of Ap). (3) MLSGP_SIGN_EQ: the scalar of such a line *)
(* is unique (MLRMI_LINE_SCALAR_UNIQUE: some inertia element acts            *)
(* nontrivially, MLRMI_INERTIA_NE_1), and 1 <> -1 in k, so the newforms of   *)
(* two points with p in their levels have the same sign at p. (4) The        *)
(* statement: some point B has a nonzero class of its system in the span of  *)
(* the casts of the corner (ML_T1_CORNER_POINT_OCCURS); p divides the levels *)
(* of the newforms of B and of the given point A by (1); the sign at p of    *)
(* the newform of B is the residual eigenvalue thetabar (INL p) of U_p,      *)
(* because its system occurs in the corner (MLSG_CORNER_SIGN of FLT/         *)
(* ml_aut_cornersign.ml, at the prime p); and it is the sign of A by (3).    *)
(*                                                                           *)
(* The three lemmas are stated for a ring Ap of any type. Section 1 holds    *)
(* the terms of the statements; the blocks of hypotheses on the level, the   *)
(* coefficient ring and the corner realization, and the clause on the level  *)
(* at a prime that divides N exactly once, are those of FLT/ml_aut_          *)
(* cornerhecke.ml (mlhk_ahead, mlhk_ant0, mlhk_corner, mlhk_l3), so that     *)
(* they are the texts of the theorems that carry them. One general lemma:    *)
(* MLSGP_CX_ONE_NE_NEG_ONE, 1 <> -1 in the complex numbers. No new constant. *)
(* It pins the numeral priorities after its needs lines and restores the     *)
(* interface at its end.                                                     *)
(*                                                                           *)
(* THE NEEDS LINES. The comment at each line names what the text cites from  *)
(* it:                                                                       *)
(*   ml_aut_cornerhecke.ml  the point that occurs in the corner, the terms   *)
(*                          and labels of the blocks, the context of a       *)
(*                          corner; its closure holds the files of the       *)
(*                          corner realization, of the local Hecke algebra   *)
(*                          and its points, and of the newform of a point    *)
(*   ml_p_refine_occ.ml     the line at p of a point new at p, the inertia   *)
(*                          element, the uniqueness of the scalar of a line  *)
(*   ml_aut_cornersign.ml   the sign of a newform whose system occurs in the *)
(*                          corner (its two needs lines are files of the     *)
(*                          closures of the two lines before)                *)
(*   ml_inputs.ml           nothing is cited from it (a file of the closures *)
(*                          of the lines before; the line adds no file)      *)
(* In this order a fresh load reads every file of the closure under the      *)
(* numeral priorities of a fresh load of the line that brings it.            *)
(* ========================================================================= *)
let ml_aut_cornersignp_saved_tie = !type_invention_error;;

(* ML_T1_CORNER_POINT_OCCURS, MLHK_RESIDUE_ONE_NE_NEG_ONE, MLHK_LABELS,      *)
(* MLHK_CORNER_SETUP_TAC, the terms mlhk_ahead, mlhk_fin, mlhk_ant0, mlhk_   *)
(* corner, mlhk_l3, mlhk_v17, mlhk_var, mlhk_qb, mlhk_rbar, the types and    *)
(* the texts mlhk_s_point, mlhk_s_pj, the labels mlhk_lab_. In its closure:  *)
(* mlrk_parse_ctx, MLRK_CTX_TAC, MLRK_USE, MLRK_X_CHOOSE_THEN, MLRK_X_GEN_   *)
(* TAC, MLRK_FRACTION_FIELD (FLT/ml_aut_rungrank.ml, ml_aut_rungrank_        *)
(* q.ml); ML_T1_RING, MLT1_TTL, MLT1_TTL_CARRIER (FLT/ml_aut_t1.ml);         *)
(* MLPT_POINT_NEWFORM (FLT/ml_aut_point.ml); MLPT_VALUATION_LIES_OVER_       *)
(* EXISTS (FLT/ml_p_points.ml); DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE         *)
(* (FLT/ml_p_refine_trace.ml); GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS (FLT/      *)
(* FLT/mf_heckelocalcoeff.ml).                                               *)
type_invention_error := false;;
needs "FLT/ml_aut_cornerhecke.ml";;
(* MLRMI_POINT_NEW_LINE, MLRMI_INERTIA_NE_1, MLRMI_LINE_SCALAR_UNIQUE, the   *)
(* rule mlrmi_mp.                                                            *)
type_invention_error := false;;
needs "FLT/ml_p_refine_occ.ml";;
(* MLSG_CORNER_SIGN.                                                         *)
type_invention_error := false;;
needs "FLT/ml_aut_cornersign.ml";;
(* Nothing is cited from it (a file of the closures of the lines before).    *)
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;

let ml_aut_cornersignp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The terms of the statements. The blocks of hypotheses, the     *)
(* variables and the types are those of FLT/ml_aut_cornerhecke.ml.           *)
(* ========================================================================= *)

(* The hypotheses on the residual representation rbar: it is a residual      *)
(* representation over k, absolutely irreducible, with the traces theta      *)
(* (T_q) and the determinants q at the Frobenius elements outside sp.        *)

let mlsgp_rb =
  map (mlrk_parse_ctx
        (mlhk_qb :: map mlhk_var ["N"; "sp"; "k"; "theta"; "p"] @
         [mlhk_rbar]))
   ["residual_galois_rep (subfield_generated qb {},qb) I k rbar";
    "galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k " ^
    "rbar";
    "!q v m f. prime q /\\ ~(q divides N) /\\ ~(q IN sp) /\\ " ^
    "valuation_lies_over qb (v,m) q /\\ " ^
    "is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f " ^
    "==> ring_matrix_trace k (rbar f) = theta (heckerest N (hecke q 2)) /\\ " ^
    "ring_matrix_det k (rbar f) = ring_of_num k q"];;

(* The clause on the level at the prime p: the clause mlhk_l3 at t := p (for *)
(* the newform data of every point: p divides M0, and the sign a_p(f0)       *)
(* reduces to thetabar (INL p)).                                             *)

let mlsgp_l3p =
  let vs,b = strip_forall mlhk_l3 in
  if not(fst(dest_var(hd vs)) = "t") then failwith "mlsgp: the binder t" else
  list_mk_forall(tl vs,vsubst [mlhk_var "p",hd vs] b);;

(* No newform of a level prime to p is congruent to the residual system: for *)
(* every complete discrete valuation ring Ap over O, every normalized        *)
(* newform f0 of a level M0 that divides Lv and is prime to p, and every     *)
(* homomorphism e0 of the ring of its coefficients a_l (l outside spv) into  *)
(* Ap, some prime l outside spv has e0 (a_l) - hAp c a unit of Ap, c a lift  *)
(* of thetabar (INL l). mlsgp_nolow_gen has the level Lv and the set spv     *)
(* free and the type variable P for the ring Ap; mlsgp_nolow_p is it at the  *)
(* level N and the set sp; mlsgp_nolow is that at the type of the rings of   *)
(* the points of the local algebra.                                          *)

let mlsgp_ApP = `Ap:P ring`;;
let mlsgp_hApP = mk_var("hAp",mk_fun_ty mlhk_r_ty `:P`);;
let mlsgp_chpP = mk_var("chp",mk_fun_ty mlhk_x_ty `:P`);;
let mlsgp_nolow_gen =
  let lv = mk_var("Lv",type_of(mlhk_var "N"))
  and spv = mk_var("spv",type_of(mlhk_var "sp")) in
  list_mk_forall([mlsgp_ApP; mlsgp_hApP],
    mlrk_parse_ctx
     ([lv; spv] @ map mlhk_var ["O"; "k"; "pl"; "thetabar"; "p"] @
      [mlsgp_ApP; mlsgp_hApP])
     ("!M0 f0 e0. M0 divides Lv /\\ ~(p divides M0) /\\ " ^
      "newform M0 2 f0 /\\ qcoefficient (&1) f0 1 = Cx(&1) /\\ " ^
      "DVR Ap /\\ " ^
      "(?mp. maximal_ideal Ap mp /\\ adically_complete Ap mp /\\ " ^
      "FINITE(ring_carrier(quotient_ring Ap mp))) /\\ " ^
      "ring_char Ap = 0 /\\ ring_homomorphism (O,Ap) hAp /\\ " ^
      "finite_algebra (O,Ap) hAp /\\ " ^
      "(!c. c IN ring_carrier O /\\ ring_unit Ap (hAp c) " ^
      "==> ring_unit O c) /\\ " ^
      "ring_homomorphism (subring_generated complex_ring " ^
      "{qcoefficient (&1) f0 l | l | prime l /\\ ~(l divides M0) /\\ " ^
      "~(l IN spv)},Ap) e0 " ^
      "==> ?l c. prime l /\\ ~(l IN spv) /\\ c IN ring_carrier O /\\ " ^
      "pl c = thetabar (INL l) /\\ " ^
      "ring_unit Ap (ring_sub Ap (e0 (qcoefficient (&1) f0 l)) (hAp c))"));;
let mlsgp_nolow_p =
  let fv s = find (fun x -> fst(dest_var x) = s) (frees mlsgp_nolow_gen) in
  vsubst [mlhk_var "N",fv "Lv"; mlhk_var "sp",fv "spv"] mlsgp_nolow_gen;;
let mlsgp_nolow = inst [mlhk_px_ty,`:P`] mlsgp_nolow_p;;

(* The statement ML_T1_LEVEL_L3_AT_P.                                        *)

let mlsgp_l3p_vars = [mlhk_qb] @ mlhk_v17 @ [mlhk_rbar];;
let mlsgp_l3p_hyps =
  mlhk_ahead @ mlhk_ant0 @ mlhk_corner @ mlsgp_rb @ [mlsgp_nolow];;
let mlsgp_l3p_tm =
  list_mk_forall(mlsgp_l3p_vars,
    mk_imp(list_mk_conj mlsgp_l3p_hyps,mlsgp_l3p));;

(* A point (Ap, hAp, chp) of the local algebra into a ring Ap of type P: its *)
(* nine clauses (mlsgp_pointP); its newform data (M0, f0, e0): the level,    *)
(* the newform, its normalization, the embedding and its values (the five    *)
(* clauses mlsgp_dataP). A second point (Bp, hBp, chB) with (M1, f1, eb).    *)

let mlsgp_gvars =
  map mlhk_var ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar"; "l0"; "p"];;
let mlsgp_pvars = mlsgp_gvars @ [mlsgp_ApP; mlsgp_hApP; mlsgp_chpP];;
let mlsgp_pointP = conjuncts(mlrk_parse_ctx mlsgp_pvars mlhk_s_point);;
let mlsgp_dataP =
  conjuncts(mlrk_parse_ctx mlsgp_pvars
   ("M0 divides N /\\ newform M0 2 f0 /\\ " ^
    "qcoefficient (&1) f0 1 = Cx(&1) /\\ " ^
    "ring_monomorphism (subring_generated complex_ring " ^
    "{qcoefficient (&1) f0 l | l | prime l /\\ ~(l divides M0) /\\ " ^
    "~(l IN sp)}," ^
    "Ap) e0 /\\ " ^
    "(!l. prime l /\\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = chp (" ^
    mlhk_s_pj ^ " (heckerest N (hecke l 2))))"));;
if not(length mlsgp_pointP = 9 && length mlsgp_dataP = 5)
then failwith "mlsgp: the clauses of a point" else ();;
let mlsgp_dvar s =
  find (fun v -> fst(dest_var v) = s) (freesl mlsgp_dataP);;
let mlsgp_dvars = map mlsgp_dvar ["M0"; "f0"; "e0"];;
let mlsgp_bsub =
  let mk s v = mk_var(s,type_of v) in
  [mk "Bp" mlsgp_ApP,mlsgp_ApP; mk "hBp" mlsgp_hApP,mlsgp_hApP;
   mk "chB" mlsgp_chpP,mlsgp_chpP; `M1:num`,mlsgp_dvar "M0";
   `f1:complex->complex`,mlsgp_dvar "f0";
   mk "eb" (mlsgp_dvar "e0"),mlsgp_dvar "e0"];;

(* The fourteen hypotheses of ML_T1_RING among those of a corner, and the    *)
(* labels of the hypotheses in the proofs below (those of FLT/               *)
(* ml_aut_cornerhecke.ml for the blocks; the second point).                  *)

let mlsgp_ring14 = map (fun i -> el i mlhk_ant0) (0 -- 13);;
let mlsgp_lab_ring14 = map (fun i -> el i mlhk_lab_ant0) (0 -- 13);;
let mlsgp_lab_pointb =
  ["dvrB"; "maxB"; "chrB"; "hB"; "finB"; "unitB"; "chq"; "chqO"; "chqunit"];;
let mlsgp_lab_data = ["m0"; "nf"; "q1"; "mono"; "eval"];;
let mlsgp_lab_datab = ["m1"; "nf1"; "q11"; "mono1"; "eval1"];;

(* The terms of the lemmas. mlsgp_level_tm: p divides the level of the       *)
(* newform of a point.                                                       *)

let mlsgp_level_tm =
  list_mk_forall(mlsgp_pvars @ mlsgp_dvars,
    mk_imp(list_mk_conj
            (mlsgp_ring14 @ [mlsgp_nolow_p] @ mlsgp_pointP @ mlsgp_dataP),
           mlrk_parse_ctx (mlsgp_pvars @ mlsgp_dvars) "p divides M0"));;

(* mlsgp_line_tm: at a point whose newform has p exactly once in its level,  *)
(* p odd, rbar has a line at a place (v,m) over p with unramified quotient   *)
(* on which the Frobenius elements act by the residue of the sign a_p(f0);   *)
(* the conclusion is that of MLRMI_POINT_NEW_LINE (FLT/                      *)
(* ml_p_refine_occ.ml), taken from it; the hypothesis ~(p = 2) (the clause   *)
(* of mlhk_ant0, as in mlsgp_signeq_tm) is the last one, with the label      *)
(* "p2". mlsgp_signeq_tm: the newforms of two points with p in their levels  *)
(* have the same sign at p.                                                  *)

let mlsgp_lvars =
  mlhk_qb :: map mlhk_var ["N"; "sp"; "O"; "k"; "pl"; "theta"; "p"] @
  [mlhk_rbar; mlsgp_ApP; mlsgp_hApP; mlsgp_chpP];;
let mlsgp_line_concl =
  let con = rand(snd(strip_forall(concl MLRMI_POINT_NEW_LINE))) in
  let con' = inst [mlhk_q_ty,`:Q`; mlhk_k_ty,`:K`] con in
  let fv s = find (fun v -> fst(dest_var v) = s) (frees con') in
  vsubst [mlhk_qb,fv "k"; mlhk_var "k",fv "kf"; mlhk_rbar,fv "rbar";
          mlhk_var "p",fv "p"] con';;
let mlsgp_line_place =
  mlrk_parse_ctx mlsgp_lvars
   ("valuation_lies_over qb (v,m) p /\\ " ^
    "s0 IN group_carrier (inertia_group (subfield_generated qb {},qb) I " ^
    "(subring_generated qb v) m) /\\ ~(rbar s0 = ring_matrix_1 k)");;
let mlsgp_common =
  map (fun i -> el i mlhk_ahead) [0; 1; 2] @
  map (fun i -> el i mlhk_ant0) [0; 1; 2; 4; 5; 6; 14; 16] @ mlsgp_rb;;
let mlsgp_point7 = map (fun i -> el i mlsgp_pointP) [0; 1; 2; 3; 5; 6; 7];;
let mlsgp_line_tm =
  let fv s = find (fun v -> fst(dest_var v) = s) (frees mlsgp_line_place) in
  let pm0 = mlrk_parse_ctx (mlsgp_pvars @ mlsgp_dvars)
   "p divides M0 /\\ ~(p EXP 2 divides N)" in
  list_mk_forall(mlsgp_lvars @ mlsgp_dvars @ map fv ["v"; "m"; "s0"],
    mk_imp(list_mk_conj
            (mlsgp_common @ mlsgp_point7 @ mlsgp_dataP @ conjuncts pm0 @
             conjuncts mlsgp_line_place @ [el 15 mlhk_ant0]),
           mlsgp_line_concl));;
let mlsgp_lab_common =
  ["qbar"; "finsp"; "psp"; "n0"; "primes"; "dvro"; "res"; "adic"; "theta";
   "pp"; "pnu"; "rb1"; "rb2"; "rb3"];;
let mlsgp_lab_point7 =
  ["dvrA"; "maxA"; "chA"; "hA"; "unitA"; "chp"; "chpO"];;
let mlsgp_lab_point7b =
  ["dvrB"; "maxB"; "chrB"; "hB"; "unitB"; "chq"; "chqO"];;
let mlsgp_lab_line =
  mlsgp_lab_common @ mlsgp_lab_point7 @ mlsgp_lab_data @
  ["pm0"; "pnsq"; "val"; "s0in"; "s0ne"; "p2"];;

let mlsgp_signeq_tm =
  let p2 = el 15 mlhk_ant0
  and pnsq = mlrk_parse_ctx mlsgp_gvars "~(p EXP 2 divides N)" in
  let pa =
    mlsgp_point7 @ mlsgp_dataP @
    [mlrk_parse_ctx (mlsgp_pvars @ mlsgp_dvars) "p divides M0"] in
  let pb = map (vsubst mlsgp_bsub) pa in
  let bvars = map fst mlsgp_bsub in
  let con = mlrk_parse_ctx (mlsgp_pvars @ mlsgp_dvars @ bvars)
   "qcoefficient (&1) f0 p = Cx(&1) <=> qcoefficient (&1) f1 p = Cx(&1)" in
  list_mk_forall(mlsgp_lvars @ mlsgp_dvars @ bvars,
    mk_imp(list_mk_conj(mlsgp_common @ [p2; pnsq] @ pa @ pb),con));;
let mlsgp_lab_signeq =
  mlsgp_lab_common @ ["p2"; "pnsq"] @
  mlsgp_lab_point7 @ mlsgp_lab_data @ ["pm0"] @
  mlsgp_lab_point7b @ mlsgp_lab_datab @ ["pm1"];;

(* ========================================================================= *)
(* Section 2. The level of the newform of a point is divisible by p.         *)
(* ========================================================================= *)

(* 1 <> -1 in the complex numbers.                                           *)

let MLSGP_CX_ONE_NE_NEG_ONE = prove
 (`~(Cx(&1) = --Cx(&1))`,
  REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Under the fourteen hypotheses of ML_T1_RING and the hypothesis that no    *)
(* newform of a level prime to p is congruent to the residual system: at a   *)
(* point (Ap, hAp, chp) of the local algebra with newform data (M0, f0, e0), *)
(* p divides M0. Otherwise there are a prime l outside sp and a lift a of    *)
(* thetabar (INL l) with e0 (a_l) - hAp a a unit of Ap; it is the image      *)
(* under chp of T_l - a, which is then a unit of the local algebra (the      *)
(* point reflects units) with residue theta (T_l) - pl a = 0.                *)
(* ------------------------------------------------------------------------- *)

let MLSGP_POINT_LEVEL = prove
 (mlsgp_level_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlsgp_lab_ring14 @ ["nolow"] @ mlhk_lab_point @ mlsgp_lab_data)) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "pnd") THEN
  (* The hypothesis at the point: l and a. *)
  MLRK_CTX_TAC ["Ap"; "hAp"; "M0"; "f0"; "e0"] (fun tms ->
   MLRK_USE
    ["nolow"; "m0"; "pnd"; "nf"; "q1"; "dvrA"; "maxA"; "chA"; "hA"; "finA";
     "unitA"; "mono"]
    (fun ths ->
      let hom = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (last ths) in
      MP_TAC(mlrmi_mp "MLSGP_POINT_LEVEL" (SPECL tms (hd ths))
        (butlast(tl ths) @ [hom])))) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (MLRK_X_CHOOSE_THEN "a"
   (MLHK_LABELS ["lpr"; "lsp"; "ain"; "aeq"; "aun"]))) THEN
  (* The local algebra: its residue map, the structure map, the projection. *)
  MLRK_USE mlsgp_lab_ring14 (fun ths ->
    let cs = CONJUNCTS(MATCH_MP ML_T1_RING (end_itlist CONJ ths)) in
    LABEL_TAC "resT" (el 0 cs) THEN LABEL_TAC "homHT" (el 1 cs) THEN
    LABEL_TAC "resHT" (el 2 cs) THEN LABEL_TAC "homPJ" (el 6 cs) THEN
    LABEL_TAC "resPJ" (el 7 cs)) THEN
  (* x = the image of T_l, y = the image of a: chp (x - y) is a unit of Ap, *)
  (* so x - y is a unit of the local algebra, and its residue is 0.         *)
  MLRK_USE
   ["primes"; "lpr"; "lsp"; "ain"; "aeq"; "aun"; "resT"; "homHT"; "resHT";
    "homPJ"; "resPJ"; "tht"; "chp"; "chpO"; "chpunit"; "eval"; "res"]
   (fun ths ->
     let th i = el i ths in
     let lo = CONJ (th 1) (th 2) and ain = th 3 in
     let nsl = [`N:num`; `sp:num->bool`; rand(concl(th 1))] in
     let tin = SUBS [MP (SPECL nsl MLT1_TTL) lo]
                 (MP (SPECL nsl MLT1_TTL_CARRIER) (th 0)) in
     let xin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (th 9) tin)
     and yin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (th 7) ain) in
     let xy = CONJ xin yin in
     let dth = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (th 12)) xy in
     let aun = SUBS [SYM dth]
       (SUBS [MATCH_MP (th 15) lo; SYM(MATCH_MP (th 13) ain)] (th 5)) in
     let uth = MATCH_MP (th 14) (CONJ (MATCH_MP RING_SUB xy) aun) in
     let homres = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
       (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] (th 6)))
     and hompl = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
       (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] (th 16))) in
     let uk = MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE (CONJ homres uth) in
     let rsub = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB homres) xy in
     let rx = TRANS (MATCH_MP (th 10) tin) (MATCH_MP (th 11) lo)
     and ry = TRANS (MATCH_MP (th 8) ain) (th 4) in
     let kin = SUBS [th 4]
       (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ hompl ain)) in
     let zth = TRANS (SUBS [rx; ry] rsub) (MATCH_MP RING_SUB_REFL kin) in
     MP_TAC(SUBS [zth] uk) THEN
     REWRITE_TAC[MATCH_MP FIELD_UNIT (MATCH_MP RESIDUE_MAP_FIELD (th 16))]));;

(* ========================================================================= *)
(* Section 3. The signs at p of the newforms of the points whose levels are  *)
(* divisible by p.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At a point (Ap, hAp, chp) whose newform (M0, f0, e0) has p in its level   *)
(* (exactly once, as p^2 does not divide N), p odd: rbar has at the place    *)
(* (v,m) over p a line with unramified quotient on which the Frobenius       *)
(* elements act by ep, the image in k of the sign a_p(f0). It is             *)
(* MLRMI_POINT_NEW_LINE (FLT/ml_p_refine_occ.ml) at a field of               *)
(* fractions (Fr, jf) of Ap and the embedding jf o e0; an inertia element s0 *)
(* with rbar(s0) <> 1 is a hypothesis. The line is for odd primes, hence the *)
(* hypothesis ~(p = 2).                                                      *)
(* ------------------------------------------------------------------------- *)

let MLSGP_POINT_LINE = prove
 (mlsgp_line_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS mlsgp_lab_line) THEN
  (* A field of fractions of Ap, and the newform with values in it. *)
  USE_THEN "dvrA" (fun th -> LABEL_TAC "idA"
   (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
     (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)))) THEN
  USE_THEN "idA" (MP_TAC o MATCH_MP MLRK_FRACTION_FIELD) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "Fr" (MLRK_X_CHOOSE_THEN "jf"
   (LABEL_TAC "frac"))) THEN
  USE_THEN "frac" (fun th -> LABEL_TAC "monoF"
   (el 2 (CONJUNCTS(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th)))) THEN
  MLRK_USE ["mono"; "monoF"] (fun ths -> LABEL_TAC "monoe"
    (MATCH_MP RING_MONOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  MLRK_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> (jf o e0) (qcoefficient (&1) f0 l) = " ^
    "jf (chp (" ^ mlhk_s_pj ^ " (heckerest N (hecke l 2))))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "evalF")) THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    AP_TERM_TAC THEN USE_THEN "eval" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* p is 0 in k; the Hecke algebra has a finite basis over the integers;   *)
  (* p^2 does not divide M0.                                                *)
  SUBGOAL_THEN `(pl:R->K) (ring_of_num O p) = ring_0 k` (LABEL_TAC "plp")
  THENL
   [MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`;
                   `ring_of_num (O:R ring) p`] RESIDUE_MAP_UNIT) THEN
    MLRK_USE ["res"; "pnu"] (fun ths -> REWRITE_TAC(RING_OF_NUM :: ths));
    ALL_TAC] THEN
  USE_THEN "n0" (fun th -> LABEL_TAC "bz"
   (MP (SPECL [`N:num`; `sp:num->bool`] GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS)
       th)) THEN
  MLRK_USE ["m0"; "pnsq"] (fun ths -> LABEL_TAC "pnsq0"
   (MATCH_MP (MESON[DIVIDES_TRANS]
      `!a b c:num. b divides c /\ ~(a divides c) ==> ~(a divides b)`)
     (CONJ (el 0 ths) (el 1 ths)))) THEN
  (* The line of MLRMI_POINT_NEW_LINE. *)
  (MLRK_CTX_TAC
    ["qb"; "N"; "sp"; "O"; "k"; "pl"; "theta"; "rbar"; "p"; "Ap"; "hAp";
     "chp"; "Fr"; "jf"; "M0"; "f0"; "jf o e0"; "v"; "m"; "s0"]
    (fun tms ->
      MLRK_USE
       ["qbar"; "dvro"; "res"; "adic"; "pp"; "p2"; "plp"; "rb1"; "rb2";
        "finsp"; "psp"; "n0"; "primes"; "bz"; "theta"; "rb3"; "dvrA"; "maxA";
        "chA"; "hA"; "unitA"; "chp"; "chpO"; "frac"; "m0"; "nf"; "q1";
        "monoe"; "evalF"; "pm0"; "pnsq0"; "val"; "s0in"; "s0ne"]
       (fun ths -> ACCEPT_TAC(mlrmi_mp "MLSGP_POINT_LINE"
         (ISPECL tms MLRMI_POINT_NEW_LINE) ths)))));;

(* ------------------------------------------------------------------------- *)
(* Two points (Ap, hAp, chp) and (Bp, hBp, chB) of the local algebra, into   *)
(* rings of one type, whose newforms f0 and f1 have p in their levels, at a  *)
(* level N that p^2 does not divide: a_p(f0) = 1 if and only if a_p(f1) = 1. *)
(* Both newforms give a line of rbar at one place over p whose quotient is   *)
(* unramified, with the Frobenius elements acting on it by the residue of    *)
(* the sign (MLSGP_POINT_LINE); the scalar of such a line is unique (MLRMI_  *)
(* LINE_SCALAR_UNIQUE, with an inertia element that acts nontrivially:       *)
(* MLRMI_INERTIA_NE_1), and 1 <> -1 in k.                                    *)
(* ------------------------------------------------------------------------- *)

let MLSGP_SIGN_EQ = prove
 (mlsgp_signeq_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS mlsgp_lab_signeq) THEN
  (* The determinants of rbar at the Frobenius elements outside sp. *)
  MLRK_CTX_TAC
   ["!q v m f. prime q /\\ ~(q divides N) /\\ ~(q IN sp) /\\ " ^
    "valuation_lies_over qb (v,m) q /\\ " ^
    "is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f " ^
    "==> ring_matrix_det k (rbar f) = ring_of_num k q"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "det")) THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "rb3" (fun th -> FIRST_ASSUM(fun a ->
      ACCEPT_TAC(CONJUNCT2(MATCH_MP th a))));
    ALL_TAC] THEN
  (* p is 0 in k. *)
  USE_THEN "res" (fun th -> LABEL_TAC "hompl"
   (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
     (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th)))) THEN
  SUBGOAL_THEN `ring_of_num (k:K ring) p = ring_0 k` (LABEL_TAC "pnum")
  THENL
   [USE_THEN "hompl" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`;
                   `ring_of_num (O:R ring) p`] RESIDUE_MAP_UNIT) THEN
    MLRK_USE ["res"; "pnu"] (fun ths -> REWRITE_TAC(RING_OF_NUM :: ths));
    ALL_TAC] THEN
  (* A place (v,m) over p and an inertia element s0 at it that acts         *)
  (* nontrivially.                                                          *)
  USE_THEN "qbar" (fun th ->
    let qs = CONJUNCTS(GEN_REWRITE_RULE I [qbar_setting] th) in
    USE_THEN "pp" (fun pp -> MP_TAC(MATCH_MP MLPT_VALUATION_LIES_OVER_EXISTS
     (end_itlist CONJ
       [MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD (el 0 qs); el 1 qs;
        pp])))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "v" (MLRK_X_CHOOSE_THEN "m"
   (LABEL_TAC "val"))) THEN
  MLRK_CTX_TAC ["qb"; "k"; "rbar"; "p"; "sp"; "N"; "v"; "m"] (fun tms ->
    MLRK_USE
     ["qbar"; "rb1"; "pp"; "p2"; "pnum"; "finsp"; "n0"; "det"; "val"]
     (fun ths -> MP_TAC(mlrmi_mp "MLSGP_SIGN_EQ: inertia"
       (ISPECL tms MLRMI_INERTIA_NE_1) ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "s0" (CONJUNCTS_THEN2 (LABEL_TAC "s0in")
   (LABEL_TAC "s0ne"))) THEN
  (* The lines of the two newforms at (v,m), with the scalars z1 and z2. *)
  (MLRK_CTX_TAC
    ["qb"; "N"; "sp"; "O"; "k"; "pl"; "theta"; "p"; "rbar"; "Ap"; "hAp";
     "chp"; "M0"; "f0"; "e0"; "v"; "m"; "s0"]
    (fun tms -> MLRK_USE mlsgp_lab_line
      (fun ths -> MP_TAC(mlrmi_mp "MLSGP_SIGN_EQ: the first line"
        (ISPECL tms MLSGP_POINT_LINE) ths)))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "P1" (MLRK_X_CHOOSE_THEN "z1"
   (MLHK_LABELS ["sgA"; "matA"; "udA"; "decA"; "inA"; "frA"]))) THEN
  (MLRK_CTX_TAC
    ["qb"; "N"; "sp"; "O"; "k"; "pl"; "theta"; "p"; "rbar"; "Bp"; "hBp";
     "chB"; "M1"; "f1"; "eb"; "v"; "m"; "s0"]
    (fun tms -> MLRK_USE
      (mlsgp_lab_common @ mlsgp_lab_point7b @ mlsgp_lab_datab @
       ["pm1"; "pnsq"; "val"; "s0in"; "s0ne"; "p2"])
      (fun ths -> MP_TAC(mlrmi_mp "MLSGP_SIGN_EQ: the second line"
        (ISPECL tms MLSGP_POINT_LINE) ths)))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "P2" (MLRK_X_CHOOSE_THEN "z2"
   (MLHK_LABELS ["sgB"; "matB"; "udB"; "decB"; "inB"; "frB"]))) THEN
  (* The scalars lie in k and are equal. *)
  MLRK_CTX_TAC ["z1 IN ring_carrier k /\\ z2 IN ring_carrier k"]
   (fun tms -> SUBGOAL_THEN (hd tms)
     (CONJUNCTS_THEN2 (LABEL_TAC "z1in") (LABEL_TAC "z2in"))) THENL
   [CONJ_TAC THENL [USE_THEN "sgA" MP_TAC; USE_THEN "sgB" MP_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2)) THEN
    SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["qb"; "k"; "rbar"; "p"; "v"; "m"; "s0"; "P1"; "z1"; "P2"; "z2"]
   (fun tms -> MLRK_USE
     ["qbar"; "rb1"; "pp"; "val"; "s0in"; "s0ne"; "matA"; "matB"; "z1in";
      "z2in"; "inA"; "frA"; "inB"; "frB"]
     (fun ths -> LABEL_TAC "zeq" (mlrmi_mp "MLSGP_SIGN_EQ: the scalars"
       (ISPECL tms MLRMI_LINE_SCALAR_UNIQUE) ths))) THEN
  (* The signs: 1 <> -1 in k and in the complex numbers. *)
  MLRK_USE ["res"; "pp"; "p2"; "pnu"] (fun ths -> LABEL_TAC "ne1"
   (MATCH_MP MLHK_RESIDUE_ONE_NE_NEG_ONE (end_itlist CONJ ths))) THEN
  MLRK_USE ["sgA"; "sgB"; "zeq"; "ne1"] (fun ths ->
    MESON_TAC(MLSGP_CX_ONE_NE_NEG_ONE :: ths)));;

(* ========================================================================= *)
(* Section 4. The statement.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ML_T1_LEVEL_L3_AT_P. Some point B = (Bp, hBp, chB) of the local algebra   *)
(* has a nonzero class zc of its system in the span of the casts of the      *)
(* corner (ML_T1_CORNER_POINT_OCCURS); let (M1, f1, eb) be its newform data  *)
(* (MLPT_POINT_NEWFORM). For the given point A = (Ap, hAp, chp) with data    *)
(* (M0, f0, e0): p divides M1 and M0 (MLSGP_POINT_LEVEL); the sign of f1 at  *)
(* p is the residual eigenvalue thetabar (INL p), because the class zc lies  *)
(* in the span of the casts of the corner (MLSG_CORNER_SIGN of FLT/          *)
(* ml_aut_cornersign.ml at the prime p; hBp is injective); f0 and f1 have    *)
(* the same sign at p (MLSGP_SIGN_EQ).                                       *)
(* ------------------------------------------------------------------------- *)

let ML_T1_LEVEL_L3_AT_P = prove
 (mlsgp_l3p_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_ahead @ mlhk_lab_ant0 @ mlhk_lab_corner @
    ["rb1"; "rb2"; "rb3"; "nolow"])) THEN
  MLHK_CORNER_SETUP_TAC THEN
  (* The point B and its class zc. *)
  MLRK_USE (mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_corner) (fun ths ->
    MP_TAC(MP (SPECL mlhk_v17 ML_T1_CORNER_POINT_OCCURS)
              (end_itlist CONJ ths))) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "Bp" (MLRK_X_CHOOSE_THEN "hBp"
   (MLRK_X_CHOOSE_THEN "chB" (MLRK_X_CHOOSE_THEN "zc"
     (MLHK_LABELS (mlsgp_lab_pointb @ ["zin"; "zne"; "zeig"])))))) THEN
  (* The point A and its newform data. *)
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (["ppx"; "pdiv"; "pnsq"] @ mlhk_lab_point @
    ["m0"; "nf"; "q1"; "eig"; "mono"; "eval"])) THEN
  (* The newform data (M1, f1, eb) of the point B. *)
  MLRK_USE ["homPJ"; "chq"] (fun ths -> LABEL_TAC "homc"
   (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))) THEN
  USE_THEN "dvrB" (fun th -> LABEL_TAC "idB"
   (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
     (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)))) THEN
  MLRK_USE ["n0"; "primes"; "idB"; "chrB"; "homc"] (fun ths ->
    MP_TAC(REWRITE_RULE[o_THM]
     (MATCH_MP MLPT_POINT_NEWFORM (end_itlist CONJ ths)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:num` (X_CHOOSE_THEN `f1:complex->complex`
   (MLRK_X_CHOOSE_THEN "eb"
     (MLHK_LABELS ["m1"; "nf1"; "q11"; "eig1"; "mono1"; "eval1"])))) THEN
  (* p divides the levels M1 and M0. *)
  MLRK_CTX_TAC
   ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar"; "l0"; "p"; "Bp"; "hBp";
    "chB"; "M1"; "f1"; "eb"]
   (fun tms -> MLRK_USE
     (mlsgp_lab_ring14 @ ["nolow"] @ mlsgp_lab_pointb @ mlsgp_lab_datab)
     (fun ths -> LABEL_TAC "pm1" (mlrmi_mp "the level of the point B"
       (ISPECL tms MLSGP_POINT_LEVEL) ths))) THEN
  MLRK_CTX_TAC
   ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar"; "l0"; "p"; "Ap"; "hAp";
    "chp"; "M0"; "f0"; "e0"]
   (fun tms -> MLRK_USE
     (mlsgp_lab_ring14 @ ["nolow"] @ mlhk_lab_point @ mlsgp_lab_data)
     (fun ths -> LABEL_TAC "pm0" (mlrmi_mp "the level of the point A"
       (ISPECL tms MLSGP_POINT_LEVEL) ths))) THEN
  (* hBp is injective: a monomorphism of O into Bp. *)
  MLRK_CTX_TAC ["ring_monomorphism (O,Bp) hBp"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "monoB")) THENL
   [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
    USE_THEN "hB" (fun th -> REWRITE_TAC[th]) THEN
    MLRK_X_GEN_TAC "x" THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xz")) THEN
    MLRK_CTX_TAC ["O"; "Bp"; "ring_kernel (O,k) pl"; "p"; "hBp"; "x"]
     (fun tms -> MATCH_MP_TAC(ISPECL tms
        DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE)) THEN
    MLRK_USE ["dvro"; "maxO"; "pinO"; "pp"; "hB"; "chrB"; "xin"; "xz"]
     (fun ths -> ACCEPT_TAC(end_itlist CONJ
       [el 0 ths; el 1 ths; el 2 ths; MATCH_MP PRIME_IMP_NZ (el 3 ths);
        el 4 ths; el 5 ths; el 6 ths; el 7 ths]));
    ALL_TAC] THEN
  (* The sign of f1 at p is the residual eigenvalue of U_p: the system of B *)
  (* occurs in the corner.                                                  *)
  MLRK_CTX_TAC
   ["\\l. chB (" ^ mlhk_s_pj ^ " (heckerest N (hecke l 2)))";
    "N"; "sp"; "O"; "k"; "pl"; "thetabar"; "n"; "es"; "ms"; "i0"; "pik";
    "Bp"; "hBp"; "M1"; "f1"; "eb"; "zc"; "p"]
   (fun tms -> MLRK_USE
     ["finsp"; "n0"; "primes"; "dvro"; "res"; "split"; "i0n"; "pikh"; "pikc";
      "pikg"; "cpar"; "pp"; "pdiv"; "pnsq"; "idB"; "chrB"; "monoB"; "m1";
      "nf1"; "q11"; "eig1"; "mono1"; "eval1"; "pm1"; "zin"; "zne"; "zeig"]
     (fun ths -> LABEL_TAC "bsign" (mlrmi_mp "the sign of the point B"
       (CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL tms MLSG_CORNER_SIGN))
       ths))) THEN
  (* f0 and f1 have the same sign at p. *)
  (MLRK_CTX_TAC
    ["qb"; "N"; "sp"; "O"; "k"; "pl"; "theta"; "p"; "rbar"; "Ap"; "hAp";
     "chp"; "M0"; "f0"; "e0"; "Bp"; "hBp"; "chB"; "M1"; "f1"; "eb"]
    (fun tms -> MLRK_USE mlsgp_lab_signeq
      (fun ths -> LABEL_TAC "sgeq" (mlrmi_mp "the signs of the two points"
        (ISPECL tms MLSGP_SIGN_EQ) ths)))) THEN
  (* The three clauses. *)
  MLRK_USE ["pm0"; "bsign"; "sgeq"] (fun ths ->
    REWRITE_TAC[el 0 ths] THEN MP_TAC(el 1 ths) THEN MP_TAC(el 2 ths)) THEN
  MP_TAC MLSGP_CX_ONE_NE_NEG_ONE THEN MESON_TAC[]);;

the_interface := ml_aut_cornersignp_saved_interface;;
type_invention_error := ml_aut_cornersignp_saved_tie;;
